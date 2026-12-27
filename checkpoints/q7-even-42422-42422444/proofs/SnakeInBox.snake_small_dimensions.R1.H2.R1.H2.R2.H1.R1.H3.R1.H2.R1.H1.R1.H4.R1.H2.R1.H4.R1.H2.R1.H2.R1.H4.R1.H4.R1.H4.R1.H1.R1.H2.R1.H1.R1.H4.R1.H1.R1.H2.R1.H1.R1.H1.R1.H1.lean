import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s46274 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 88521223348365) (lf 92369446043676) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911211163) (lf 1080966173204283450) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272225) (lf 972885281718435862) (lf 15101272225) (lf 15101272225))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528894308389) (lf 102265856147496) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 963886876543598676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 7305703380186586021930) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 819754097556504628) (lf 1812111379) (lf 1812111379)) (node (lf 8633913990596238000266) (lf 819754096281436212) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178579089) (lf 5682263782215928414216) (lf 132505178579089) (lf 132505178579089)) (lf 958563)) (node (node (lf 7896026205551422750854) (lf 1080981567373705302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405331) (lf 125356540198966) (lf 3691405331) (lf 3691405331)) (node (lf 119311441764505) (lf 7305604284502109274124) (lf 119311441764505) (lf 119311441764505)) (lf 3326223))) (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 6375858207) (lf 8633895967397272535068) (lf 6375858207) (lf 6375858207)) (node (lf 4228309023) (lf 131955623329876) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 972886381498515482) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (node (lf 127005338443943) (lf 954855488033030184) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495239061920104516) (lf 8634058128869695373398) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207784521898) (lf 999917876343980080) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46731190542357) (lf 12214951990) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611226252) (lf 128654940913716) (lf 11611226252) (lf 11611226252)) (node (lf 14430134419) (lf 972865489569316872) (lf 14430134419) (lf 14430134419)) (lf 991349)) (node (node (lf 88520954912905) (lf 128652189565034) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094074917) (lf 8043744286519220420662) (lf 4094074917) (lf 4094074917)) (node (lf 1558295504352788506) (lf 1044931879968833548) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 53328528777233) (lf 128653330300956) (lf 53328528777233) (lf 53328528777233)) (node (lf 6778626117) (lf 126458870415456) (lf 6778626117) (lf 6778626117)) (node (lf 13208364209366475784230) (lf 118758396182564) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 1433739) (lf 10200743943) (lf 1433739) (lf 1433739)) (node (lf 3288670245) (lf 837764096744439852) (lf 3288670245) (lf 3288670245)) (node (lf 7449747535) (lf 1026940569861783642) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 972886384317087812) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136316053) (lf 14362402902) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 8412679166894570913844) (lf 16040468655) (lf 16040468655)) (node (lf 117112082825364) (lf 8781505937789120135176) (lf 117112082825364) (lf 117112082825364)) (lf 16577781943)) (node (node (lf 87421711769747) (lf 810731503863889944) (lf 87421711769747) (lf 87421711769747)) (node (lf 100617327796375) (lf 112162668904506) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690001951) (lf 7674566191972782178324) (lf 53332690001951) (lf 53332690001951)) (lf 3244331))) (node (node (node (lf 6198790635083801870468) (lf 3359083) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1008894837821505680) (lf 8634085118581622439964) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023109831) (lf 8043744298613848326220) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 127557308121124) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 954848891969896476) (lf 3288604689) (lf 3288604689)) (node (lf 58827831877675) (lf 8634058105779951190060) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 1080990362460094566) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713616) (lf 1071984267951456326) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517546404981246148614) (lf 16107233392) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030849709) (lf 8855464075059188760628) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441649815) (lf 5903624713299868942348) (lf 119311441649815) (lf 119311441649815)) (lf 3293443)) (node (node (lf 18143888236565) (lf 10201530392) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120623129) (lf 8486457139288823463994) (lf 8120623129) (lf 8120623129)) (node (lf 1008928926708908190) (lf 1071984264596013076) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309881)))) (node (node (node (node (lf 155659) (lf 3424585) (lf 155659) (lf 155659)) (node (lf 86321998758028) (lf 8633850931400998748188) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155389082) (lf 123158993305676) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913040483) (lf 7010483408616565243930) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 88253503491431971867082756) (lf 112161460944936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416455883) (lf 8634085149367948017748) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 972881984525680682) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 12080734260) (lf 10403094675) (lf 10403094675)) (node (lf 33538393350187) (lf 8043618184630142189620) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080978823360118928) (lf 7010438362724686807048) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 974899)) (node (node (lf 2214797335) (lf 1026943869403299936) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 12214796342) (lf 12148170915) (lf 12148170915)) (node (lf 1008925627905638552) (lf 7305631306099873546252) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211543))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 14966595743) (lf 8264979100320919928860) (lf 14966595743) (lf 14966595743)) (node (lf 860289795624386718) (lf 125358687682646) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604253569890156580) (lf 999917874867585050) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 385035) (lf 3383707) (lf 385035) (lf 385035)) (node (lf 6715398561535624495238) (lf 1026913082071089192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724082829) (lf 1008923972329013334) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211051) (lf 7305793463174249873470) (lf 7584211051) (lf 7584211051))) (node (node (lf 83418980840616371656237060) (lf 12483387450) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719399) (lf 8043699249423435006004) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 792708304429416456) (lf 46734814781461) (lf 46734814781461)) (lf 2023543)) (node (node (lf 720660063086346376) (lf 85772107743256) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93091568025196665124454420) (lf 963870383869182006) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245001371) (lf 972888579582279692) (lf 122610245001371) (lf 122610245001371)) (lf 3277089))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 10625756950164884652056) (lf 8412670146501176623132) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 125908377247941) (lf 126459138850916) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643271) (lf 891809487940616228) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695879) (lf 954846692946640920) (lf 1695879) (lf 1695879)) (node (lf 97318121824393) (lf 119858310889516) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 1053962167626055770) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058063) (lf 8191291225207982391364) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136283269) (lf 15033491552) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226791) (lf 963869284357554228) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248672326) (lf 1044943974328483848) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 25502318652)) (node (node (lf 120407060603027) (lf 819738703118647320) (lf 120407060603027) (lf 120407060603027)) (node (lf 135801968320663) (lf 123157785346106) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 1071938082556903444) (lf 6376054815) (lf 6376054815)) (lf 3522861))) (node (node (node (lf 756688309946753158) (lf 3506539) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2617548835) (lf 1026906485001322524) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575865442438) (lf 8634058123372137234508) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8781695141208057757862) (lf 130857453862948) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715085) (lf 1080949681536499740) (lf 10805715085) (lf 10805715085)) (node (lf 96218878664867) (lf 1026915281094344748) (lf 96218878664867) (lf 96218878664867)) (node (lf 62128917192783) (lf 936845487368699952) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194345) (lf 1044957172897398858) (lf 16175194345) (lf 16175194345))) (node (node (lf 100615582834835) (lf 983051) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030833297) (lf 1035926878395613236) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 6493920523659648335884) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 33537051025429) (lf 8855355973274968883224) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120508441) (lf 8043744288718243676218) (lf 8120508441) (lf 8120508441)) (node (lf 53332689952801) (lf 972865490508840982) (lf 53332689952801) (lf 53332689952801)) (lf 3473723)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 2214846487) (lf 7896017197248293535772) (lf 2214846487) (lf 2214846487)) (node (lf 4094124077) (lf 131955086458956) (lf 4094124077) (lf 4094124077)) (node (lf 7181459491) (lf 118757590859802) (lf 7181459491) (lf 7181459491))) (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (node (lf 88859811084653856798556166) (lf 123156577386536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982156300426) (lf 1026937271326900308) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355938164155175485482) (lf 999917875941326890) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12013723795) (lf 1008905281637974068) (lf 12013723795) (lf 12013723795)) (node (lf 33538393350181) (lf 837768494790950964) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 972859992011096072) (lf 5839167571) (lf 5839167571)) (lf 13651122103079349665842)) (node (node (lf 1677893641) (lf 123153356161031) (lf 1677893641) (lf 1677893641)) (node (lf 12282388627) (lf 8265060179407863906358) (lf 12282388627) (lf 12282388627)) (node (lf 123159866671256) (lf 127552744357900) (lf 123159866671256) (lf 123159866671256)) (lf 3326231))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 12819095703) (lf 837755300651417628) (lf 12819095703) (lf 12819095703)) (node (lf 105015575691422) (lf 14362280022) (lf 105015575691422) (lf 105015575691422)) (node (lf 15571132642) (lf 972881983854592032) (lf 15571132642) (lf 15571132642))) (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (node (lf 8486322024707295297670) (lf 810742498980167724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936861435992506508) (lf 1053959968602800214) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856897071) (lf 972886383914434622) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626131) (lf 102263910498362) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 8265096207105371308084) (lf 4228243499) (lf 4228243499)) (node (lf 1531287650685190164) (lf 1044926382142177288) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 8121147447)) (node (node (lf 972865490711134344) (lf 92369177608216) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1482900) (lf 981884782378696758) (lf 1482900) (lf 1482900)) (node (lf 122060489179290) (lf 127557845483532) (lf 122060489179290) (lf 122060489179290)) (lf 3162407))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 123705863954589) (lf 8634040082585348653084) (lf 123705863954589) (lf 123705863954589)) (node (lf 125358554316997) (lf 128658296356966) (lf 125358554316997) (lf 125358554316997)) (node (lf 131407277777063) (lf 118760006991908) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842271574581133446) (lf 1008889888743620632) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96768366002312) (lf 128654404042796) (lf 96768366002312) (lf 96768366002312)) (node (lf 14027448519) (lf 8855473106447699329120) (lf 14027448519) (lf 14027448519)) (node (lf 1080995317913796814) (lf 1071975471724216388) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7822230218758660702340) (lf 15301927012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688749) (lf 8634058110177997701172) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038389123694614) (lf 8191291192222633558024) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 210014640521278)) (node (node (lf 120409073901723) (lf 116558433779736) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107986125593821334) (lf 131953878499386) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025195679) (lf 8191264177221939052564) (lf 123710025195679) (lf 123710025195679)) (lf 3260721))) (node (node (node (lf 352267) (lf 3342703) (lf 352267) (lf 352267)) (node (lf 12013854883) (lf 1080949680529866780) (lf 12013854883) (lf 12013854883)) (node (lf 5436399625) (lf 1026932873280389196) (lf 5436399625) (lf 5436399625)) (node (lf 132506789404901) (lf 7305766428382346068006) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456905) (lf 11275427880) (lf 11879456905) (lf 11879456905)) (node (lf 129204227498147) (lf 1053936878858616876) (lf 129204227498147) (lf 129204227498147)) (node (lf 7584096337) (lf 1071965570817966150) (lf 7584096337) (lf 7584096337)) (node (lf 16175194289) (lf 1044957173300052048) (lf 16175194289) (lf 16175194289))) (node (node (lf 118209782161559) (lf 112159515148364) (lf 118209782161559) (lf 118209782161559)) (node (lf 8855234388183685070992) (lf 102266795671606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804116066455) (lf 7453151215494289850380) (lf 135804116066455) (lf 135804116066455)) (lf 3178765)) (node (node (lf 33537050976269) (lf 8043744270026546003992) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 8634058113476532584506) (lf 1531963) (lf 1531963)) (node (lf 123710025179345) (lf 7305766419586253045782) (lf 123710025179345) (lf 123710025179345)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 4228112411) (lf 810733702887145500) (lf 4228112411) (lf 4228112411)) (node (lf 4094009373) (lf 123159530176596) (lf 4094009373) (lf 4094009373)) (node (lf 15772475619) (lf 972881983451938842) (lf 15772475619) (lf 15772475619))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218610196643) (lf 131952670539816) (lf 96218610196643) (lf 96218610196643)) (node (lf 1053962173398212746) (lf 1053958869091172436) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 129207851638955) (lf 1071984266072408106) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7748434236364146507923) (lf 98965375615028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390292621) (lf 119858847760436) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 7010483398720960593928) (lf 14430150867) (lf 14430150867)) (lf 1859795)) (node (node (lf 119307280507029) (lf 1053968765970890854) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 8265096208204882935862) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 8191120057635816423436) (lf 50033349713947) (lf 50033349713947)) (lf 3293467))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9463472261) (lf 9463472261)) (node (lf 1318945) (lf 119857237147676) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 128657491050586) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 127557845647392) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 756688302966505483) (lf 1302673) (lf 1302673)) (node (lf 22542605918217) (lf 8043600165833586163756) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 8634085152666482901082) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 999917877283504190) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516339658901) (lf 14227767303) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 8855392017465150701620) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 7231979435594699227144) (lf 119311307415701) (lf 119311307415701)) (lf 7986798679)) (node (node (lf 50031738740763) (lf 774702706844860440) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309015) (lf 1026920778652483638) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034775) (lf 7674539170375017906196) (lf 53332690034775) (lf 53332690034775)) (lf 3309863))) (node (node (node (lf 79790579942186610048679940) (lf 3506533) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 123705863905425) (lf 8412697168098940895260) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 15704457322) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 936859778536783908) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 810733704162213916) (lf 5435957261) (lf 5435957261)) (node (lf 1044931881915957384) (lf 918828890037256236) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966972619) (lf 1035953266674679908) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317645164718) (lf 127557845958726) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 47830836387863) (lf 15435874315) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 8486511179185817124916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 1071975467697684488) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 8043618172539944263818) (lf 125354526933016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3691421721) (lf 918836586618650682) (lf 3691421721) (lf 3691421721)) (node (lf 122610245099679) (lf 127557845549076) (lf 122610245099679) (lf 122610245099679)) (lf 3424565))) (node (node (node (lf 1400971) (lf 3457393) (lf 1400971) (lf 1400971)) (node (lf 1017911383730471075) (lf 810740299956912168) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 180325276221448) (lf 8265105231896812109908) (lf 180325276221448) (lf 180325276221448)) (node (lf 131957033582820) (lf 7674755353052736733222) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14027202705) (lf 963864887586111532) (lf 14027202705) (lf 14027202705)) (node (lf 129205167022243) (lf 7896026217641687826484) (lf 129205167022243) (lf 129205167022243)) (node (lf 123709085573325) (lf 630578717038575624) (lf 123709085573325) (lf 123709085573325)) (lf 132506789224625)) (node (node (lf 6715326495144419672198) (lf 1053958870097805396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1044916486805815308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 10478020867438799912972) (lf 8855446045267516456984) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11584834534455804051482) (lf 8855464078357723643962) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025113761) (lf 1044939577221431318) (lf 123710025113761) (lf 123710025113761)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 720662262378037388) (lf 8412471988117571960860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816351084699) (lf 116561923440716) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101206689) (lf 7674737329858134196246) (lf 15101206689) (lf 15101206689))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55528894341157) (lf 8486340035802906968104) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 8265123246295321624660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 972874287944171562) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812127763) (lf 12080021511) (lf 1812127763) (lf 1812127763)) (node (lf 8633913991695749628042) (lf 102266661453876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353681) (lf 5903624711100845686792) (lf 132506252353681) (lf 132506252353681)) (lf 958547)) (node (node (lf 1253401) (lf 117657073287254) (lf 1253401) (lf 1253401)) (node (lf 92484965266054652776169490) (lf 126456051843126) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709622509721) (lf 7674539165976971395084) (lf 123709622509721) (lf 123709622509721)) (lf 3227925))) (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 10805829787) (lf 8855256896282189807644) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 14228062292) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 55531981545509) (lf 972888580521803802) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (node (lf 127005875314855) (lf 963862687287787560) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495237412451287052) (lf 8855419057754612645974) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071985919098699946) (lf 127557845778480) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46732801155093) (lf 954863185889493046) (lf 46732801155093) (lf 46732801155093)) (node (lf 11812577420) (lf 131953475846196) (lf 11812577420) (lf 11812577420)) (node (lf 14698569875) (lf 8191075019440519381000) (lf 14698569875) (lf 14698569875)) (lf 958565)) (node (node (lf 119307817394325) (lf 131950724448368) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074901) (lf 8265105215404137693238) (lf 4094074901) (lf 4094074901)) (node (lf 12765570287405265141786) (lf 7231979437793722482700) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (node (lf 53328528744465) (lf 131951865233436) (lf 53328528744465) (lf 53328528744465)) (node (lf 6778691653) (lf 128657893703776) (lf 6778691653) (lf 6778691653)) (node (lf 13208400238163494748198) (lf 891806189405683748) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695883) (lf 10201653272) (lf 1695883) (lf 1695883)) (node (lf 26940786647049) (lf 112161729380396) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 8855473103149164445786) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090855) (lf 1044943978355015748) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339626117) (lf 14362435670) (lf 99516339626117) (lf 99516339626117)) (node (lf 11745452199) (lf 8486466143189543338036) (lf 11745452199) (lf 11745452199)) (node (lf 118761551593620) (lf 972885280778911752) (lf 118761551593620) (lf 118761551593620)) (lf 16577650871)) (node (node (lf 102815008792731) (lf 100065759117336) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 116560715481146) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087639) (lf 972865490374623252) (lf 6376087639) (lf 6376087639)) (lf 3260715))) (node (node (node (lf 684626317392527492) (lf 3391851) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1008894837821472912) (lf 8855446047466539712540) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117661570228358) (lf 8634040108973627719756) (lf 117661570228358) (lf 117661570228358)) (node (lf 135805189808295) (lf 122060286967844) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 981870490002604060) (lf 5436088337) (lf 5436088337)) (node (lf 90067113590792198824411146) (lf 8855419034664868462636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8781650092566125297862) (lf 1080992561483350122) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317723713584) (lf 972891882277961802) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517546408279848181766) (lf 16107266160) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030849705) (lf 1026919679140855860) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415255) (lf 666609713080860684) (lf 135804250415255) (lf 135804250415255)) (lf 3318163)) (node (node (lf 18143888236557) (lf 7822338305145354944536) (lf 18143888236557) (lf 18143888236557)) (node (lf 3557105689) (lf 8634031091878768312378) (lf 3557105689) (lf 3557105689)) (node (lf 1008928926440472734) (lf 7010456384819777716246) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3359035)))) (node (node (node (node (lf 286731) (lf 3457353) (lf 286731) (lf 286731)) (node (lf 87971467526284) (lf 774704905868115996) (lf 87971467526284) (lf 87971467526284)) (node (lf 102816283967642) (lf 125358016593996) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181475939) (lf 7305631313796454940698) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 116559507521576) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 1008922872817385556) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098538) (lf 1044939578563608618) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013707411) (lf 918833289090400308) (lf 12013707411) (lf 12013707411)) (node (lf 26941055131661) (lf 8264979113515059462196) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 7231799291609604079624) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 811091)) (node (node (lf 1677910025) (lf 1035951068926492768) (lf 1677910025) (lf 1677910025)) (node (lf 12148170899) (lf 7822338321638029361206) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905638552) (lf 7674566187574735667212) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3227927))) (node (node (node (lf 729663413244969092) (lf 3359063) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10671579287) (lf 8412553052910864777244) (lf 10671579287) (lf 10671579287)) (node (lf 105015844192430) (lf 126458199326806) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603345245796859940) (lf 127557845598234) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 385031) (lf 3408255) (lf 385031) (lf 385031)) (node (lf 8486285992611741450374) (lf 1053934679835361320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 8855464093750886432854) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929871) (lf 7674728344649111994430) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 86321931657363) (lf 981886982677020730) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 8486421107193269551156) (lf 4228259887) (lf 4228259887)) (node (lf 1531287650685304900) (lf 6494001586253917896712) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 991351)) (node (node (lf 7969714099905612644488) (lf 8633778871607937433624) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482930) (lf 8265123229802647207990) (lf 1482930) (lf 1482930)) (node (lf 120410684874907) (lf 8191264172823892541452) (lf 120410684874907) (lf 120410684874907)) (lf 3293473))) (node (node (node (lf 319495) (lf 3473761) (lf 319495) (lf 319495)) (node (lf 10625756950164884619280) (lf 8634031075386093895708) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 117111747289221) (lf 128658162139236) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 118759067353124) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433759) (lf 963853892201398296) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 123156845821996) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731143) (lf 1080983765390327898) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 1044949475913236548) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6641530511650192507012) (lf 15033171979) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 8265123228703135580212) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 7674755336560062316552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7449862207)) (node (node (lf 120409073885339) (lf 102264782405656) (lf 120409073885339) (lf 120409073885339)) (node (lf 855784546461073558) (lf 125356808634426) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 105784551419033653416149022) (lf 8781397857995132813332) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178801))) (node (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 2885984291) (lf 8855473069064303984668) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 8855419052257054507084) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076843046387410583718) (lf 972874287675736102) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456909) (lf 85771236081692) (lf 11879456909) (lf 11879456909)) (node (lf 102816082665643) (lf 8855473077860397006892) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223437) (lf 127555160940592) (lf 6510223437) (lf 6510223437)) (node (lf 132507192074449) (lf 999917878491463760) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118207768879251) (lf 1138808) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030800529) (lf 8855491096656953032756) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804653068487) (lf 7010429357724455305228) (lf 135804653068487) (lf 135804653068487)) (lf 3227913)) (node (node (lf 18143888187405) (lf 918817894920978456) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405152774043533336) (lf 8634040099078023069754) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 193520556818512) (lf 8191075027137100775446) (lf 193520556818512) (lf 193520556818512)) (lf 3506491)))) (node (node (node (node (lf 548899) (lf 3293515) (lf 548899) (lf 548899)) (node (lf 4228128799) (lf 8264952078723155656732) (lf 4228128799) (lf 4228128799)) (node (lf 4094124061) (lf 13691191372) (lf 4094124061) (lf 4094124061)) (node (lf 15504023779) (lf 972868789312208922) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 88859811120682653817520134) (lf 125355600674856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576194228362) (lf 8855473099850629562452) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407411962059) (lf 127557845729322) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161207443) (lf 1053941277911760948) (lf 14161207443) (lf 14161207443)) (node (lf 26941055082509) (lf 112162266251316) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8191029983444245594120) (lf 6107603027) (lf 6107603027)) (lf 2023651)) (node (node (lf 2214797321) (lf 123153356161035) (lf 2214797321) (lf 2214797321)) (node (lf 12550824099) (lf 8633995060882726027318) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 7305676342096147333132) (lf 1794139) (lf 1794139)) (lf 3195163))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 112160655638556) (lf 14966579351) (lf 14966579351)) (node (lf 860289795624386718) (lf 123159932829786) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127558718603460) (lf 8191210140623480274976) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 81605370723245044590002182) (lf 3539327) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1384489) (lf 100067101294636) (lf 1384489) (lf 1384489)) (node (lf 114362968260748) (lf 1080981566367072342) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584211023) (lf 1044946176975650878) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108525670547) (lf 13690830855) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 8412670159695316156468) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 6494019600652427411464) (lf 119311307530437) (lf 119311307530437)) (lf 974951)) (node (node (lf 972865490711117960) (lf 7895963151853741735960) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1499191) (lf 1008906380142968886) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 5903633724897170210836) (lf 120410617757850) (lf 120410617757850)) (lf 3211559))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 88521223381137) (lf 8855401011470265925660) (lf 88521223381137) (lf 88521223381137)) (node (lf 116561924366468) (lf 131956831289446) (lf 116561924366468) (lf 116561924366468)) (node (lf 135805324288199) (lf 127556502716452) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187857) (lf 1035911486239457304) (lf 1187857) (lf 1187857)) (node (lf 127555161366694) (lf 131952938975276) (lf 127555161366694) (lf 127555161366694)) (node (lf 14966989007) (lf 1035951067651424352) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317913796782) (lf 972891882009526342) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957683957892) (lf 15301640203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 8855419039062914973748) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110882003) (lf 1044949471886704648) (lf 122610110882003) (lf 122610110882003)) (lf 210014103650366)) (node (node (lf 120409073868947) (lf 117657945423896) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974220062870) (lf 12483231802) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025162959) (lf 972891878654083092) (lf 123710025162959) (lf 123710025162959)) (lf 3309873))) (node (node (node (lf 614411) (lf 3375473) (lf 614411) (lf 614411)) (node (lf 15235080355) (lf 94569274638376) (lf 15235080355) (lf 15235080355)) (node (lf 5436383241) (lf 1035940072535146572) (lf 5436383241) (lf 5436383241)) (node (lf 128108608659625) (lf 972881984257245222) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14026940553) (lf 810742500255236140) (lf 14026940553) (lf 14026940553)) (node (lf 129205167038635) (lf 1080958476622889004) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223377) (lf 5460866824533992112136) (lf 6510223377) (lf 6510223377)) (node (lf 132507191877809) (lf 8781650092559614853200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488019) (lf 963886877818667092) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026328720) (lf 7896044233139708969014) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571270) (lf 7674512144379207122956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301)) (node (node (lf 10478020867438799962132) (lf 8265105198911463276568) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638710399019) (lf 981886981401952314) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101321433) (lf 7674701301061115166742) (lf 15101321433) (lf 15101321433)) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 6375596059) (lf 100066027552796) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 8191210137324945391642) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100616656707747) (lf 11275272232) (lf 100616656707747) (lf 100616656707747)) (node (lf 1679437) (lf 1080980466855444564) (lf 1679437) (lf 1679437)) (node (lf 130857656139978) (lf 972881984928333872) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1220629) (lf 12214255623) (lf 1220629) (lf 1220629)) (node (lf 96768634470540) (lf 123157382692916) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698586323) (lf 7231844327605877866504) (lf 14698586323) (lf 14698586323)) (lf 1859763)) (node (node (lf 88520954929289) (lf 1080990363466727526) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094074931) (lf 8412670160794827784246) (lf 4094074931) (lf 4094074931)) (node (lf 1558297154224275530) (lf 1044928581433901068) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 53328528793629) (lf 123155772080156) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1071975469308297248) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 810731504870522904) (lf 1433745) (lf 1433745)) (node (lf 3288670247) (lf 8264961094718503436332) (lf 3288670247) (lf 3288670247)) (node (lf 5436465227) (lf 8855446081551400173658) (lf 5436465227) (lf 5436465227)) (node (lf 7449960495) (lf 127557845893182) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108525703317) (lf 14228185172) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 954862085102796852) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708356) (lf 7305766411889671651336) (lf 118761551708356) (lf 118761551708356)) (lf 7986798647)) (node (node (lf 85231410240267290920763402) (lf 98966247473176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691307031) (lf 1035927977907241014) (lf 3691307031) (lf 3691307031)) (node (lf 6510338139) (lf 972862191839690772) (lf 6510338139) (lf 6510338139)) (lf 3326247))) (node (node (node (lf 92918464454789) (lf 3359079) (lf 92918464454789) (lf 92918464454789)) (node (lf 725166411895472272) (lf 8486484144393913319452) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5839052867) (lf 16107110512) (lf 5839052867) (lf 5839052867)) (node (lf 127008828350631) (lf 118760812396580) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 819740903416971292) (lf 2214731785) (lf 2214731785)) (node (lf 127555161366664) (lf 954857687056285740) (lf 127555161366664) (lf 127555161366664)) (node (lf 16040714443) (lf 1053967665184194660) (lf 16040714443) (lf 16040714443)) (node (lf 1076488969238724782) (lf 1071975471858434118) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 47832447000599) (lf 15436177510) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124826914795126800) (lf 8634085131775761973300) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804653084887) (lf 1044957168468213768) (lf 135804653084887) (lf 135804653084887)) (lf 3227907)) (node (node (lf 8043618171440365453450) (lf 126454038577176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120623157) (lf 7896161328929044070458) (lf 8120623157) (lf 8120623157)) (node (lf 1008928926708973774) (lf 1071975468502990868) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522869))) (node (node (node (lf 1663115) (lf 3482023) (lf 1663115) (lf 1663115)) (node (lf 55528894275619) (lf 100066832859176) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 8412679184486756958292) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 8191291208715307974694) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7674638256168252833928) (lf 1080958477629521964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 6862972516324592599178) (lf 8043600170231632674868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132505178595533) (lf 6272523563778688778248) (lf 132505178595533) (lf 132505178595533)) (lf 16174948529)) (node (node (lf 7895918115861830975622) (lf 1080980467862077524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 8781316788803793485836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 88521223397525) (lf 8855464059666025971736) (lf 88521223397525) (lf 88521223397525)) (node (lf 11584825526706189451290) (lf 1026922977675739194) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101321377) (lf 8781505945485701529622) (lf 15101321377) (lf 15101321377)) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3375433) (lf 286725) (lf 286725)) (node (lf 87971467575444) (lf 8855193845887406506012) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155454634) (lf 117661435084876) (lf 104466155454634) (lf 104466155454634)) (node (lf 1013431976446263456) (lf 127557845565462) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95117487743109) (lf 3506547) (lf 95117487743109) (lf 95117487743109)) (node (lf 55528357404677) (lf 8633913988392851816488) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385855918090) (lf 981901275053113428) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 1044931881982099498) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3422773267) (lf 12080701492) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 7822257255745224917044) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670284) (lf 972858892499451912) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 974947)) (node (node (lf 1677910037) (lf 1035947770391609434) (lf 1677910037) (lf 1677910037)) (node (lf 12282405043) (lf 128655075131446) (lf 12282405043) (lf 12282405043)) (node (lf 123709622493337) (lf 972862191302819852) (lf 123709622493337) (lf 123709622493337)) (lf 3293461))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 10805829783) (lf 102265050841116) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309487) (lf 119861129461846) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603345245797105732) (lf 8191264180520473935898) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 647185) (lf 3539325) (lf 647185) (lf 647185)) (node (lf 100617059360931) (lf 981877085797302312) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495239061920055308) (lf 981902374564741206) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1957999) (lf 1071975470382039088) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 981884783653765174) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 12080578612) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 747672307484622856) (lf 981902380739747986) (lf 981902380739747986)) (lf 958549)) (node (node (lf 119307280490633) (lf 6198808653873847435288) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557072917) (lf 8486466144289054965814) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066955) (lf 972881982512414732) (lf 122610245066955) (lf 122610245066955)) (lf 3178785))) (node (node (node (lf 882786900221427845) (lf 3375457) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10625473221738958618640) (lf 10469965852) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6778560517) (lf 131956428636256) (lf 6778560517) (lf 6778560517)) (node (lf 13208400242012120989734) (lf 118758664650788) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1302663) (lf 10200743947) (lf 1302663) (lf 1302663)) (node (lf 2751766537) (lf 116559775957036) (lf 2751766537) (lf 2751766537)) (node (lf 6375989323) (lf 1035947769116541018) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090831) (lf 7674755369545411149892) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108525670533) (lf 14630871130) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226795) (lf 8634040095779488186420) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 1044942874816839688) (lf 1761367) (lf 1761367)) (lf 135805122822326)) (node (node (lf 120407194837147) (lf 7527091320773662916632) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322663) (lf 117660227125306) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087631) (lf 8191075026037589147668) (lf 6376087631) (lf 6376087631)) (lf 3309867))) (node (node (node (lf 756683911430455428) (lf 3441003) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1008894837687255184) (lf 8486529180390187106332) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 126457663250566) (lf 963882478497087564) (lf 126457663250566) (lf 126457663250566)) (node (lf 9076870068535266394310) (lf 130856380121124) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 1008892087498440732) (lf 5436219409) (lf 5436219409)) (node (lf 90068884478223274941366282) (lf 981879284820557868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 666609718516678668) (lf 1712209) (lf 1712209)) (node (lf 1657386792661942320) (lf 8191291228506517274698) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517546408279781031942) (lf 983047) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318390276241) (lf 8634112153373526245428) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976631495) (lf 6124985642184786214924) (lf 122609976631495) (lf 122609976631495)) (lf 3482023)) (node (node (lf 33537319477275) (lf 8265060162915189489688) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120606761) (lf 8855392020763685584954) (lf 8120606761) (lf 8120606761)) (node (lf 1004422578034032798) (lf 8191048005539336503318) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3490121) (lf 548875) (lf 548875)) (node (lf 1302559) (lf 98966515908636) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 126457528238156) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181492323) (lf 7674566195271317061658) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628540203047) (lf 117659019165736) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314784459) (lf 8486529211176512684116) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545428901930) (lf 8781505956480817807402) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161191059) (lf 954862086109429812) (lf 14161191059) (lf 14161191059)) (node (lf 33538124898341) (lf 8412553066105004310580) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080987069898653840) (lf 7305586267904576503816) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 811059)) (node (node (lf 18143619751945) (lf 1053965467167572064) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550856883) (lf 7896125297933001785398) (lf 12550856883) (lf 12550856883)) (node (lf 119311374647448) (lf 891789696731217932) (lf 119311374647448) (lf 119311374647448)) (lf 3277079))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 12819095707) (lf 8633913981795782049820) (lf 12819095707) (lf 12819095707)) (node (lf 105015844192414) (lf 128657222615126) (lf 105015844192414) (lf 105015844192414)) (node (lf 128108474425541) (lf 1071975468905644058) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (node (lf 8486322021408760414342) (lf 98967589650476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 1026938370838528086) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929839) (lf 972885284402790462) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516071190675) (lf 1008908580441292858) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 918833288083767348) (lf 7449485359) (lf 7449485359)) (node (lf 1531287650685304852) (lf 7010510420318724866056) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 8121147495)) (node (node (lf 972865490711134356) (lf 8855139800492854706200) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12148162708) (lf 8634058111277509328950) (lf 12148162708) (lf 12148162708)) (node (lf 122060489244874) (lf 8191291194421656813580) (lf 122060489244874) (lf 122060489244874)) (lf 3227941))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 10625756950164750401552) (lf 8855392004271011168284) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907840311429) (lf 131956697071716) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 127555160375332) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695903) (lf 981868290710913048) (lf 1695903) (lf 1695903)) (node (lf 128104447402121) (lf 125355869110316) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 8855464099248444571744) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 999917877686157380) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7822122132367603810436) (lf 15033524320) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 8412697181293080428596) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419007622332438) (lf 972888579313844232) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 210014640652382)) (node (node (lf 102815008776339) (lf 837753101628162072) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107989974220161190) (lf 126456320278586) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025195735) (lf 8191120062033862934548) (lf 123710025195735) (lf 123710025195735)) (lf 3211569))) (node (node (node (lf 106507) (lf 3285391) (lf 106507) (lf 106507)) (node (lf 2886000675) (lf 1035913684256079900) (lf 2886000675) (lf 2886000675)) (node (lf 5436399685) (lf 981896877006602316) (lf 5436399685) (lf 5436399685)) (node (lf 9076870068535266164902) (lf 1044931881713664038) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940557) (lf 11275395112) (lf 14026940557) (lf 14026940557)) (node (lf 129204361732267) (lf 1035922480349102124) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965261) (lf 118760007442494) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074417) (lf 127557846040656) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615985504407) (lf 1035940073810214988) (lf 100615985504407) (lf 100615985504407)) (node (lf 797232803100295312) (lf 1053941276905127988) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976533143) (lf 7231790286609372577804) (lf 122609976533143) (lf 122609976533143)) (lf 3260681)) (node (node (lf 33537319477269) (lf 8634031073187070640152) (lf 33537319477269) (lf 33537319477269)) (node (lf 11511308763640348606488) (lf 963872582892437562) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 193520556818464) (lf 118757322424342) (lf 193520556818464) (lf 193520556818464)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375612447) (lf 8412526031313100505116) (lf 6375612447) (lf 6375612447)) (node (lf 4094074925) (lf 117661971955796) (lf 4094074925) (lf 4094074925)) (node (lf 15772459235) (lf 972870988335497242) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 88859811120685952419553286) (lf 126455112319016) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478226456714) (lf 1035944470581657684) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962027) (lf 1044957170749915178) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013756563) (lf 1080962875676033076) (lf 12013756563) (lf 12013756563)) (node (lf 11068316684945203691532) (lf 116560312827956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6107619411) (lf 5903651732698609958920) (lf 6107619411) (lf 6107619411)) (lf 2023635)) (node (node (lf 88520954929301) (lf 123154631426144) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824083) (lf 918834387595395126) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905995) (lf 7453250294686092181516) (lf 52232909905995) (lf 52232909905995)) (lf 3244315))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 125358956118106) (lf 4765294659) (lf 4765294659)) (node (lf 15369781444) (lf 8781541979780278698016) (lf 15369781444) (lf 15369781444))) (node (node (lf 1187979) (lf 702645113813434392) (lf 1187979) (lf 1187979)) (node (lf 26940786663461) (lf 7527091331768779194412) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713499443340) (lf 8412724223781565628506) (lf 112713499443340) (lf 112713499443340)) (node (lf 7449960551) (lf 8781560010671462629438) (lf 7449960551) (lf 7449960551))) (node (node (lf 117110136283283) (lf 13690830859) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 8486457135990288580660) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 972874285662470152) (lf 119311307530389) (lf 119311307530389)) (lf 974935)) (node (node (lf 1269787) (lf 8633832914803465977880) (lf 1269787) (lf 1269787)) (node (lf 3691405335) (lf 8634103147273783115830) (lf 3691405335) (lf 3691405335)) (node (lf 999919527894007962) (lf 7010456383720266088468) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 123705863938201) (lf 963856090218020892) (lf 123705863938201) (lf 123705863938201)) (node (lf 125358017388676) (lf 15436021862) (lf 125358017388676) (lf 125358017388676)) (node (lf 128108608413863) (lf 127556636950564) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140957193) (lf 83572212826136) (lf 1140957193) (lf 1140957193)) (node (lf 1044931881915957384) (lf 11543707692) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040730831) (lf 1053965466160939104) (lf 16040730831) (lf 16040730831)) (node (lf 8855513644349823500462) (lf 1044949476047454278) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230220957885309060) (lf 15301959780) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215841098488869093392) (lf 981883682867068980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748167) (lf 999917873659625480) (lf 119311441748167) (lf 119311441748167)) (lf 1974497)) (node (node (lf 6862900449933387776138) (lf 119856968712216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653868811560468630) (lf 7822338323837052616762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162911) (lf 8191291198819703324692) (lf 123710025162911) (lf 123710025162911)) (lf 3309875))) (node (node (node (lf 1155211) (lf 3408241) (lf 1155211) (lf 1155211)) (node (lf 12013887651) (lf 774711502937882664) (lf 12013887651) (lf 12013887651)) (node (lf 180325276237892) (lf 1053954471044661324) (lf 180325276237892) (lf 180325276237892)) (node (lf 132506789404841) (lf 1044939578295173158) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879587985) (lf 819749699509993516) (lf 11879587985) (lf 11879587985)) (node (lf 102816082649251) (lf 100067638165556) (lf 102816082649251) (lf 102816082649251)) (node (lf 7583965201) (lf 5682227753418909384712) (lf 7583965201) (lf 7583965201)) (node (lf 16175145169) (lf 127558248759390) (lf 16175145169) (lf 16175145169))) (node (node (lf 118209782145171) (lf 1008922873824018516) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026295952) (lf 8633913996089433210934) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8191327264458147414166) (lf 972858892767887372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260685)) (node (node (lf 10478020867438799962124) (lf 8265123213309972791320) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 34638576050203) (lf 8486511182484352008250) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 972881983183503382) (lf 123710025179297) (lf 123710025179297)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 4228112407) (lf 7527091322972686172188) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148511) (lf 126458065109076) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772442787) (lf 8781505947684724785178) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127004935774371) (lf 918826691014000680) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388921925) (lf 8265123247394833252438) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857656139946) (lf 972885283463266352) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46732801122323) (lf 12214919222) (lf 46732801122323) (lf 46732801122323)) (node (lf 11812577450) (lf 125356405981236) (lf 11812577450) (lf 11812577450)) (node (lf 14295916691) (lf 7305631303900850290696) (lf 14295916691) (lf 14295916691)) (lf 1728691)) (node (node (lf 119307817394327) (lf 1080990363735162982) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187621) (lf 8634031089679745056822) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275482) (lf 7305703363693911605260) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3162463) (lf 13221568645) (lf 13221568645)) (node (lf 18143888220177) (lf 125354795368476) (lf 18143888220177) (lf 18143888220177)) (node (lf 6778560579) (lf 14630715482) (lf 6778560579) (lf 6778560579)) (node (lf 13208400242012121219142) (lf 1044957170078826528) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695889) (lf 819738704393715736) (lf 1695889) (lf 1695889)) (node (lf 26940786663433) (lf 102266124582956) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 1008926171352268890) (lf 5436465223) (lf 5436465223)) (node (lf 7449927759) (lf 1071975471321563198) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516071190661) (lf 14227767307) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702695) (lf 8043744285419708792884) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708308) (lf 7674701293364533772296) (lf 118761551708308) (lf 118761551708308)) (lf 7986667575)) (node (node (lf 85232590831888008332066826) (lf 7896017195049270280216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 1053942376416755766) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034719) (lf 7010483405318030360596) (lf 53332690034719) (lf 53332690034719)) (lf 3162411))) (node (node (node (lf 92919001325701) (lf 3424615) (lf 92919001325701) (lf 92919001325701)) (node (lf 8264866511433774596240) (lf 8855419025868775440412) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 6912925767) (lf 7896161338824648720460) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941383) (lf 118761215098916) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (node (lf 1400875) (lf 8043744281021662281772) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 1080989262948466788) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 1044957172628963398) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 15704580202) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124826914795094032) (lf 1008905280631341108) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881943) (lf 5534689831825006821388) (lf 122610110881943) (lf 122610110881943)) (lf 3252619)) (node (node (lf 8043618172539877081226) (lf 128653061865496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3691323417) (lf 8265096210403906191418) (lf 3691323417) (lf 3691323417)) (node (lf 8265145767599913156766) (lf 1044957169273520148) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178809))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 29140078370853) (lf 8043600163634562908200) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 8634040113371674230868) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957033582760) (lf 999917875672891430) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1204243) (lf 1080958477897957420) (lf 1204243) (lf 1204243)) (node (lf 8633859947400709554314) (lf 8264961099116549947444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353741) (lf 6493884492663606050824) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367650955440)) (node (node (lf 7896026202252887867526) (lf 116557293224020) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959857203) (lf 119858981978166) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 6272586616372495335436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)) (node (node (lf 88521223397517) (lf 1026904285978066968) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 1035930176930496570) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272273) (lf 7305793441184017317910) (lf 15101272273) (lf 15101272273)) (lf 3227975))))) (node (node (node (node (node (lf 548869) (lf 3408201) (lf 548869) (lf 548869)) (node (lf 87971467575436) (lf 94568469331996) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454618) (lf 119860458373196) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859683) (lf 1044957169407737878) (lf 1859683) (lf 1859683))) (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 55528894275589) (lf 837761897721184296) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 8486511196778003169364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 7231979454286396899370) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10134659219) (lf 12080021515) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131685) (lf 7896044232040197341236) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 5903633718300100444168) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 974931)) (node (node (lf 18143619768329) (lf 119856096542810) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550840499) (lf 131953610063926) (lf 12550840499) (lf 12550840499)) (node (lf 123159866687700) (lf 7010483400919983849484) (lf 123159866687700) (lf 123159866687700)) (lf 3162391))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 12819112095) (lf 7822257242551085383708) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 123159664394326) (lf 105015911309471) (lf 105015911309471)) (node (lf 1603345245797105700) (lf 8191291202118238208026) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 253963) (lf 3359103) (lf 253963) (lf 253963)) (node (lf 127005875298467) (lf 1008898683561574440) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 8634085150467459645526) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929895) (lf 1071984266475061296) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83418980732527781374738436) (lf 12483354682) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 7822338320538517733428) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 765686706262540296) (lf 1744981) (lf 1744981)) (lf 958517)) (node (node (lf 119307817394313) (lf 6715317487938654404632) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538661720085) (lf 8634040096878999814198) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245066907) (lf 1044942875085275148) (lf 122610245066907) (lf 122610245066907)) (lf 3244321))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 87046200935750735069642768) (lf 918820093944234012) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 15033368672) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 127554757672996) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433735) (lf 10201686040) (lf 1433735) (lf 1433735)) (node (lf 3288670217) (lf 117659287601196) (lf 3288670217) (lf 3288670217)) (node (lf 7449731147) (lf 8855491117547673960538) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090799) (lf 972891881875308612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136348821) (lf 15033171975) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 8855401024664405458996) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 972886380290555912) (lf 52232641372183) (lf 52232641372183)) (lf 206716307161204)) (node (node (lf 102814874558611) (lf 8412535036313332006936) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322647) (lf 119859250413626) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376054863) (lf 999880487445233684) (lf 6376054863) (lf 6376054863)) (lf 3457325))) (node (node (node (lf 756688309476966532) (lf 3457387) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1335331) (lf 8855464061865049227292) (lf 1335331) (lf 1335331)) (node (lf 126458200121478) (lf 8265123241897275113548) (lf 126458200121478) (lf 126458200121478)) (node (lf 9076870068535266394278) (lf 127558247759908) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731940489) (lf 1053928084040663068) (lf 9731940489) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 1008900882584829996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965263) (lf 792710508083281932) (lf 7583965263) (lf 7583965263)) (node (lf 202317723467824) (lf 127557845991498) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 87421443301523) (lf 1106040) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030833321) (lf 8855473082258443518004) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631447) (lf 6272559594774731063308) (lf 122609976631447) (lf 122609976631447)) (lf 3514795)) (node (node (lf 15944730714125) (lf 8633995044390051610648) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120606745) (lf 954865383637680186) (lf 8120606745) (lf 8120606745)) (node (lf 1843297) (lf 7010483406417541988374) (lf 1843297) (lf 1843297)) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 2214846491) (lf 7822230220953321111580) (lf 2214846491) (lf 2214846491)) (node (lf 4094124085) (lf 128656551526476) (lf 4094124085) (lf 4094124085)) (node (lf 7181459523) (lf 972865490777276442) (lf 7181459523) (lf 7181459523))) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 88858040197222780681601030) (lf 119858042454056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 8855464092651374805076) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630361895557480490) (lf 8191291210914331230250) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403111059) (lf 981883684142137396) (lf 10403111059) (lf 10403111059)) (node (lf 24741897609229) (lf 8633913994989921583156) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 7674521149379438624776) (lf 1728595) (lf 1728595)) (lf 679987)) (node (node (lf 2214797333) (lf 1080987064931844192) (lf 2214797333) (lf 2214797333)) (node (lf 12282388643) (lf 8043699250522946633782) (lf 12282388643) (lf 12282388643)) (node (lf 123159866687640) (lf 118756651335692) (lf 123159866687640) (lf 123159866687640)) (lf 3293463))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 14966579355) (lf 8855274910680699322396) (lf 14966579355) (lf 14966579355)) (node (lf 105015844126878) (lf 131955757547606) (lf 105015844126878) (lf 105015844126878)) (node (lf 127558718603460) (lf 118757993512992) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (node (lf 8486322024707362447494) (lf 7822230229749414133804) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114362968260804) (lf 1035945570093285462) (lf 114362968260804) (lf 114362968260804)) (node (lf 7584211047) (lf 7674737351848366751806) (lf 7584211047) (lf 7584211047))) (node (node (lf 117108257235091) (lf 1053944576715079738) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 8043735278220454035508) (lf 3154468903) (lf 3154468903)) (node (lf 12544308434414017740820) (lf 972868788104249352) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8121147479)) (node (node (lf 972861642219094152) (lf 702645112806801432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12148162708) (lf 8855419040162426601526) (lf 12148162708) (lf 12148162708)) (node (lf 122060489244826) (lf 999917873928060940) (lf 122060489244826) (lf 122060489244826)) (lf 3309861))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 88521357631641) (lf 954848890963263516) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182341) (lf 15301804132) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 882809985133166628) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695919) (lf 981868290979348504) (lf 1695919) (lf 1695919)) (node (lf 128104984289417) (lf 126455380754476) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027448523) (lf 1026943868396666976) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 127557845942340) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230220957885309074) (lf 15301640199) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 8486484157588052852788) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248573974) (lf 972891877848776712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 210014640652350)) (node (node (lf 120407194820755) (lf 112160387203096) (lf 120407194820755) (lf 120407194820755)) (node (lf 1107989974220161174) (lf 128655343566906) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025195727) (lf 972886381095862292) (lf 123710025195727) (lf 123710025195727)) (lf 3244337))) (node (node (node (lf 221195) (lf 3309935) (lf 221195) (lf 221195)) (node (lf 11476983971) (lf 1053928082765594652) (lf 11476983971) (lf 11476983971)) (node (lf 4765294601) (lf 1008918474770874444) (lf 4765294601) (lf 4765294601)) (node (lf 9076870067985174806694) (lf 7231979452087373643814) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 11274616843) (lf 10805715081) (lf 10805715081)) (node (lf 102815948431523) (lf 8855491092258906521644) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 1071961172771455038) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 1071975472529522768) (lf 16175194321) (lf 16175194321))) (node (node (lf 118208171548823) (lf 1080976068271767559) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080961229026328744) (lf 1080962874669400116) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804653068439) (lf 7305577262904345001996) (lf 135804653068439) (lf 135804653068439)) (lf 3293449)) (node (node (lf 33537319477261) (lf 954846691940007960) (lf 33537319477261) (lf 33537319477261)) (node (lf 1405189058061467672) (lf 8265123232001670463546) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 193520556703776) (lf 7010510428015306260502) (lf 193520556703776) (lf 193520556703776)) (lf 3162431)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 2080595991) (lf 8633886960198017777692) (lf 2080595991) (lf 2080595991)) (node (lf 4094074909) (lf 119860995244116) (lf 4094074909) (lf 4094074909)) (node (lf 15369789603) (lf 8191120065332397817882) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 88859811120685952352403462) (lf 128654135607336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173263995018) (lf 8855491114249139077204) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 131407411765419) (lf 8781650071668893925418) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161240211) (lf 98965107179572) (lf 14161240211) (lf 14161240211)) (node (lf 11068316686594672459788) (lf 117659824472116) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5839151123) (lf 972862191034384392) (lf 5839151123) (lf 5839151123)) (lf 2023603)) (node (node (lf 84122774184073) (lf 125353654681700) (lf 84122774184073) (lf 84122774184073)) (node (lf 6863008549520194945170) (lf 8043735279319965663286) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232909840411) (lf 972870987395973132) (lf 52232909840411) (lf 52232909840411)) (lf 3277083))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140627843104918) (lf 117658213859356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 126458467762266) (lf 5033730115) (lf 5033730115)) (node (lf 15571132612) (lf 999917875270238240) (lf 15571132612) (lf 15571132612))) (node (node (lf 1187975) (lf 702645114081869848) (lf 1187975) (lf 1187975)) (node (lf 2751782949) (lf 7822239236948668891180) (lf 2751782949) (lf 2751782949)) (node (lf 114362968211596) (lf 8486511200076538052698) (lf 114362968211596) (lf 114362968211596)) (node (lf 61030076833839) (lf 972891881472655422) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 86321931657349) (lf 13691347020) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468967) (lf 8634031088580233429044) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1044931879700398088) (lf 117112149942421) (lf 117112149942421)) (lf 974903)) (node (node (lf 50031738724379) (lf 94568200896536) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309031) (lf 8855464076158700388406) (lf 4228309031) (lf 4228309031)) (node (lf 1826911) (lf 7305604288900155785236) (lf 1826911) (lf 1826911)) (lf 3260711))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (node (lf 123705863938193) (lf 8265123215508996046876) (lf 123705863938193) (lf 123705863938193)) (node (lf 125358554259588) (lf 131957099724906) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407143526599) (lf 1071965570347876388) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731789) (lf 810733703893778460) (lf 2214731789) (lf 2214731789)) (node (lf 127554691580040) (lf 8855355984270085161004) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893198023) (lf 1080987063925211232) (lf 13893198023) (lf 13893198023)) (node (lf 1080995317913600174) (lf 999917877820375110) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126824) (lf 8412724202890844700724) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311441748119) (lf 127557845450760) (lf 119311441748119) (lf 119311441748119)) (lf 1966304)) (node (node (lf 8043492070650799079562) (lf 123155503644696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3691421737) (lf 7896125300132025040954) (lf 3691421737) (lf 3691421737)) (node (lf 122610245099727) (lf 999917874464931860) (lf 122610245099727) (lf 122610245099727)) (lf 3391797))) (node (node (node (lf 1269899) (lf 3441009) (lf 1269899) (lf 1269899)) (node (lf 15235113123) (lf 98967321215016) (lf 15235113123) (lf 15235113123)) (node (lf 180324605132808) (lf 1080976068808933452) (lf 180324605132808) (lf 180324605132808)) (node (lf 132506789388457) (lf 972885282792177702) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14027071633) (lf 11543863340) (lf 14027071633) (lf 14027071633)) (node (lf 129205167055019) (lf 7822239241346715402292) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901350691461298487312) (lf 5903588682303826657288) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175145137) (lf 130857454731374) (lf 16175145137) (lf 16175145137))) (node (node (lf 118209782210711) (lf 1026937272333533268) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961228892078224) (lf 112162400469046) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798002144061571222) (lf 8191020978444014092300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 10478020865789331144716) (lf 8486484142194890063896) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584834534455804051498) (lf 8634085135074296856634) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101321425) (lf 8191210135125922136086) (lf 15101321425) (lf 15101321425)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 6375596055) (lf 8412535038512355262492) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 128657088397396) (lf 4228341815) (lf 4228341815)) (node (lf 1053968771944571042) (lf 972885281986871322) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617059377319) (lf 8412670153098246389800) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921869) (lf 8412697199984778100822) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857655943338) (lf 1044949474571059248) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 29139004497941) (lf 12214255627) (lf 29139004497941) (lf 29139004497941)) (node (lf 96768634470540) (lf 126455917625396) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698602707) (lf 7674566185375712411656) (lf 14698602707) (lf 14698602707)) (lf 135255098540210)) (node (node (lf 119307280507017) (lf 126453166309478) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187605) (lf 954863184614424630) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224209946) (lf 972874285930905612) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473693))) (node (node (node (lf 10000375941) (lf 3277151) (lf 10000375941) (lf 10000375941)) (node (lf 53328528777241) (lf 126454307012636) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704884293) (lf 125359358771296) (lf 5704884293) (lf 5704884293)) (node (lf 13208400242012121219110) (lf 792724797103849508) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302667) (lf 837753102903230488) (lf 1302667) (lf 1302667)) (node (lf 2751782921) (lf 8633913990591875072044) (lf 2751782921) (lf 2751782921)) (node (lf 6376005711) (lf 8855464095949909688410) (lf 6376005711) (lf 6376005711)) (node (lf 7449927727) (lf 1071984267414585406) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108257235077) (lf 14228217940) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819243183) (lf 8265105214304626065460) (lf 12819243183) (lf 12819243183)) (node (lf 972894631594852500) (lf 972881982243979272) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577781975)) (node (node (lf 85232590957989897410068490) (lf 8633886957998994522136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 1080963974181027894) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338135) (lf 7305631310497920057364) (lf 6510338135) (lf 6510338135)) (lf 3195179))) (node (node (node (lf 92919001391241) (lf 3457383) (lf 92919001391241) (lf 92919001391241)) (node (lf 1008894837821505688) (lf 8412724189696705167388) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 98531217821735768159698950) (lf 954875279242330188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 999913472794427428) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 10470121500) (lf 5435957257) (lf 5435957257)) (node (lf 58827026571307) (lf 963864886311043116) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714439) (lf 1053968764695822438) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 8781650087062056714310) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517438318590189256710) (lf 15704612970) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 8634103146174271488052) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415303) (lf 5682263784414951669772) (lf 135804250415303) (lf 135804250415303)) (lf 3260675)) (node (node (lf 1286173) (lf 131951596797976) (lf 1286173) (lf 1286173)) (node (lf 8120623145) (lf 8412670162993851039802) (lf 8120623145) (lf 8120623145)) (node (lf 1008928926708973726) (lf 8781650059574266019860) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227961))) (node (node (node (lf 42334217805837) (lf 3391859) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528357437477) (lf 819747499211669544) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 8855401042256591503444) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033566376) (lf 127557845696550) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1543675923) (lf 94567329103916) (lf 1543675923) (lf 1543675923)) (node (lf 8633913991695816810634) (lf 8633895980591412068404) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085556881) (lf 5534689829625983565832) (lf 123709085556881) (lf 123709085556881)) (lf 974965)) (node (node (lf 7896026205551489900678) (lf 116557561659476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 7010456379322219577356) (lf 123709622509781) (lf 123709622509781)) (lf 3293455)) (node (node (lf 86322065875085) (lf 1053925883742339096) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 1053944575440011322) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622460577) (lf 7674728322658879438870) (lf 123709622460577) (lf 123709622460577)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p46274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14147500fa01e02ca7f0c32f1fc1428607c909e912f1fec408c8971021427e03c833b01a1125603d8494a13b0da40685011816640440af449980f6126284dc053067a034284cc21900de040c84bc3bd208142563418f1ea12700bc0415091857a0d747b58fe09fdb3fb405947818f0202ca847c047030e057a846c685090d422e1838354a1131ddc05950879fca0a42842c18b0f7121fe44e887f0e21420e37c8374a103011c15c803300b141fe3b587ce9feb061c06d82bd06521ee6023901b10821ee4147800f000a3fd280dc0470ede1e3c80d500fa01e0a5283ec0b31ff33fe412547c590821f1283dc051046615740bd48038fea200a3b8c77101651de63bc80b2a0f3411412247738ed61dca83bc10302b90b8e1fa82e2a0eb14542dc859ca0e70cfc217507180e20b8a837c22d07a941b6111820aa0d722ac3f2c89d0fc941a680987a6a0cf21b43e15065869210ba234c65508d1418e39585bb1f9126ae4d5811f0246292a4d5c9ed024a26aa830c33d0551417e3a4888b113a226a3b3c767105141764558835913a20d2446c88f11191dfe3bf80b29ed320c442788b09047227441147bd8f7a3da41aa505b85460f3282cc23107a1415e39a85bf0ea141561168432a0a70dfc20f83f89fb303a47ec48a79152229c7de505189aa0342827c4e10bc140ae073902a9fff02cc7ff87bea09b22543de504b8be215e2824c26d0c760a5a823c8870f6941163d3876b910e1daa821c1870489410602480b3202205923f1c8a90fc540fe113903d81ee17fc131503b8f7e1f341ac50399fba0d6278fc7110e923c7c43e5037a0621d4281ac72120673ef4818c7491e3e229a817cf0b10a140b644b87bea01f403c3da5021809640823b8c777112a1dc2815c0750072025a814c77b01651ff644387fca04f17842b950258f722104400502389b21792810c26d0521407e21c854708bd40760c58fda9ecb00ec7b2475d82061f4a3acc04901ba0b1c0c580b30eee1dec3ac875d0ed21e2c80dc059000605721adc35b01651f3644b87cca03301ec80bc4cf01a1405680880b28fa71f4c0595013910e1e2a808c78b201f221c3bd47d38efa3d840ae435b8efe0d6c3b1c7630fa53f6603a82011fb1403602483a5030a0fac0ae87dd0f0f22543c3500b809200cc06d81871fb701640598fdb0ed13fc643687968f633fc43d85009842e0572803c04f00c5401644a87b0a007013c0304793912e1e4a3fcc8950ff1400605987931fff225c3bc4ffd81c23fea7f6cfed0efd3fee12280b31ff33f6c3d241d980ee07627fbc10702f11e363c6886d0f6d3fd60ae80591fe71e1c7f8c8950ed13fbe0708fde9fc701e47f14f4f80f63d3a7f6c28f1fd71d8c3dc4fe986920f427f3c8ab10c722744314fe58f7202cc3b1877e9fc70d1417f41dd80ee07727f0c26d051d077608781dc9fbf0d547eec0b30f963f6e44a87769fb300fc04b4067809e019a43cc6e30ecb1d9443c4fd78e561d3c7eacf0d0e8d3f4e2dd85ea9fa300f47994fcf89ca12ba7e6c07703b910b626e85e4885710b4065842a9f9703342174fc989e23df27e3c27104e61c7a3b3c76711253f1611f85ec9f8705c41e84fc1811612da7dfc72d0e8d3ef639587508faf22743eb4fbb82723eda7dcc73908ba15227dbc38507593ed611a842f1f67033c2f14fb1871e00aa7d3cfa70bd93ebe39b87509f5b051c29e4fab870e0eb27d4c5eb1f4f208c44e88469f4b094c7d1c13b04093e8628c85811eab04ec29e47d98e923d543ec4f9f870e05041d64f9d88ba3b6a440c8810e2120964478824906720cc454879c9f3720ec42787ea9f3320847cbc8a910653e5641988a911113e4e2a48821105722a44154f91880e10241c982fc9f1f223c3ec4f8d8052187a7c5c08b04ae081a7c4c34505f53e1e1a182fc9f0b11242574f83891a12ba7c0c74d0dc23dfe45388a910e53df63a38f7b8bd61436446888f1091141628280bd0a193de639285110a553dde00d84529eeb15b42b281189ee701ec26b84989ee306547b7c10702953db63aa867e9ed71ec47b4c8950f951fbe44a87ee9ecf0154232873f08c53d9602780ef0342018a7b1c7ff1ec321b43c64f5f88ca192632486530e3d3d761c383aa9eb7030c064802a9eb31c8c3158f578e9221547aac88f113d15d639f85751ea7015426b84649ea3015426b84629e9f136424c4f4d81de08940cd825a9e9713840684f49821a14927a3c7130e3215da7a2c2290bb913de25d84f69e8703bc02781a700c53d060d18590907b225441e4265816e0314130425f84ca02e412f4f3f8196098279ec0f506e53cee1a086d88af715ec38a85749e73134c28580b90bc13cde2bb85750e7e3cd2795c07b1e553cd626885df80aa11922edc5df019a176a799c04f01e60192798c2290bf2134c2f04f2f809e13442324f2d809e03cc0314f2b894e133c2484f2989a2118a793c5670aa606b2792c47d1e47166c790c74910663c7e45488989e3b0d1c17f4f1b84de0bea78cc88b10a722744294f178e921f1c43d88a09e2b1c7438a8f1385460f42788c09109fe095c25b804304153c3e23e85a09e1b2224785c8a9114d3c2608b81d69e0f290c2098bd09e0b14740154f0384de0d0c1584f018b723bfe28a859a9dfb13ac77c47478e421d1a77dc4ed09e231ba77cc45d08e9) (q (ReplayFast.packedGroup 6 0x3c2289ec3b902b944ae078803d225541e61099078a277147c2e685aca27305e40c0855d036544de0ea81d9022e16b281dc30704d640ea7f6c06f00960cd410c8fec8cbb187401546578cae197438f5135877a435a899c33f06e53ffe038833107ea3ffa898c3bd1ff21e34147512f8a3214ea88dc201223544b6113842ea2570b3c03247b184d242043d8828ea2530e141d5508381f2420a3ecc7d90751449e028823101a144961198178a2470eec0ae51218dba1b0288fc01900c944761a086ed06e1446e0ca825aa2330acc0325117876e3f8285fc051217d44560678506a22710bc888c431071a102a3bac7750101443e19f82350f153d2e11a8f4aa21b05340aa810b0755442e36c86d72127186435047ad81e2401a3cbc6c501a100de1358331020200dc3cb90930f5944260838180a1a308c402890d0a20f18e42ef51058036401a881c02f03c641e2880c81b094143fe27090e89e970d347a550fd8776402487dc78d052943e626985e2848f411412350f789ba118a87ac3bb201143ce1be83f6a1e30ecc21450ef8ada118a876c55908c543ae2a38164a1d30d3436c50e787e210ca872c4df0bbd438e36f835ca1c308c486fc10702f1437626f80d0a0770c9c81d82e4a1b70d3421750d99eae18a2859cfe10f1a4022856c8310e21428e07380648eeb1dd43d48244a13303b4256809aa1270c140ef902a8f7b01c4183826b0f79424602c8ff320111f061a684308f5b09ac1d282e505121eb43e0508f9136423642685eaa11303dc28350878942207444d5049a08e3f8280fc18720110f4e3a183cc87970f2c38b83d28eef014c3bb40b381ca02ca3dec3270f79020e0368082a01f012c843500b8096403a7afc0551ebd3fd601d90069153036c85148a586524242451c211201515d62ba85768f2f0cc43cb42e380e20b8a450c32b06b9227e039908c913b0cd484c4899809a412244ac4c5203d223e02790b28ef701543bd488780aa42b2440c211211d21ee1088ff490e301b48494059808e0162314c7230c5106ee03781ba851f012c14742e580e20b920dec06f037906fe03781be810301b4040448380e6120a22fc04d08bd0a4e0258292852f012c14b429180960a4214ac04b05290596024816482bf01240af4161809205820b1c04902c50576024815c890301cc240448580e61212437c4ef09410ea639383a88a631c94298452f8e4a14ba296c7250a590b9e03882e6890f01cc243452b8e4a14aa315c7230c55189639186248c4f1c8c313406180a20182435c88f11012176447885c905f223c4174809911e202242ac88f10a9219e44e88989033227440c475b910e1d6a3efc8870fbd1eb644387ac8f07221c3c1484f912a4222407c89510d51fde44a880e8fdb1fdc3f647db8fee1f6a3e4c7f70f911e8e3fb87a2909b213c426483b909e20ea418c84f106120a64278828903b213c40e480d909e20323d0c84f0f41218643d886690bf21ec42f481b90f6206a405c87b1015215e43d88568ec322a43b0485b91522182421c8a910b51fd63fa887090831fd4421481f8fea207a1c1c841070521b6420886e8fc321043f047af90821eba41fc86d107d1ea643687a88e9322943a4489b91461d2244cc89b0e91221644c8748910722843a4487d913e1d22388c8850e211f5644187108ec321f438843838faa0e0a00ac76100291d7e3af80148eb71d6c00a507981b6011c83c50d787ea086419884229fc3012c7f0500982060124804446989a211a2830c05320c13e1e03c8f869f1301e47c44f2980aa3ca2248c07b0921027e03a809e813701d404d42a980a60aa2249c07b0925125e03d84968563014c15842ad80a60ab2155c05305550abe02982ae860701e418142fb80f20bea17ec07905f90bfe03c82fe9e3701e478d430180f20c020bcc05102f105fe028817e830301440c04069809e01a204cc0750131025e03a8096813b01d404e417d80a205f20bdc05102f53c2603b8f0883af01dc0eb41d580ee07520edc07703b5119e02a846688c7015423150d5807a3d0a781c0531e05434e01c80e7200d43461a69050a0f341e402c4ff7844a01440ca8ff6a19f09543ab47c790f61f1a866c6150d41432e0288225033605e283bc32b0f9b03841aa47bd8f7a0b923cbc07104320fd43cb81ba8f7f1f343df406380a2066c07780629ff3086402583bd20ed02ce05985e91ff111960108464a19317fc285425d845217d412e446b80aa11aa842c2bd21091fc680987f08f2f1e5c17350c78bc2178c833c51f0b651e5e83387968fe721043f9508581ba42123dcc3bb0f711ed63da88870fe12b762df8adc902b1fd440a406180760182862c077045e1e2a861c01b08ad403607f900c80cb013c03250c1821200aa85fc22501a142f6270909aa17705a408c4fff9ffe0b9a78ec0791e3942e601e8f2ca16f0d1c36d45998b323c7a85ac597186542ce33a80648167039425f80b28efb1df405950b187be2f4a857c0f1004600743bd50ad81f242a626880d08f1703e43b8c4d301a1020e3b880828ef70b3c0324061832e01823bbc0470166011c3bb877b112a221c3b4878b00b242a40ae50ab8bea15e2854c2b307660aa2853c07120811fee3c987faa123011c848446980a611a2834d0690495423621c908ca14b32e42df8ca0a147011c0c982bf00b2) (ReplayFast.packedGroup 6 0x388e08d82089c4315fc8d74e1d8e921e8c0fb4e1980f601d427e84b29c2b182c3134e1388fa1a22707c2e10d15382623e859a9b7b144c2964d8780f601dc6c34dbb88fa1a3a6c3c51b0b653616017805880d701ac4b546478c8e1c7a6bfc8830eca1b824b1c8610fd121e643c8882929b220c492c8570c49248620f89209247460c34548e3a0621d3a46cc41124c9107620e892280d74a0c4948025017e05e4060807500ee01ac0cc819d11b210a447188df036e248a471c921083e24a246cc025017e0604487894480d702fc0128181121e01ac4a2441da4ee36f40f38d8680d702fc46c928312520304214892111be009405f8179030601e403b81b711c6385470c8f4d0662107403549239afe3822035c0c100f601d4035802700ee36ec7118d851a2e0f7c1db8035008e035402c8e130ed20ac48ac884f1c5a130c3308e2091c701d403b8dbb1c1e07ac6c248d9817e030421988d891b7142c25948d9804a02fc0c0890f11b2251494189291242237c0db80c3018201ec03c8077129a1d548858963083e1a7c70e86a912bd236601280bf02f2065c7fb811b0302243c941892911b2050447188db124624940db85130a5a20847cb89018b761672471c90f00ea01dc480841f11c6369670c8e3103c63692487c07b00ee419a480c183083e01d448081b91c62369469f83df2205240603b8e1891b3179c03d8025017e4a0c49481810186006403b81530a3216cc9438901121e23640db90c7083e16ec8a9528780f601dc05f802503024a0c00c81530a3216cc49485e700f6030c05f807707b6236c49290c7036e16ec714528580ea01dc12a8206a50701d403b92811fee0822940c07500ee081a93fc7670a5949f603a80770411360e0f581e11b0549ee3b28882a4f3463443e505fa3ba14aa6dac72120bd35fe6da81eb1afd49de0f081e31ad524ae2dd892aa4eb0d0c13782aaa4e73fcc0ae52718082026a937c7050e161522936c1710a3249ae2bb857924d313742ef52678d6a219c455924aa4cb0b8444287e307ed498e13a82770e3d49861c9925f8e3e09dc205525d9e0216e441a88470bd9225e261843908be225c243525b8bea178a92cc4c7087218ec22f52578206404292ad1fb0931494e03984c5109d494619a82212051493e09e83b0a49b08b420081d4a4971ccc3a7524981ea089c0684e6d8452034269bc4df08d534c66988d37057e39b2698c2bb058e34c2453c8a7111139fe77b8e7f0c763b6291dc0512475491e28f91969f5b15fc28c8faca48b182c3145243a462034403b840aa483127c24e8d6ca47f1b8c91ec7651121417682e859ca47701542bd523981ee03a46b94dcb86520cb46e552378cc20ac291ac217020606ea040c773010148ce426889aa46301e41a280d0a45f03fc0818d5ea45b04547e6501180924042915c7410e3d48a605e80bb0dad1efe19383550f7e41c2913c32704d60c1c1725225819e02f41559223803a0192910c22b021e060290fc55909ba11aa80ac211202a058a90ec4011f11486e345921988360b742025217907622c441c88610d521a241bbc7050e990dbe1bb80bb06dd485617086a91d19484e1c684048b8b171435c874c9e1b3c343a85211812a082a907c03b00c9483638b83aaa417182431352098a2214b2903c63f108621428ffc51123fd48162df9057240717b4900c84d116147fe82b852d104a22b28fec139075947ee28f85ae82ab04240ea414f82aa006c0a751f98d521d3a8fbc861234547d61a28430a3e7173c24951f18a3614ea8f7c62523db215443251eb869e47a604a8322a3cf47742984817902e128a8f2c8830eca1b9a8f1c0ed0135478602084ab08a5477e38d8634a3bb20a444d51db8b7617b28ecc51b0a79475e246913aa3ab0e1c20551d39046214c312870b0a5547462e185a2a39f146c2a051cd812a072c10451b98e56185424685ad23721a6a8e5c6a50e9947262248540a38f2064423468d910a216c34651c582e2470e3a1857ca3830e148d351bf8e860f3a8dec5190a7d46ee4128530a3731a942db874ca36f209429551b5910646ce430868ea3631c6431851af8a3214f28d6c1cb235712342d951a9889218d28d3c74302e20f3a8d2c2f30815468e354868ca343185434d519f891a16b240bc85b102d467642385eaa33710ec29d51998e8605c42c08576a32f072c2d751958b76167a8c9d15d2323144c8c7c837231b2094296518b868a10ba8c4c43b0c49461e0a28540a30b185c015518390b622128c0c4e50bd545fe296852b023610ec10584b7047213942f7517d8a3616b284ec361213945ee12b825101a145e60a383aea2ef04940fb517587f61f8c3ce517385e61a728b8c6150c6145be442837d0fc60fea82fd05f0e8d45b61798404a2d7206c41c5169870e10128b3c37d07f545960a383b0a2c72234432516189a6140c068515f8c161a3a8aec5130b4141561a2840120a9456e02588010ffa3fac814800b0521456603984c7109d455e03a80e901a1455642f87d49c37010404c4de39bc637de10b8df69bc745546f1821f1c35455610e8219044237928a9d1371c3537de10d82191bed454611480f70ee1453e0248547112a3d8c0b2514d8656108a8a5c6190d35452619591478efe1fcc2115145807202628a1c5d72283147c2d6513f8456043c0ea4f098b4e))) (q (ReplayFast.packedGroup 6 0x4cfa3dcc2bf0f714f1607290e2a4a3012c928526d8b0249b28a7c21f229d44c619a9130a10b0ca48424ff581e63fd2452c0dd11493b0e2728ec2824f040409352c38d524b0a978c21b25e1492619f9248a4b708a492d513d843a44f28e8c51523a10b8e19882e291430384450489f8986227a44cc333113122560268894893b12ec24e536f834e4dba9b5c22f26d54d6e117935aa5d708949755237869648da3bdc0f10ef521c606a88708b4f08bc2d353678c964d9a851c03921453c261178f089e370d0c78d53b1813201049d853afa75e4efc04d53c38cea177a9e0c4550a754efe00e93bd85fa4eee0678492a7731c2c2d053b7839616c29dac1cb276716bc38e840aa76300fc8e78496a75f02f424953ad89c20d1c0684031858600c29d5c4dd21d94ea627785eaa74f0a0c18a53a583964e029d1cf970b414e861c683cca73f0a04313539da56a3fda9cdc27f24154e66083801b235e115a83cc3bb271d063638e83d0806306340189078a72f0e1c203539582fe44240d9409d81da02729c9c30720ed4e4626d83470d2e1b529c7c269056e0a3a9c6c4e1046a1782974c26d25d14e2e5e1841314694e262098a36a70f111c9224d05882e10645584185832234440c28d04a70b03e407a8604a66f1d0c3a084669d8711c47614da79aae4cdc76c45658e8615b41e840819b4e3514017c02f010110b62b2842c8b4f045c2d3538384d20cd4147514581ce45129c0c51b0b5d4dfe1178154a6fb1c7c9bdc61b00554de65b1840f17f53f563958fd50e99127621b849d09014dde2058432a6eb193c8724f8784de3e1a9b9c335076e402a040c0d5010201629b8d2630e3e1a64181536f81de01a288dc22501d2446a9b6c19301b601629b5c4d90b521782369c23108611b4636880cf0da54da6179831ca40f182490586af240d4d9e389871905963f1c19e82aaa6cb010404b5363807a401a987c0f1261d4bfe31d92fea6c3144c295535f9116144c9ab533384d24cca919d2330bdd4d762f885930bb94d6e2d481d6a6b3084407090108eeb035c3ba4f639ec6117a9abc8230a554d56292871ea6a7087c9a8c54702bd3b0e76184731da94d3e194877ca69b1d0c1ea4127806a079c09347838f061e529a5c62f26931c642a04d1f8a32150268ecd1b1a3e11b468e4d0f88da343a9a3d23d0dc14d161de887a848f061c1238058a687184c3175341816e005c0fe84ab01314cfe357863ca67b015402887190e2615f299dc7670e8d20364068474a6731c5c2be533788e23bb299ac26d201d408619790208f630ae43d8526d8e8649b2999c2b526154cc60e59302a65f222c4118530a65b1d8444447ff8ffe1ff47b090290012057a995c6130c614ca638c87130af14c9e23c880d901a224a992c67f0cfa184c31a4e0b90221eca336c6090c4919a633687130cd136262d681d69b03360470581e71b1136060f581e11b014c8e38787090a91495e3c3815ca39314648e44d158e561d32681c48d0d35340604a84b699ef085c92b4cf599ea340c67981e31a0133d667a8cf703ce345267ac1eb03c233d2990c2830c5536ce06280b70306098c6d9531f8c1242b26d9c051009e36ca6adc4711ab54c5e06380c500a6014498b83caa6370324062805500a2178c98d85e0a63b015402885190af14c6e28f85789b6706446d9818f19ff062467f4db380a206440278d079a0e06146814191832606440c58db2a6330a5c3c68164a62f0f441c6842e91af072c10248b591ae22d2469c8d308ba232a98ad1df07554c4e46188ed07c62412988c05500a6184c33550ad8e7242b47dc530f859e01a2986c01d05514536109914ca6170ca480747b983161ee2984c7190e3a09e2983c11502160812982c30326070e34203530184d24bfe19b8290a5fb00f403352fb9eb6177a97cc6190d454bde05e80bb0db54bd625584909ff7084c7fd52f38202079c0de45a78b4e3f32409c4830d8221b440952f18b2e06fa081c21702060592977c049043e1dfa976c0b7016a010c01552eb832a05ea974c32f052d4b9e0218454a5cb0cf418c826f05f94b8e10e8164a28712248a152e1889e18d296fc207041604247e652dd89b61a4c24952db9106218434452d990c220e2464c17b07a922d645a88c9024a22ea46bd2d911ae048c47052d98242047c48652d780a205ec01280d0a5ab014c155802701a14b4e28c92d18e861c7a967c443259b182c31252cb82e21d0c964c51f0b5a3d4c2be52c788821892962c22724614b0e2dd92c30e161c1c3448fe70e994b0e2dd921725554b0622191d28a531c2c2948628a573106495c52bf891a12d295ec4a1103a216295dc61505da1a7295cc07f256f220c40d84a4a56b1d0c2b952b3891612ca958c4b70bfa14ea957c6a90c1647bc34452ad871604d41d752ab8b76166a954c6a70c1a1a22953c095063d4a962c291d8813f010404f509380f601e484952a382360ec2950c34f0dc54a7e42a8876a53b01d403c8320a53710ec29f52999056152a94bc07b00ea12ca39dc73b0c1a3c7a943c725250d4a5627686e0a52718243918f1ea52301ec03b85b0a51f16dc2d8528da46617b2945cf0b0e9d38b603d8079219a01d400c8e2c8e231c44944c8290a554a1e1bf841f11b14a0e0a083b0a4ef219c8a9c88b22071cac3a34f4d8e360eaa716c4570969) (q (ReplayFast.packedGroup 6 0x504c64854178836505c4bc8417147628dc1d191fea82f122403d9409224e1c9c20d847b282e00ac48b941b27ba306c61f8a3d024a50768ff8c28a837307c6219419948204948ff8c2ca82f014c062941587a210c2489c5af0e3a101c20d91fb05ba11ec4898b211646468c3548861115e1d3c39587351691504e48b802aa82322bc82b540f8d522d82a06c86122eb22bc3a749138b5e1c74203841b05de148c38c91fb05ba1d54590891312f22f8658d8a0d162e47fc0f692049227501423d93dd12262c7448bc44d0c69244e03d81530056099445d41ab89120b7403d847b03561d54489913f1426269c48b872727be2f848c18489227e284c03d89a714c2316c1ed83cb170d2f865308a5096bf19cc1ba4a5198b226ae1ed83cb1709245e23d82dd28022c82489c755091201ec23d8913122e105c5ed8a411486239427f808d22ea12dc51e843b255d245e489872709121d5416e807b08f6245c47284ff011a45d425b843b06464e149f48727113620a44d59277193126ae298852b13560494288858314a1245e39382dd12ba24568c1896092271d5424482dd00f611ec4898bdb11ca02348ba93c89227122416e807b08f6244c47284ff011a12dc8ba843b12ee1c945f08b5e9227244c48b89150e42460aa05c72727d150260469014a80f21ac43254058e421c9459d5401962a1c949e949118d5e492a0e7c22301a106ae244807b039e06ac488913f142629844d394011635500e1a78322a803311c1ed83cb16fd4ffe39391829223122403d8911129245d617781d322ea00ac9fec44d096d244624482dd00f611ec58d87271222239480a8c4323ef2624666501586d20c8a666d3dd110647dc666498da7fa262620b8a3a92232634488898917b640529fecc3f202b1c9c9ee48b5809240520d5c1cf0356122450988b50a164fee37d8322a7a3103c20b8a2c91c31d2444187ed10c24f420d5c8b5094e122403d88e122ea005c4ba80b700a2013c28586f5278e18bc99e8587035636cc46148bb80a2013c6d981a911752d5e8b18fbe91c322d424482dd00f611ec5ab88e122e94fe654f83e519214fde4bc93f5a7ba220c8fb8c8ea3db47b43134b57916a12245ab906b0a154fce20b93f1948a4fbe1f28a00a7db31649f5c3e5152d4fa69ee918318994f9e20b8a4096af1c9424482dd00f611ec28088e517b62d5a8bac8e520d703e419148b5916a12dc2d5906b22ea1c4c3ab93e586464f8e37b8630a79f46dc9b8c88b0e8d288e1ef8a22a36f208c431852b0e161a3a8bad26322df0c0c19d8322a0d728a422b4dd3847e27625fbcb03082628325fad16f17fd22d617781d3096e01ec5fa844d12ea00ac05b93c700a2013c45a81a90b212fd625b848900f6115c00b88e506460da43ab4be18e16417a4bccb15082e28d24bbcb33166e243639193dc91c324344bc88e112ee1c9c20b93dc927724ec45ac051009e06ac45a8a2097bb04945104b5f90fa220c42a88610d1e18945af4bdb920a105c46e4b5792a24f744ae4b0b989e2bf61ed8b8095ef45bc5e983db16e129861378343060528a600e801b0606032c0ea4a13817602e4181802903a926066e98c9907b62e724bac10902a524ee0d4858a8f3f46dc43241cf8b5606d424482dd00f611ec03e84ab0952024c04689a7039e07d4472913f12ea18d4303871b0e26184c9b8834307aa260449d8a130f3e3062509c72714511e7e20b91770f3e1e7443087e30d22459c35a8bf4927724ec64449819616284c5ad8b5915fa104c35a905312c61a424bac9810e4e25d43938e1d14534f84514498196162d5c509898116b525d6513916f17b924ee5308bf7082e45d2472c2eb03a203420fac91111ca38744ba41cf80f6269c03e85ab036a0b7423d81cf127644fc9e786370c6a1c6c389861326e2032c1a3834302aa0f5457b8a27183e09846e98a270cee3d4c03292c90352161c5ed837d07f61fac3d08a3503ea08fc4e84bdb97c22f6c7cec6b51f392bde5078b05166e2cd457b84130e661ad420f905320d61d3a9e7c2dd08f626943938a271bbf307c6ebd3dd1835289e2078417144d374e393888522de216c8d18be4934f0d14926822d004203424d2cb33141e2c1459b89818e46182c20991b4927701ec0e982ef127600aa0e7c5ab279e18dc31a871b0e26184c0e78981227e4dc40658345068605541ea82610eae19dc03292c90b0e06a40c28a21024a26bc4d283df134d28866e18dd30bd2375a4cdca2107b629ba4c0c6370c6a09dc03d81d303a2054c01582610eae0144027867703524c4a474c8e91336260409286b50b7e377a0e7c61304ee1c4c16e807b08f6241401581d3021e073c13081090e4a2c849e9867700ca4b240d48587030a26ea9ecc6b516cd4f3e03e93d9279d4f86207916ea7bb182c8da53dba2c6440a9ecc725036a0b7403d847b27b64f7c9ec93dca7bf103c20b8a24a7bb29045e79175824a0df48ba81f6a7b706d417581d101a2387446e53d9910a38743f1885b0d1e1c3430583fb145538763928417024a38729ebc3db17094f561a386d6a7a728345818b230826460a9e8c68f0e1a182c1fd8b0ca79f0b749e6c47b27914f2e5878413142d460e8c191a2a7932c945908b1d2206182c8b1868ea78f088c130424781b6091a409c4c7102544e611991389fff08647ff533f8e66) (ReplayFast.packedGroup 6 0x315c3578c50a803105c51c53f3882e290a76fc45d1dbd4f6619a87b8a7ab1aa49ec4833835620cc9ea48e9a7e6311c6198c2711d231029f9cf9d2206222c41a88630d2230dc7808c2a9f3b31547ce8c30a7e31c9c9f993dc91d3170c47451dd8a264aaa7ccc51325563e567ca91029b8b14ac2a4846d0bd52f76015839512fb148438f483389b613ec06680bd01921d54419836705d63dcc16e847b04c225f400d8dc51b8e3e6403286f70c621c643898bdca36f15f42b9816b0b212f7600d8bdd086250bc8d9c5871b4d2636289898d22b93e6639393cf072a46cc7cc8406a367106c218942f27e13e660da91b29b8f0d9c9f64dc585ba4f2437b8b210c62184ca0d4b4f8a262a7e955898d9f3214aa4bec319096e10ec1b382ef1ee60b7403d847b0056075c2268043144e1c9c37b8dc712fa4f3c20d8727131a37149ee91b7082e22ac51c8a450b763ef24bec72705de0bac16e807b08f6101c98287170e3619945a7897927ba25f454f83df17352d3e8ee91b7148a28fc4458fbe944f0b749e4483385de0bac7b9807b08f61bf43aa8261280212dc049802b106618d433886770e321c4c93a90a3169e289c9f6541d992a3e746404a27872a2f7420d8431285e161ca189433283a308c5138c1ca83b0494a0e5433988e289c620541d9442041c1e84bdd872a101c4ba810f0afa2f725a7d41b16412d0e39587471fae222c35a883516863c045a7541b96322c6c5928b1f0b7623a635a8fd490670e5403e82eb05ba23a433a8833080e106c218942f2792506c393898d283a50c65228a27147d50be29081752385289e35a8fd690670b740da93c91066289aa04c44323a6222a474c39505d60b744748407083610c49e49409021a041c8e1941b27e31c9c4c693f1283b105ca0e8ddea813371c393841b131a4fc420b8ddf285e50742909408a83b1c9c20b812527ba5072a17c719023205a40ba8587144250b609281231351502608c83c70e3d23a603e82dd036a23a49e4540189560c8a8c9d40119a9371e6e38c1e9b8b28f461a9193024a16ec6e281e31aed4f560d58498a6734f5417580d1258a089499c8406a80316ec66453d58a0212da9e7c9791bbd4776393841727ba2c2a8e6c727239a4f7420b8a3924ba28da8e6cc3524ba30a28ddc6fb096d46ce8c993f09b8f29046218c4b18722a5c2dd81250502371a5eec1a917b9464e3938417024a4f748c98c3497bb163c0c289d113522f744eb51778c5e3c4637a84b6944f307c62c8c3918a245747ca8fbe908b3e5c422497792f225da474ca27106720cc20b898d147228f4474919490671c9c9ee8c3f147a306c4198c34944f4f9c5208c43183e30e4419d195106645da4c0cb19163a4574474c60b236620e20d5c4890356025451388e923ba06d40e485ab038a4f548e68c7f14c2025416e807b08f63c44191833b213e0c0c8bd84ff270a007490884b702a2046c21d9263033210bc39483cb13022f0c9e78bd29e2331fc530809505ba01ec23d83230676427c8bd842f09fe4e147889211096e054408d843b03320f2c5e78981881e459c4c091bb0fcd4f56244809511d247740e285ab239a31fc04a807b06460cec84f830322f613fc90884b7023610ec931872927aa14c458a53d59052224c3a38b24a3bb082410385af0a460c8c63f833b01ea0c0c84f801d049e05428e6ca270ead40569ca81b09baf103c8b349b587ce0f944da4c7f8046031c18148e9812a122403d82eb0396473492382070b5e043497587150e3a101c11388e924920c8a513c095091201ec5138c7f144e025410482070b5e04343aa8dd7003a405409b83030196098a6ebcc7d02a2093c5f24c7f838a45bc5f2c023213a0c8a513c09505d6072c8e69247040e16bc08692eb0e2a1c74a048407258a089c474c053282906ae16e847b035616bc8fd850f0e2a1c6447491dd1bae50045138c1f0e4e12249ea8a6105ba11ec231866f23062f9463f8c9306fa1cd43069407a80e1a42a11d18318415006a008b369baf0b7423d938b162a307c9f287271bad32263aa8c88a833117431e51dd835623a453085af0e321c5428791fb09120b7423d9419284647749ea84630cde4f7c3929183185e1cd43928c5b285a222488146918c1a1ad4348542d97a2314c1be860d0ec150ae9ef940aa8531aa47ea54278b7e17b28eed3e527be1c9416e847b27ba4772a12c82f0a9147769ef8725185228f409291dd2411508e16e847b28465002a07d3dd281e1a32a11cbf705ba11eca1193e58c6a12ac9f254238e4a4f7458e542188863de2a0fc43b09ca12daa0cc1ab0b5e143c5908a4118b20494a0bc52d27eb20a4449910299bb118c3374c7d86062456063802a9227055c2a548e98b5e148c38e87190e2a47ec16e82ef080e106c48988e90eaa01ec23d8c7d122a00ac48b940b082e29145218cab8d523f5a5edd3dd2306337248ac72717b6245263ed3e712f71c9c93b8c5891d30bbc175848905ba505c9ea88e9082e290423d8a3b0836290c51b90571fce468a474d4170e4e106c03d847b11d231f49fa89170056460c4bd4c7d991231f44c7c5bf0e6a40da474d4170e4e106c03d847b283232ac48b81530056014c02a866f230623a44c74cab8e4e4f746668cab23fe04948c18a6699574f748c18caaa833310c20d9418a8270f6c50d497d92fa)))) (q (q (ReplayFast.packedGroup 6 0x285c33b867127a2144c5018bc917c631029e8c3e5151d323e392809505ba11ec6478a0317ef30fc5fb8bc8a797285c04a91758dee0c8a644c75517be1c945388c3d0a260b7423d8c89142e19c45e98c5517c70df45f14c8985ba11ec5e98c4f17ef103c9ee4bdf812a11ec6448c38961b00a47e64a0f873606ac52482ef161a283c8ba8bf70eae2f7c8d1c3e713a132361ed8b7897ef45d46468b0d05de292416e847b0eae2f7c9828bf723464ee61f389dea60b0f9c4ea517f87b62df28bacc23191a0b7423d8c3d17ee468c62d4c8d991a307a64bc3e713b932365868c5905de0254524847b1872280c62183e713ba2f7e03d8255242204dc095802a941f06ac1cd8b0d05de0bac7b982dd08f6283c6468c9717be45d460d809505ba182c347886910c220ec457917f0eaa30628bfc5bb255646547808d151f7a143c0da8c150d6a106c1048207183a4c1439f8ff70af945d604a847b17ee280c8af8755187d2f7e611847b17ee457c23d8bdf0eaa333a5efc5130b76477441b8835104a211c5ef4c9785de283c61e8c171ee6323e16e847b191e30d4305868f10ca5164287851107b60f9c6128b7d238a2752647c72705ba11ec9ee8c34991b06ac1cd8c39183e1d5404a847b1913280c6214bdf8bda14b411c8b4d82364842586c2ef05ba2c345078b2116322c5423d8bf723462c8a59ccb6f28a62d72586c2dd08f62c345908b4d16c2218c5fb887516662f7c59c4b618d1e182c8d18b60969b2d345a991a317be2fe642d887297ef144c04a847b10ca21a4412883b22ba06d4104811b0a5e10ec5174bdf8d524abc370843b09ca3402587c24f01a12c3658a8a718eaa025423d8a6b9632280c58d4a65854619a2531c25302a129363828746941f02543aa8a2f141e29260648498945f3404511c4cf0931283e03d844d093200ac05e80cd038e0824103812b04c528164458893104621348bf4a038a26477441b8835104a211c8bf4701907622c43a6439b87361c043f5d3df17ed1fa658181b714191f9e9e893ca8e0306ac1cd870314c23dcc16e847b0e021c9c3f48a031492283c50b87e723061c9c5268a2f0a260df45f18a6b0c2619cc3378a71140a1d0451147e78e4e460c5e881b722ce1f9c3f5888d107645748818c9a94971cfc2b94a0f8e4e4f748c18c8f14ce283c5fc4a4985ba11ec9ff8c3a94574f748c18cbe940706ac1cd8701140629043f4872705ba11ec5e781b722ce1f9c3f5888d107645742d08c970e0e1d1c5314a03835630e23f4c7270e0629847b982dd08f62c3452593dd186a280c5ef8a49036e459c3f488610d223234334867527f1280e5868a4b08f60b7439393dd186a1c0c5308f730a262c3c515837d17c62994334867514060f945344be38c1a1ccca034b0f88f60b7439393dd141e2f2a582c2b70c7d292e16e847b18722c145f18a4b036e459c3f5883b232a3222582cc3905ba290423d8bcf141f06dc8ae8f9b22cd20ce41488588e07136c24c4701873606ac16e847b10662c145978a0f166e06dc58787010e061a3c96c85a0961f22148da8f97277120ce0d5839b10662c3416e847b0e4a4f4c5904b0d934a0c0c13b93e4942f238450ac303134b033c24c48e184ee18c2419c2dd08f6269439288851f2e20cc9ee88e1161a2d340db8a1490672c3c5a88a17036e45721cdc1ab05ba11ec419839b22ea25e29f9cb2f287a2cda8bac9ad22ea105c9f38a392346144ca2c8864a31f144c8ee9459106d45d662994571641314ea238b24935b4fcc591439b90660b7423d946d0e4e0e6c4d69183183d298e8c18c98935b1c9c16e847b2846325a1cdd46d0e4e0bac41981ab07360bbc16e847b28e226b48c18a630c2630e428991031116208c4c0852a94c730e42898a531116208c2968a5d824a2902529cfbf18a126b6a2d8f7308f6315c52e8a630c2630ec28991031116208c41a852d0a56166c09281230876170c52989ad0c5e1cfc2c1946f0af5298e3938c3b22ea314a52ed18f024a298c7cc8a5ca31f1c9c8c786132206222c41189810a61463ea3b851322ea33448c791dca8ef330ca3ad3db0d2151ce4469102a8e31c9c16e847b18b6460c62c546f8cde05c433982a8a2eb1ccc35a869128de218420d9174a8df144c30687330d222194434886b10760de4a26915ca8db11ec16e8833280a51ae59091831645519e3578fd6a8cb08ac08781d6a8c31c3c29653f78a5e260621d863483d3144c4328869104a20ec0f4439b906606ac16e847b28c2519c4c0872728d24fdc3939465230628e41cd8a3ca8d31c9c5ed9447882e29124c0d40512ee468c354886510c222bc592872b0e9e106c58e8b191302182c28981b5288d519e5918a4328cb105ca0554619642307c9f3946127ce518e3939276a8c31c9c66d8cc914de144c092887d28bf2094a2ec4430a5d516e26d86d68737468c395860b0a2621941cd886aa8b320941d1852ca8af4f6c8d1518da36a21f4385918ca8ab105c93b41e9a2ba07a42965453a5862d52a28c72727ba28f2a27c41b289b06d4203544b8c1225328c8d19123b947de39391f69e433c848ee5449836a106ca23c86b288b0de4203544390ea1b82a20c60d23693b7e2e18edea87f1ccc357874ca87b2ce49618b30a87703e41ba5439884e0f3aa1bcb1b16464b0c58c5435882e28e49618a42a837) (q (ReplayFast.packedGroup 6 0x4f7c486858f1912462c50a8a61284630a439a8a6717ee2f6c38a871d079a2c2a5edc36714c22f6c931874507963dc60cf82d097ef1c9c5fb8747111620d478093d094cf1c0c7b98c3d15fe3362447c9b513360e6c644918b142a1c0c5308f731642223c38a87190e3a19bc7b883cd030226aa447c39b13362c8447489b50b1e2854644870314c2508c7b9807b14ce19a424c8c7d017a09dc447866f0e82060462c91090351299e50a942308f62f6c93187291ee21d1c445883514ce310a7b8c72719aa2ffc66d8cb11992337c2df837d0a2a4c7a5edc07b18f926d61cd899b142a508c52482dd08f6374c13a827725a626d49e493df17b526d61cd899b142a23a42c094230296347c25589b51641333639f866e936b0c8c1b389b491d30e6c4cd8c89142a1c0c530942314923dcc16e807b08f633344748f710e2a1c6438e8f050cde0ba421783cd03024f4c50b89ab16413dc68e688e9199a0e6c4cd8c8914c2508c16e847b0a7a4f2c7b88499019e10bc1e593db27a750ac50793d2a7b71f9c590910917eb1c9c61c8bf517fe06dc53751f7a85650da8e6c75711d333341cd899b19121c0c530942314923dcc16e807b08f647dc38a87190e3a3c1433782e9085e1d548e68543079a23a499ccb2118b2442688489aaa39b0e6ca11849909f602f47b984ab239947de1cd94231ee614ec25384ab093202f48e6c32306ce1bdc7e2c0651b4d33361cd899b142a508c7b98519235e15cc2bd853b02961cfc0cb84a70956333476fc6791b4d333619186f71b4d2f6e4868b0a93370e6ca118a4905de266c04a8af7137e28ba4ebc3e713ad2bde03d8a5f9e0a14f4521c133005528a604a82ef00f62924a118f0505d63dcc9f389bf1a02133c28080d103864ce410349bf80f614e401581c70411266e177839b1492508c1758f7305ba11ec52f899b137e28a43aa945b1ba646a41ca86070c26101c20d8a4315ee1c8459c91cd23692ce69ea8fd695ef314c57b872723692bfe35a8ede95ef2da45a48b5516de1aa476f4a43942e506c7eb4a179992338c6588a1719bd28a61cd899b14be1b4a4dfc07b1492508c78284490a823dcc6e981070afa1c4c31a46d385de01ec52494231e0a11242a0853b05d61b4c2c7812f0055266e1cd82dd08f6266c4df8a290eaa290a52cc5c30b3528a6177807b07362924a118f05145226fc16e847b286e1c9c8fb943527d126fe4cd8a5f05de0e6c524942305ba11ec4df918727f2374c3938395080e106c93b8cc9196228ae39a85c3206d26fe177807b07362924a118f050eaa2bda4cdca5f05de01ec1cd8a4928463c147b982dd27ce16042bf8dd314520e54203841b08f6266c4df8a2b082e29648af8865111a440c6294a2ba7b62ce24dfc90d142629643938bdb145633348c185bb13f63ef49008fc493373dcca179407137e105c4cd49bf96da26fc1f08afea80f11ec9fc872724ee501aa11c44b0126503e24c84cf096d501e5378cc919aa27fc2dd93ff847e4a329fcca0f28d54f9e03d853b0af6112c9cc802aa39b105ca184a2987360bac1778a5f27ca0b7457b8a290da629248e683950932101c06684310b1e497609790baa39b0bbc6e9c07b005528a6524807b08f614ec29e843b005604bc92e8dd31452457a6e9cb1d187e47345f2cdd314792bde1cd82ef15ee316423d8be518711b4e5248f730b02497436953e58896024c24c84fb096d1b4e0a586d2a4bb3dcc1ca942f0932101c860c0cd08611b4e03d802b072a0464a1786d3080d2f965208c430e5616ec3a3888b112620d44268a671f8a16044ee49b5936a316257bca4900f611ec29d853d089600ac083812f0aea30e45208c4313ba30b411f925c8a1b17b4286874694bf0bbc1cd8a4900f62bdc782839b15ee0bbc524807b17ca0e6c52482ef15ee430452f82dd08f64f349f2857f14874f9c9fc9469082e28e45218a370d52170c7ea53f9964a4f6e9ed8b60a7cf502c50953e594be1d5a860c07b218214f29e6d18712f62c829e5c53b094e1812533cc391e0230b252fc39b15ee06d452482dd08f61d546478a672792262420b8a4514be28e28c3d3e7164141ae05e849894cf1d54533847b121a06d461f8f95989e297c61a4c8f85de01ec5f2c44921821502533c755036a11ec6218c591872297e7ca919494b3296453392c314bd2bde00d89a79912075a1cdc07b0a3612242d7839b18fe269c04a81c9038a294463e82e917ca0c8c06880f501f248446808539270a1d5a528c44b230d28a643288552599284ea07890d0e422d8a507c7210e462d8a4d3c51b0b5e0e6c89f807b0912284c4d38a61036a0b7450781090a8211249e693df0e4e0f2c57b4a0f8a3616bc1cd913f00f6122450989a71452298416e847b18fa09dc8d493cd14a24f7c39393dd141e4f7c39393dd189d283e1e58afc8737122403d84010736014c02883cb14072414472c96707b624721cdc1d305de2394015808d089641ac25b41ab83560e6c5078a03012a322450a8fcd0412081c8678c8ea33b1c9443e91b5104a181c9fb4ddf881e2f42647c1510646007419d8302942b00a450a4c89819a12625f1c22d085d2f7e41a919c94e3103c5e94a178d5e3b7a501c1ab141e0e6c16e847b14062c549e587271786103c6ef4a0383560e6c04a8a0f0eaa3dcc16e847b0e4a2f7c5388c89191e) (ReplayFast.packedGroup 6 0x30a45578c489e2705c4789546b8d6a2da2a20c36b06c603429d0cf8727412cce35a8b58955f05c4151874307a11e7e3cf93b5288228d4a208c1f288207c423d8b33239a2abc3938417110621849f68c1c955f2abc59a940508325142599d44103e22ccc59d8727082e2b6ca348c9096672ccca358ac4a8db0f6c5c5546b8e42105c60d946985062f6a55bc3db156d2cce3908aaf164e2ccc20c94618c16501ea03887ca8831e7c9da9441148207c43cf93b528822834a3091cd0e4a11ec5038415110621849f68a3ea8c307c43cf93b52882283423d93b528c210545199457147951869da8a06a8af111c392889b10fa4f7440e885509460c3c9c35453a7da2bb2a28c88310c24fb255ac3db15695106a18879f03e250d456a93b3036a387403f8c12a87b0a0ca1bd461075150d620b941aa86307c4a15cb25155a1064a0dc72524ed4fb630686b50d114efe20c8aaca77b4ef49df93af1f0e01ec9f6541590aa189a9f6c4930396491c10380cf019a3d6c2d782091f2209d438a92eb28291e7e0f893bd27da1e7ca0d8c1f05ba11ec60d890d28471054562541b83e24ef49f682dd08f62c9c59b8b330c16457c432940790aa4b1a3ecc37b0fb146363a093a08f3f46340f88725277a4fb49d78f8705ba442423d879f280e2b446078a41189610540e58209088e226c08d9378a80f1c94a03841515862b34a0d8a06a80f4f748da868d147a181c30686a50396501c624479f941a491c3cf541b888e457c0e5820910ca16bc08d88250a1e14baa03c66f0e2a16ba8c6c1f1277a4fb416e847b0e4a501c20b918d15a2303c6258283281701fc78b8314a31b049420b872508f64632a03caad16422c7420c93dca77b00a49de53f980fe226c40e84a2a7db4efc2498f5b04ee4fa62298634a7cf01442be53dfa77610c2646cc2317c3323458a41f197c207c458a8c2307ca371c54553db85020c741b38a9a97c31d545f081f11636311c6e3903387ca2a425f0c1f117c2371c7cad3ed16412f860f88f952066179c6e38be1148a4fbc5064be183e21c947ca910920662f846098b25024a105c44d8829087e14c25f0cdc70e4a2f84092841711360f941f383db105229ec4d892090a5a2a3428791c497c3371c53b8be107be2bd25f0cbe127a751cc4564be18e560e3420584050b56106c5f0874f279f1ad458f53cb81da02629e4c625273b3c648815379905214c26e3c36706392f861c684050836371c58b8be10b7e40d299cc3670df9371e3a085731b8e15f28ced1d322a52a5e1ef8a7683e33e540f88a9705ba40cc8e68c1f12f211ec8ce872708f6510460e519da80a510459a4a97a33a2a5c62c531fa3864ad46e3c1710b212a5e7ca81f1233a2c846e3903307ca2a5c33b91f785b64514191519d83e23e548fb82dd206611ec8e6919d148a51d451f519d8e4a105c09291b50e16467296dc3e5151147de0f882dd164a47dc8e68b1ea3ef11eca3a51cd8c2619c43184a5d8a46074c2d74977899e124a0f8c2dd1f2a40cc23d81f10e4e4f3c0f882dd1f2a40cc23d8977230e105c51e8a3322be111c432886910aa20749c384a3050201f41918367140125de0f882dd1f2a40cc23d8977121a303c2238a5d0e4e479a4bbc1f105ba3e54819847b18961c9c8da889b0e1620a4296812528a107c623d8f9520660b744bb872516262c745068b21088e457c9ee886510d2209440e853103e2128a3cfcb13163a2c5c590844722be14443cf51118b7e4a32884c4d7092540ce0e585af2766148c17784930eaa02f40668f5b011e0824103813704c53e560d593b503e93d962218a3c99070c84255831d18fb1bdc31b4b6183ae44420fac75503ea32245b04c798446089c2044bf7a0ae30925fac38d084e10125b0c1ab16c21024205838d08620d8418e4b61835607d47b981b503ae0e5424c8405019e106c218942f16c225e458a8bf51906322c63c85c320692fd63938c17184616ec8194b618e4a2d845fa8989186628ac6134bf588f606ac5b08bf5082e463c51c4bf58e4a0c8403e889b1c3a20ec8ae8a3896c32c6c3928b19162e16ec39a8be1206d25d62028265845a075a0fac1ab276607443aa85ab036a2d8400b805100aa031c4ba832100fa12a40fa8bf5080a10c48e1826497eb4ecc00b897500aa01442d587170afa099449dc4a90df60c7a132c26500a2013c49d4bdb8c162f467ab862696c306ac03d848927660744533d09d0639285693b8b249427024c18f49ab8c164b6a3f3c4a7099e14ec28d8498873706ac1cd9423133628545fb91a903560e6c4cd8c89142a3f34a1187e7012a0824103813b135614e481e8d009357322450a8fcd012a0824103813b20d6098c3aa918b14c229247b982dd08f62bdc24c84cf1a0210ec29b926311d23d943948edf0e824ce44d5940b081e2f449578bca93572d845098865111a2154966874726f123a69ce857a8fcf06ac1cd899b11d21c0c533857f0b0a322450a817b14c20b7423d918b27a61f9c9fc89ab17e9299e381839b13360b7423d91f70fce2c84393927717e91c0e3aa839b191241ac1308702936b222c41a8f00911f133c285470391d226d41cd899b284628545fb870314c23dcc16e847b111e4f249ef8a6717b62434337874115f92fde03d827718f92f6e9ef890d17a630f45348ccf036e3e52533c47b05ba))) (q (q (ReplayFast.packedGroup 6 0x1c7a9d8c95103564ec49d2947b29054ec64a881ab274a28569df8a1494cf0f8457a4a158e422852513c43b023615024a8c951144e12240d5851b0b5e07449d2807b0e06259c5334951944e12240d5851b0b5e07449d2807b0e064ec44a888dd14cd254620b89510e4201ec23d89ab0d4a1ad418e83690dee427484d80550cd2255a9efc38d084a10124a8c07b12a2299a9d8c48900f624145334a2783564e9423d8a270e4e4ec46278a450c16105c8da82dd289d4eee9f68cd2a763289c0d593b103564e9457e851b0b5e0744a09847b0e4e442420b89ab121a1a9435a82dd27764f7c20287170e360e4ca3794a0a7634e9423d9497092602f49d8832306420d9c16e93f0a8ab1c9ca2a5497871a1c9c28d847b147a105c442885b27da31243a0871f0926181c05e91b52762525aa5dc74126f952e6378831c944f06ac9d2847b092602f49d88a270641513e24980bd27620c820f8d44f1f7906ae0d581f1183d52de35a93ed1fce492aa5ad49b05f952ce5978b31294e2cd2a57c2eb254d529e2dd94a483e306ac0f894a70eaa305c60c85bb08f64734a528c1ca94f1d54a5354a988621012a53c1ab294e07c423d94a90c16305c6118c190b76529460e94b10d4a52ba7bdcf7b220552c63448fe71a2952be0d581f11ee60f6c1f28b791516299633a8a64a95b01ec06780cd005610c41ca8404a9570d9c19154a98356306a5abcb5727d9529e0d58b14a94b4fb47f39386a513110c42cd2cf25122162a51c283050229ca9dfd3bf141951ee20b947a876b0ed42a554a187b62e0a4dac9b50e8d51be332866f0cea0aa2764c4eb1d9106ae3aa81ab03e230e4a378c58a937185c31a546f988611ec7cc41e9888614aa0d5c75503e207a40d591cd08f651bc392949b15961054a4fc88310c24fb4620549d836a0b74205549b8e4a3c848c6cac9082a220c430918ca427106c909546f96322c6c8ee85bb28de20ec5b488b1270d51be8ee85bb107622c49e78d14a8d3226c78f8829073e14b20d5c1f10356125a9c3c6b50e661d328c6d3ed186d2ca62898f6495770f6c55d4ab987b62ae2535c44723a51716151918c83eb1054a3441e983ea07a40f8847b0b8a2ca49c38f2114d62b2a9edc39f1e3d3c863928f20a70f1c947908c3e96532b2461a8a6b882a51ba2e2cb19155a2c74592890712062c6c39591dd0b76464441c883b106a2184458884722be17147de85ed0bd60b7c0c780e31ff507d60f88a6b165206ae0fa81ab231f02541904b2988f62ca46238c4f187a477441b883910aa21848af82dd18264f6c9c34b29965230cc2898c3f29363022594c72516523c868c78f20965330d4305949d180d29ae0f88b2903e211ec0fa809514d52ca623d8b2916c62cb45aa851329352ca658e860b1652144ca4d8b1296532ca4a4ec4472791526e223852b104e206c43084a322be01f4a4bc2dd064107a60f881e908f61d545908c43024a464461c5435836a10220f4c1e9082e1c940f8847b286a525c8e68755110a3e5c42d93ed19a647746625497a86a077ca4b81f503d207c43aa847b082e0494392949b27ba21f444282dd1f1e3e5ca4e828307520de420581b522ba30f2a4ecae523ba2b9aa4dc725199e3c846605435a86a07a2a37c72528dd52661c6840b17ea075aa4bc1f1092d52561f28a9283d32c940ef872503e207a424b81f5277e51ba5b0c1d716c107a60f8847b28362c6458e91cd163e07a49f64b6196c21022a49c5471aed524643288552415523e16e915ea91b4ccc6b25379a6f22162a45c01d20c152262df874ca90b0db437e541187b62aca557c84311111e7e448885f0c7907c63cf81f1155e5214a089481146950463aa847b155e521460f8a350396491c9da85af05ba1c7460d8c19182a457c203886108365042a43c60d0d6a5062a42caaf03be25e461194838e4249daa18c6370c6211348c24b9987b62e62557d48303e21e7c557948128621c9423d8a41140e1054441886127da473451f4dc5909a20c441487350a2216fc6e25483955e50c40f8879f141a520652e848903964ed42d787190e3a101c31a83450956113417e820714c6008c962547f871a51e63a083d0a86307c455794311a0a11eca3c547d8772152aa3cc72518b2220c43093ed28ef473462a5431a86a50c2a15c51f2569417e065825a9ecb1c9482f4aafa8562abc0f88c59189e1c9423d8f65276a0b7456a8b25082a4f727b2cc4f0e4a286450584150506220c42b8f65248950de5ae9057169150ae55781f1285651dc3aa8a410396491c2d7871d15a230b4a1b8c42a8ef1d54a158aaf0f3e297424481f108f651dca3c81cb276a16bc16e850f0e3a457c2038865068a209417e801d0046298c9628205023614b2a3cd47728f251ee20a8a06a8f31c94a348a06a8ef28f40e592470b5e1c745668c3f185250de20384150b7e106c81a542b955e11ec5068a272769298e045820714c60822557c1f128562abca1b47d98fb22ef2a1bcc4b024a105c3928ad1050621f47c78825286d51d63a181710aed2abe0f8942b155e313c20b872510fa215456a94738506110c9225471836a106c2064aaf83e250ac23d8125082e1c945578afd10fa3e3c41283db287a2aca557c4170e4a0e34557946f90fa21549674aaf824a105c392887d11060f941f3882510c22a4c4ec920927da) (ReplayFast.packedGroup 6 0x47261c691c8a5731aa434487050e9d388e1048205275e12248ab43158e4e21f44418f8f0f8e0ea418a807d1c4547be08d8239040947469da94812779418e015839326f93b261418f58994f482c42b88911f7d31f627592b897ef1524577c82f106d292638c8634942b418c577497b8e5a36d2381c2650ead1b4e01f809684cb1d541328cd9092d09961cd8b21073631640d58cd912f64f9450a826507361b4c38194c90a8252649eb4a1592f602545fb81aa92f70e6c4bd89a5882a2b42369ccd9144606ac224839b134a4f946808c7d04ca1b4c18e4265949201ec13282ef1e09269622494c5134a4ce41c9840b080a106c0da8a150a32143c23d8ec91116222441a8f0b0b42329c82b8ca0994f32e48e88ca69f8b10041e64ec9a206316266cc1ab07364e949e64c8386c60b42517c2a5084a0f2a505c4411d9126fe20a8ace934f1054565499b882a254614194c287371d544a8839b092d24ee7c788698e1a0ea22d1c41514150e6e1cd8b25035625445248f7300f6266c2d193e510d23c1424c82ef017a13ec9538d0106ce1bdc2998fc490d3266c2d18095035625449f28a4910d23404a4b89be90d306ac5178f2b12761f9a2d1c99b03561c9c1cd8951149201ec23d8fd3134e143c38e85190932033c06684fb28aa3c146418cd908623e4420281b505ba457c434883b187a28a42d14cd98932136c38e87150a1e3dcc23d94952392106c66c949d121947269d0840499071c74287839b190647346274c83835625441cd847b190611244d284050816106c0da8cd9910a4e8c66c49a79fa61c9c23d8a15189e182c43e88851f2e30f462389a7298246261418ad4942b288c99c839314293f4e20a8ad499b352dc6624c839982333ca538cd896af1d0430d871e942b11244d28541096e07fc205499b83560e6c4a8847b142a2d5c4cd94470e4e22147cb8c3d188e16ec95591950e0e06d4a65903696af11eca3d890d05ba099423d947b121a0b74393888310c221f442a8867108e292403d8b57190610ec225924509320a0c06780cd28a65334a564c838a8230f46238c83096e00fc8358096991f10c47c84c8389ca3f4a5abc47b28f6243416e872710fa21543059189293215025a1c03f01d6025a50ac39b035628544cd8c83189d28a62e185bb19511b4e0d593e51492323c3694a1583560e6c4a894c5189d0e6e4a8849712a228a40148499019e03341cd82ef231e2d821cdc9511452126426d84fb019a033c1c9801d03560e6c3aa8a491ee601ec23d8a1516862d5c21d93ed23de2c7a5abc3930932136c06680cf1ee612dc5ab91c90e2a1c64a548b1ea4c33e1c20251c980f615040ff8f9124c210c43a08b1e96872c7424c84fb072611ec22491cd134a12dc58d840b080a07fc20d91c9168547bea68860b05ba47bc8af53ed8c1647bc9f654a98cde52547c394a896af11ec5ab54958e321c54a674a29835625443aa8a4900f652549f28f05296202545178af7137e12dc49dc541127604ec514858ea96306ac03d8951149252549f28f0507363dcc23d899b2962182ca64854129322d5c58f91031116218c34486a5063a0d9c37b90610cd152c658e807b14924f9478284490a825264a568498a9330e34a4c8109081552560d58951149201ec50a8a2328aa3c145248a51292a12ac4df549594a2292403d8a4394861502a2ac091289f112c25b53ef8816101c1a282fca76304ec2c753399492112451189a5267212dc24c838d012252b299cc4491446269425b8499081602440e38f5a942b0e6c50a521387b60f9c4e1439b92a20e6c24b51b587ce26da532c4eb0bd5269e38792aa87370e6c0d5895128aa269c532809517ef266c1904a658eaa182c395847b1ee62fdc1ed93b1236a16eca5886a507ca484c99c8a7314ca2aca99cc60b1475484e39081f5159d46d63058a3b15912fde305944e94770a0c3138a3990ae22443a349a78c1606ac3aa847b17ee266c49d8a3b14724ec42dd83e5147e52c450086a50cea4ce2132c71d0a3a269c132840a97ef182c0d587550e4211eca3d890d10fa221416e8f0b1f2e28ec51c8a0717ee4aac141918d8e1e53021cdc755035651544a8839b231a266c51792a706ce52528c6c72108f6463461a8c3f159a16ec20a8885206a3e5c20d9195255606d438591b508114636390847b089247344d2918d07b60f941f393ef0b76535c20a9212a9af112453989b70cee535609d934aa427529481a921317054fbe5658c4116fe10549099266873706ac51e94c50736371c9f74a2f889228ba4d2c9a52969534e1c692d2a9a3186ca6684050e2a10c4a67c2a70cdd26fe4df8af6a99b00a41c9937d080a1d0421851b585ba46d2a65c41b08112fde23d850f0a32269c955841b17ed269e38e851d134e1032a64c4ab0641531e38d8404a98b112451184b70932033c05e80cd296a025c00d8b60a98721f4a60cf8f10aa0ea45138628a92310ec2a053b18e421ad49d883a113554ec6a4893ec92a306ac9d2895127622c9452291cd0e4e11ec20b945118a952fe33b8636a97b185c31854a18c2619c431753b192a24ec40d593a508f647345ab8a3ea76351549d8549785de0c829d8c95108f647345ab8b1e92a325449d88b25292e1c9c0fa8ad4a92f4ec4627539d8c164e72a27cacb273b0a0c9ce8626a8270f9c4ec53f18e7e)) (q (ReplayFast.packedGroup 6 0x232c2ed847f0eae06aca2988e511a711344668f490e8a36cc469940e9b6701dc05f80c10862535a469c12b004e50c23a2c44d0ce21bd43a284b3298601d4a0748cda4fa4234a0780290c2e149438f91cd0e89232e23f94530b0e1134a7a94f70042054402a805300a2176c6d9947f1196233446985c31dad53dea7a838d29e6176c23f87570356514c226940f005205443ab838d29be070c014817b089a1494a5d84670bb628bca7b9430a9f307f41318501096553de37a86e909c612cc04580d0a9eb0e342ed847f0eae06aca2985871f82008c027805127de53c40fd81b0a9e3014402781ae9f8353c47a4838d29e604ac7e09430a9e701dc01393ee9f830e3422686f50cee18b4259871f21463f640ff8fc1036153c61c6844d24fa503c01486170a4a1c7c30b86310dea19dc25990a3036606bc0fe8fc1878e535a63ccfc104c6032ca5a8c789f8303dc7e054ef830a484c4f054538bb6514c3ab54eba96a031c17a940ea8a711fc425c1ab28a612ba23fd4e7109653ac23f54ed88fa2c62a75c51b274a072c2d994cb89b21c0a23fc75708fe212c22491cd16362c4c27594eb16da2d545b485bb299553aea7585eb109222347df8b1ea9d716ec58c4fa582763e949388208a9d31834353868aa7631cc43978af8908b17ac422859e948714ec9d885409097290c28d8d87274a072c29d85b327da136442585e2a9cf0e1c8bc5425a84a21225acc5bf0b762cf2521cb591f42525c31a85190a820514099861714863d6c99ec0c50bc24cf290bc47d242d539623e93cca9c7031c17e54df95d6101ca6ec22704092d665ac858f27c92d6609d8a499492150257fc5db16962cfc5ac8aff16b5535e203840900f24232a4fc07700f21022a4bc0b5017e098c940540fa11a00ac9a3c1c727dd4b0ea4b8cbca4c32b9483a8adea38f38c475b85e91d7142361c9839500553ce630b82788063398c6aa8e3700623a82619c7310e5e2dea570d21315c22e22575c205041203a41314ae187b22782529d40f0969285619d82fc91fb1cbc3988ba291f749841ea447f88fe146c0e585b3274a13643818d8727da178c29d884b8ab6530c8ef93ee8e07112424946bb8d52345223fc70310963ce42ed85b70e4e423421d8c33142a294c23f86bb11f613aca6b8ae491f71c9c23e93cd2586105457946bb8e4e2b6463b84151df6423a23fc44f0a321cac570847f082a1aec23e92c315d623ec47e86130e7e527a529d1c7268d285639383f114a6285463a8af109d6535e20a908e94a7294c62c54c38726185c38f54978e4e335c6378ae708fa10542769086a11b1c0c4258f390bb614642db853b0ab64234619949729862b8461e54c3a986538c20a8ad915e6531623e92c2a98715040a281330e5611fc20a86bb08fa4b0c57588fb11fa184ca61549798661c0ca6294df1879423638183f11886423450a8cc915e21054a71508da98a316279cc4491f0a525c79c4ad78b722f7c780475d80921d72425c84b089230cc56b93472119527ea4f9062a68f1c9c7e98c3d279a11f4609508d95ae3162571c89b0b7e423256bc84b089210ec619870307e2471c2828a1515ae2b869a39463082a2b8c35484ef15c14d1e63586a909e22b869a3910295af1cac2dd847f082a1aec4b7c47d29b11aee7e48ad688ff16ec395872703be4f34442889b206e01cc23e847f1e16213468a85eb0bda0f9c35486bb01c625bc7fd4a158e4e077c50a8ae1082a49da50ac72b0e4e16ec50a8415110a226c81b928d1e1621341ed83e7042634542f5833901c6108c12287ef0f49471e52991c729ae1c9c44d884d180e5374a6dc5bf14c9532630686b52436492a8e3c5bb29921054561847d09d612848e385eaa99316ec395872703be4f34442889b206e01cc23e847f1e16213468a86bb251a17ac1f3893309e63fea529c727134a21f444691cd14a5212e42594c918794606818874c9097532461987030b76537ca718415134a212ca6d92c308fa2b0a425cf8523021394425876515a61aa437054e3a9be16ec3938883110a226c4308f0b1f2e21348c094e3279a11f463b86a90e9a1d4c382870708361a2c2ce943585ba50d2a71c727113621342dd8ce3275231d28c0d1811f09538638c91a8a9bf16ec39394a1292e3f4c4428f0b18b24f349c3847d18e553761f389d51f423092a6dc5bb15ae11f428294d989d63b92a68c7410546184c3398666a9931c0c6198757298b525ca5094c529925344a6bc4151591534639388851e160f9c4ea8c371f424e1ca67c5bf184953262dd94c9082a2b0c56794cb88fa5292a64c5bb0e4e4f34442847d1e164e1c60654c5a97e4faa82dc74120b5290e38c86171485530e01583930e3d530630b861325f54ae68189386a30711f48c18883110a0b744308f0b25721012a58c50f0a7530ce6198756a95b170c68a549f872a1c7aa4cc6af0dc130ce61987032932310c565949f08fa3022a54cc4707b62dfaa4fc4150e4e4734a4f54a78cd6199ca4ec4df08c5526622494979f0a514e37a86368e0701ec38184d926d617849f6c0cb046a3e42381c3990e052bae2dd92c3294a2baa9f2ca490a754f364428f97110621842dd9195255606d438587070d1e40dc9d1c2dd29954e862df8fd4a42f14542e192170b354ce62e1874c8b4306d42d04a598a2a296295cc41b2571) (ReplayFast.packedGroup 6 0x1abc371481d90ea21cc4318f0b0e9a1d4c382921a88ff1aa439b874c87ff1aa48c0411d87fe11fc08e81cb103a264438e8a9f8b66264e26c8492932352d4205484b8e5e4cec7bc4845887e3de240ec1cb23a216c23afd4990c2348f47df4599986e499c35a860d2435047608e884483772f7c955411d90960ffc23f8ab7023a06ec20a859915ca2bc456c860f8a2611f421f8a9e8b33105455c85990a2616eca2c884914c9166620a8ab483771c9ca31889b105206ec636843f09d614c491992b7023608e4251c07d041506ee39388851e16226c41d8901037610fc59441bb8e4e31d45ca93cd0e6e16ec1bd85990d061d3208ec47f156e077c08e841515762b9a08ec72707e2226c40e882910762c9c5d98c6f132626447938cbd19aa3c3c1bd843f0e6e3c9478f847d094638bc10d86110c1e00d408e81bb1fe21d7a593c727113620a41ed8b9117562bfe21f9360956f2bfc55b8b9707b6321255bcb27082a2adc56d4b278e4e2c9c64c94e518bd2c9e393946d07b653945ce4aff9732322a425caff108b0ffc4228b1b1632212c41b8b21162611f48ee484b904a4d8421f8b12908b11fc5938b2f166e2cc423e85bb09d64fcca59884b10892bfe1ff8f2115fd4b0e289859c9e1f31bc7938cbd1e1e335257fc47f28a61c9c1c68fd325862bfc9dd94b5a7de007417a845329695206102820901d2026a9ddc89b107606d44808c3c95ff1c9c44d883b071a102c20281b5083624046368aff087e3f042878f64a5871c9c442885b113620ec23f8c6f1e4e32f466a847d087e3c3c9dd92c3109706d4338884aa8a71c9c6428c8b19322b6c62f841529c950ce2898f0ea7fb007422953e78ace1c7a915c03d05a93c8639383ff24563c8493b531b8e0e3d92915c72707fe11fca118c19183e305ca728c029f83184c9154f21882a269c4d28ac3159211f479049018a2624027d3c6730c613e767e98b24952f2a5c57a4f418e421cb4306932d1f7d3c4604893fc9b6702442268a52999b0e4c2024aff8e4e33245728cc5082a499a3a2c46119990ffe1ff8745109718c438d861727dd1d163a28757109611341ff8db308fe18b457f92470a3e243c2ec85b323c208241038f411e221c5c3a191f508153c4638f931b211936ce203840929fe0e4c6d94aff8eae19dc1ff8745109610ec23f8aff0e2e1d0c20583450862089c102811b18f22c547ce853095ff1d5c33b86f50e8a212c31683ff089a10ec23f8f110a1e1c74290840b15fe3e1c7e18c79162a14ac7cec8291126440c5924f118e3e530c1ca83fd1eb612642598075211a0314063911295ff0544a6f43ff8396070c0e383ff15fe01dc2f080c928612bfe3a28757109611341ff8f11239a2bfc38986309e4f32f42898c8a9e230ffc8d84e2f8a5e322a63cc55316b72e241eb8a9a8aa70f941ed8a7a87ff1d143ab884b089a18b437a867707fe4dac25981ff03fa428c03b81c303961784064908d0aa61c7c2ad87430ade2d6a2a9c5670aa63c9c0c289bb13c22cce1f289b087ff1d5c33b874510961bd423f81ab0966428c0fe81ff011619c4374862d038601dc2268b3307fe2bfc38b8743080a36cc17a80231176157c2b88b5b836606147884b33a14607f40ff80770e3a2d6c91d81b3281e2ccc2b481851f3a3e1c202841b137631e451083a51c5e398c2f48e5c9f3b06140d9871d0e2a0f44788d4ef13752cce91d81c7038615ec599817896b716442ab81a89667022c0e1807709c622ec15294f495ff071c03b94c325f64f9ca0743ff838601dc1ff871f0e8610c406380cf069253d4a07484b909618dc7888075012253ac8ef840a909711fc0e581c3109617849b584d3095d1d1623f874516b6072ca0e85e309123e9c22685b30a460324061802b0e3a102c47087570cee033c7c8871509ba138438c8f870cde106c21d85b715fe046c7ce8b33114e2cec8ff8b489f3b161c7e085311052224ca198f9d18b150ce1f28fbf1529507605f93ec9f4f134c24484ae96b752049db4aff88fe1d140e58205041208e457f843b23c24edc2d985b70452143c38a87190e3a431c20593ef080e13742708f8711c2106c33787570cee3e9c59988a7240a2d22453c8a722052cce5ad8b5d16663f527d3c58718f23f047d3852a9f83307ca0e8cd987ca2a2a63cd43318852bfe3a281cb040a1d140e5875718f2093c57f93b7095e13ec8634aff99b2236e26c85e291a701d403d80b50186236a466c5111ec9232e24c84b29177022c8f084ad09c603423a2caff0bb611fca2985870eae22ec46685db08fe1d5c0d588cb28a624144698744919b06ac226838d29e653f420581c703f605447e0804f00a206c245dc8cb08fe161ca6688cd009e014405b80c5117606bc13148cd8eae11fca29844d11995336a29844d15fe49f4a7e85db08fe1d5c0d588cb0b0e0e345fa840b299a53e4a788fc0a99b11fc226927d29fa0e3420581c70a4a10142128bf50bb606ac45d820b1f82503ca6684ad21a6119c6d34aff88fe161c46587570bb606ac33886f50dd219dc23384b315fe428c5ac8eeb9aaa3b5c2388eeaa9ff01dc00f94d6a9fb23846d954fb9dda38e42f48ef4a9ef423420254f5804609e417a80d0a9c7081491081ac9b67538ca0748cb919636cc5704745a92e176c23f87570356514c226940f005214943a294309b67))))) (q (q (q (ReplayFast.packedGroup 6 0x50440f887431f7e3f0c1518ace9e2716ec78987c9a06a2b8420d87c8a31b16ec9198ac70a2a07c48814f13882a46d2577c6a90619299e28981f19116222441a8f0b03e2167251dc2dd10c65332082cf5d1642041451d83151f8a3d742dd8a670e864f4c3a28fbc94cf3e84531ca67137528ee7e28f5d22a62c5442992ce820b0c547e28f5d14760ecc30585930e462d643958b170a2a041420d8405080e3e1c0da8aef0707055c1e541058a2a077c1f8950320ae06d445588ad27de21fc4178267020a152c1c18799246928ee30583150b263f147ae872327622d6457a8b170a2a0ed482b841b080e06d41dc8aee8b330cac0728fde876b22ac456887f105e0ed218acfc51eba463418a87430b32146492f81cb14c62b2439592d30c0e28ea531c5190e86497c0e58b188b330c548c68fc51eba298c58c8ac9082a1c8c3a1888310c20f941f38c390b322a3c78989d494c74d1c0e5851f248e101c9f785b30bb2175c212801d0046124c5319242862b0c54a7f8ac923920a0c18a94ff1f8a1cac78c8c38862b3f1439591c9062a2b2420a872310fa3e3c44d8829182e30e4612943d0c1614449ed43159f8a072c63d84070816143c20d82dd062a2b1456385bf20ae40d4a2c88ac862b105414181cb0e460c5443e870d282947267ae91c929fe2c628f7cb57281d47b694c8888a3933d7458c8f5d0396101c20d8b1723de2c528c6cfc51eba47b47e28f5d231a47228f6cbdb1f53072c7d49246a3933f147ae8bdb03962adca0e85b103561d5a8c6d4ff17b53f161bb918d0a3247247ae872327ba1d0c92f8b251fa6226c41d91ed1f0e3f129eec377231a3e847ae93cd95c22c92930c5b7251946368e4859306ee3d743918b251fa621f44428f970b7647b416e93cd036a49842ce82830a1e1c2c8c653cd8e46219c4558407083628ac3a88adf0e120c528e4c377279a4f7428c87432392497a9eec37729fe30f29e6d1c906ee2adca0e93a5187947260e58c3c9f53176455b48fb82f630c4a81841b11f52e767d08cb093db27b41f08b9c8f931d0c8e44745883647221bbc11d189e0ddc623439b86f61cdc435437795aa0e6c6118f5d0e8a0de41c68c59187a1c8c7ce88851f2e24040da85130c163c7c9e683770e6e1a1418a8b008e8b31646118f5d07361f246118f5d07363e7439188851106215c7cb8745036a2404a398b548e8b308c7ae839b268e53cc20593ef1f0e1d123e4cf9d187a50d460947458c161c8c7ce888510b6102c16e868b0d4a219c45584070836415c13b801d2992298c3e4842729ea1d142dd90370e521c2418a94371f5251aa3a2ccc50e8a32927d4c4610cdd1f2620582dd080e1c8c7ce87490f922adc61e82270a2616ec103944500fa4e9c580439b9eba1c8c0e5890f080e102c1cd841b05ba2ac45788fd327ba219c23d88ab0b66415c28f8ade921f072c38e838d072a31ec8cb85b3121e175c2ec8c8f018e02ec7d4946d09250e6e1cd8c58a7db1d0c7e1439b8396102c9f7801d080e106c3918c231eba3e7443e882507364ef4a4085b702364fb422390370e0e14ba9f6c72303ea2cb21cdcf5d29e64d1c0e5840708160b749f7801d004609dc7c3841b0e46298c1cd842729ea12248a185b3276e16dc7a584dd1fce525435a946b29d632ba1cdd4f303962adc9f685b107361d5a5a0c3db16815436a088aac97b745fc58c430d8e460c34433888517b621d442d86e306230c1ca66430d862221d442988631c2a0c34a66550b81ca1b7c1969038aa130f6c5d3532da65a1d1a976d2ed096d3c663a38f191c292cc64118b30aa0f0dcc07580f5040d4a2e22c866495df2bbc2ce516ba2d61282439d28b10e554163be883f0b95540e39a85150b8641743a8534780524d1a4d3c9a716355406048820aa8db072ca36908c9f53098c7d454ff8a3631eaa22c86711561cdc7d78f1f08365112a7ec6af1cc9480e9018750a9f30e549f75205a05e38528ffcadd082a2d628f7d20523de47fa7f3d4cd1fce1d4aa2bcac3082a2c4aa1ac47d28ad47b62dd84050816106c0da90370e0e16721bbc5bb0e4a219c8f688ab06ed47b62dd8867110a22ac7cb885b0ea62404345841b28690c4630586e306120c448f694cca9e310ec31454ef8b7616fc651431585060c5256ec5bb15b927c62dd85bf13e153ae39a8415206d533e2dd94ce95d7081457580cb044e3e42a06d40d2999539635a8acea99b182c34554b5882a2b3292fd25f27dd4ef60e593bd0b6131ee0e591970b66507446d498f931e31eaa59cf57259951b609b80910411518e528908ca8a7110c9b053f38a264a22577caef0a954eee8ae92c3a5b21a22593cb2725854cee141920aa553072ca6f498d88fa111c9b0898d104e06d4430948f0815499e60d8b15158a48ce39181f4a4371c8c5ed51f5906618aa42cc44710b147462bb857909ba17827e7c4ed09413ea61028207007e0542793c0bd0bc504767ae811c9e4b11ec9544f21819a141a787c3df138538be23d8fce99170d4c3714c37a99230da5efc5bb0a260e1c5ef8837115a24047de81b508364e5a5efc82516612e6623d843b095d2cc6598852c972f3e5c2ce4b918b762cba59bc143075d2cc608d83ac965f10fc2758fa926c12c9e41b882526c12b9ea408abb8082082255cc43f1ec92ade20591f5080d2ad642188729323) (q (ReplayFast.packedGroup 6 0x46d60828255279926964d28b2084ef04143aa82769f8b0e349234c7b8e6632ba570cc7b2749285e7ce8a1684ef07d408285850afe23ec13b926115c2180410591b5071a232438a8fc50a8146d68da810495c349840fa91f312ce2b828f9c10504ee07d42c2857f268e101c20281c31f0e05ec1e591f2a4c307d408288fb0b0a49841c693cc8d1f11ec3475261820a07d413b84070afe04cc2c281c302f610147c388fb07964f32902c0bb017210c213bc8fb04ee07d4082838d236909de20d81f5020a17cc30091f3084e481413b4f5788763d5c92252478e2a1652902c1b5020a07d42f993a511f63e742bf8723240a48fe664811d196148169a381f5020a23ec7ce85850afe2c9450b85950e52316c90291f8a3df53cc8f74a178e460a0c56f811d15c909de9d2841b020a15fc9f7840b040a09dc16e85350e3e2d5c39493370da248fc50b52438a6a14e40ff92b0a47f503435486b519c147ce0fa810511f646d62c293cca3130a0c1408a74a0bb4624592503582764f3272dce451cb61a147324fc580821152642cad905062cb2344c60b0d112b8638e927d28c523eea7381f48b2b23ec61e43a788fa31920fac595074e0e1c1c68aeb020a1d547e283a7071a0e1c1bc871d0b2a07d48cb85b71fce2b846424fe7a8522c8a0fad50d0e462f6c28981f50c161c8c57a873126593f162ca83a7070e0e345f04c57867e10c2575d3d716410e9e1d3875502090e9e2ca83ab1f8a0e9c3918b23184228ec62b8ad3082a144c395860b28d10e9e7e2859507561c8c51d8aeb0a2630943918aef155a1cac93b91031e320e9c93f4fc5820a16541d581cb080e106c2058aeb27de0bd401194f32206222c44488231e163ef42db9197276e4ef4287848922f6081408d945c991f106c6554c398e82199a612cb21134a49da575d267183d28ee61c8c3b0d523f5c881841b111628ec20249518a26144461247458d5248fc8814595820a1d542ca44a38236128a2cac951071a0e1c1bc87230e8a3e746428595187a144c594844718ea2e543058aea990b041438e81cb232e31ee8f985b28b2b1c8c56d8c9916762e7c64d8c85082a182c57586a90e46219c4d588ab0b2a11fa575c7371e3d1d160828745131a0e1c6118c3d0a2631ec5754745871a0e1c1bc8b2515c21d143058c588e8b3e743918c3d0e8a207478f4ae1871a1c7408281cb232e16cc2e8807b191e031ca368ae09f531a9ca0c498d8b9a491a4a8c95113193da6429944292a331644a88c7b1845388e30285d3119531ee9f98c3c95d7110c59089a51ec926365758c2318f630f4609898d18b131ee082875518b2072c20582dd080e106c6118105277a16dc2e784930b66143c7f386a910b231da5efc1c328392e5e5cb8884973b1cd43e4874c95d731640828755173a30f462d86a918621cd45754b9d984604140e5840708160b741a287d90ba209448cb93b7040a143c23d811b22be517c432481d8e6a1cdc5d443118d521cd42e1874d103a22ac90286e310c60c4257ec425084e1f62575c5c3122a1d340da88ab1476102a48ac7350b86145482e874c921f02f42f247d9a9e604140e593ef1f16008c06884890b9e4eda3a2c5130a2a3202186c6a706190dde27f84f901a104762e19034820b04740828c3f06ee041408e87d9122a0ddc082811d0e8a3e84487898fa8262c72487d1790e8b24541bb8105023a254448783b50e861c845668b1d186a105439585bb0e8a40da4a8c1cb0a3e3ea248ac9151f8a0ddc3908105023a25448bc891586ee041408e89150e42243c4a8cb1d296a30a461a94cf206924560e593ef004624542038427084a106c63d850f0816047408283770e423d7458e94b51136263c414852d02360814711823924c24eda48ac11d020a0ddc7ae83b4921f306c5ef8c348fb30e341c383b595fa2c721bbc105023a313a082c3b506ee04141c694a8876b0ddc082838716350dde08283b5121e0ddc1c693d686ef243c1bb83b5020a0e341bc871d0e462ef457884150e6e1f6466485bb206e266c43e83b907b21c2c41789ff0a962e723ecc3b515e210541418377020a0e3438e8723039631ec8cb85b30bae46d408d87d886ef243c082838d06ee0ed49eb490f820a0ed41c38b20876b0ed44a88105071a243c7d08ae1071a0e1c57a8fa1070e0f844dd490f820a25441c6890f2822243c9ce8950921f04141da890f070e25441c6837917b6182c391872b162a144c2218710921f0e1c48a890e876b2bac0828387071a25449218b592762182c1bc872317b62c5c57a851510fe0ed4416947d1f5d266e391899a95d72544082838d273a50422cfc68925b2167a48acfa1292e0e341ca8393274a072c2ec8aeb191e051448a495195aa3da47e983770c1604141bc871d0e462542921c1050e3a31ea8dac541041212ac2494f69820a0e1c5924105820a310c0828acb236a4e747b451c98e32529a8dac105188d463639f937c91934d1c20284071f0e070c46450358a2a226c515883b083651342ce4fc58a36072ca7f8fa9a4be1d0c7d44f698756041458d41f18b8607c2789c43b29611f267b4854a862b1c3c2ce4105820a0c547e28f13231a16ec4d283db0f9240d45c2841b234d463639189a50b7640d444d8c2d083620eca2690749e27041418a8fc5231a0f942dd8f131f424e745398ac50a26) (ReplayFast.packedGroup 6 0x1e43528323011e2d94781912908a63c147ad8757285e0e44099871f0a7a0f242c28119036a2cac5a283e713aa24544e950638b2247142c34b65817a18d47ad8f770a3a04cc29e87570b0a2d9281ac2550c092eee3998bba9cbb52a472e8b919d922e4272ecfd507b616ec5be4b65a00e0b424fac4ed1df127ce5958b651fa900c6a678a210062471a4f8c9f113ea170c4f94b6596b6533c5b24e239cba185431a843b0d4a28ec711811b152e04e40a38fff204540ce0218452990b32145924e5d95de0bb434b86150c6240cc31a82f100f240d472e5059964a2a6c1f189e0a06b0e4400d80210cfa3ddc7828fc0a067025419190830965408e5c48a9b07ba27827ffcfd71fcf440c3b385311f8b2f0c20f8b789cbb185431a8e23008618c4577807905da0bc433e865114762d1c0154e238c2a18c4577807905da19f432886cd1476388c0448e5b1cba1d5a7abc1c50b653b7e0bb91c29d9330f42dd8c469cbb2d1c068917b040a08b411583ca9c470bb403c832306ea02dc7114e5b87622a5a5e3cbc70b862f12720c10b021a1c7a40ec72b1039388e105917b0ead37fe10386010ead37f605e80cd04c537b61c883cc9a1701941298066961f094c5874ce984520812647c20703460822642c72727c22f4a612c3cd20b210ba604c26304052bbe30a8aef0c612f264b388ed07be2472577c6150d42136c18e86ed15dd2e466098c3d165e308a599c3e716652a661f28a9896d740cc6234b65988a30243938bc9183213b4207843f256d2d7e1368ffe96b72c6c58c8b1317222c52595cb2b18b52d4e67491e4968f0144062842f07952d163478fd4965730c460984ed0e6a2caa59cc5230b5d1a3e3478b18965730f42e18f8095df0c84318831d01120d045af8f3a95c32bd420f8b02952f154c54b4a3b8c2a0bcc34e8a3b03964ecc204834d046a444a51dca6314752a5e5ad8b2494c70bcc8c74a3b8c2a285e179895d8d3a1a8426d84908aa7154c54b490b882a3b2247dc60511933d3c25945358e7e199a0facdff1a1611c46fe418587ae2a9208ec1f5030a047438e838d0a6a14f409d8b388b2b15e489285728a6b07d40828585023a0e340c288fb242604141c68a16823b04143aa811c8623182c963411d830a23ec0fa8723023a0c4429a8543220610ec4458853259a269443345358276325c29a813b07ce2bbc4db453582764ee2188c11d030a23ec0fa87230622309430585950a6a150a2cac60b0276165459191031116214c966843b0a761c5464788c88b2b146429d853588764f22188c8fb164204740c288fb03ea440c4458853259a10ec2a1813b14c504760c281f5020a15fc2c2890b023a325c5708310823b04140fa890b15c214d42c2857f030a23ec3918595023a440c4448f0b1116214c57092cd08761cac2a087151192106c655875116a6170c5a3490b83ea04142c2857f030a242c51d8c96921707d4082857f030a23ec59091f316323f9c347c5c3162d14d60fa81050b0a15fc0c288fb028a14d44ae8ae10d1e242c64b831112171c8c881888b1112214c4318f0b023a182ca648b2b23de4b1c4854b2ba58e2caa59cc8fb15cb484c531411d934a04724aec1f5020a16140c2895d192e25740c281f5020a16142bf8a3ba3e60c461f38a3b13be274c18889b692bb06140fa81050afe1a3c8f98535028a23ec88188891e162b944ae8b6b16a22d148f785c3287e2d92572c185020a07d447d868f0a6a490c20393ef08362d5c59c4a178b0a298a347c10503ea16140c292130b2b07d40828585030a23ec531427785ba1a3a0c2c1050eaa0612100c1cb0b6504765a8811d1689061613b88fb03ea04147ce9035071a53cc9a381851c4214644c6874325a6051492f931d20c6187c0e181fb03fe1b449318405084a080424b859515e22db46718cdf050653f22cac7231cb646d4642828315ca460c579420186ee388a0c2d035071a23ec7ce81f50e460614570923f03ea40d41c6818515c223ec7ce82770e4646d450b82011eae150a100c8fb030a40d41c681f515c21c8c7ce91b5142e4d1c13b8105027605141008ded036a070c7e285950a761d0421d924510a23c2c42d94c918a9384638a853a9bdb0e342038207084e478c04d890f0c090806082838d268e077c1f886030bf608040fd92eb080e102c7088ded1cc639746c784251f0e01bc10b9235009212fc06c95071c823fc49a78e4a95c3041428d81cb15c106160fa9035071a47cca798277020a061409d82550a7a150c102820b12ce112c25681c30116503c30285e5085a1384067949506e619e46d38065145f0a6c1694185a06a0e349a38277248e28bc102820b0386434c0bd818513c128be923810503ea40d41c691f3268e53cc13b81451dbe070c0ff817b12ce503c51783770c0a408c2594edf871a4d1ca798105080e4fbc2058f8b040e109c21280231f0e48c40bd837728fe181426e90d31dbd491e08281f5206a0e349a394f304ee095c128817b248e14f42a18715089623241e88967200e1094a078377054e119c76f5247820a094412b838d29e605140fd840727de102c21280231f0e0ddc1e8947f200e4cdc76f51f3820a072c9d2840727de102c7c58bdf0b9e008c91851b596de2d548c18b2ca06b07d447d8277206a3e849e65035a36a40d491093cd027606b281ad0350409))) (q (q (ReplayFast.packedGroup 6 0x2db672d8279190a00aa0b9c0bb017210ba018c62d07f60c1484c8041214601d40ef8b6d1de2022c832846716d60f2c5a38e5b079a1c5491f8eeb04f200ac0b48107021e05cc2d982630bb600c2775c2ff0196033c2f18eeb0b5a533a8f3d05916662d12832c0750e862d1c72d83cc9de301042294edd8e4a479a5b6c587236a1642388cb1105c22db21fdc04100ea0fec38880eb01360db4063833d067e41947e58dec9ab73b746ad8ef09bdb01d431894310e2637b454b50658dee1c42642c74312f91c461fd90990e221bf464284ab25ba18c2642c71107f642643aa86fd190a3d367a68630990b01048b88a9725ee2d1c04d8449190a18c2831c6a10d8e0bea7e5c6310e36185c1d78fb1826200aa348c69109c208bc0e485e0990b426402090a300ea1c6438d86170c2a43940158a83190a3a968318da6990b1a4427081c919091c461fd8041087601d4316871123c212ac93880b7184a2a5c72d92d30eaa2dac752910315a93a96448880b159e2b0c77e8ac68e230fec38891292306408c55983e1136d2b761c4838b00551c4656e923f0c5a0fec7d891a90eaa1ba45b5807500822a5c5a38e5b2132428c752871108ce161c77585bf158d1c4603a8041168e396c21d91410e862b2438f85bb0a4200ac13c82a50e2241942bd91bf1f96177a832c0750ad205dc45d47118a1e155c38891bf1e1b1cac881841b1e193a9654b85b71ffe161c93b8fd51cca3a941608a749fff1d0c38f8567237e0f4411a90649cb70e3c72d4b4780a6031c5a34fb18c5a0fec02090a300ea49c405b80b9017a177c3aa8a9708a64ac47d891c51ffe297c0148fcd155a2b547d28b32a38b49c405c80410a7214cc2c79481238a16b47e64fb1a85e3ec2958c5e10bc6431c0e48fb19f624b4a84cc04121314a661278233036149dea728ad08e232bc45768ac115622b6c306873306fa1c9c3884adda47e18b41fd804121463e1c18082ff04ea02ec06580cf0136177c25691a90eaa0eac54b8b6b24ee1c543a185e30b0e16b456e8eeaa47f1ba48d04aef95de1a7275dcef71d761d2c77a4e5b872200aa63fc6db0df92bde20f8a8095070d2c155469189c2431c06586da83ff07f40ff81b287f70254020807515ee2a0c23d91e10e06125c06484d90a3630942d78755036a07fc0e4853d0056185c31886f7063a0b7493183fb0b1e1d0c72d43fb9f422dac1fd8c55186231642df94a487f7440c1fd888b0b7e218c615869118592a0e3aa8a82984b051c91f4a83a46a2a0c63f8361008201d46129299028e4c4c52f861727c5309629c858f1cb61d0c37b86310e36309294cc53d0e324f8a7ffc51b0b6607fc8ec4c7f95ee02547ff8089063a31fc88ac8e1222a1bf263fcaf7063a31fc91a8a830082022403a862d2532032c174826314be00ac29c858f260e4b4c72d5299863a49d418182750756416454b8b6b16664b4c93b84670b1e1c5429e81ff0b66176c5ac8b1f168a3b5c31d8e7ca4ff2f4c20f8b88a4ef0f4493383cca48f13ac2f752438b7e329288ad11506052a0e541831d06c248d409d86f70c621c6c3898c258c2e0aac61252138056490c90984e2984b309472d52438056034412781c10409484e2ed81c90b652a0e57b8041012a3ffc21d807500fa0b7463f9243019e0c0c47084530eaa04ec7d086f5247e119c27185b70bb6146c2d981b516d60fec5928c1317a613ac393840f256d0fee8818fd5111622248f992130fca3c2c9f583e507f64e1c5415213a3e60df4909524395ee31fc0448041214601d491a813b248614f42c29235027601d4851804101122bdc63f92430a7a3e8493a92470b5a022472d9261040a06a48e2816d1f99499e1a28231085d49860ce92c50795491e2ed90b50bc5490e09d8f050a660ba4068824f036548fe95683af071200aa91ac041012a114a909cbcf0d6a2f321fdc40f07f547ce9e78b2097fb2ffc35a8bfca3df533c5b5cb6b163533a627592b695ef01047ff861523421a7495d875523c249d41788ce9019203347ad8af723164ab48f78dfd0b1e4c1c9698a96a3df4ab454b8169079547160fe810f035133a68f080890082428c03a92f519d247148b29312a38b031402891e125ea146c09d8fa10bc616bc9a081a899d3146c0688af7038a14e467485aea16b071412782049fff37fca5c8fc5868e0c0c37488e09bff18546ff4e5d8e8614841c8871e9c4714542e18fb89bff1ba431849d58c2a27543184b919722311a6a6c20b0412093c7e649d58dd2275268bc1710bbe15ea642d38d0bc2176c119934c965716ec59349d595de1a5c17682dd0d4a28ec30a8e230c6a18c421d86730db2033426a84e1231627cc4ea85ad0b62143c38a871d0a3606d42298b37011e0c8c16583cd190a440c7eb888b26ae3f124f9c095096527565778a3b05da388c30a86310ce61b64066918b09be138426a80c90c6a0acc34b82f100f21a9418289d5063244ac16589f3089e3c147ad875702664b7c300853c93e710ec0ef8f771f9a37fc8e289f3206a08240bd811b07963ffc59549f393e62cac72e8fff25462d6a4f9cfcd079644a40bd8183165627cc7ea802f299e353485a8d16a38b15ec8898179206a460c72e8b5aa36b05c41e5518382720ec2889d2b50e862d9638e83cc93ab2bbc1768e230c2a18c433986d909be1384064863505e2) (ReplayFast.packedGroup 6 0x4646361869c9ca32694a2b841529d937b62278ded00f6394484692b10396102a728c07b05f242347828a5f1ba614e4728497d8e7e25f28b3c5b3206301dc0154e8398b2308c62a8bd3270e1c9420890309c8b3c6c29a4b459c8a18540188e8322ce433476888e11689459e226847b00f6123456e83af0236308c623919118793a0e74184529c8b0e1c9ce80311c8a459a9cec07700f2102a8b3c387166e18540158fcb05f2459a9c6c1370089421e27590869d9b3b347564b0d961a0bea9bec61526af18d402193e89fcf4bdc37e4e8380860ec2725c235080d39160e381310411367e38c87130c2e4c7c2be806b1fcd363e6c78e831b3e0c3c7254d978b6e4dac2f682390405363e6c783070626365a6c7cd8f061639129a7ce5b25a14d3658a936116313b468d086eb09650db605a80c106d93b36766874b1da14d1e03d94310392081a29ac6690a6a3d4259cc1c916714d0619d82fea5a3147c968533d86760d0434e53378c2a4f8a997c33b05f5342e01e8d0a9e4302e4790532d845605ea98ec22b021e05e2989c22d1f990e9e65283a719614c468d0861520c64c1e00e93e8a563185434e86a10d8a1242879c40f21e50b961a2830283ff1a141724031806207fc95892eb828e150496fc71d07594b661e883cd257708c40bd52b183fe00c431a8719247f150409d8b329d931cac91f4aef8c2a2bba0ffc1ff1eba07fc3aa8031294201d49588095011e28ec31b8a97071a18d495a87130c2e49d41e880511d914ad637b831c97771d447d78bbaa5631d545ad810483ff1d540ff490f8172243a94ccfd5165e1a9434e51b78e4e501263dc73518f507fe0189315006207fc5adc6150c6907fe54b8b5b0062528431a87190e36185c1808b3324ee07fc8db527782e24fb48df926786920aaa599d05913772ccc4dd83e914ed07fe5b590a303fd46de5b585870bb6533c5978e9115aa46dc62c41ff8b0e07fc82c8b33165e16fc58b41ff83fe16bc94c923591b616ca8e2c34d0db546de1708bd29fcf1c4c38c91b71fcd3a865ce8ad4914b35547488ea1114a39f28b3c6e90d393bae37a84ae96fb2df42dd8b7e96b71d54018931516b6185430b808f012a01d477550278196033c2ef90269fff3d6c0158507018e31fa7f3cf5b267a00aa778cf3521ca1bf2775ca97168e3b2601587031d4b148c0e48a9f0b5a16bc24981c91eb537fe2ec8ce9838a16ba5adc0310c692cbe8818fd5111247cc78593eb07ca4e1c54a470396d62d6c5c88b6d07ca2a3c5448703165d00c68e680308a671c5c988908c806337fc22480310eaa010403a8533020a49c430a80b7017202f48468ce9092237b2674c1cb0a3616bc55b92d30bc514ce6ff80311476539c29994cb04c914ce2998031147602246ff84490eaa010403a86310e321c6c389861719d2141c752831d081610141b081c3224e10c415583d09d4b0c641758c7e99d303247ad862d94be04cc7284533806237fc3aa8041214601d431686f7063a49d4177853314be0144989813b035d14ce0208ce900ea14e429982010e3e1ca4728802b00a22dac54b92d30796106c91f89669ca3071c08c8205033a537a6ffc0310eaa48d408291e11bdb37fc8d04ce9871a2a5a11bc1c3084e093c0b682368e072a442dd8a8e8063473401846918e82396c38f43fb95ba1c7a018c75500620fec1829099008201d43818690973b2e7461147038c623f2c30a80b7018e032436d94848d2300c41fd830521321a44224927101d61bf48b892f68d2300c41fd830500821a44075809b06da031c19e833f1bd91a4602083fb060a00c48f0917121321bf497b809b152e2d1c87290a300ea18c4a1887190d223a92018c6f70eaa0fec18280310e064784316843b075644a41d89183071210ac811811b0b222d147f38e508e07010403a8449184a02dc93840318eaa18b41fd8305006247842559271017a1c0c97a8a970a360c1493880bd017202dc020843b00ea01f472d92d30e3e178c39485af036a1ba434e82dd16d63b247ce8b2518261c9c6744ec98e8e222c44887e510163b2420a83e522ce2a02764cb1b162e2c4c77e8b1e806300c454b4af795ee29ea5cecb8917a64a1c62c4b458602418c8d040318c5a0fec1828041214601d4018844924e202dc05d80b9017a05cc72d92b125a645f45ce90cd238a297c0148fcd1f4a416459991f316892e765b5917d24ea0bfc1e591a102ae1a9445d8ec9187a30c428a8b9c9177533c7ea40318c5a0fec1828041087601d401880531cb622ec1e283490e3e2f8c217850f044e081408d8eeb1f3a3d946114eeba2064cbc5b648bb87f60c14018862d08762dac45d8e9b1f3a308c7b2851118613a6e881888b10462db429585111d132c5c66cc3e515192db666c8b14917701d402080531cb6114c21d8743190a3ffc8df871f005645040bb81710ad2143c15288bb20b21a948818fd51116208c5b64e519d3639441838e8896db16ec2958c16806318b41fd83050082428c03a803108363bac5b68fb516d62d1c72d8ef104f200ac8f387150e520f1c2d6923f20b204ac0d7523f8e8e222478594cf0ea1479e1e8906582261c7a778d18b24ce3f8c113822d234206c42d886a523cd2db61828ef11fc62d1c5b64ef1a3421a84872918b24ce08d42bd4eeb808201d42c385910e8605c41e88b471cb5)) (q (ReplayFast.packedGroup 6 0x3cd42f08d9e806f00c40dd8d0b0cee52f47e287190e3600dc0b3c1671ba6459a0b3c12b1672072408c85b302d6059c24485e2806f3f1430981bb173a00c433b92611a1600dc01280bf0182030ca60842f0db617846cf8587017e030c2f08eba806f3f1438d8719037610ec5ce80310cee52f49308301056650c40958fff023205a40b581670856161c2ed8b7d04724e54750820317c246c45ed917f095a533c8e38a21169e22ec7318e910d0a00da45dc8bb23613ffe389871b021e3ffc0da917f1d411c461d28710a2ff2f848d88b2b17b544567b98f4f0af941660b483d09fff0f441e7829f17c53f160188ec98cee18c2728c17128ea1c748df4b7d96fa3a82707c3630d961bf25becbe123622df42f6884710464d349b0917e96fb16ec5be83db163137f638a87170231342e22694be973b00c4909810494074234015812b038e148470741bb806219dca5e81bb06ce371c8e686370c620c8c03c8615008202243aa84531ffe008405b8fc5222906ee3aa81ba8c5b184c63f41bb806219dc0dd9175297a4984082868d0c5a361c82c462d806219dc0dd9261297a45d431694a10c2610ec082868d0e0600ac52f81332902043c08a8a031b4e163c6fe8173237d280e7d08a0304722e7463fc7410546529a5cecb9d2362533c63f89a50bda211c40c945709d6128423e8e51159131fe390928c9407082c0d4809b81ce026a346cb47140518b601886770376498408292db168e52f48ba862d0e063c1401581330a8231fc21d8fa108ce31fc0828ec91a16082c11c91ff1f3a1a328ffd483134e47fc2f69457108e21242758819111a12847df8e51159d31fe63f836b1bf94b6e0dd80310cee369c9308497140645d4a5e86310e3204ec29e8fa108ce1c0c7648d0b05b63d0c1054ec986d60d8c76452618062484e33b9170837747340dd468d8d1a2b520ddc0310cee06ec8bb51b1a9522c6a8bbc4530c6d369e57293cc8c5b124c24b8ea51eb506ee3aa80310cee52f4a5f803d05b60b5c19e82b106d618c430a871b0086010400b8019020a06ec31686fb08ce1c6c0828da70b2218b42c34c7f9a16082c63f80bb1bf945d622794bea11318c4836c71b0e260f3a81fc6171e1f0a6c13c4ec98df61bc49094dfd81365204105822304c5356e80382d6973b2e746234d0b8136478c7f34c8f82da10ba63dc72b18f5197e32f871e9793144c29748e1834a0b62335c235085d18b60b891bf225a06a20ddc1bb1bfa082a0ddc0d120da08220d5c7410cd502de846862c806300c40dd80b71eba3c3a05bc1bb006206ac05b88e108922f22470c449096e13f425a8a3b04ca45dc3f3936b0e36081c647903f080d02de8e681ab006202dc54b8b33168e04ec3aa88e10412082c2a0824f13ab146c28e8fcc91c306ec0d58703006245d4a5e844f016e00ac09982090416072408788e1019e0d848448491063e1bf44ea90b691c32f8c15583ca8e0749f409d9496816f06ac0dd80310eaa2a5c599838d02763e849ce82090396071c2ed8a49166604ec7d084670416113c6859175297a00ac05b8053152e01441e5841b16d63b248438d5a8c5b3c14316802a8357473401881bb064606ac8d8803103761c0c1b0832111c20c0a8d8c03122ea06ea381d337064506ae3818b33152e06ec0188755147606ac9fd84b283570e340d584d926d6081c205824f24ea37b42f14703837600c419181bb00623c3c0dd875514761bdc8d8926104021c0a958c6fb09654a661118fcc98ff37f48448c7ea4c3264c0d552438086054291fc3911f99421e514924319794166752802a9f33325435a8c989e1f0c848ba863111c218545a24ed18c2e4c1a05bc0b70192141a741c02b038e535a707c16b023137b61c693ec97930c84191863506c2185c30a8302968b0c841918361060527564ea91a0837706ec5a281471f6e2f249584b45837600c45a28449247e112438c9176968b1d540dd8b4520b23e845b58b9d9f3a2c946098c310e4e2e462758ae2968b2d143aa8b6a968b26ec7d08573220613ac449884d0bd616fc74441bba39a2e440dd875515aa2d14082912917392d160dd87551722259c30a8b450c692e460dd91290376460c597cb2f14f626c61f089b0965f0fa478741bb8eaa06ea2b9d2db162506ee54b803116d615cc82c8c23165e06ec0828ded187a2e442db85bf259630c26f6c5bb17233a0c56a41bb9da211ec2468c3d0a2616ec5a7941f03752cbe2b98f9d236e2cbc0828c591106218462a8ad517a61ad43068e0e965f15cc5b580311f3a46dc5c88c13276237b4843847b262115ce5b58a97006215cc7cc8b3324c2365c59785b70b7e4b2c744526196d616ec5974f9996da2dac768847b091a3e646cbd3d1163115ce5b587030ae62ccc9308b6d165e3a6c2df8d96a4c32a5c96585b7165d15ce54b803116d61c0c6f692610ae5365e21f8c048ae7185431a937d262210ec7a98e9b22061d0c28f88930ae621346cb5261952e00c43818ded0b0e164496585d70b6e18545a3937d26224dac101929904a649d49304ded839637b2818c20b040e04c48184fa58b9a47ea768ced122e137b60828615040e082431a81050086114c6f68fa5016e0314131468d98b22c9462a8bd3182630f417087270d6a11f434652a582764a929d8cc23087e304a958c14724fa2924612c44f1849) (ReplayFast.packedGroup 6 0x2fc03c80771a6610c42044a7986ea0c7a2cec5150b3926766c08a78933333ec4cc8cf9060e33f24ccc30b061e34a24c5c07500f20c6a4c2c0c1017e10a24b6c99d131626644c294c512d9447e05a911e9a670e349ce47af80f601e435042898a72115a00ac0150f5e0a22693c07900ee47523fdc8950ff64bc267dccfb1a4e0c4c69954f18a1e1c2ca788540aadb0a8c1b3867505a54d262249349235155ae3978a3994724b3218cc319067e102c11680d0a55f12dc259843b08f64abaab4d56705de53daab3c02b03a6535aab2c4890b9e16b2ab1c61505e60e548b990cd0816136c0e98490aac301e403d90ccaabf0bcc9b48099864203ac04c555d8832219aaadc66f1ea21a6aaacc2cd035121c61a6869c8ee71dcc4384cd999b230c2aabc5a91e89555684d8666aaa71da402c5551811a0c8aaa7c4ad1c35553615882d0aa9709942d64a4f949e048c50c554986c60a7c16c554781d6082a7eec0e51fb90f563a083d48b3f11f42cf55458e6e107c20988e2aa87186434e554186ca0c8aa9fc089064554f61a79206aa7713b48f255398ab23d422d2c5a5093154de720802aaa6b0f341e8823123ce4b4c0bd553386f20eaaa98c51b0a7a4dfe2d9937f0b5954be8e993709d8b1a0423e84971d8954b6177840aaa57007422a5529889214ea0b5c16b0055549e24693b6a33b10fc8ce552589c213648a54e4b845e392a83fd4b9058641fa92ec51b071a074c92e55238a3254863a181710af1547e2dd8d149efb1cbc2dc8f7c8f931cd43e48750813716142a140398072026a8ccc5192331547651c92ceaa3738842bf9519808614ea7c9cf790a223e4aa8bc41f06fe0fda704c5151c1154560b881aeaa271aa434554ed89c253b2a88c36b0556464630c9190a7231bb49c8550f895200fc8f1550d8d5e1ccc7c044fd89fa12baa83c6c3229553fe03c834718112d9638a8b64a9fb0d1c1814dbf85460b4a6dbc72510cd29e66b78dbf03c636da53acaa914f20a0c53a54f584fa09fc5b154f3932e23fc1418918a97300cca5c54ed869a1b5a688c18903263442a75c2bd204d5396014814aa9bf39040a554d5a4c60beaa65c22d080244daa60c651055541fe83f8354a9730b0c02c54b18172033428454a982260602a42c01b08a933fe1bf83f8831f063c11c819119fd3f761968fdd238d520613583070f7d1ef66b48d630f7a359a834c21120d151f6108818920d341a40ae547b80e20c9c1838fdea8e70c9c1ae4e71877639c2a36c0f300d151ae1378343055151a619e8374a65b043c9964f6f80763dbaa31c0ef04c505f60bf817d01724412a2fc4d708d551660068013201d515e4e9823f146d51369b38634a88b133426085ea9f4f184c7d35443a1a60b42a1ec10702f950de1a582aea86b2ddc1ed8b12a83f05c40d8541d8b7217b2a0cce5b27d9505e56e802b025a0eb2a0ac511282d504e3918db50e0a2f42a08c1471f6d503e39686b50e99501638e87170aed4fee2768441253f1b8494f8624a7d7110c9f4ca390c5545568aa863ca7c7186433353e185ba43ca9eec4bf044216629edc85f115d4f5e2769498901b20343a353d39e060b4a9e8c41310cd4f3e07284bf1fbd481e43092069f373e6c2ce501785ee0bac08240f7844601dc07b9016a79b19542ef477181e6013c11a8770837b01e41a180d08203040410781bca78b043c9ad50eb843e43aa9dfc6150d394ef641188069e1b18648b9494992ce24147868949277a16fc4a053bd8e862392786c05300a224141ed891d1e1a0f2a146c28d0c7d4ece23d869aa76306dc83a539586fa103c1fc537d8a2215229a6c63b1fa939c61dc8e70a68f11bc7654def80aa014c0288dfb1bde18ec6f84a678b76299a99bc5b7114d4c463528fd6a5b71c6c38983d0a4d70df43b0526186f21d82903d4cd05ba0c72900c8231ef147fe8b982f3298d47863999206a38f0cb49e2508587764212707c6751c1d45fe04a84b4a2cf51ec9df4a0f8e4e283a059c21501651f4e02487d2a293084c8a447ff80921ffa88ac3b72705409631d9259204a0a52813c7b70eda016400282909fff01bc67b4fc58bd648043a84ea186ce0b6a748c72310cd367e39787468ecf1d9c4224d5b87160eb2604c0f720a12e762c2853c96fb16ec7d74a218082010c10141bb8196033436b40378d3a3c6c3374031806219dc7a68031037600dc346c095295500de3aa80310376342c33b94bd173a00dc224862f0e32150409988bb0d1a00aa45dc07500f612d201bcb9d0d1a00da0b3c07700f616ca01bc037297e00c201bc0370b2200c40dd8d0b0cee52f40b38fc50e32184c51088bb1672072493485b323c212245be85e304524d1a5bec175265122ee389871902ce16445be85db11763bd25f0cbe3079d288651080bb06c6401c16d4b7da04e28845a7c17524d528861588d5b06d60b4a45dc9f1210e0f9c34741fd87ce2c7a0b5ce5b1909059e015924300ee01d405a80bf181100de0dd80310cee00dc22494d4806f2e7434680310376342c33b94bd006e18bc38c871b02ce05aa0e0c07700f602fc863929082d700c433b80370c5e1c6c38c8b9d297a49840dd8d0b14a601d4015812b038204640b4816b0bb6161c8d894cf1de9070609580310cee18bc5298d0b0382043c0fe88bb0b0e06b245dc7130e32528488a84af09f6)))) (q (q (ReplayFast.packedGroup 6 0xb1c6b888a9094e35ac28295fd11de19d44ac480f9aee568c02380d3107a11c46b9923901f235844078d69042a35c403992532bfa0ca4ad88d6a907b35dc41e85e704b2358410a85cb0b2609646b08215008e034c05e846f08e235b46b980f91e56140c6b48d7100e6494c24095fd065a18e46b590e91af5203e40795a3017a11bc2388d6d1ae635e407c84a70a0a1bac6b484930dba35ec340874b065a35ac36083c30c7635923fbc2c51ac5120611c8057036602f42408d6f0ac2118a240c23900ae03ec2728d69058e06cc02380730306034c67284c3087211bcafd87690eda1fe480287f70f52117c2a295fd1ad622a49108d5f2b52083c6bb824b048a16e40f292b7090122a61d983c3115235946e58294abfb084c195884eabf735a40c180d32bd157e634b92f6abef01c41989028abeb1a043de55a3ab4635d2af9c4bd097613046b78d711af656d4a2f55a3897205c4ad18d73097a57be2318d6eab4712e40b8816d08c635bc26495a31aed22a61e18d6502e205b40288183033a067caf88d6119e635dc45484c9098a57ba454cd77042a0afc06d84d521420ecc45495f31ae14286194832f1ad242846b348a980e6085406d804b24a61dfc3b48feb115157ce26a834d076601ec06880f91ad20ca4aa986391af21bac36c55f189aa568aaf7cd6f1ea235c2af6c2c71ad257ae9b38d78abd352e46b15463834e17d41149462a91b013425d807301c611b49858d6d1aea35dc8958d6929825794814884f208e1e943e5948d2bb613c41ae95e78582358aaf2c20d0422083c6ae8d5f033e1574087817aabc735d40cf907aab630f0c6b2548d897601cc6b1948d2b6235baa46d21f0c721954a4655b19ac612ec03987cb2b62578697e95df88da35b2ad8d4c105660b34ad88d651af64454999835d1ad618e436e90fea61701cc6bc846d1ada44ac6b494c12b9a358407184bd009a08542f4877f109e3fac3d2930b2bb602f49b154c1864a0c9c194832d1ace35946bd826f059a5302985d5cd1ac217a410a807308da35b46bc912b1ad200f407184bd0f4a1f2caed806705660b34ad88d631aca35ec134911506524c2c1ae8d6b0c721b7487455dd865212f402680e5017a138426d8d771ae201ccae68d61042a17a442787a508da35b49b195db8306092aaecd5ab1ab9575eae69238abab06046ae55d3803a09cc1388d750aaa118c05e8064ab7b1324ade8d76aba357346b955cf859a3cb2400d2d71ad220040d38d74a5af0b3c796d36f1ae9200607793631ada3cb46b182b51aca0b3403442b5856a566c31d88011fd64c027f6d30f1ad13cb62a28fed1e5a35727f6c54725ae35d46bb81a7261e134c6b495cf1ae53cb60778225033605ec00d8f2d200635ccad882cf1ad13d0e2a28f4325ae35741128feca5af15142a38d751aee069c86a85f51e8a473c2c44fed81de066c0bd932d02fe4b5c00d8d5f07660d041a6834706963cb48018d691ad6359c6b28d73056603941368fec9e87151406684e11aee151c6ba8d5d034e05ec00d8f42a92703bc02790bf01a235741149492ab9f35e4ad8936eab9b11c42368cf31aea43546b655b1ab62572e2388cf286b30c1c15a8358a61b4c34032548b8592522c03245a585e6099426c85a4ab930624804533580e24cd2ad3c20d042a08446bb95a71ab9571e0c990270f521ee41228d5d03be554c1db8d6b2b8e01c40378d671abe043c92655c7909e403c3b4800526d9571603880731ace35c42679230aaa70a5480590050002554aae1c2b51ac557063e791c6ab7f129c4bb55bd898612f46b88d7300f61dc2addc4a71ad956e62d48f729f130ca4025900f0efe40e4133826d10da0c146b386c1243a3e2434083fd27dd56de11082191aee16a46af55b58c9e35e2842d0851ab94f1611c8211041e35746af820b278956ce1618d62ab630cb436f82b301ca0b346b28d630c764c0482387cf06b956b611895ad02fe56be2ae8d74ab5b56a467995ab833e35d2ad4c23108e235d46b995a78aba569626995a38be2178aad0c2b71ac5567e3a58d6aab3b15846ba559b8c7610d4265845eab3315b4855c74b1aed1936855857c8c8f193432355978112082a6a7c53d1eaa05526a1cd4f1a8611c47634d4f88da11bc6a75595939e2c4c1f38c12a4cb10441bf9264ab2756142088b028abf2e0420f8bca8aab157c2aa871eab232acc20f8abc9bd334840c58de8ab1f1824321504381b6410aac6cc23148a0494592558b8ae21c7aac4ce5b237d561e0bb87430aed561620a840f1579560e0c38162a41f483c0d640ff81fe1f4aac0c1710b0d55fe266884e82a700fc0a9557d8086054aabdc03d00c955e693a8320aaef1334451557583a24e5a9f1c6c327c555ce205822d080955c638d869526ed36562f081c101a1341e08a81d4922b29dca518a92832306dc48a418f8322063c6834d4588e211b46a24d7d8a324fc24afc14724f9237e46f88f6925f04e493e492989de17ba46fc8df12be251449b892f1251243623e890c925f0b8403d807500f201dc03f8d951afa11f40db892eaadf112445d54c581ca520297cc8c707ce242200fcd87003e01d40128019004e05348188150a58711f4961859a8383030c0e049ab8e4626aa8eac07b00f24be26c0c7170e36199216cc2a305b133f603f84a499f7442c34f4cf98182) (q (ReplayFast.packedGroup 6 0x580ca394d1f9a3e20046b94d1fa25635b468f86551baf11b46b74d1f85920cf485782aa99ef03d485f4ce588e235ba47ccd79059635a241fc0e51ac2038c0c4804f11f218e431d8d7b1af252346b88ce501e235a4194883f271d339626d807b069a3d2c0688d77045a151c6af806f216633dc6b38329272235a247cc269052620fe67287b68f3b23e40fb8d6b01ca35840c482110f3a359468f87b71ec2058c0ae85450a8e20fc9174d1f84d24bfc9c782931af60c9419484d521d235a23cec0e51ac2062440f8771869203cc0728d610422447c7e880650ee235b400e8d77086a0aac2a386390f3923e60fb8d6b01ca35840c4821105660adc160911f1af235946b4912b069203c4a4580651ada56f41d9801d086a0aac31c82451ae61dc46bb85470f3b3d8c0b141f791f235cc0fb82c11af235a4122d12b2bbd07de02680e51ac208440c484bd01c60a3c6b283b919ca347c3c790130fe61f843d395f707de0fac12582451ace0e842f4826f03ee01bc3be832b067235a46bd82c92c062a0a0fbc1f70f3a3c2c3f18dd708460ce468a4d1f81ca3584108804d02c605742a38009245e35dc3be8077045e0cac19c8d691af603c485e4ce581ca3584071818904223d843d4816302ba09142a380fd245e077c6bb935b1ae252346bc428f877209a415b8335051e29de3db90471ec240a44c2c00902b923e61dc80e51ac2062410886b31aca09a415b8335051e44c43db8d5f1ec2058c2a28547107f35dc11795a48d671acc6b6881f1fa11ace07983b901ca358420d821102ae10ec3598fb720da35e416688011ad20cac31a8d69058229dc477804d122a2a4c141831b1fde49d426586511af52006166833d21051acea458d690582207c53d45f98772357224ec5f90bc5066e3a58d7a81cb35e40cd8d6f093a03946b5419b833635941f9c2cd2441066e0cd93751af5066e796819b1ad60b3c6b483b70d6635741f98d748d67358c79682b3033635ac88a90470f9e0b3c6b491c71ae61344acc846281cb573c6b28d7501ca4dba24ec8011af61acc6b28f2d059e35a424e84d52bba35ca359c0ef0d66207c03246b38d66207e1668d788d6700741a482ab1af219543288d6f100235ea2ded0fb02c5066e0cd849c89ef3d4c6b843f3843a0cac1f98cf301ba1ee40c582c71aca406c3f9876308460d541ae83f1060a1b7478d8d6700e21d6425c86b31af60d2c33086d887e70d3c07781a728c6401c0348d7700320fcc066874b0bbe35ec327866105a50fce02a834f0e9635ec26f90e526ea034415082d286af4e3c6b140e59ac60acc88a90470f9e1edc7b087b3205a0b3c6b483b7066a09a44008d7b01ca359c03c834706ae03341118225292658046af4357868e01e4077804f29fe35ccaee80d081cb20046b18ce5060e41c41ab835507e603946bf449d81de358c134828b009e089c9628d67065e3cb415982cf1ad20c6c8658307051e1ecc3db902d1ec241c41f8849d1ade20046bd834d2b7a03447a180770032261447c8d5f200e05c4b00449d809e03bc9628d671ac63cb41678d69065e09a4159828b21960a3c3d9902d244e1a043db883f26ea35ec3428d711ea63d447b986732c2a127486a803d23b2115a24ecf511ee6147c2c985451ea618e4ace8d1f1aba040c6af95b91aee15d410f81a70b22179c2e5419b8336359416686552449066e26b84d109ba12e49ba8d7b03364b5c6b4419b866e358c134828b009635c40398d771ae60aec07286df033635b492090cb051e1ecc3dd90471022207c814849d0b7a13da0cdcd6304d20a2c07793630336432c6ae828f1fd64bba865c3b301de35941dd8d5d2196066c882561f819e032c3a58d771152178ab0ec3431ace01c419e8d69069635ec0248325019e032c07284c10dbe1e043bc87f50f261b04342874b1ae235dc2f285930b52357c917931987ea06fa7b5cd7b0e96584a007c21d00920ef400590292082411c007829680170024005931886b31b7c072832506920d146b28d672b86358c8108f6b06b1586e0389619a666358ab0bc325067a0cfc6b28d6b04da0ef4081c2970f1a040ab0acd7b099613346b796139aee58462ac8d74ac1f1b7436f850b1ae5583610882132c1735741e18d6aac1357946ba506582224192135c26b065e0ae41485473abaa51cc6b755d581e233cc07c951188e235caa39c0bd0bbd4bde193830720fd43762678d730afb35e416695ca877f15142a395d482c30d24014811502c21c7c642873f0561058607e802902ae08b403b85450692014c389865905560ac415983b3077e359c2be81610f1e1d8c872942f1e9643fc97b80d30dba5444a398d688afb35740c4818b1aea3584679946301de43742be43bf845a0efc1a4826f08020c0c34a92d1190a3f32b03c7872c0a0ecc1e18d5d0316058ab02cf032c0719446bc560182063572affc2350d2e57f62d985e4ab931ee46b255b18d020c0a83cc545066e56c483c8d62ab631edc7b083bb02c556a60078290a443195491285dea1d318e436c86ed1af1411602780f101a1372e1d983c32b9235724acc4711ae622a62f88d748903060c0698d771aea06746b0821508e212046b985e701f235a46b1824b208a52e241ec3f1101f077c0ea4481901e35d40ce8d61200a568c02380d308de11c422e8d6d1ae635e407c8d690902) (ReplayFast.packedGroup 6 0x8c1198d65037a359c149c071060e40e2119c6f91ad21bac6bd832d1ac603cc0728d6104d20384027802325fe1edc82387a90f9e3fb41ae8d672c1e48c42f38d6b0426092a106c4dd041908a67f592e883ef03946b08d5d042241e2011c0231aee07dc6b780cd041b43b46ba4023907e33cc1148d7301be07dc6b780231aca083406684bf0526060c6b185df0c7208cc9998770852708a46b9883f19e603946b085e9097e037c0118d65009608341498d5d046208ac6b58d5f066a01bc83e4293845235cc25f883f19e603946b080df03ee35bc0118d65019a0a4c1168d6b066a0ef4379863908d63d4c2a28d7100e622d2149c0231aca20fc6798d6304d2357c1148d7301ca35842f484bf03ee35bc10680cd077643d415b878f0f223fac42082930c7211ac7a985451ae2165c2e5483f845235cc06f81f71ade008c6b280cd1aea35e42ef8463275618e432785450ac235dc6bd8d5d204e447419b800f1ffe35ac1168d5e8de7008c6b282291ae6037c19a81f71ade003c2a29222846708a46b980df03ee35bc0118d65019a01bc0548d5f045608b46ae8d6b001e151423140df81be038c35941f7845235ccae582291ae607dc6ae80b91aea067c803803d2bbd07de0fb8d6b045235cc25e847119e6008c6b28d63056e0eec41f41f7845235cc2388cf303ee35d2114cd79045233cc0728d61004635943798d690652038411946f381960b3c8414233845233cc6b180e51ac2008c6b286f303123574118822b046641fc6b58d5f1aee411c037902724a11bce0118d651ff235dc813904d00de00246af822b045a35746b586f3077a422a7fccff9046635727fcc22f1abe08d46b580231aca0ef47fc908b8f1a008c1ab8d64a09b358c0118d65009608343be877f1ec23fac83f904d1ab941fe0118d65046235ac1db938ea09b358c0118d6500960834379922f045a0a3c6b546f38046359410691228453008c6b282291ad608c4116907f1aba357c3798f6121e91bce1148d6b20fe089c6b080db004635943b6904c845335e40118d65041a033405c83350de635741158233044a357c6bb8d6100de036c84582291ad21be485e87a50496179c28550bd80463594025820d109e409e26684c91af622869ba8d6e8453422c3798d5d044a358406d822b1abe01bc1198d771af2008c6b2820d019a02e415e82290496179c28580231aca0cd4025820d0dba1bac4508d7b2afe1f2a114d08b0de635741128d6101b608ac6af806f046635dc0118d65066a012c10687a50f52213c81384c90c7208a46b7508ba1f61bce88e80231aca0ef419a820d21161bcc6b080db0f71422e0118d650f1e3fac15f80231aca0ef49c18d62a0ff089c1188d61030e3572826d0811ac513de93183028453131427b40238452008c6b080e5044a4414679402380460d540c98229804608a447c4d1f819a02e42854229845226ce07080dd0d6735840728cf28453008c11487cf0ed626cc1aac81f19e508a61a786b30046347c11483551ade358c16d86551e06359c193908a86ab08a482687871a3e41fc6b5832b06aa33cc1a7904d0fde1acc011820d1ac60b6c0bb83070772359c6ae8f0304661944857c19b1aed41fe1068231045a08d46ae922f26a235da826c769136608a46794fed864e0c1c3e649b3804635e41658d6901ba57a2359c0231ac61acc47c476f859635e2379c225044635748048d5e8d6708a467980330766347c10680dd00b21da43f787870d6605dc6b546b3844e08c41168d61215e35720bbc0dd065641fc2118305060e05da114c81f004505de6b383f11e35008e011817719e63fb40b680b900d105de01182251ac2064c9128023044a358406d8047046635dc1158d5f046235ac68f820d0172032c02c87690eda1dbc3b5904d0f521d8c0bb82a928d6099c6b38d63272657dc1718d69099a12fc18283711af61bcc6b94177804608946b082331aee347c106817702da26cc2df824a8047008c85e8d791fda08a46bd8d5d25ae1acc6b752d78196574c898c655055508a61149130a4e7062c67950bd9aba03947b1c1891ac108a605c801d00ca008e1148d5d004635d2114cd61044e35ac1148d771ec644c40cd4f639ac2089c6b582231abe347c138826f1ace10341fa8a80804733cc68f80db030e3d8c6bd913104de358c6b3803300b21da43b787870ec6008c6b593932179008e106822d004648bc0af4f6399e6435491281871a3e3d8c06d820d25ae01640049272a5af44740238d1f041a036c7b190911fb6357c19c822d1ad54b1684892258066358a0fbc1f71ac5488e06684629fdb02e4065930c9a3f42fc6b182c11af2347c6b447719fda35e2359c4cb017255ec6b683b308da35cc6b187710d6635aa898c0cb2c060aaa85ecd79217a35a288ec1931ac20894882c18b1ab943ee6ae822521d3064c6b050d5899613342638d6f1aee54e46b84fd18ed21e1c89e4f63876602e406582a928d60abc6b38d6300e20ccc8658fd11ec633ca865c3b91ad542fe3fb8cf2a17b02e43289579223942ce3ff88b500e200346b3845f0c7249d2857d01f1abd41c66428462a03708e40ab8d6b03520ee44e14fd1844e08d46b095771aed3d8e14e92229e8701946794023ac06151401380231a6e35bc2a38d771aea13847a5823528e6496caf880fa9e5b0ccc6bd83271ad2))) (q (q (ReplayFast.packedGroup 6 0x35cc25e877f0fe60864051802921ae108c6b383f10d2a53f23e6c10f1abe03741d983c31ad60d546b7802905561e746bd816902ea00840128023181213546b080d101e633cc0c989db08ba274a3cec2b3009a086403780a300420094014802309961dfc3f987630afa35cc3cd80d1247203e46b08d690f9a453418290d707e20bec6b3479b9ae6134c855435581ba0f0c6b5811102260f2438f81750cb634dc2358d7b09ba42aa06ec113022200a415880dd1ade058632d86630e3d0376089811100520ac4154810f1abe028c1aa881f19e603740b0821b1aee134ca8840dd81ba23e2216c48707e256c20b0c5cb103e33cc6bd84cb009a0acc03781610f290d5601482a906aa0094010802301a2034c089811100520ac42e58d7b0996013415482b3021e357c03780a302c210b43cad2251fb510b60128021004603441078d6108e248e20b0c023030605fc39f871f0153192c6bc40a3864a10b46bd80290152028cb0182b081574cac22a40a3885a35ec054960307220ecc2168d7b02c235bc0558681015202c4051832500360084012802905560acc3b78d69064e0cac6b38d6b0d2a1a5c1e183c50e3e35c46ae8f05022e10e46af879519e603941668d611ac645c46e587891aea20443ce8457090649046b9479583164b12216c0ab01520c9401486a5065a35a4216914b0eb71dbc155442d867235ac1928023086202ac1998d670d320cb46b483391ad61a940b08d6f0152028c192802907660e441e183c50e3e357429181171abe10b4332875b19e61dc41228d728eb711bc6b68f2b2a2110b615582b30592358c6798033031642420b0c0ab015205846b8875b1af60ce42168d6a8eb700a491b86610d260e443ad442d804a0c94010802302c235c426b80d1240a05846b884d701560ccc6b38699072241c20b0c0ab015211ec21683910f2a35ac1e181611af60cb46b495eb0d3505866ae86611a6e14840b081188f2b0e4405580a906720cc46bd8d670cc21a543adcc851a6d1696010802501e642a2216c47b015602a41928029056248dc8a540ab81520c9401480ab1af60cb46b4842d0ede0aa2216c0a9015635ec1998d6714c20ce46b584011abe0094010801b211a0fc407e802307660f0c6ae81190a4616946b7842d1ee635dc6b892f10f2a404c8048dcb03161aca2d2c0250042006c05480ab1af60ccc6b38a61211a0ce46b5840107860464291832d1ad23e1c1d783250eb635c424c85a5017a43741ba475b804a008400d80a9015635ec1998d6714c2423419c8d6b08020f0c08c85210a4600a47828d5d0766357c1968d69064a03f4011847b0eb635dc3c584b31ae611b47bb8d6c8eb7165c2a3914f0d6e3282055c0ab09aa137c27084db1ae635bc6bb8d710cbf11c47fc46598722043c1e18406815702a41928021004a00a401180d101560c0c6b383271ad2580c36a836b055502ae0128325004202a400d908d01561b6c2e5c6590cbd02ae1f880a9064a03f401181130a46045c2908d5d0932357c6b886db0c7219846b787fb0bca35da054c3250042009401480231aca0cdc194832f1af635a46b380a901560bf484e86d6815735941978d67066a35ac0558401004a008400d908d01520cdc6bd802900461a542e58d770eb614845ee856f02311d6eaff85230bc9172e6b2832f1ace0cdc6bd86971ae21a0419a8d6b015610046af83f1065235a401280a9004249246b08fed1ae602c405680fd0bd2165c978879b102a210424385cb08721514a4e8d6e8157359401183351ad60cbc8c58d66815300846b28fed1ae60cbc6b383351ad60cdc6bd80a3064a03f4014802309c235dc0548433225a0c0c1d983911ac21a542f491e7078e51f46ae40a9866e35ec26d8d7109be35bc21c84e11aee00847f68d73065e359c19a8d6b015602a407e83f10802357c97887951ac609a43ad80331ff34c2c6794fed866e35ec01184d52141155626d869324a909ce233827104e615546ba4985871e52545ab4103866e151c31d8102910f3584108913d02ba35ac1d992048ed708743b5804901be57dc6b387690012213c19a832b1aca35a44438cf3130a1dbc93a49858cc23392443c2c92c0649d241fc4711ade35e46ba93670caa1554233477b89be008c1a0904500321dec6bc48019aca09a46b792ff0f6e1eec7f58f611006200441f8d770a8e576241fcd651ade09a497f87b71ec2411c26583370306012c0728d61046635cc06f8d75033e57946ae902907762612400c4cb066e18ec0c1804b01ca358422f800d002220046bb82331ae6037cb04877e9003060c9a995d88ee303e41678069030608cc6bb8023009e447c3798d7b225635b46b188011aca09a43b88d6f110e0cfcacf4771830608cc6bb95a125fe35d43dd819f100635742a3959a8de70d0482846ed833a40f20ffc33303fd0a4e0728d61291a35c426c807b00460a4c6b480f121361bb46b2863b1af50a4eaf380e51ac257946b194c10dba18e40728d61291a35c425e80df009a013c37982931ace57e46bd863b1aca0b3493a46f389b201ec25e80df009a008c06886f31aca18ec6bd834728f6359a379c023037a0d2c6b38d7b00e20c1ca854233841a35bc0728d6109a603cc6ba95e50be2142c6bc86f91ac635a416080e51ac21be46b480e10dd635ec19684cb1ac61b74079804d009e) (ReplayFast.packedGroup 6 0x4c6b7842d1ae210dc0bf8d6b0226044407e900b266a0ecc6b3843307e206fc2c984990d321c7c2b88d790ca611aa009c3c71af610dc01280210046080c06880d302fe35ac06e8d650096043c6af806f014603f431d84cb2bae3584107877d0dda402c8ad900f1fe235dc1d9801308be170c87381be885b0f1c6bd84c7004a0084011820301a2034c0bf8d6b01ba3594025810f1abe01bc08880a301fa10b46b7850302ea3dd42198d7707e2086c80092f08a0710b46b783c71af6131c23d8437004a0084011820301a2034c0bf8d6b01ba35940878d5f0226028c07e846b0c721ae4afe8d76885b0f1c6bd80dd1aca18ec3e643c7886e0094010802304060344069817f1ad603746b2804b021e357c03781130222028c3e88681085a35c432b83c70a061c7c34a95711ace0ecc0ba826d1fc21ecc823902d102240a417381b90b2d0f1e011817f1ad60f1c21846578046043c088811302fe35ac3e8842d1ae218e432b87cd1add10b63498697085a1c7a3e8c20302fe35ac08981110c8e47123e6c437004a0084011820301a2034c0bf8d6b01ba35940878d5f014603f426186b91aee1bb410787c3abae3582376c06f20160eccad646b9809601bc10d900b0efa0ecc7f8843307e24bc22cbc6810c32121c69b84391add10de0128023040603746b295c31ad2411411e442d878e4dda101c0dd1aca5684101423d857e33ca101c0dd1aca080c21b8d670972012c0878d5f00de044c051823d1ade137426b84df1aee16d46b88d7b0436165c342877f085a3fac7f083b116a20f6c664423d847a35cc00d86b8847b080c21b8d67097202f40bf8d6b01ba35940878d5f0146009426890d109a635bc6bd8d770c76086c99a420381ba359408781130046037c1ab8d7309a6133c2da95a1040633cc06d8d610dda35d2101cd5f01be35cc2678d7109a635dc2cb84d11af603946b0820301c235a411e87710cd108f60728d611aca037c6b984d11ade18ec52d823d13ee20046b14437821e357c21b821b041e35dc6b084dd09a657446b74437803610dc26b84cf1ade35cc35cc0bd08e233ccad59006886f043c6af806f014612e406e8d6500961df47f88781102a0d5405e817f1ad603f400d80291ae210b418183f125e235dc26e84d31ade35cc2388cf32b5a05a4803442d9ae235ec25c806f0146012c3c088150efe21b434091a1085a165c6bb84dd09a635bc6b9863b08721b042768482885b12e400d8487090a10dc24d84551ad90d5625c80fd0052137c27084db1ade35dc6b8859725e210e4216417f81ba3594025810f1abe01bc08880a301fa00a420d821902fe0d5c35c8ff10f8612e426f84e109b61e046b78d771ae220542cb92f108720fd41aa84868f8705fc08981110f86191e3238d788f870094010802301a21ae47f8817f06ae043c6af8219083603746b28113022203f401485030fa21f0c6b887cd0b963d3c6b3859326311f0e0bf87d10f3635bc1ab810f1abe01bc051821901ba3594025811102260094010802301a2140c3c0881508721b6c02580230d02121c2c988410e3e1a543e148418ade17923e8c17f06ae043c6af806f0146086406e8d650096044408980250042008c06885030f02205435c8ff1083603f40148d770fa235c42cb92f107ea359c2e586950d021c7c24384391ade15c469b47d19abe1f342d784988f9b012c34086970f872d7c6b345038a0635dc26484c51ade35c42aacd370aaa562a281c0230f3635bc25e8d730a06130c6b845038db2140428192dd0e3e15bc2f1479b8ada34da35cc17f06ae043c6af821901ba3594025806f02260444051877d0f3635dc35c84bd097635bc6b8856d0cae517a35cc111022605fc0878d5f043201bc05180dd1aca012c1ab877d004a008401184b901a21e6c6bb87d10f6e106c0148d730f1603cc6b48cf3057a0d7436e86b91ade130c6b886d90c7240846b386970b951e6e2648d6f0d73195c87243578042009401180d301be034426a8d7282ff008401280231af605fc06980df0f3603421aac6810b96359a0bfcd7b02fe03746b2804b021e357c03780a304320d543bf8feb076e0d5a1aac111021e133426584c71aee35bc6b88f7528bd05fe6bd80dd1aca012c08780230c721ae439f874102fe0d543e184c1099635cc7948d6e8f8735ec6af821900de028c3be87a90e9635dca92818304320084012802301a2178c2f38259049635821aac10f1abe106c06e8d650222028c01485cb1ace0edc1aa46b99af6043c6af8219083603746b2804b00de044c08880a301fa00a438f86190b96359c13683f50d720b9c3428d710f3a1df47f881bf0b263d3c855479d8222043c26684c1099635dc6b98d6f1eea3ca235cc06f014603f43e1902d1fe21de40df84cb098e164c6b78f731ae1172e203830286ab086420d804b00de0b741fa92e9081a2dd482386b9205103760878d5f00de044c08880a301ba0ecc1e4816907861c7c6b5821906aa35bc026879d0546172c30c8d7b0cb229842658d6707ea1f343fdc77f0fe6435a3e6ca611ace006c01080250046034c06f80d1200635cc2678cf31ae257b43428a848f3b03741e18d6b00420094011879d01a6037c0688d7309aa134c857479d80520aac1aa8d6f009a043c6af80dd078635ac10c811102260f2438f83b300de028c3ce8d7b0f9a)) (q (ReplayFast.packedGroup 6 0x9401184b9097a03446b980f3247233cc9a28d6081bb26cc0818d7b04c6359400981b51bfa357410b817f1ade03f401180cf069a0d1c6b58d67077a0fd406e85f9037e132425e85931aee35cc2f2904f0a42412a081c2631aca004c6ae821700de05fc6b784cb0206080c6b441038b4a033c0bf8d6f04c6359431d80131aba085c07e802306760cfc6b38d6b04da585c1fa83bd0206151444c82971aee35d43d980df0f2635cc9ae81be8b4b05fc6b782631aca18ec0098d5d0b4a0eec1ad45a5802635741318d6507760a5e0bf8d6f0996004c6ae8217014601bc024877f1fd6098c6b2863b04d30a5c1348d6286b705fc6b780131aba03f401080250046034c06f80d11ae6134c2678d77229e35c2131c02904c60d6c4d98d69067a1d6a1adc1b504c60d6c0098d5d0b4a0d0c1a48d671ad60ee42fc45a580de004c6ae8217014601240da826306b61df47b0817f1ade03f4014802305620aac1d983910afa410487581191ae615146bb85231aea134c2f885dc86b705fc6b780130042009401480230972132c2648d7b1aee0d2c15880d1072204642918521121d098e0da817f1ade004c01080250052008c1ad83490b7a098c6b485a505520ecc1c881190a46148432484b9099203444878d768c93004c6ae821700de028c07e87d30eb2062435945a584c635a40da835b069216f40098d5d042e01bc0bf8d6f0092028cb018d7b103e132c679884f1ac61da40c594b884c700a4131876f20c1098e03780131aba085c05181b506b60d242de804902fe35bc2d28d73097a1df47b080fd00460ecc6e587d321d635840c18d771aea03d42fa82628b4b06d41ad834902fe004c0108025004603e437985a50596420a2dec63902fe35bc0098d5d01fa008401280290046034c06f89b306ae03446b98d690b4a134c26782cb20c235dc6b883b3229d0d6e00981b51bfa00a46bc835b136616f21adcd79002606d46fe802906b616f66b482cb20c20e441e7435b8026357431c8d6b1af219446bd811302fe35bc2658217014601bc07e90410a8a16f46ba85471aee00a42fc8d670c8e0fc417d8a61060a54940bf8d6f0996004c6ae821700de0124051802306b61b7c2f185f11ae5191e0098d5d00de085c0518049228d17e60098d5d00de085c05180490ff516f610b961d2c3e35ca2d2cdfd1b02199438c81188b2f045408b8160886f004c1dd8d5c82ff05fc0098d5d085a10dc2aac6551af1140e6b592311acd11960098d5d004200940118464886f10dc2ef4465a21e03e46b5909b077a359221bc17f0766004c6ae8029019e0ac4216c3bb1ac905fe0bf84dd1aee004c6ae84b9043e13446b980df01fa028c26b8d7100e61f4c0c180bd0036401c939417f80263574051801b0046118c2ef85450c7210b46b9817f19e603942d280f31ac20194803821105660a840c185bd1ac905fe0bf8d6908c614842a285df0026357407e8d750ab235dc10f81651ec2062c4d986390026357405194eb1aca058433081151af6357c2668ffe82ff10b46b9846300420094011817f01f21bccb0a442d88c6584c06f85df0c72118c29085450026357405180fd043e12fc820806f0016357c6b2811502c10f1e9e68d7882ff004c6ae80fd02fe0cf419f833b1aca35ac6b384630bbe151431c92e304371e34974417f8026357405180fd0042009401180d1208a034c07a8cf31ac2061c10887d300de357c08a81171ebe35e2089c0130bf1043e0b085de81bb1e643f991348027028c07e810f0222044c6af806f002605fc06e8d7b06820d341a3834b1ad235ac6b38d6513660fd402583c7043635bc3cd8d770aaa35c497884c52001086e00980dd1af60d046b4834b1aca0aec1a68d6b068e359c88b801301ba35ec1a58d650096043c6af834d1ad60d1c6b383f504da0d046b489b302fe033c03780a301fa1ecc823902d0f2640a417381bf09861a0410d43c781ba35ec08981110c8d037600980dd1ad20cfc19d833d1ad6359c6b283c70f6610b431c83b725d110b61e387b3002603746b4833d1aca0cfc6b5833b1ace10b46b783b7113110b600980cf08c90f1e0878d5f002603746b4833f1ad60cec6b383f5067a3594136817f019e028c07e902d0f260b9c0df86810d0a086e2c984991ae1037606e8d65078e33cc163810f1abe004c1a48d6b0686359c1fa821a878f043c6af801301ba35941a48d6b0686359c1fa80bb0036446410dc9b32902358a06ec0130176006c06e82b3057a3d0a06ec17f0026033c0878d5f00de028c06e8d77099a080c6b7910713664cd46b3834526e635aa101c9b30c76586206ec0dd0982132c6b985971add037602589b302fe004c0878d5f00de044c08880a30efe3fac06e8d6b02fe043c6af806f0026033c8778d6f0c764dca06ec0cf068a359c13692ff01ba35ba0bfc013019e02ec0878d5f0226044410d820f1aee35840728cf301ba35bc23889591ae6142c37a8d7881bb15b46bc864908d5004e0878d5f0406004c6b780dd043643bc6bb40dd804a0084011820301a210b46b09239078e35ec67b8d690dbe130421b80d302fe35ac06e8d65021e357c03785031f1110b61e38d7b0f3a10b22cbc56d1e51140e0098d6f0406441a216c10f1abe083c10180131ade441c06e8d650096043c6af806f01460094010802304060344069877d1fe2) (ReplayFast.packedGroup 6 0x35846b48cf3030e4d6207bc115001635dc0548d7b052e03dc08980131aba028c07e81651ac208442d2416582fe57346b740a9801635dc08a80f7022603746af817f1ade004c6ae80a301fa006c0108025004605946b490c51ae6066c15980a91ac208442388cf3208a03c426c90031ae2060c03990108153066c0548d6501ca08f20cdc115001635dc01080dd1abe05946b490c51ae605fc6b780a91aca18ec07b8113002635740518103042257346b0416582fe35bc0548d650c76002c6bb811501ee044c0098d5d0146008401295c3020608440cd8d60822f54446794115822602a46b2817f1ade004c6ae80a3022a059408b8d7b0c76003c6b5833f068a35a46b395c306b240846b987bb10064964acd8d711e5635b20b2c0cf022602a46b2800b1aee05fc6b780131aba03f405080df136635cc6b4846506820cec0b28d7b1ace1e3c31d8228822f044c0548d650026357405180fd069a0d1c6b58d67043a0ef48534115822602a46b2800b1aee03746af80131aba028c07e85a91ae201cc08a81171af60d346b5821d212d045e08a80dd1abe002c6bb85a91ae2164c08980a91aca05fc6b780131aba028c31d800f112e35ac34283451acd04560678113001635dc0098d5d01fa028406f89b31ae635a42328341067605946bd8d670f12204408a4113815235940058d7702fe35bc01185451aea044c06f89b301ee35cc6b480cf0be211941a0833b0bba35ec6b3863b25d2382c08a411382fe35bc0098d5d1aea15140058d770042009408982111ac2045c0cdd1512ba1045e067925a8227004c6ae80a91aca0eec0098d5d1aea15140058d77014603f408981171af60a5c0cd8f630fa5045e08980a91aca05fc6b780131aba0124051863b022e40a48238268822f002c6bb80dd1abe0084012802300e635c426c85a9121e0342089c00b1aee03746af8023019e044c0398d710b521792089c1131ad202ec0548d650026357402480a301fa006c81487d3208e060c08b8d7b068e359c7f082b3057a400c679411782fe35bc051863b2b860a52089c0a91aca05fc6b780131aba01240518341067635ec6b3863b00e23f9497440a9801635dc05483431ace0d2c6bd807101460cf46b489b30026357402483491ad608743c08815022a033c07e8023022635842d285450bc9045606e8d5f02fe35bc2c985a9113e35c2089c0a90686359c03880a3067a35a44d980131aba01241a48d6b043a1e0440a834b1af6033c0058d7701ba357c0bf8d6f022615146ba85f5022a3d146b88593113d044e0728cf301520cf46b489b3002635741a48d6b043a0d0c6b380710176002c6bb80dd1abe05fc6b780a301fa40440c18d7504ba11c40e48f311ae502a60898cf301ba357c08b801b00420094014881f05520aac0548690822705fc6b784710225066e270925a822b1364aab4113801635dc07b80dd1abe004c6ae80a301fa00840128029004635cc8a884d31ac2034410880f319e6061c08985451aea17c42ee85a91ae201cc91287768227002c6bb80dd1abe05fc6b780131aba028c07e901100e611bc6b88d6d0b523caa07bc021004a008c06980df01a2134c6b9400b8052002c6b28113069204541d982a901ee26cc47c40f781ba357c0898115076600a40058d6506920ac482a8d6700e218e415480131aba087c0bf8d6f0a8e012405180fd004240443c0857d100635cc44a8d71031203dc6b041158016359408983490026357410f817f1ade151c06e8d5f022e045405180fd005243ac3c88803033641040388073001a359c6b8845f080218e453082b10d320f1438f419b805226cc1ad821b1ad1044e0058d65005235ac089819b136635a419e835b043718e43ad419b9ad605fc6b780fd0026357408990eb2026002c6b2821f0a8e012405190412bee359c1a182970335002e21b82631ad205fc6b783551af618ec10d80131aba087c2a380a301fa0d6c0059040843705fc6b780131aba03f419d833f1ace35ac1de821b21d50d561318d690026357410f817f1ade151c06e8d5f014603f4011834106ae0a5c808904106aa060c1d983bd1ac235ac07a8429038e096a14bc0dd1abe00a403880731ace0a5c6b8435584c635a41a083570026357410f817f1ade151c05180fd0b49098e0098d5d043e05fc6b78547014603f44d9826319e603946b084991af60d542d2c18920210d56014807100e6359c6b883550d2e53f224cc9b30026357410f817f1ade151c05184878c76570c081435581ba357c0bf8d6f0026357407e83f1080235ac1de90eb0fe24532131c9b304c50a5e26d86970606074c24c4263802635740518203843e1ee2081d15b28b2117a06ec0dd020635ec1318d650026357410b80a3004a008c1a08357040641143dc8cf28407040c6bd817f1ade136c27084d51ae235dc32f8d7281bb004c6ae82631aca0eec6b480dd04c635940bf8d6f0026357401080250046080c6b58297097212f4ade80d1247233cc43d8d60852f35a44d981031af6004c6ae821700de05fc6b780a301fa008c82085450a8e35dc6ba84e10be6178a101c0dd1366040c6bd82631aca004c6ae821700de05fc6b780490146008401280290046080c3bc889d0bf2191c3c988110a8a151c6b383f11aee0d5418180d10d021a5c6b88439090e164c487420382fe35bc0098d5d0042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc1828d6b022e1ecc81681ff05c635c46af8f531af6550cadc90aa822f00441018cf281b70b2c19e865525a903266bc81170df203246b282cb28d103266bc81170df203246b7801119e6036c6b8824504bb11bc6b64245894e142206dc1171af21be4064801119e6091406d8d610a1617fc6ba424580e6045c0258d7b066e35bc2658d790df2032408a801119e6002c01195a10a1635d44ac85ff1aee358410a900b02060ecc1df41179ade004408b4203857e408206ed46b064103266b781150192033c1228d788193033c06480c31af20044679802305660b2c6b18d650066080c6bd93010f764014401876926da35842388d730f16133c6bb8d71112a496406e8d5c8407004412e8cf2822b004467981151aca080c6b782698c7635ec12ec04b2a21080e31c82031e6a35ca101c01119e604546b2863901be441c26e84df1aee35ec19b84671aea15841018d5c8497060c024c0491ab9091637b8374822b18e46bc82cb067a49d408a8d730df20c841b841158c720454119cd6f02bf0044ae54115867a07da072c18302f101a67e382aa802300446bc404d9fba35ea024c56102f500460728d61009a35740248211022a35cc06f801105660b3c1668d691aca358c0c494c107764e3c3db90471fd63d843d487cf02ba092c1ae800909d21dfa008c2331af622840728d61009a35740c481151ae603946b0948d1ae201346ae800b0022151c6bb806900de357c105935a80d3004408a8d7301be12f40268d5d009203946b0821100d235a4a60884f0f4a151c6bb8545046635eca468d7109b6008c2368d6d25fa576c2f385e2802303946b0804d1aba04546b980df00d235a4a6084bd04221ffc0af9359116a11b400883b31ada117cabd863901760abc216415f80d235a4a60804d1aba04546b984bd01ca358410880df0ffe35d41198d7b291a35c426d8071001200346b3815f08be0d1c34b901308da18e436a87a71ada0a4c97e8d770bd2576a119c2331aea09146b74233822a35cc26080691ad2530406f80e51ac201346ae8211009206241068d770bd2092c3d587a50ec6213c8e3807100120aec6b390691aca0ecca35406981ca358488f81151ae6037c0268d5d0422012407882331af6130403481891ac606b41228d6f244235941dd833714ee4e3a122c115048a35ca119c1151ae603946b080230ef60a5c6b7948d1ae1045612e804b1af601346ae80e51ac203cc0c482331aee13346b182110092013c01189b3298209a408a82cd1aca0eec9c7828f208e35acae29028822b012c6bd804d1aba03946b081891e52488408a4269a98226cc0258d7b009a35740728d61031208cc6bb84cd042235bc1aa8547003a00f43ff8d6d2b3610d46b2845f059a18e485983b3055901361348545009a35cc0258d631af635d40cf8561261e51b485c8d6f1ad20b346b682b51ac9092e4d9824a86ab012c6bd8d6301e6401c03282b3059a2002026c26901ca358402682151aee15b46b7948d278a35c2026c2692b3a01346b4912b1bae35b214bc4db06824112134c00b004656ac0bd425d8ee235a2026c25d01ca037c272804d1ade09a40cf820d1aee181425f80e51ac2060c12587a52982252c4a3884e84d3002c0118263ab3a05ea026c0e51ac252346b8800b08da35b4027803d1ba612f402680df004635d40cf92fd02f6358c15985630aae51ec9318d6684bb03946b0800b0bd2578c6bb424588b209146b495e71ade098c6b2863b1ac60974980426381ca358419684bd009a037c40f91c70ec657840cf8d5d042223bc3bf425da08e570211ec2151ac108a610f82212c1507de6bc82cb04e644c20bfd21f1ae9059697b8d66822b07dc6b2404b822a35a46bc86eb09aa1394025923901e6358467981651aca05fc194819313660ecc10dc7b11ac505fe6b48d6119e635940bf8d5d06520b1c02389b3001644e46bb9027042a571c31c82d10cf905fe1dd887a82cb02ec089404b809635d2089c6510db1012e37584d50a1635a44d980230be217fc6bb8d61204e08540bf8d6500960aec0b286390436044c1a683471ad6359c1db90492bed044e36a811301a1086e027805103374214679417f9ad226cc01180530696194496a81bd0daa0accafa41659366008c02583290576586cae38d6719e601e41a3804f01a104566bc86eb09aa03e428585fd1ae9044eab0867881ef0f0cacf40dd8016008c2a280a982f606746ba40a59f9a357a051c0f90de5008667980a5015e02c405180a9004600841a0878a8153002c013801900f635c46bc84c31ade193c97d40a380a65722010cd6119e635a400984b9004600846b280a91ad603dc06e85f122c2028c36c40dd876635846798013015e12e401185e30bc203742a287430b26147c9178d5f2b061e243c787930fe61d8c0df90d707e2359ca6a8305058e41da07bccf3030e406a06ec4b9004603dc2f140a99ac233cc0108d650972008c00980a90bc6037407bd36b1ae2130cb088d6e81bb008c25c85e30a8a061c052922f11023d843b695e88153008c2f8916121fe028e3288dd88043029405780b10f71004e1a5834d1aca4d146b5400b82fe35bc06e8d5f0016132426184bd1aee35c46b988a926d5002e06e8d5f0026357405180fd00420094011800b1aee044c08a80a91af60a5c27080d101ee35cc91c90c501e6) (q (ReplayFast.packedGroup 6 0x20f4821400f800e357410e801119e60ecc00787591ad1004e1e38d6e801f0014069801119e6011c0038d5d043a40a480983b30016008c07a8d61030e407c41f8d5f071a203c7fd400d800e0a2c1e54007800a003407c8d73000e00446798d750ac23392006c007001e35a40068d65000e151400995af1aed004e194801119e60af400284c9002608543e14013800a034c0088cf304d2040a006cd69000a034c0088cf3009235bc00687692bd2064c3e1400d809235bc6b480131af2008c0058179078635ac19583c1000e1d0c2a2804b0c72192c006871f0ace35da025c01119e6008c0058179058e0f0c6b5832b000a034c0238d631aea41ec6bb84c9045251ec9298d671ae21d2cafc8d7a8093008c005801302f20f040038005017a15a40874013800e003c0c18d69000a034c0088cf300261da4af44013800e05c40c18d690a8a004c6bb8049065a0c9c6bd96051acd01260088cf31ad20014069800d0c723c0c0b28d62801b13243fc800501a60044679804708be11c40069239047a213a009c0050022002caeb9138800f0014069801119e6002c011818102f6060c0038d6f002635a40248d65078635acaf487690fde12046b181830766001405e801119e6008c0bb960d1ac209642f14049800e35bc0088cf304d2004c6b48329002233cc15e800b004606040bd83b3000a0a5480287692bf5004e0038d6f2baa0012003c005017a118a002c00b0046001c6b78005009213746bb8215043e35846ae80130151012600980072bdd004e00280071ade004c6ae821f2c25004e003800fab3a35ba002c00f1ace01e40038d6f00aa008c002923101a2118c6b583471ed500160088cf3008e01244d980c91aca0ca40038d6f09ae35c415e84dd1aee494c3e580051ae6137c8718d7a801f00146b98013000e35bc02480c91aca0ca40088cf3057a26cc0238071266a18e4872804c800b012c0038d6f09a2441c0078d711af6001c6b784d10046015400280db2462359c34280c91aca09b400980490652004467982bd001640843d987bb205a20443fa82e70d820fc436e8509093612142c981b9014900160078d7100e6001c6b784d10026015402480c91aca0ca40088cf3057a26cc01180df266a001428140df800e35bc2689106800b004c02480c91aca0ca40088cf3057a26cc023800b0046403c805800507660ef47ed80e51ab9036e6b584d10046087411082131aba35dc6b0856d0939003e0038d6f1ea618e46bd80db1ad6001c6b78f51002601244d980c91aca0ca42a2800f2b32357206dc0071ade13440098055009203246b289b3004648c46b38f291ea618e4b0d8d750ac254e46ae821f1aed004e6ba80db1aba12e40038d6f00aa01240088cf3004643546bd80df1aee12fc2628d731ae240647a980130d9643246b040dfa1aa35ec0038d6f0ab256d469b40db800e35bc005802304c6001c6b7800b0046568cace8180800f002c0118007015e037c07b854502f6568c0c040078016008c6ba819b000e0ecc06d8d5d030205e42ae819d047a35da06dc007019210b2003c19b02be35cc0088cf3009203246b28329057a045c0258d7b08de35b414a87bb0fea001c06d90251ae2133cadf82450d02448206dc1830016008c2a2815901b5001e0648d6502be35cc08b801119e6012415e8329052a40143b487bb1006066c4d98d750016008c02c80072b4e117c6b0854503ee357410f8d7709a6496a0fbc19d02f5066e0648d6502be35cc08b80490652004467982bd1366002c01180df01ee15140c0817b0766060caa941178c76045207bc117098613246b880f71aed045e0af8d73009203246b283291366121c08ac04b1af503de0af8d7309a60044679846f12b256ec28340df809203246b280110335036e0bd8d5c8193004467980db1ae6339406480cf078d036e6bc80c90686359c1a58d7b0092036c6b786551ea635c434280de81b703241a18d6700e20d246b5834b1af60c9402489b3002233cc02384cb01b603dc6b895bf1e561a04adb877f1ac61f1491340f781920d0c6b3834b1af61a1402480df93660d3caf387bc81b7004412e8cf28193014c024801119e6008c0648d73203235c406f8d6f058e036a06fc0c91ae635e432a8f3481b703246b980530092008c06d8d7709a606f46b3804b1af61a1406f84d3002233cc4ac850a81bf359c4d986dd2076358a06dc0c91ae601240058023009635d46bd80db0452085410f8d611aba06740bc40db865a10e426180731366004467980470016008c81487fd01b6225422f8d5d01ee0efa06dc32d136601cc0088cf3008e1e0440a91590f961da46b194b921d20cb42ff835d0dba1a9c282849b090503266bc8233009226cc0088cf3008e002c011865502fe358c6bb8033058612fc0648d7b04e60cb415883b3045235d47a98d7100e61d641258fda8193195487240499ad235e406480491aca0cf432a81f68093004467982bf1ac6036c6b98d690192015408a801119e6008c0248769200a09ac9808d671af6137c84f4049802233cc06f800b004642040c1818b009235d206dcd690192015408a8d79002233cc011804b0df213446bd909f0a16359c19980db1aca09b408b82b30522358c80280330ed24db43018d60822f008c6bc80c909a2036c6b28055213e359c13686f9009635ec08a837506de) (ReplayFast.packedGroup 6 0x4940f9448596462e1c1ed8c5a8907120c67086b519c5120e35486af19bd120630686b50c7d11a610a8213114d119620c807f1e2e0c5a22fd1cd22e242dc6e34439891a4dfc291814d008600fc95f44378c1250fc9ed933e886b1aa47b492cc885b1a8434d83470db10fe643986e0822f1abc08b428980860a221fbc51b1b0e38842bf85cd1f4a44eca8d8109247656fc2ba86051fee44fc474838d29763d4a1e3c61327e10f162bc81070b290f0e17c827887830df420783a880d30f3c1e8834900d10efe1a482b0876f106c2db8e5086e30dfc43f435d8506214c3eb88690c4d0d6e4ff8cb10b0232621acc04d0e3246aa1abc4431db90d5621d956a868719743504335823e048c51a43338b72423a197c651286d0c5645587e5106a0c541fc432b940e104451241db83aa076c11785ac864f010c22b4325803a00a40a642e78176417a123c211048d0b8e01493fd2862115a161d02f25990af6103803f04090ad605a80bf04c10abe17094e8852f043401542958ba61814268857a852711743cf8fbe8523050496f853c851f1a2c4b183f684e7461431a41d78212075a136c03f279509ae220860b257a4b1a134c73f05463f0c8da81711bda1c7438d85770af205cc26e823501a21a4419f826380ba0b4212ec4f109d631aa125c6a10642136c97a42458c3a013211ec2f3064108ce27786e08453050c7d5421f8a3231fa10ec16d071a50e210dc6c31e190836363879684072b741d74201888e18920ffc44b0a8107de383927883e313b46bf41b9824249e20cdc07b09b239b2007c00f1b4236441838d9a830f53bc65d417f8b7633420bbc38d247d05960b28deb0316348a0b2c1930312344a0b1c7150e3a0f3a0afc45d0c8905766aa8d590e9634fa0accd4308e6351a08bc609253d045623e916b1c11043e8d08454820734446f440f9887628e207bc5192a5103962c091ae81bf10649fc40db8832502a069c6a70dc1029e1c680a6819314540f840b18fc64f82057c2e106fe107c20883f6815b04ac90840a98a22111c29540a7a32e080472588da814b08d42f1407385e61a8202cc02b0c3a0be4026c48d0d41012e0a483ae809312bc25a803381da025a011d0870e99008638d87130799004e25584968023270c20f89ca801f003c742830f1c99003e189830b1c8d00362548976801701046e940098da21b6426d86a0800f01d40488e82800b122c8a54003895649c2000c0071aba004c865800d1aca00240038d5d002233cc0018d61030e000400280d30016358c0198f2d00b2359c3b4826f0f0e003c9178886802700440018001000a004c6b480fb065a0452009c00d1aca000400280131e5a359a009c0131ad600346b28009000e35740088cf3000635840c3800501a6002c137800f258a357a009c00501f235cc00480071aba004467980031ac2061c00080b1015a034c19c92251af601643b4876b24ad003e926959724390036001800100160cd41978d6b1ace00346af820b249900360038d5d07760014004801119e6000c6b0818701a64b12004c011217d000e0029239002233cc07a8d6919ca00041958d6b064e359c1968d7b0652359405680071aba001406980bd002233cc330846b03161514af496070ed100060038d5d000a034c0088cf3000202bc0118003001e48e2001c0010022008400280fb001235c46b0800d1ade001c6ae8cf30026359400187690f0e40147a88f530a8a18e4ad488808013001c6ae8011098e131400440039ac2004c6b280071aba004467981870042001407d8d69000200346b780d300b2000c79a8f290c721514a758f611101004e6b180071aba00446798187004235a400280d302ca004c000800d1ade155478140238042579c6b44021800202bc0038d5d000a034c0088cf301f235cc007c00f2b91004e00083b30026359401084bf1aee00346b796112be500860038d5d000a00446798d73247203e46b0887b1ad1004e1d9800d1ade02bc0038d5d000a034c0088cf31ac6003c6b9923901f235846b4818729721da43c381630a8a11a46bc400f801a35bc25f84c11aee35ec330817e801b001c6ae8005002212f426584c91ae648e4004cd7b004235da000c01119e61fdc0038d5d002233cc0c5800f001a000400280d3002233cc02387948003001c6ae800501a602ec0088cf3004601c403780a7000200246b38d5f00b210043b4878721e20572007c005000e35741088d612472087c6bb95cd041a35ba006c0071aba0014069801119e635ac0078d6901ea35840c3800d1aca0ef410d400d800e35740088cf3000a003c6b480f51ac2061c0068d6b01a6358c0198013114601640048fd080270044679800501f235cc159906104e220fa007c01119e656cc0088cf3244a001c6ae8d6b043a00446798047000a034c80e8d631ad6004467980071aba062c0088cf30012001c6ae821d000a034c1dc804a801b001c6ae8d6b043a0014069801119e60ecc0068d65001e00246b180131ae648e407c8d611ad2061c0254013800a358c00884e5009203ec00280bd2bae004a025c15d1fe652e2024c0071aba00140088cf301ea51cc6b082a3030e06a416288b8801f0ecc0038d5d043a0014069801119e6011c42790290f4a404c00780071aba087400280d3002233cc023800b004635cc91c80f91ac235a480f91491abe))) (q (q (ReplayFast.packedGroup 6 0x1aa485241018e5e04043a3825d1112224c785882b109a0ae42df90570a9e0ef473d42b9a9b62e3a093cf5108c613748be846708b2049c39781010e8e222478582b906b62bec1f285bf14fa50a433a8bae86b70d6c1ed8b0886b73c2c20f9056857342945d68bf1030b107c7d741278e56049c3908747111606145b98af9041f103c43341858e3a2d043a3888b0e4228e421d8a4307b62c1c9e88a10824f5424590411580aa16047a88f29293a119c23180c3017a1374023838904ea0e3c1c9871b0e2e09c4a53917d003a1a8c1078459030a0ae450783790a4e060c093845506b60e9c6328b950e7a04521d3c4eb12de3b142dc844119590d6e1ad8c7519b616e4505412780aa16047a88f29293a119c23180c3017a1374023838904ea0e3c1c9871b0e2e09c4a53917d003a1a8c1078585030a0ae4507875b18b21c6ca4e8f510d46118c26e8f2906f2116402a8127103a0452093c0c3024d0ae6507871b0d4645f45d88bf3199233045aa840f07ae2a9433a8ccb09e20ae43b48ee51de61a1474742b9a8c231b20c2d17d1f0a4734339806505722ec40c28b5485730ae46328c77165a2f642788727081e0cca15cc4eb057216e41d383f515450ae6275896f1cbe354473d82b91555083e2c08585197a33546548b5d17661454393873d041e333c7c291cd0ce631bc66b8aa700ca11f477d83f59cf2396415c8d4a841f16141bc871d0c161f5442b8625258e10ec637875b0a81011e2c08f51293a1c6c34d804681bb2e8c1ed8b3e808f011c02a858108c6030c3b5858501b9049e8be871d1952049c8438f8503fe32b48468e5b15ba1c8c5f68ba9103a2d24207850681bb3d4423184dd019e030ca4e8f2906f21c7422c805501ba3e142a081ff0876423472d8add0606283c1078c591862207408a8c46841f2bac1078c29103a28e2107ca0f0e5e46c408ac5150b721524416883510fe3c0434186871d2d03767a8846309ba45f4794837908b2045406e8721041e0fd439785150b7215244168831106a21fc4588f010d0634521facc05043316ec4b7420f88b2040463185bb037f13ac7bd41018e5e14542dc810081bb049c28a85b901ba31d453287352849049e1d38c65210e536206ec5b90e6a037460941159ea2118c26e917d08b2045466a8ca9210e31bc39a80dc822b309c22c872f022314542e181018a9220c4449874681bb14545fb8e0880e316e42758114808f14cc02a858108c6030c3b58f5109ba45f40678467293a3ca42c28047193a32f48a5917d0e3a32e406e8071285232ea038ccb90ce201c47ea40dd996a5244ab540718e361c5c33386fd1dd21a1474a830305fa4b941c694ab01b9011e2c08f5108c61374299876f1faa16047a8846309ba45f402a8f2901861dac299846703061d8ca83876f0e5612e406680cf0e3a1164093854103fe10ec846802b0eda0c0c91680fd0222378c453874706722244405847508ee13cc0238e171c4a379403886850fa6107c5f84047808e01bc3bc8793037e04041fa8dcc820304042864127a2fa541c3b5871d0a4e060c3b883030eee48b43bd820f1cb61dfc3be81270432229a107d17d2a0e1ddc3b8922d0ef61c7429381830866083c093877d17b62b743bfc0410a81083e10c820f1bee067471947779baa37343bb8dd08efb36ac6d687771b311dee70b8e251c4e1dde34284eb18d11dc61c3838d17b51dbe8be8c3c8ec73d4423184dd22fa527479487770ec6332466584f10d523bca3b1cf5108c613748be8f290e3a116439587631f0a150421d876f198e328cab58cbe8edf13c44064763a2fa09747bd453380aa160423180c30ed63d4426e917d08ce5274794858508b21da43bb90870e561c743b881870ef6421c390910311161df43b78763294200c4338844f14ae14cc9e88bee8edf10eca50876e8efb16fc2758c608ef71cac3bd47718ee21deea48880c8eef1c6c34d477189e213b4633476f996a1104633476d819a033c061908d1cb610ca3b5c12f027e00aa3b4d17d0b02161438e8f8522961d6c2a081ff0876396c85287630b7e2e846528c9f0e6e28e23b1ccb5210e3274ab58cb88eb714e42574759a93e3e420f9c41703e5120639984808de71cd4a4446ed8e5a563a32fc0290cbd0476310811c8dbf10549d346d581e2522a360c3052b251ae60cb8f6e8d671604a91410183c20402349c2b7222906f602981bc84571464a8d41dd84560772076c0ed2a9d1a2e7de8bba8cbf006c752439b8e4e0e6a32bd2f912d5194e1c78b5681d303a470d464b97b630f2093d2f30f06049a324c5191f423622323c0410956115231dc401017202ec9898b0d0212565a313c5a91e9d063638a818c82b3350c0ac8ec08bff111ca9745f9828203922f8c72110fa36d442a8705258d17a653288471092214c4468a4d258d179698d8db48bbb1c84433459b8bd638bc2cd45bd82d206a22d2d2c122a515f635294d08adb0d3c2b3c4e50dcd158e22c828b222515662df8fc48aaf22143f18cfe8807100c509908c8aab16fc283c41f206d079683a81e52839140e287891302c513a6153827889a31c9493c44c9827606ca263d1ed0e8d13162c28f54898706dc5cb44bf9ea212ba0dcc725037112f611681d889531c8c3049406893b119c76c44998b0615ea0acc1591da50efe1df8f030809121e092853083e7) (ReplayFast.packedGroup 6 0x74c02c48698e3e197600b865c909f16048ec4841845220f241fc0890f7520f600b93b5232e0bbc3f84833a532082a40fc40103b10da600b81431f6102ae00b8095064247a41b083692422082405584fb13e6122c26c8489102a2d147d58264902b00a4177929881eb03d419d837490230a9c61c480f8e8e48f494a417b820e05ea402d06502f51dd63068fa88dd7144426845f58c124f2208ac71d0229093620d9336849314441b84035806a1dd2050c24d01420922214c4430c125084419862487771ad4a0640538b261242028c6091249013e2fa88d6802f259c027890511ca014402983cb0836005c4b08b4728ce51fc4ab40c7858e39aa062c2bb1a5101560c48d1a809f44a448e89671eba249c39883e11186460c46e84131b69005e06380c500aa0144027880f12ae201448e88e5120a3d744938429083e005c6fc8d091be237bc37584711be5005e4b3880f12ae20144728905123a0f7c47683e111863d74493841f018a031c214805500a6013c00b8e710776117473a8d2d128219dc2378e731cde160422b4805900a4c5a407c0c7018a014c028880f123a0f2ca3f842e901f259c029804f07be23b433a82d6900b1d5490689488f67340c38c919e8a8f151c6fa47a58e3a1fc439ec2f908151b560218aba8d571c8ca2545558e7a1552320c6411aa64d1c76a466389063afa1a3c69b0d420d1ca6a4661868a037232dc44127d119067618d451a91165e27d85011b290fce224934a839f1174770417f8d56139c370417d9d7e3acc3428e8a82c3530c5ee40018002079c0f18dc0800300040f08d8a8233298418e40ab80ee073a033cb590f662d2a023c03d009e011c055811905460a9c0328067016a05a4015411987e600f402380ab02fe04640be8463032e067c06694a90a79046636a8047015600f41f9804f08c215843208597200e02e486f40ab807a119c2ef85710ad2033c05e900702e23f1c1584047807a0fcc02781190daa02ac02384670bbe3bc406180cf05620b8c2c080e503420a543ab40478156046436a803d07e6013c0bf8641018602f4032829d1e0a0584782876b008e14f2320c17f0cc6118c28c85810b2e05040978fc7005601e403a831b001e23cc47f83db11e902ae08c86d5007a0fcc02780672172401c86980b5017a3d9c2ef84630cb60a743d28597275602aa2cbd1af02fd02ae2ef84630056148432d86611ece165c055869d17ba0c8c78d45978b2e16ba0bfd32b08ad02ae2ef88cb0155046601e880f200e013c01e880f00ca0a6c15192fb0722009423382c902d6181c29083f31de23cbc2ef926908761164145805728ea46640d2858308ae114c7db8119236e45c48a181b50c8205fc23b88071016208c448880509e2204459a888307423982408d361198a14ac3838746900b32dc9b08c8682ff324c661817f164d190632088110e5a11dc32188431009204666b8c9b1656332a320c81108ee201c40288231086190432186a70e0e14ac64c48118e5a3efc5578642901f00f402780b5017a177c23182a70cb605aa3aec90f0c0901be037875c81c30384a3e4803836e540a400c0bf1a4e10ba3ffd32902d51ff6391872519211fee78285408a8f3ae42a38eb086972dec61883df15190aa61a582a88fef1d043fb47f98ed614fa3fbc385079d1fd628a8c168fe71c7c3f8c52300551fbe2098b7121622a023f4cb81189e0f7c54947d79402286c1ef8a448fab18543e8c57908591f3eabe86348f9b2c4c20b8a328f9722aca1f40fb80be096407d47c598b61f0e4ef83e716451ef630e82f10d391eee179831e8f73148c08c47b780f24eb23d9c5c3167d1ec630e876a8f573efc8b194e88f5309948be46838d063d1a3d2c04f007654da3cfc51f0aed1e76215908d156d1e6e38e91788f33111c9bc82008f2f1c5c38d86668f2b12cc9b284ae8f27025452947919ef24ef423a478f8c124b1a3c6c2f10c3a3c3a3c4c2f104f11e1ea7095288f0714542dc90ac8f030e4485d477f85e2187413c477d8e6616ec3a8477b8fd22c623bcc723296510ce219888a8eef1dac07247719cb600ac30e92d281b3177c76f408381b2020a3b6cf2b0d351da69828b188ec71754ac3475b85ba550a343c2ed0d3d1a0e93493288af31b3c8a5455d836e144c7cd8cfe8a67058c1a4818c89bb030472d84dc893f127c51245079eee55f226ec7431fd2562225dc0c1085d127e20f8a1a81ab03546c24083893e12ec04144b98a323cda219c8231b79047e2198a4f0242047c59d443393de26bc09289c087eb2c0c8298af483d736dc4238725087e13ac76e85ef03d64ada1decf0b24950e9e50689a907ce29121adcc1d0d6a307a15cccd3270e33520c3d13b0b9a061a12ec2cb14c20c6a10cd4351825061e28f91fb227e15d208ac7170af104462ae913f23f504064c78c4e81bb1c5c38e84f6808f1c6c22c85850b023d44231949d09ba45f4023838904e209d41c783930d46045408088fd01ba061c0888baa830f16142c08f5108c613748be804707120e3c1c9871b293a09d43518271022a040406e88fd08b2440c444882b024e0f6c5a541278a2a170c2a441018e361c5c23394a71ea2118c26e917d1e5211640938f85239a0404395874711123c2c0c38ba1174e08645c64187a2fa061c20f8be917d616ec4b78bd6830f1d445be874f030e)) (q (ReplayFast.packedGroup 6 0x6e45bc820124f227140908a1c83731cc43838b9b138e06e450f4bcd881e2f324dfc9bf163d35c6a118b149adf04143604d6b8d4a4a2a6b2c29d1ac92f2e6b58bca9adb377c5914d6b882628f20fdc1fb0c0935a60a08e20898714542e184c29acf244c1d54d6585de09e26a8cd511169358e2098a76947f2c7c20b8a3e9aa30bbc6a84d61965628f23e0c22d0f81357e04794aa974b07445d285b10e3a392a5d2c1d10b65046608c82d4839b006c4b088f505d607340684a73827a3eaa3bdc72d17490fd63bd83f4940329cc5004d5d97060f6c58f4d5983a64fba6aac1d329f1354e28f91fb0b5a44fc884857a815f02bc4e14d51853a4c226a6c71d071616520a1c3ab0762050c48943ad846a08c42bd436986d20eb26a5cb7108222aca6a4c3e113ba272c4db928713a11b06ac286c115592cde1f08a1a815f27744db80af13952a061ef8a80928f251c318871b166d2e9639787311749276e1f089da994b0d9ca5f8ca50645351e1b393d31b8d351621f8edc96a316dc5a84ad395a6105459149df970e0f844ef4d4387620eac69bc389168134b62db87a89a531cac3a74d238b6e139481a4a73883229ca68dc3e113b1344ea5a8b1c9a230d9c1918bb7a1a60b6a4fdc3db163919a65db83e113f5199e505866688c31b24230866899ff00e41054cc3a4ea330a67bce41029933ce4a4820a99cb1c6c034449982e21262671c521169d290e2628a4299c32d942d64cd58fe216b2668c38d2991333e45a8cba821b04349214ccb832e0632663c6171681330e155833d063932fe309844f175532f68d18b1499771dac5ce4cb9841a1bf265bc6151cb932960768ca4937b04844de4cb595060f2a658cdaf1c52078c71b4a83a4ea2a0c34e4ca59c3603ac7f34ca382da109c1e54ca1a25a0f2a64fce41035d2d3e3a18b4e993b06b40d7805f278d324e4c98264990b1c6c6424c87807a06ba642c71319093106a678c40990b0f441e794bd24cd31ae63084b698d311241f9862f18cf185c3b54c638b0203da630c50109f6034261cc0bd019a09820fec1fd13b5309e23e9450959b2b342088bca984b105c09284d08fa70d9c9b445178a2e1f4a604c23924052fde5d9879497e7498c18e432b8656104c20c8abc97e34cb41e544d9a70213645f44bef8a3e37fa5f5c1ad036200ec7994be98a364dfa5eec8b50e3d19968368664977727c41f38066976702e47934bb18082082a5d7c51b0e3d2eb65ac802a975722d43484ba9a40222aa5d3c19d07a12e8e177831c9743109421380d0968305245a04b9596ea2e3e45a876b0896150a5bec61b16f92e362f1822f0b652df638c8b758ed614f25b9cb5927812d7e25985ad010e1fc2458c38d1162101a5acd5190a792d5e115857f08aa44ba5a8c47b22f92d2e1b382d2968f08d406844c984aa13222a8c45902ae15425a2c5cd28552d0609a802a967f170c28a83cd07a2106c0ab87c896770e4482c47b983921ee2595c41716392c9e0b4802a862b5314370404f809e4e920dbc413083e2df42dd81b706290a462c28290961f15fc8974b0d88323a423cfc5cd0f3d2c262088e90960f02541034afb8b7640da57cd1d707ed29de0db8af894bf297c04a8a7695f322143f1905295bb095410281dd03592aee36686cf01a12abe9318300929b1c8c4a64aab90a2216ca664a078a32281a552c1411f6d2a8e0ff802a951b0d7c1b280d0950b02ec79f4a7d817a033412d4a77a3b214f428e88339066082252fd1d90a7a150c28e845514be0104419456d8ada340252fc6d508a9296e528802a94af02546a647ad85ae1eb41694a4f863a0c840758374949b0b5c169803d0f59087e38c821e944b0b4c82282d694271c6466e47a5845a537200bc0170f491fee00b87fa8f6f005c3db47ff802e1ffa3f9c0170fe51fc600b87f082d7005c0b547f9802e1fe23d8c0170f61058600b81608eef005c3bb4771802e1dc23b5c0170ed5137600b84dc8f3b005c3ce4403802e100a508c01728810d0e00b83428407005c1014273802e09ca0cdc01703350b8e00b82e2852f005c14b4a0b802e4dea503c017231909a600b82689407005ca0c43fb802e0fea106c0170419001e00b800693ef005c80c400b802e002a051c0170145270600b95888633005c18c49b3802e55a2348c0170d2126be00b956692ef005c8c24967802e36524b1c01717b9258600b94f692b3005ca0b4957802e3a0a4a5c0171405252600b8b0e928f005c7e540b7802e02da4a0c0171ba5249e00b934e924b005c818491d802e297a489c01715b9241600b8c2486ef005c1bb48fd802e396a47cc017211923d600b94d691e7005ca1848ed802e427a472c0172461237600b924891b7005c84e48cb802e455a461c01722f522e600b90c48f17005c3c540d1802e034245ac0171e0922c699683ce91533d4433748a3a26e16c2450c1392421168604a917f041211ec2d040378c3200da44fc7652a7a1b8a2cbc44b10d913f600b91ab03a2467c24684fd1f0614042cb820d05ee1a7a44ec0172356074c8cf848d08020d0c34f8f4b0a02226604384b2912b0bcca63807280b3005c02c844b257d221e075837290f721ec20091aa91031384863487b891a013434f861921fd21ce8cf95270e3221ca027c04f23b121ce246804d299616c2015c017005521b600b84552356) (ReplayFast.packedGroup 6 0x2e043968fbf1b6a2fa45984243815e092457281190612090c881888b1112208c4318f0b12720f9a121c6bb015e0acc1829103112222243b28f0b1236247c1218b8692733eb44ee8b788d771d54184cae5023202bc184810507cf352c146430993b62b920a4c9c31236247c5c38b7f02922dda146c97b1705090e354874519561aec9ee86e0815f02bc50f4149a75213bc1198929042a1b9ca22832d048502be0a48731015e2f3c6da414986120524572873107ce1d1c4448f0b11221d9442f888b10464c541828119056610ec6c0828c88431d1c44887651116208c21089ce86132b9494e8d42815f1cc41f3814904922b9408c8537127236d449e87310e8e2224785888b10c6208c3f28309015e27761c38fab131a046c6de8c3686132b146108c1d0e8a0c243d5493d820a352249cc5370e621d1c4448f0b11221d9442f888b10460acc182828d0843362c98a428d8e62308449c893d183a1d1465586bb08420a349e780d293b74a740a149cf9832308460e89cb89e2034a4dbcbcd163d0f9e0a486771e9a2b921ddc9b707ce2ab20a4c3bb02920f845e094828777346c0a48ae502321cc408e83e113b626dc4e5801105c20eea0a4cd1b15ca052439887210e8e222c1f08b371eba4f444e5414995ca052439883e107563d741c48d890bfe273a1adc36706b6481a0a4ca1d15ca052439883e11a3627745e08db493bb03e497542b18d4e08ca0a4c11907560ec41c4814913ba1eb478182b106be2eda5f4c3871116214c966843b10c604646e38d4705ba457c23d83111dd62224785888b10c6532460649dd8ef619e24e9c3110f99090e1218fde849309245c28249143d251e33b8d468ef70d9c4ee45cba53a251a206c60b147210ec13b433d867a0ac21b8c5cb08190926619877b0e8e222c619872115ca09241b88b7916f62e0c288860d0d6f54cc43f43718e42276c1f0860d13a2274c28883711eba272a146c60d0d6e0a3255fc8b505de4c223bdc77b22ca2b92559cabf1a252906353929493bb0c741918f0328851dee520877b0e8e224442f888b0e422cdc4ee8be92aba2aca5f4cae507560ec41c3814917062e145bd877513be0d9c5f449dd8ef60f844ed89dd13a6183435a8292966f2cdc4d44cc7962e2c7c3ba8b22972746a4ab78cc72691012e9568b930c6a1c6c0254be597ca30fa6b7cd6f22cd073601281cc9a9f184c34149058e4e49aa264c585099120f6948883c90834a4442044b98afe12e2093c735024d0d7620a835c85c7009c1714537920a4baa086c5370219204630d8810903f08b440f47fd867e3cf2330c7210ff90ff61fe86608497092c34e46ff8e4621f20fbc6ff03ed0c6603a831885c7007417140599b0e01624eac9d51a9d26bea4f89ae9af7357462a4b93a53a09ca4d9d49f13652586a4f89608eeb1ce43ba4acd882a2aca55fc11d0d8109de8c7827722fd290608c8ae4945b010c8864a09941210642088a2c94132afc2098a0882330464a418fa723063d74941866927162f2c3cdd51d0e0e4a22319cb41235d04668949483023218cc5c981051a961cc4a4181190c662e4c0828a410f3635eca8e8fa715991e6ea0881470f36352c2a08731087628e44828acc8c67520c08c8f5d04920cac7d68d7b2252352c39887471116208c9608acd0ce6184c3198d8b8876360695185309af72b142088bc2981f19cc9a14b939eba520c568912917252f3e1f08bc1935210644db4bb5943610645594ac38c162b0a5c9c3e116632dc42098a1a95a326a420989ca957b4e245e24249a90604647ae832b148209243a0838505463edc1e683d102624aea124c32b18661d1c445882304922b3433986130c6610ec4828abd08222f0c7bc8bc4957b2b147bc8ac6920b257c482424998661d1c444888b1a960cac3908a390c1610ec975824908222f0c5618bc484931c845628ac704922af2561c51124c22cc2520cad108222f3a51acac5083228d2519c6a9101d27b6519841915850c564f385ff271504667ae81190629279e5e08413146519a65e7841314810c567ae91291f4e303c6c5872b05661d1c4448f0b13ce19a418a8c210bfe304218ac3150bfe365218ac31516f1279e39589e713da17fc68d8bb48cd32e4c3344c0fa2ca303a5c9c55f23f1279e4f383e11725303e894872b1eba3e9ca418bcb1b02303ca8e938a981f3d7408c8d7b181d366638a8a129b0327741f08b84823319d408c4c0f8e56520c3a3888b10a63d747838fa7179636641d58c0f0e361c5c3a388910eca222c40c8441252a13b440684a50d4a116403e866f04ba36026cccf071f4e2f2c89482b30622365618a8b7698bb0a841af82d097170234aa049e38bfa12da0adc44308822e2c4f1815b18b9364601f803b04ba0b426c5c3b107560e246c4910d012636161918d85064136268c791e91b0b0d7c1814be9863a29845f44d7ba53a0eac5cdc71d17352fa61d582d121a6401c18d80bb01b913665f48493019a055426c4d7986be0b4a6bbc4430882278a08cc3670232434c1914bb7976e0c6a6bac71f0a6e40ca6b9c09100892006060880097370e245a081ff1225287e1f089dc943b0f844e843158e621d1c44887651116218c78c860b19561aa43a29513083e0c524e2cdb718291fd63fa8c14815f0f8405741b98e4221f442a886711161d1c38287070e62)))) (q (q (ReplayFast.packedGroup 6 0x160c242847f0e8d27ee01a81e5135a2a5c2428fa71aba099c8c749b784a6565a0f2c0150e6202bc4fd89b703c92ace2c0912e8613459c18449ad935a1d5426c49ad935a251e54b8fa7128d2a26a008b18935b2a240578015006a26b418487311ac254744bc4a89815e00544dbc5810a3214ec21d8731147227ea4d6c7311f421d544d68095236232345ed8513140a1d1a4d6d29d17de450c46d91e8801b160c89d85cd001a40d24c0c3df151100d61848981002a02bc01a85830e6226dc4d68ab315fe3d744f387471116224441187650d6e2b0a59bc7d71eba1fba57fc5cd1eba354a559c755006926b64db80350e621f343a388910eca1d5435b89ac936f02bc8c180351302005439880af156600c43a385831116208c43189b708fe2b0e6108c1115fe30ea23fc8891e1622443b286a908fe348c37049b7a276173428f89b72212292a4dbc98d227635b479289b69567086439889fb1313110451c4981930200d400a80af1ad21d5439083db10ce2c4c59188750d6d260601a8015161e10ec0578fa11ad21f341fb8755135a1adc27688751032128423e8bda862b3d749c540358e6202bc18a8035156626245618db50e620cac51a87471116208c4c04ac3931200542fc80ae931300d426cc731081b35bc6da4035815e0c5401a8a1f15661cc420640358e6236d439887471126213444887651116208c40c8ab3060a0c5400a80af03061f3442784d912f210fc01a853089b31f3442784eb015e160426c85531f4e254451f84970a0a034c771847d1875213e4c48b1a806b29942759247094a07b401a44d9909e361c097813f0eae00ac26c94bd05de4ad255ecc0326c2301a559c9d306292a7e94e88db2a7e034201ac2150069274e0188756862b1cc46da8a9f002a274c057831513bb3d745e543158e621d1c44589dd1eba0c524eec58113b92a7e4e98a7ba30602ba4e9c9d30e6227ec64685ff2869274e3988db5015e00547d087310e8e222c42989d2914309544504a1f8282012a4eec721028254cc4ee49819a4e3eac08d813d025a14c44bb898093b70eac4e2c71b07160e2431a844d005525467d3867719491fd6851912b0645111633b8d5f22ed099e16e87aa82ff04ec9ce89db0ed503e621d91ce802b1cc407c817f002a1114133840c8ec302d40608372888b11142a946b78d524a52356d56f089254a4a4d8b8e888b00543568fa70e620f6c2428d5d162e1a9c1c0c60d0525005600a8381088a30a43f48c1b0a22046462495331e8111161ef8381002a03e439886ad0e421adc9b884450a2227147ae8abc8d6f182c60a8c211516046460e86a705251ab63aa817e888b182c35b443d92a21fd21c0c01502fe099e14880ae802b1cc400a89fb03cb5474646401593f60f6c4848903120e2c5c07c8a0d07be05fc05785850e621c84ab58f190e8e10ec2208445087a222c444853b0432214c5c781e504ce0e04586801483cb182c3128f130ec105fe07c873102fe1ab40f2840d8e421d1c206888a943b0cac6da440d90464c547ae83b10876046c298938b10cd07963a3888b10a6103441181e51b691ab60bf9283015d012e94e804b075e17062278912881b30a49678c1483cb0ec47ae811b24124e2a0bfc0f90e620f7c1ed91b1152e283458b874711162244411885f02fe27ec2068fa7191a2874663417f8e421d1c445955d155a224c42688910eca240c48381e5090a13c47e4817f113e1b9c2f785c10d5a3fba50ec88b0e42287c43341e58e8e224c426888b106a214c4488a97015e4b3c9668b0d1b6a323421d8aad03ca0d9c5ed920723e2473c8f981a50cea287250fca0d112621344448f0b111620d420981e516062c643d485b714ca2c4c3798449294247ca4e9c9d31ac128765868ea115592776305885310fe4b34287929a93b70e4c17789b1881655cc0eb414986ce2e8a07cc0af23060f6c05781490e622a5c07c89fb0eaa1d1c448885f136103e6a8e8c8d0276161407c854293a30954105808f242216144e7c4550a8514de12a813b0b0a538a0a4c3090e6214dc3a3889110be222c41183db015e27440a49183081b2a5c58b8f791f4e10eca5f8cc686131cc46da41498e6214dc3a3888b10c602bc0a489cf061210348c18d6e82931cc429b8747111605244e18c28829302bc29b89d10e621d1c445882311120f6c390920902360c24561814893a3460c64649cf9046046c09c83db162a482458b49c3980a29ac60a45378e6214dc6da493d8a362a7c9c045378e621d1c448885f07b624f40188537152e26c67d38cc6927b1cc43a3888b10c6214c057813b0612182c966916508762acc13b831104310c261d889fa815f0c244e18309015e0fa453d4309815e0c2249cc6131af9246e99286368b2b16442ca40f5a3d203d48c74915a2de0c8235dcf4f04c90cd6a16833513a115b69a491a908430514099897687cf25044f9430987be26c2124d4a3122a09fc5564149962e2c4c0548b14815f02bc0a48b84848715b48f44149815e090c12480af02922b9408c828d97062e1c7df86a70f56224416e876525420c720a4c755048602bc0a4824995ca04645da828c829302bc572811904920c2418282b317061cb47df8891112610843b2884d17260522184c24915ca04640578b8717062e043538fbf113e2242124cae5015e090c08c89471706) (q (ReplayFast.packedGroup 6 0x24b20dbc8bd11a222fc45b81b7119d1076035807500ee063c008841d116d271e008847282b7271c7ae8d4302b629ec1d88af5085600544e4842b04be49fc4e6cd3f032638c24e4c011137227344e489ff19da499257cc325075650f486f87171a9a02e40bc4af58076443253dcd430b2105e6065817915862dfa4f8c6f50df60b6a0adc15b138f271c3bd875688e711cc69f418993e2064c0c48d0893e3379c0c58d188ef71dec33a8ea0938f216486980f1064526b63918bd080ab10ac4f28055002126a66d289a88b2b19d48c886192a0e1b0c722458993fa346c4e34439a0c61a6a0bcc0cb01720dca0adc25f07620eac7ae810b0e3a1c5c38d83890856350c88686ff0076056c1a3859102f250f47a8810300223ab469f846f1d6105e6886803b0b2a29ec561932f2321056e6a186ff16b60ec4886803b1eba10ac12f8179287a162408180111d5a38c46fa8be5135a10e40ad49ad8bb627c475c41799a860ec4886803b1eba0eac1c4871b0e2e1c740858af9017205e457a84391eba10ac12f89ac95f310ac12f8af908722bfc4d6cb81002214142c889ad1d6d2e062c8810296ff0dccaa64affa63a44948fd4af9822605e457ac59123a1044e06580cd05f60dcc34e82db02260b42578c1c100552bae17d8008959b22847ad86d8946348d42d74859a00e00ec1d8405583ea0152090c66110b223644e68be7146204845fd4a6fa12629ba504ca6919822fec6b18bb88abb2ef450491930ab92b0e16d865505a127464e88bbc94f7164493485df143b28742bb4a799fee356c0bc46859dce1a147494317883201fc18b44739d6e11cc75649e594f2279423784731d5d29e67558d3908e23aa2537c61912fa00aa516c4910859288e30c8d7c943f19f43184a1d819a437a42cc85915e1281617f827893f700d488149f99d9e3bb42398d56806f1b0c01b446584fe11924f2cd3b08da34f24d6c9ad13f213b44f249e9a8d60cbc9df49d199b629bc5ff89d11991015668e80550312343c68649d18e46358a4d6c4eb09e227a24c4c07b1acd0026004869c92533d4432791a091431a7434f807b0cb90afe0218cf6818f031c15d82bf1a69031e0638d2e8abb29bc64c8bff0aba3322261c41309851a163428ef690b32b6c3d58ae8858f0b1c16282bf1c7d07d60c5885903e9015602a81f490b311cc2378e0287f31aa41fc412182421eae2219379259d1e7e2758c768f37110c8fa94208e634c5437fca2d07611a26392888310ae110c312870b1ec918463a1858302e21e7a29bc97711fa4b4a23fc44f028a473a1fbd27123c61d720fdce21161e44ec7d285cd07ee56fc0fd438191860af2146c85310c64b345cc868884ef04ec4e841f794161a42069c72d0e5e30aa057c72f0701012e0fb8db4802b00545c2801504ee012c05780d3262a3d741d8843b1662046c76e8b7884ef29ec025c015009609dca41404b81a6012c00a828c86ab10ec06f404b8eaa012a13bcacd15e902be02580af052202bc02580d3002a09dc37f873084ef3e8429b40d3802a2e0413b8355002a11fc0698b7888ff012c057827706aa00543cd861108fd1e6e00a8b790f362ddc38388588f3754745bc4611914204746a5427784ee0d5602580af05220ed400a80af00960d5427787210ef2219c21d888b161e367c5bd43558b0a3e8409d8b7b06aa150a158d56f2692319c8d4404b815e012c00a86112905034e6da87070762046c268404b80960ac464680d3152e36d42f2872d0876303c6ae4731952e3e9c4bd8d5c81a72a5c8d88d6f128e3e9c2428d5d01a63efa158c04b04ef32343cd83b48097012c00a80af04ee318c1588b7b0cd31cbc6da42b188921bfc6b7813b22fe34048e78a2284ef0ed400a80af04ee1de46da843b0e5e2acc5bd4277809600548a9886310a62e046b7860b259a10ec13b84ee8097012c158801516ee2de421f85e516f10ac600a80af056218468c1847f9eba2cc2158c47f002a35bc5bf8a97286a3e9c15886111ab9012e025948285632a5c4a38fa7090a0ac46ae404b88fe005405786ff027619a4018804b051b2a5c7d3828c8dff2ed450f84ef95ea105c50d447f802a02bc277847f0dfe1c84441885716ee0c445c046ff8dfe3e7c59846ff96ee2e048ce8b7888ff005423f80ae8cd304146a5447f96ee11fc5c044ef802a02bc5bb8b8115ea11fc50d841708821de223fd19d16f23e846198988862b223437f421580f201d405a80c114f1005600a8215062a1cc46da8f5d0cd10ebe429882306b71894196c70b0a5d0c560579183042b005457541e589de08cc49493a90dce511419682151ff900d62888a04802b00d400a81e50e6228720f2cf5d03c900d653d81e4802b02bc01a81e5002a4a7423f8119a53a0ebc101871b122d005605781e523061cc400a89dd1b690056057801503ca0d6c2fc918302321cc4a8e41198e42306c61083df062a2a2c4418119113e1a9c60e435b815e00540f291830bf20f7c057835b0f3625541d8847f827a359a1adc72118360c54545888302320d6a184c43b048507960f2847f0611136657c8b0e88ff26b400a8731015e11fc26c81e5935a0054057872103ca27ec561858307be0f6c54b8485141a3e9c3548d5d0da23994aa287450f5653143af4ac38e6246c454b84851f4e1d1c6ae80d389e222443b280d288ff) (ReplayFast.packedGroup 6 0x942924997819a124a4c4c581237925fe3768faa92bf1864aad4959965e408a490c92118b524be24580d0825b04b409e802a925b2aac70a492b9826316423e8c3c924b355c0178db092430d4c56a48d9a8d6550a43cc72110f1235613f89ac91a31c6434d42ad855a27a4a5e48cf916a2e72463cb9d0e32287a45fd3b11879104e522841317a522f61bb84b2916f0bcc4d8488f93061bac4bf485997c644b410347ab9902117464a47938e4643623bdc5c323011d2e14d829f15d51cc631492450c12337a37fc2f100b51bb6aaf803f04791b66529803f0066025c83584ae828755840a146618032198236bc45d0dd912f625e83ca8cc7083434e466188ae22ea327cbe30cd616ba0b3c1670f5d193645080790055190633591be8b133cf4168456181a636d2239cd8708e5004689480108abf182431f455d89c210b2294c6e1051b139414641678e32059a02ac05515a9127e7a9926922f911ce32e8bae805b27840168a4488df284437e42fd81960bf4ab9441d8ba628b21f0c243087619b21c5c1c90cb90cb62db86a50f650806223832d04010e2630d8d6486b71014ab9843086af3d4c872869a864b14f48d7871523910a461488ad4848f19dc8bb417d8c3a05f20dcd0f917ed007e00f85408317223c25a414d802a1b4493f814c82fb19740dc80791141004612387551eba00441238143250a02d4192801502fa216403586d1085649fc24188d51bf6062c6a04325864a0eaa19ece871c9e0c3c6d1432580221c6c3d7814282fb3d740be429188222f4a0bec3ab052200440a190930186030400a86d702f90a4638e8325002219cc8c18143003202d406080c312be059c42c84630b1a115c0ac85091c5a1e4c00a86d705210c967ae83ab048e004438e835b067a0044123873f06ae0e240a18325016a216416b923723aa00540be435b82ce050a1abc357048e19cc0088fad028649f48ea811b002a26844bf87ab132d0d5e39f82470022193c192433d8272160c56e432587121c740a1801900ea01ac326892485cf033c860417d80f601e421589a124fe05f2148c0790856268447f8931134649fc90a4247848e004212dc77919bd091e0a1892f292d08964418edd1eca215c29441f5817602f436c41b98da2197434a80c11599064e01c81a7041506261a0837282f32dec20f8bc482cb017c12c81b080233d74008415b91561d4204cc4830da219e475f405b81320c72008c05b0022493c94e8d66829b19e4331411182f2064c648405b80b61d54008842b249e044400a814d1f4e120c93f83ab0da2359c6778379134224c446c88fe829b0044088801500b60a44330927f029a0a44330832b10fa209442a801524fe19841d883ab02360de40ad844306b5057616d833d05ad04461d883ab027a1c7438b871b022105365fd8bb919b60dfc0ae405b87560e2438d837900220ec409e812d0236016c195814d1d921984090927f0312056c57881650ab9064e21f844318e1062609e812d128210e20bcc4410886317a0a6c3ab07121c6c38b83790e3a00441d8813d025a016c215812124fe05e40a6830115e23e9c2ae84830da2256474688ff05c224c20bcd27f06561984088815b10fa2154578855d259e28220b2c35702bb2fec46c8ae882b7059456d414d92820d1a090c32b290504464c4834680b74a0c008405588322912016c23f188d007e38c87af116900461d5801110b202d402d891280233d7400880bf016a096c035801f0206231a00fc01101860064012842b017e02d412d841d029a007c2bf84630a7201ac03d807502b6015425a8508802310ac00f8d43022200b41d583b10ef61cc438e838b221a1bfc01f8121002207d42398ead1a7e11bc2c48eb11aee062479440118022040c1128603096d0486886803f0dfe10ac98e8121287a437c8928fa5017203343028509064212d4529869702ba27344d4415d8856004424f8cb102ba1d2c0c98e3a805b0ec40888d43085600b437f94bf181e2d6c00a86d1022749fc2418ebc805b350c193801f0226180c00f87550059059664c88d917cd00b621581111a862be4081801102260c9400f85e702ca13fc886801b005a00fc1598ead1c6237d469f824708de3694758817903a906262fb8575096905960888d4315f222f2089c11113f205640898a7d02424f0c7ec82e71e7a0592089c1111a8610ac00f875515f2040c4e341119a86007c089860107621bfc1d583890e621dec00f910d007e10ac2fe8321096e0c8c1af8303022208940c48ad107c206e44fe43e195a206e434489ee844b157c93f81b9271646744f341118cc21634215856121be044432089e5019a19e4008927f07c212448a589df16622ddc35281f08227007c30081128243089453c41138762350c39882891a86163400f88b70226007c2fe8055096e12bc5a18ac31ea5044e192811b0756437c08883790e361d5405c8113002a49fc09089d0916f350c45b88bd82360cac21588bd031206e44f78d4513d522f60dc927e916f1634192842b003e4c741d5856121be3e9438d80cd092222dc00a927f13ca27c4a5848b7817210e408941f59bea062c69f41b79d6e34fc2388eb082cb10ac16d82d10cf23c6c32a89e5002256440fa899882b71d5400fc25f02b602d4693880110b2107400f806b018602fc12f85e1036e06240b289211256))) (q (q (ReplayFast.packedGroup 6 0xf54599423393a2010c1ea814304663e542b991cd0e5636d45198ad28467274402183d5081a47340a18b5b08762db42b98e9b0bca440c2b08ad30466269a210c0bd2452284a206c0430c2618d4021814322ce274421d8b8107ab473433983d50546534416b80f10311010e0a18b7f008600c420695950cae07f43e184210e5a279446b440d96fe010c20689d1088a274c01888c6888b04ec93e8a49089e23f401891710c2a19f43c48ccf0ead10365bf8143088a56540fe872d006210345ad87c311af203c3538537992e2c82206c9d116fe010c22281430062279421d81fd0e5a56543a3889110161d942068bd111ae2d12206c1fd0e5a195c29b840c93cb050c021843b13a22dfc0188ae7220622443b2880b03fa56545a28bb711af27d49dc444595d6050c0218b7f1f42274422288c701a61032222c4450286010c5bf8fa113a2279406986c11b691116575804316fe3e844e881430cfa45c44638d6f1799010e0218b5b02861c842228b33197a56540fe94bf0e5a1d1c4458823087e219c29883a316422c8c353880e888b010c5bf89d1088a00c43ab891b0c6a1c4c31b8b5b04aa4a1446b8be7025605a4aac8b3a91af4a1412a8ac30c6911160218b5b028611146b79482888b010c4e88b830286034c4e88833071a1112419c6c1290511163a3814300862d6c5dc8db48087010c21d8b7f0286235c5998cbd2b2a07f4222872d0e8e222c44888230eca14c441985e507462c845208b229067050c46b8b7f00862ccc2228757008618541ab8b7f147610ec0a188d7166611140fe872d0e8e222c41188910eca20647bb924327fa27445f28601106627a246bc8d716fe09545d88452883b3de4298936107462cf2021c143083a10ec5bf89d1008635bc6da872d0bca30722b0c255169d010e02186c1087628b412a8b4f0ac12e1e4a08cd4969f160c0b890330359010e1c6843b08a6010c020820b04aa440c5dc8a2c95d700c45bf441d93a22dfc0188143083a1b0430a917108762bac516c5e51979107620e88d793a62dfa20ecb7f13a2050c3aa843b083a32f4aca81fd0e5a17945c38ad2883b18541ab8755071a10ec12a841d11ae034c51680bd24e2272408d87471116208c2988d711b69288600c894914412716047938c8a6f113c28c857f169e14da463c6d104aa3e84952813b098a161428e854308ce125c227820b00ea0fdc4678fa3118e271414d8abe854b0a9466149c59f9a032ca58822f13892b0e30b8bdb158604ac0154bb1826e2ec25f3c6351236185c4bb808f1b092b0e04782bd06420c8c2008ac297b7081410581c7011e25da5dcc8891e16222c43189a5299226fa5c3c6af101d2d165dc8b1693cb55845ad844f11fa185451d8bb513c927a62b08d6d17b627a2419c6152ac22d145c3883297cb082c047845295d719f49fe8f770e962bac067933d085a0b4402e894091af40cc46b49e993d2103c5894bdba52a3f3c5ebc6a527652f561fb820a96ff050c4e8872b16fe2e8a5e8cc2d185e30ac5208c04952b2a541f28b1e979f034c5d14bcd8cd23a225e5c7eb0ac1242648483e511e12b9eab08b5b196e2b9a5e2d1f1239e1dac2c747f98a3216043fc4bc1a4da29ea3c4c29b0f112ee65918b1313ea2c7a5dbcc2f18564f5c6024bb585360f0a54cca9916452e8e3a3888b1112218c7858b851b692dfe0a18b7f17462ebe3f59482974727ac5ad476d945a29f42e9860509aa1db25c3c635008205aa5c2d1870fd6334451f4b83941218d25c0c5e516d912660b88583035d1076968841d09312dfe0a18b798e562cc68b38db495ff1d5433e4af98e32339257ac519169e2b9e227853695b7119c24b84e293ab146c4ea4a1f8cfa287a568c01b028a20ca566c301197d2b0e31a8637289a00822b4c1b32b0206a2274c2ef17550f563398dbe86030e3c27442ff8e823f8c7c3830105fe3c745578275019e26141ea856914250b965308631297a0b940104aab8a3216043a1817123a129ee710822b0a3215fc5a7814a832706940c94a7985b645dc01e8636949f05c40d79521007a4bea50fcc850c6128260b885831a9d27fe390872b11c527564ea8a3093fb1d0c9f391be93f31054a4149f189da1d7a4f7c2f9016d2796227891d005614e40e38ae6914700c445144218c6a1084524423391221d9444588190465277e21d8efc9147050c54b80151f4e484c5ad89d10892277c21d8615028627943b9c48d1a0601cc21684e1019a228a125c2f3049503563b980d489230bc43de90cd0d9a12424e8c143152e00540a192131f4e27424f5d55f008208f24f4cbd51ef22f5a4efc01522e2050c4ef8673152d277e00a917113be19dc0a1855281df55ec07781ac90df206443749df802a2d6c21d86150286277c4f289e9091a340c21681f509aa1e524f4c14313a127966ae8c8d0c964d7c7df49df8286005430a91a913a3440c44887651aba12149eb9434846721bc119847b13a10a9693a82a5149d271630284e31185050e0a1929d075627141d58143253a1c6c31a85c126ae0ec24e8c6a52341273689f906f02a92726867820a93530a9c1e14143a25226a40a18014938f0a9c274947916ca26c60b6918a93533d7409040379ea200da4b9ca8b07be2de2490c2f10495223e4908a9a898f1cbc26344d1911e13446da872f12e526664bb87f28a4b) (ReplayFast.packedGroup 6 0xac3b58781035230e492d8223233e0762566c8b500560e440b4812f17c21e023bfc01101a61d1c444882b128a0d9c168805f00ba2e8c9b48acd071e1dfa566c8b516ea06940cf83cb25b600ac4d38be30f0125166c3894312b6388c4a24ac390563c2c0698c43185a314482b85bf08ba106c1c1854e82c710bc0b143e181a632f43e181fd0bfe1d1caca888b1122214c3b283e0806b31146108035185d2af644887651116214c60e83e11841270e0698b150bfe2c4a31ecca71839166600880d30e8e222c41182b3138618f443c92090746166231ecc1d0c7a3082556ccbd233a5652544c029071e0a6c96c4a81a8aa13ba49dc61923221b0ca83893b202e122c4a4438b8c3a1a721a3c7d702ce123428d8f57068e0e2c5184a4388ae0c9ca804a2180ee03040618a211175094671680111a0227cc24589d704a2290a4ebc0952422275c1034a77a502277448e8a4985e2463a521c8c3151a0bb49534289896e0a241054a4189661a6c350808b0f6d28de0e3840a9443288422b4a33891a173c2e884b3011603443e88a2d8e3219740e491aa8abb157434d4a1b812a03d48c791e92422081c17682f1287604249768374942706940d39210941b083c5e147d7a35a1c643eb493b90da27fc44043f990fa24ec4d6428d8d5247e41fc828d115518f688188910eca217c44588530e56182433694990d5e11b431e49ff838e04ac10249ed8916135425749dd828a54024ebc109248506ee9218a52814706ec051945b13e5220634e82f9005521b609b95008fdf0b449b190d309691f5e2468d032a4e072c5d28880802f072c8cb82bd002d13be4f6895680b31234a9840338e4600cc02c80110fae3d7427787ef07be2a0453b8a8e89df0164881888b1eba27fa1fac9d72525016601980150096440c44587e500b20f6c50683f5161a27d4556405989de520a019c04b0c42284c00a8a2d0022286c5728d870a3624048d5886d13ba074c09f803300b128b67ae85529437004400a8a130e56012c716890116610aee15d91e094271cac5d780110fae1fbc6da432d9fae0cb445349ff8e462dc49e88a1a90db146c8e781ff10d927d61799369047a01d404988f912c20b9c075440385e647fc8b684090de2100a0f0cb1b162a2c640f08a0c8d0f12340e0851f2286419c8cf822f13ea12cc0468967041a1a1a4fac6ef0d0e31821fac7eb07e9165e2cb84fc93db0be44b049e9841a1a7a4eec51b0b2e3e0a4ecc47b291d26060498322926b07044804933aa3e2f5c9554901891a01cc44a8719042d07866de890103c2476a326c20d0c99213e4c08b768f9b300c2218abc877b482c1de8850837f10ec4c4412da33a2cd2025c043025a302c0258043025a27740df43e987260f0a0dfc12d008628f4595804b8096010c09686691851012e0df8011009604b402183e9154a1fa21f4c043025a06fc0088a9307d227622e3c29b27d906fe021812d0096171c1da91990b6e2d5c0df8c3e8b8f010c096898e8097010c096804b04d7004489487e88097010c0968a3d18362c740928b2b009504b6096948304d644a43e6426b825a44a4a41826b109e171a250c5c3094121e639785fe909f520c3f59167088255ac4259187040625e22e3cb17082e28da135d48322ce1fac2e3884f233a25e4101918709d617a413585b708f611f48be8a888b8f520c021919d16ae25e22ccc721126a24cc5898c05181a30443578ca713fe46046bf88790506171c2e4859893cf300c4398c0493af0e744d644338866440a4bfc669162d23c64eb8b1a8be328e47ca42018c321a42096c12d0402004459b4201802a04b410091670fd6080c8ce897884031f344f6897f13cd04b6390812d0566154c59783df16ee226c441882910ae0ec4941811b040225ca096c5f10aa63d7457b8b2f13fe1a947ae801511e204843de812d076117c600885f10431279658b83db16f52746a4c846d267d26a6304885510ba2c1490549a781960d14331490f850626b246bc4411eb1231e1419412913b1a944af487b95761a72439c443109511961a9846486fb0df44cd45098d5e0a4a079c0f30a110f0e30e83c283f715fc0fd46ed8c361bb240fcfa114850c0630d83008fab49f46794789816a2d7a376c3931ac91b7e948802a842f227443d887280df085c037463b819e1f522b9c5731825156639a855888bf18ec40f440380ee100a18cc67708bd0a4e397829281d703ac18c46b785ba1b7a250c515258511d621d87fa84070bccaaf89eb0dda006c8e78a170e3625d48d241318262080a188c2f322e655cc55d800884671e3c53284eb08820c442dd85bf0942225c23a40438286010c8e6804f1f4e15cc10a86130c6a27443958789046615847ca910311221d9435b888d9ada36d2419c6b30caa4fb23c4c9d10086013c0a18fa70ae62ccc3098635087618c45b68e9b220605c444588930fea208c4268531023606bc0d485830472491c5b5475d847215a2074c0e91c3603b43ae45e5921e4e122b0c6130c6a4b842748acc8467184c9708445092232fa027c14310662744021823307aa050c4848b330c261c84a699103111a1584027887c8ac30e343098b5b135232fa206cd870a3647c43298cbe809f459c6b786c1081a04ec02744459b0e146c348440da2ce35bc09d82550b0a150c5d88bd48467010c4e881430466)) (q (ReplayFast.packedGroup 6 0x34c294813b0eae0d9c6af87471116214c00585d7166e4b3414d8474801714a43ab8367087a04ec009800b24224a9c12782ed18c232e2005c5290eae357c21e813b0c42002c8e790b52a565214326400b9abe034c3a388891e16224442f836700261884169832305160a6c3fd94850016043c352855f18821d322fac08f15a114a63919103111622244318f0b0a522e1443345d7a206224442f8ac3185a0a2c36b8c508a53440c445875706ce4da43f58e9089772b34015829f1675078602e8ae48027004c0f086211ed9078689480131666004c25d89090c4214a42fa85d70cf62db4221872b220628e444588931f2a214c4118835109a18643618d0303d214c4385811b0c520e9405581e08beb05c42c0867b10660e3c47e87f90ed6321a294c0130a523a242f4c87316d9175e00980588a53004c48485290e8215947448b6b0e5e1d1c2df8fd51112229c352882b0836140c2b38f952ad610ec2a0853b027e066447e83ce8acf18643de8bab0ed607fa2b2c5731d122dac2df85e88a531884009867a8977004c310867e851b3a245b589fb16d90a263a09479079a19bc0b690da80b315cc8ce8b6c802701643aa86210cf20a8c02c80130022028c3e1843505121cac32b8743045623f451183cd0a6e106c14644358022028c3109595233a2d5c65e40a38546160c0b891b51bda3c543b184bb04d1016600880a300b20a262d28cbc80b30044051805900261d0c310875706ce4a74144829f0646024c21a838d043a1f4c8d38c610836229c2db845704ca12ba21ac289002601643ab83670646024c14d829f253a028c21a91a702d610bc3358719019a4f0c98f44358eae01641b38323253a024c47e4289802601643ab929d06ce0c8c0498a028147016400980110146195c3ab867506ce07f488186090e5a224442f83230126434c168828b053e0a6c24086430a6e11643e9802b11fa06f60ba8641285d04b646088c51fbd028e55986b3233249b422586550aca19d446988fc80b3004402c8aad00b2012c00980a30cea03ee1b3872b0e8e222c4118323063a022407d87cd17de4b2c2eb88e5037a46d207dc0110e561d1c44588531b6a196c1d0878f0259028e009817100b21884228804b0e8619e4151947928fe46d459d838f01460b3c4e29073017e00aa051c6210cf20a8c009817128f20b444c58aea80b3012c00980111f4223c4aca844101f6004400985450c4219e43e18639088217a4275872b220616ec21a880d1116225c4374013814601643468013051200442fa80a300b21f0c8f4834f22061d1444885370eca159c12842898bea1d54008801300b217d4051910311221d944458657012a188433c87c30e820a8c294853712be1a9436786cd0dc2230c272828914ed17d602c8b710147004c00895950022004c22080a301f719d42fa81fc8147004400984410c4219e43e18741054613b43958435101e227429b4013802601643468621002601643bf8a2116e20954908812b10da2d7c04a86790e820a8c5058b4501f647a462e80a3115222f25b8c68d0ead2d7e16791e8968b032c651816d10b20f2a3bfc095027602ac4e4401380b2004431080130e8219d41518b4504ee440c445885310461e945a7862b0c4a4b34385888d06ca1dfc5af488d85461d04411885300222234168805f0efe2d3c31292cd0e162d7e59083a50a5e307a446cb4f0c551e96008862104ee440c44887651116208c0658ca302da52c41e5818d0f4a08d43279035034a0b441a7888d0dce13b43e6488d8e5622325a7c4430882300a5a2c013167b19d43ab4a0d85461c0c3a08b3b00ba28346a881f6941b1c0c09d8a5f033e23f4a3c49b7827605b43d283ca887b04ec4db40dd819605b406e83d08027004c50680d313ce110421e4a0d80260044310867901a61c8c3a3888b13ce17fc3e98a0d1629004e02c86210cf2357c94e83670eaa04ec59a8b37053e0a6c18e8323060622d43fd80a708ce004c37a86e90bb6138c11b8a9e966f04ec0698ac3147210ec168881f0a86067c0c64ac3a2062b0c4444b358dd21ef422a87fa937b1c745ac477fa1262aec4af405980221dfc02c867505461f0c0259103111622443b285290a6e26f49608cbc8a531aa429449bd8e821864a9a838d175d016631086790eaa012c008877f03fa182406983a704be163c478874711162244449882310be213459a8059197a110ca108487137a14c259ac28b059a190c22e94571a4211c42f740598b1e119c0fe8bcf166a24d402c4b359776176c76b934d1cf91dfe008877f1663440c445872310ce4b044bc40fb92be1b3c36680fa920b1fac43340fb86ee0344546808d01f510f63a38a39111630b44118f79183d019e06980671882182421e8905178d232e4658322965f0bcc4808b608eff1dfc3a086750546012c3ab8b0d00f201ec05f80c1018634cc885842f08c600843374b0d8b0a0a8c3a08b7d1546033c586838d0dda2e3c38f4b0d885e44b40b68b04819f033c1a68cdc960b0a8ca3c81b115d7017447e4aa38546416c5b2838f1975251628d86530ed62a8a3bfc6210cf21d543bf425d85360b3428d8d8704ba2bc43b5808d02d21e049e381a88eff00440698747111220ac02586210cf20d9c4a2877f059a0a7c14d8ba315ca4da41e44ae5812604fc2258044879322d45ba8acd0792) (ReplayFast.packedGroup 6 0x1b6036800b03ca012a0f7d3d51641079612a813b19fe1322036caa500da0794069800b0e8e07bc44589bf10a6482c3c783a1162507be18a874683cb002c0258565032704ec33a82a305ae064c19241af85461d0409d881f0a861c6438e8f1516ca2e9c0cf80cf0416221c168406d8306002c31081af009607945b58e890e5e01b20f2c741054607bc16881e5047e11545d8819d0ffa0f2a11fc13b1eaa06cc3fe8b6483df04ec01c805d0326082c7aa80631e29079609d881f0a861c745b28ba72a8e44ca0d7c00b0c42060c0698679009606bc0368b6a835f04ec0d7805d0326273a0d7c2d705b60a7c1b98f3d2a8d002e894800a82cb05c4907941e81ab0b1406a412d8e8223f41e683cf054e2c9a07dc74102c9004e14583828017004c0058b3301f604b40d782a3047e08ac65e8a4d05ae110c8698ecf13c610d20d7c1e5025b002c599801311e204b415181af0f8613c411f82d705a600ec1a786e710ea4b0465e821f03fe07ba11fc2a30f5907be096800b1666004c47882a3035e1f0c27895950a0a11045268eca825b002c0fe88f11f7e222c429878f2b2a22443b28b33025a02540f7868d0f8507be27894030dcd04b600581fd11e22ccc1598013060a0e9c0968d110f8507b626e8034825b3efc449884d11221d9439684f11f9217bc37086e7099a08ec120823f0d6204b207dc00b1666004c07d82a303da32f42c68443149a3b3a0f6c00b00262ccc07d82a3043e293416b87ad0076150207dc0fb03cb1d5400581fd0c121f0c7df888b1122214c42f876513a219b207dc00b1666004c07d82a30eae06be5a58b3281f7002c4788b33002607f43048fbf1116214c411858f258e56540d78cbd01f60d9ca1081e4835f23c40fe8fbf1116214c30492c72b2a163c44887651666119c76c845d035e1f0c1b381e5a3d2097ca2b8e38835f182427886251dda1b9c21d834f05b63fd42a140fb8b16034c1f0825f074e053c6da8e3903da3762077c0ef035d019e1158a03054e1dda005c067001603ec0f285a516d9079648481ab8a32194c3bb40fb81f61d5403389090016004c744872f16d616fc3a38fd5114e222c44486a50836214c41588110a0606ac5b685650ace3e54966843b0ed615020d5c72f0e8e222441587410a224df4263845902ae199207dc0671d12242400580130eae03ec2f487410b0a05965be94a7054e2e5207dc6210ae621e45b68277009502061778ccc80db1d1c449884d11221d9444588190ae6177427592470882196c1d084a503de01b4591890303c9019e005801305462d2c00582a30026019c8da8ded27da1e5c1a681e9017e10ba033c00b0e820a8c59d80130c421d5c0338255250a09dc040886d141606ac7a8845722fd020603386210eae09dc228808100ba2712040c00b0eae019c942862104ee1d041518b3b0026282c33381ab09be1e948818a8d111a222a033c75700162cc402582a300262c3463f80bf018234cc217802080b30a8c50682d68017002c3aa80590102019c7d082a48103002c02c81710b060594009806704aa4a1414a8d170baa03640684067801601645e0806701021cb47df888b10a603ea040ca3f0d123072033c44312f2520a02cc00b0eaa002c310805900ce3a2413b85e880cf002c02c825503be060c00983050c420acc13b8309012a4844436812b2206224442f876500ce47a406c84b10592284c22b80808593095443682b3250a077c0c18ecf124a0b8c1648941168a22f2184c00b00b2188413b80d3169e440c44588530cda0c2202cc0d30016004c02c8e890e8e222c4118a9508ba11d42c2849c80b3034c005818300260c1431082b30096126c02c807500f6198445d84b30b0a10ec2728db10e8e035499340598096034c02c910311162244429885f0eca019c07d84b18c46110c60e89d1184103ee3368a3f1b69019e06993eb0c7901660f08013001616142338ccf11fa0a6c3c682d305ae1b441a780590876019cab58e7f18a1019e61692cd10a621d461786a90dc5016629d8ccb0a85002e00580671f4203ec02c8b6d0962440c4458823088614c408d80aa8963019c0058fa101f60a9602c8a1b231e12c415283fd27d903ee03387570d1a002c0338fa101f61d5a0f4d3ed15d60b5a033c00b00ce012c9368b6d08861cac881951d11163e54429882328a607a4298870b0c520e94258841b065a2c62258d1a7236a0e3c6614067a53a019a146c4b1126d019e00581710e86004c025875706ce019c1c68ded043a0f3c14f8c6108364c4437e40678026002c3ab836702e2036416d82d3063a017414d8a6100ce1a540b540d9853e35e2033c7bd138200ac2908035885e19ac06680d880174a740058067006a016404a828c806b019c0058b6b1d12034c3a3888910563c2c82b85bf0836140c40f8565087600d42f840678016019c74480d30e8e222c4118475a8422db2033c00b16d63a240698747009622244158f0b006a3e5437986b5152900d637990570b7e1a9420d87bd0a061dac0ff802b02d241b465a400b80ce00d41b391e90016004c310858708a22d3c7674309981a17fc60e403580ce002c0698747111622443b28475012a00d455e830923a511d62cc89c280cf034c5d1800b0e46440c445804b0b0e019c49a890480cf440c44480130bb63bd4033838d234a22dca328c9c8017))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c59d867505ae0b4c02e86f10ccd064e391819328962bb2087c2830c464b1c59640a78b0209a202cc51b146100de01b877f006e04ec7d082b3001618841d980a70bb6421c02c875706ce357c0878a2f05b622d47aa81a7033e04a67338ddd1c7a381c108900c821f0d9c18e8d5f02763e8459a810f046e0bac37a86e915b62a7a087c13b14be29844db82d123160c5202cc621167a0162053c037087a04ec7d0862123b2473c28d90b5290a54ac05383250666036432781290eae0d9c6af831d170e250453087b7021d0cce8e7952b290a19e41b38d5f063a2cd45c38fb306050c96ab68756843f33146398caf09d60cca094c31505ad00de01b800b15a900de01b800b0252087a142c71d0e321c541518f1520b6033c647421f850a23f410f811d016e0a6c1e1421f850a087c171c24911690a1609d805d089635ca124c29b26122d944d8818c843f3e84124821f00223e7409d85410876064a0d7c1af0e3d09267d0801105c6176c31090870cf2399c1418b6f16ba2da4278950c825300dc3108337025204ec8e7844b11fa0d1c015829b1f42087c28d91d904921c4c14283251f6a09e41e593411ee10d1e0b487b8864b04ec8e7844b11fa146c8ec8b3922fa33a401584890536284413c82d11fc60c560cf83ca850b340c8d5919f0d8a1b1c0e28bb312cd092609d91cf0896146c8ec8fa1068e1c7c30f829b079a0f44327819f190504a601b83370276473c225851b1f42077c29381830566002c31083b305c619e41248713049a1b442418e691bc20a0c142812907da1f843c2424da33e12342ae4249827623f4008871f035e2abc36884831d3239a43888de0835f187425d41938e46242ca258b68806f002c56a8011001600dc592872300223e74441885712160a0c90581930097110463940379f42004401b85db1f3a421c748884700962dbc5ae93a91659012e7d0862112160a0c21d8e67035e19e201bc13b239e10ec4858b24801744a401b800b137500de00580370022195a005c037001644a4484400b801600dc0088249049a24fc47b807500f24a140258e191c5a1d846c7858312861cbc2218314849b01d42c288f700f24a140258e190ec2363a124c011049200dc381824d1116361c05f87470e5e2aac4a1424d8016459c7484233854651e2099c28301931c8c1fc4037a2520c941248037046603243958b0f08763884099822b0a321d0c00583bb22060c544458869071a1b0474840c9801600dc1dd80c9197a0d344398b16819300dc00583bb069a2c5c6cf888b16122c0c1c680c90ed24cc412693a486bb214c1ae8a27264108ce119832580162de2119c03700160ecc1198cbd233a5654a0d86c1077623c419b83250ed108ce01b82330ed2002c1dd88f107660c921a6c415118d0c963959103290616ec4498411082a3f544538f7b0a1a21344838903288a0ce40718469228d08ce00580370466520c3608d6f071a4aa40a281330ee10c2628c8a51235607243b84233806e002c119916706120eea119c03711e2002c881872b077608cc65e919d1b6a56543608415071a299c19b8b188467002c01b88f12206222c449884d1122202c1928e911776229c7bd8233083613943608a811add08ce478881910a608ccaca4325a206222c00587230a36029c3608866854b1d0415186750ccd00de89480368493002c1244037806e002c0368249a90616946b841ab871e171a036c1ab24d900de01b806d049107de0fb8a0b138d09263958fbb0e8e222c0058249054a09fca0992c114690a969608ac4849300445008db480db2a9401bc03700da3a240058b6d0e5e1d1c44588530492110c315406d806e002c03680d30e8e222c4298823054a0d3458f42a5864a110c152406d806e01b4151910311160e0c9608b148707002c881888b1046214c15284430e56440c4448f0b0e82002c5628c1505063c6460f895f0d4a52b468a8d29182e16dc20d848d19c10a96152862a869b2c54221866c866f1f5c08e4325983a4cec56243158e8e222c4298a3926422c82152c2a50c4906968f891cf034a0b5c16886f9168612da11fcb950536018c07cc67905a60b5c07c805f0a7a44cc5b240f985a60b5c35c805f22660f2a031c585172a0a6c1c780290e822a8c5be894528f2033c0b683770ca60a6c1c794790e82007411f84212266025c168806311f500de005803722ce03e4184c8c712fd03e63348ac6806f01b4005862106121d5407c8e890e5e092478c8f95006e2a5433d846708ba395201bc741127600dca8340f980da0c243aa813b0306002c1d982b3043e034c3a3888b10a603e490589bf282503e606987471122217c445885301f22c7c58b83eb0c12117414987dd0c860cdc802938e81f30a0c56786090cda03e418a421f8e820a8c33a821f18fe2cec30d8a5a861304ec0058309064a095426490a304150c96744872f0e8e222c42986210cfe04ec124862b0876473c2ed91ef1ccd09263108248862b1c8c141839d159e2b1c565878315910c26005806d0eae0bfe09d858504aa131426492a5172a150c38c805f15ba082c001811d05f21a82171c741035e0a8c2258b3b0056282c47e830120b60f440b6823f023a0bfa11fc301068a2ed4217406d847e01b2164c67527c501b6036800b13ce520c8ce8d70854b1c2c14183a50a5e2b1211fcfbb0095) (q (ReplayFast.packedGroup 6 0x308c62d819f02e2160c14a81ad0332345c08d83af0b6e1f2a0cfc00b0022005c10f8c55003e308c11184291691005e005801100a2087c00f8c5304aa028c61182a30e82067c2e2947f0836055c1c6800b18a6088c5a4851103d22cfc3e48b21002e2d52111c3a10f3630c20cfc19f1649005e2db8016843f002c0088b250016007c108cc2303ff110c02c41e98a224a220cfc3a1081e1e6c5f6406380c62ac42088b1080c710542078ac080bf14446124051801600443ab819f003e308c6298f9d00a207643468c55164a18241d18799182501460058011003e067c3ab81991f3a0d9c310858700c6017c413805118a906865d486f2833f06840cf84430d5506860058757034231540ecc2a30cea07a20d0c1a10886067a02fc183056618e43a082a30cea0b6459d805d00be0a9436486cb01a2115c0b68ca31cee3a7470083cb065243f45f18e1e8343067c008800b034107363a082a305910686391805911362d746e28b48833f007c0058c228333110c611404b8096272a0c4c60907e905263578d7e81f3563437540e982e21a0ca3a95211ea61572053ca431a01018e61180631ef22d22031c3a3241230c202cc7231dba0e94112404b956a1dd2022c5110b7e3ee201bc1f50311007e00f8755003e002c01b804503c2161447e8b950f1a06ac3108b0d0da2120c33c8ef6808b002c00f8037008a1614008862104ee19e4629804b0ed654ac70881ae8097161400885430876029c6ec40458b0a188405182a316fa09dc022804b027e016422282850a7603a4191404b8b0a150c1318454808b18842c28b7d0146011409f8059050a2dca022c36506be0044310827718a616145be80a3173a150c38e828508760c443bc8c58806f007c01b8621008a012c2c28b950536004407c404b8b0a2e540d58062806f002c00f803700223e7402540378c42161405182a3029204fc0978a0b008a11140cc8011006e068435c8b04833317948998b6516e505262c28e21008a0044310823f0b0a150c21d80111f3a18840c98b9d0e321c542c285431c420a8c5518455019e01742c481b2808b0bfc0f2403785460b4200fc0450eae007c0cc819f24da04bc09f80370022002c0a4908718a61c8c094414986ce23f40a4851b00222bc414d832505a21c4c35c827907960ba432741af827e00443b588fd05360b5c35c83d0834f3bec3cf8cd6834b498c02d419f827e1dac47e878c8333007c09f812f1416069c3ab867518fd01663a0838d07122f7200fc0450eae066400f8059239e1504529851d012600ac0a4824880b3007c02287572ada0ccc0cc8467006e00440058c5306ce188422588fd00b2052428e925d1f1a176c843871f04ca067c394800b0e46221444d8f0b109a0ae42f584e523961bf20cfc6f50dd212cc271808d174207320a4c149005501660058757003e0664022956d066600dc0088c530e460164843812998aa4ae462c4059808a0d9c01b91d900b20d9c51780d906060c7202cc44b04ba146c168819f0796193c7da834522fa12ac18d401f833201143ab956d06660d9c01b82b3001618841d9801f089623f40d780590bb6421c3c6802b116a06940b4878103b2088c09441a5866623f402c802b116a069414f82cd079106be20182f3234a1eec116808d0c8e27a202cc51b00b208ba0ccc0450eae55b419980370022002c62987230332220c44288611e1607fc8e7821f035e0e34a6484a918e907fe391843b2896096a0ccc0450eae55b41998037001606648e780110406314c0d7c723043e22147cb84a90421066631094852a5600ac02094aa821f0a6c55f8248803f150438e81e10f1a007a053c7231eb2512c1d28b6880b31c4c0d74045821e00dc00891670016029c936875700b2176c022811b033207fc132813f0092004413441ffa2ce1c8c43e8f8f210e417459283a907821c245fe9180833301143d881990ed60e345da4199808a04bc09f810f0eae002c01b802b049204bc09f802b0536029c11b853b03320f2c0b986d3096e1bd437d88e0808b002c008804518b22b549198b24808b1d5c0878045071a07fc1718719176a22d2171c00b006e0c520ffc44b03fe1c5438c821d05c6140404384b685c7198c10682f7125e1a6a022c757021e002c01b804505c60c560538541046f10ec00891670022064a0d2c169097a1e02022c05d089607fc00e87190872122c0228087034a3c6c34e86f10dd20b6a0d2cb65031a320c8934059821e1d5c01b80a724da08dc09f88fd062a0164097813f24da2bc414d83250e26069429c89d501962812192c3cd139a3ed49c043158a361ec411742378a361d5c087800b006e029c936801122ce1c8c8e7843b046e1c4c117888310ae41743984059802249743d4802b17660a6c651805921f2189c3ca422fa33e340c02691ab176608bc3db42378a3607fc47e91d9046e0a6c14f802b24ba2b3211bc3d1033e0b5c37b82d0814f029c3ab8675046d08466328c6f17b2291c9d88c6c834f06ac3b5410f806e002c0088757034e08448b3804b8326043c0254211825e04fc05386750421069e3ab800b006e00448b381a7062a0c94199c1ab0a3216044c48ce3149d0c968b38723043e043e391888310ae064c905810f08822b6210fc21f19a50c568e782698876064a11bc74105462cec16b805d0423282c63f41a78e82) (ReplayFast.packedGroup 6 0x90a0ccc00b002e08fc07d86210192096c13b8255012a4844103811b1846096c10781cb187a144c0ff83a1033247d429740fb81921d54005801718a6188462d867f0422032411f8017001606fc140820118aa03ec46b857281f7161403380fa84b74624310836f111e096a121c11108a2394a112c47b068506fe00b800b1535032600580c9164904ce4599056819304cc00b8b6b0eae08fc00580c9044a3e540df838d04d23c2c7cb885b048633643a18ded234e08741a4841b050a30f42dd87510e0e4aac23d847d0ae631844f942858396102c4ec906684d31c8c4288e1507422212121c38d00163c2c7cb90570836101c99881b520ea30f20dfc017001629c40df42258192005c0998757047e002c112838d04360bcc8d2916d036a072c20d8c3d2a06336493b861d231e285a112c0c9002e04cc3ab823f001629c41218fa104d215cc1128c2284d305c404a868704d205cc42c834925b6269a134c171237e46d4836838f07222a0c52b9507026e2502121c01719b2002c53880c915360a0400582430f36308a121c01716d616fc11f813b0e6a1c8c81b886704863d62064c0170eae04cc5b5800b18a603240df838d0016005c629823f04360bcc5fa93df04d249dc00e8029165e557a134d16d08361c8c66c8c7b0b7e40da0dfcf95050a486a064c00b002e314c14282690016005c11f8285148a314c5b5872311363d640df80c9107610ec66c811b239e22fc5e9428585022a6a099c00b164a04cc0058ad50332242a099c017047e2dac099800b15aa3e747d0813b19b216fc39a87231d22242c81b8243905a10ec20d85030a8104ce005801715aa46247ce823f16d63a44455921b1f2a1c8c099890b113626b4134811b087620ec30387050e1606fc8e780230d4a1a6c23d92ab187906fe0648f59023606fa107ca710e46226c41d820f243603244d68f591f2a046c385843b1846111c2b980950b424afc61e420f98b60a043918aa1150e103c107805910ea10ec2238243153909a6ac680c884bb34142d1425b8cfe393211fc017166504ce20a8132845f105c9ff4225888e0162100c7330d5e26a443b86e305820aea0f4c4f115c5062e39182248027106c00940c583161412028c051058e0314692405185820adc1628d2a802f004400b865704021d540058011002e01441008c531f3a088c5e981e918b20e341b38d5f188e096c62a822f047d096e008956d1f3908fe30586b5270e22ac43194cd05ba102c95381b5039656542cf8c3c845f16dc2dd883d187907a61c683670f7645b48d282f30112109c0f486628403014400b80110016314c62d8f9d04462f4c1c6822d18b21d5c10082a328fe171411884250d52182c9fd9595012a0ddc957420184462f4c62a820107422c92116c38d22da469421281e906220d9441f4223881e2c92100c6b5077a486449641e9838e1974047823c83ab163c77a41cf871e1e320cfc0bd091613e43ca418990ba1dd20bdc7350ef5014600581e900a21d54005817b00a2073c62c822b1c4215fc0c4800b0022005c62d86a90c1614640cf814b27f6565432981cc839f01443aa805102f62c3c21d857f0016316c0e78c550c121ccc357866d10a23c2c4218911287e4cfc2af841b0b6e158a0e7c17b00a208ac28c820082f701443aa805103aa05ec0058c31039e002c62d822d18a905ee005801718621cd41c6874105461714a3f95350836109c0bd87190c32150462c843b045e087e35482c30e9d0756005801700a20754618821f1862315439c8223187a170c3aa872318b61abc8c0422380221d5462a872318b6088c0a484ed2b2907560058c3100a2075410fcc590eaa1cd43918c5b0d5226ac8c0847b0b6e170c3b741d58016005c618873505461d0402887230c32075461e887d0b861454515882f2302106c35283cb0aa219ba0e7c00b18b231546188c5b0da2087c0058011002e316c62a86b518620144310851b047e5654ab2867908d6073a11fc6b50c124fea117c75518b508b6005822d043f30f42e1821e845b005c00886af0c12088c9fd95948447146c8cf85b7043f117421b41d585461d0430c95350e3a075406585d10c9e2fc42d741d58c320a8c3a088050796033c21741898e46220c62a8c5b061a1a9c44f8ad480a3002c0f481d50eae002c008801700a2315462387230e66062411795950446316435a821f045a4602111c51918aa311c3108597044508de52880b6845f002c02884a918a908b66968c3c83ab002c0288c550e66311c39181d518b21ad410f918113562d4461e41d5802e0044005805118aa12a4aca8189188e0754111cc3d043f16ec39986090e4621f4433944b135a460481b885d108e1af435f91db211e084c279846d12ca25a48148643208e1a4a0eac519233e46ac18485d91a0e075489f91bf003607b20c4c00b0022005c0288c7b18aa163c391944b08762c9429d850f0311073648e844b028a150a028c051001607a2028c05105461d5c33a8461039a17142128427144907360288757001600440e685192ada3164592860b17a60df456a4051801601440f4c6891845014600880170b1e1d0454482a300a222d429e819f123a052a0cfc391020e08ca028c01b16b21c7496c4017802e002c4b5401f8b0605c497d81632a41005e028875500a2087c008800b18a6095400b8c55003e))) (q (q (ReplayFast.packedGroup 6 0xd4005898f019e028465e83bb013a2ccc15983b328ce50fca4c822109ca08bc78885370c2a475c3b493610876526c0b540cf813a017c005898f0062017c0679595220622443b287c30016263c59993d7252a15f40fe40cf813a017c005898f0062017c1dd87c30016263c88188891e162ccc067858d042207f40b6943f13f21a3a0b6c05f07761f0c005898f2206222478588910eca217c4458863006a027459982b3076607f43579467287e5264371841b0b6e0884272834f26622ce41178f110c0a25dc29b8257091a1d2c3f740cf80be002c4c7856d013b2de402fc09d04b6017c01a80cf1f3a2ccc2c1861102e209547d0941f187a06b48db8c230076144c08d812b12ee226c41493f6819f027402f8035047e3e7461880cf03ca15cc8db8c23113620a442240cf80be00d411f825b013a00c40678f9d111e316c14291b709ca4792067c035047e017c618825b013a0a14611803104be184c3a091b718b61cd44478f9d1e220a7c61e88fd0d221fcc15394a7031a0f340b680cf054a10bc3ec8613037e24a47c195270ca2016414442a58b6e28cc7ca86a90dc63dfc3a6429f8a22170c5948b991e450a1609d84490135097e447836f0cfa45c400b423f80be2cca04ed16704b6017c01a8b3315aa291411f825f0b0647341b7888f18b60274140d1cd02e2246c995844d00b24fb415386550ffd097e11f825b239a017c5228ad522ce0dbc4478c5b04be02762b9807f09da2d4c04e8ce72a75097e02f825b1862459c48d825d887611244668c22847f00d402f825b166608fc07dc7430b0605c49368af901f50936abe80ee848305c450f423f80be00d412d8b330eaa0904272823e8483223c1b78c31148a19f41208c69184614446128b24847f316c447836f22ce19f411f42418ae6316c33e84ed1d3d05ee078957a80bf096c1ea824100bd04365048ce302f5017e01a825b00be0434121c5831412338c11d417b8eee1f3c0bd8498847706ac3bb858302f65454a0f82550f9d05ee02e802a821b00d412d805f1f3a316c62a810d2b2a13b409191b70291048e2bf8af5161d043662d8c5515aa15147ce85e7014246dc61186af0e66220c44d81492302238c3b2882909ea139c592896512d2278411086e302460d4411d40a18afe03da02fc24104b60f54592810d048600d412d8c5b18aa30c48db8f9d048e46dc7ce85e700be095423381df03060acc1d983ef08ba1f7c35787a702f6028461e8e3504921b4202fcc2300be2912124c615091a0134126855d0c764edc12482fa821b2c9412d8243236e3e746188c5b18463154357817b187a14442c6845d021a2ae4aca410d88ce043409189e0821b3b6c6e786d10c2a1234126842d021a27b2121c0350eaa2c9412d83d5006a3e7412d82430b0a1e1c393824798aa316c0f88c1284873e7412d82b3076630c462d8ad518aa1cd435787271afe238c8c0888309ca13b411085c310be2184aca822f187a11247c18c5884831d5401a41f18d5e07c211dcdbd2a0908ce2c6811f029e120c3688dda845f1204a74822f0f6a3f82117c2af29d20b7c21141eb8cee52f4685802a8013185400441d98d6a2c820ccca3d163a04942198c3482eb2a4c1f28b1c806b1d5c01a817500622de20bac00b040200d601a8c4681f318344914035806a2c92034c735033100d607c803505660a1412d803104ba2ccc52281750e86147c0b8806d184607ac2b991cd15f201a402c863482eb00d4142825b00620acc522825d07c60ecca3b872719b21cd44b4845d02e906f663084b283334e1c9ed948682eb16fc433928d230240dc416824104760ce435e8fb90a2e153a07ccb25050a096c01880f9187a29146118513184903ee67186350f9e03ba07cc035050a096c15980f904662cca07cc28504b600c412e80350e4e0acc84385db01f233645c882b10ae503e6121858f033100d65928a9b045e096c0ba80f9050a00c412381d9242600c433b94bd0e8600d41c68ded043a469c14f80fb27de074c4cc805d297e29e4283836b04c215a207dd14318c24714237403581f606f401a42478b22097a01ac51f048e05c433b805d2a9200d484441bd8cee52f46858af081f3096c0ff81bd0062097461880f9184506f63938af31966326c20a8dc5113505d6117825b0a360a0457382850cee45d4a5e88fd00563f0424f817509ba35640de428583fe316a140c22f04b60a1439381ff050219dc01894bd04ba2f1421d82a50b7e2b7c6328c7d14a90a96609829589d6423a140c72715e632cc20a8280850b1124a4d8bc48503069c571422f845e2c9212fc25f023e053c0168dc284d310ec2cd422f845e2a6a119d1cd24d908be7ce822f04b61d5c61e872710ce22ac4238677297a00c42dd8a651826342c47e802b02d208cc1348281196e270420d90370ea61df43838f99184a29b2140c5db0b0e3bd2134c76b07e5096e0058c4e845f07fc62d800b189e00c41d38c3d0b761c9c11789e084872ac41f189b8847f33ac8f242118ce618b2107c75f137d0806689948283ff1b743ab41ed861e3a020dfc6151a05066613e8e62822349ec64540fb803605d429081ed1381032639384c280b3113447e40178da2005a005d1290015005e2418ea68017002c4b5800b164a03243aa80c9047e03ec00b800b0c4219fc12d82771846066408880590742) (ReplayFast.packedGroup 6 0x30fc7d0956d0d1a306c6248c0b1f7e13ac21f888b1122224c411880b109a14c423c92470236015c3ae404f80be001c0118367002602747d394bf0cee010c19180ed03d63bc4027409d80be002c003802300260404ab68c49147a30fc7df888b1126208c426809d1816299458e85b72332306c21f8486813b002c011805f000e004c080956d18923efc4448f0b02e21d0c9368c1b03321a1c96485b7281e312a02fc02300be00c412d405f800e008c1b3801304b63e9c76494bf0cee0c8c30b91f7012603b4778802b009f1bf4a1784e10631008e00980070eae017c04e80cf1f4e008c02187c303fa013c8c782670a6d033e070809d800e1d5c02f801304b6008c04e87c480473e9c2c1817104aa353c0118630813b001c3ab805f0026033caca825b1f4e02749eb88750eca206409191b7184610fc4418fcf01b206244c6892a819f004c003825b1f4e017c04e86af009e47a48c78c59069e0b743718bf929d1017e3ab80070026017c0748fa70086033c02781fd0e5a2e8a074c05f01c3004c3ab800b131e31342c180a318921abca3383b71fa9017e009875704b63e9c067805f0f89033e2c181ab0219017e02f825b1f4e004c3ab9595013a314c53d91b703e1017e003825b1f4e004c3ab82b30142013c24186d104861f148db8c53013a053c08f8c591b921ccc306888311c605248c089230eca088427384f512ca51ec371404f839e185448b816a808f14cc0b14023835605c4a0f81ad00ba0b3c1668297063a4fb48da80e907f9004e00987550046001c00983670766011c76494bf0cee371c909832300862e2c8f4871305b60b4c17280ed03d611242c390d3043a1bf407e86591d4609843db8e051c7253ec07040478046002c6148c3f0e5e1d1c449884d11123c2c4c781832742509c2df9057288a0ce47bd8953129e038c7fd8b2b0cd1008e00987551862096c00980071d92185ca5f83670646010401592130cee0b4c6e38a610cb241b4200842705b6011c011803112a1008ea5f843b1d921c641b383230cee3e9c22484ad14621bf435280228027001c02f8fa7009e043c02182b102da034c0218013185a30bc3a291eb1745004e881888b10461c840098c211ef24824288843b0c6a181c43f839f03de0a4c5b34013a206222c4118721002630747bc92090a2210ec31a860710fe0e7c58f4013a206224442f8013019d05b6027800700be043c02182b10eae3e9c06981cf0c2a2d6c48b843b00561d1c0b480ad1116224444487731046217c415816d185e034c0b68c2b28ce1abc20d83cb051618fc385852b182905b67bc8c1d1c46305a087c05f1f4e043c0b68c3109061b4462a8c7b08ce117472b91b7164a3164611839d0c1a14448aa40ad84aa02b20b6cc31000e062402f8b5b0876043c8db816c83232404125418998a608b406c416d90fa20947bc8c22821f013c3ab805f0b0a4f94087816d0e4e2d22087c00700be3e9c3ab804f0b0a4f94233810f09061b440b6872719e211745b4416d800e3e9c0c6844f199e23f481f82ef01b2091a087c1cf0c2a4b8466740d9844629c458840cf8eea307a011c5db18f6161c84380231dae22ac90087aa80bf033c02f800b1852306c62791030ece302a067c0cf009e001c13b800b141e096c8818a3d11162cac43340cf8016313461480cf187d017e02f804f000e1d5c12a92110236002c614827704b6505460d405f801630a402f80d9147a2caca4140d996c629a46298c91024a1baa009c5110025017e02780070eae2c34003804f0eae16145ca829b071e07840058c4d141e19e406c82d7021e2e740d781970e260f2c13c841b05de193c02f94671891033e39a85bf1f92096a02fccad14d22fec2618cc0809f001c0278fa700be010c067809d0f8a56546188c7b0d5e13b43708f8110ea21dc2db85c31046217461e8845290e2ce46118c5908fe073c36f40cf809e017c3e2959509da1f140218c531f4e02740a480af8e4e2c9202fc757009e001c7d3809d0f8a017c23391e9069e1abc2b6858d015e1b4476d845d18621d1429b40af84a22d6c30189d680bf013c003805f029e16347d3809d0f8a1abc06782330da214dc0578ddb066a2c5a067cfa7013a1f14357861516b61dcc21d824b019e440c3b4935f1979033e1d38c3117a6064461e405f8f8a001c7d3809d08924d248d48b5b0c6e1c6c389805f0836033a02fc8b100bd033e4889467115a30c40c48c58813b07f462a405f879a0f3c16581071b22052a027c00b020100d62dc92c2800f002c01a805f019e001c2c18171009e05d4504804305021e1c67182410c6a00c4126404f806a001c06780a30b06002c671809d1a26013a04eca090475013e02f800b12f63122003c0350eaa017c003800b02ea033c01a809d0402002c0ba8e9b0876246a003c0350eaa05b402f804f00be00d4067816d013a080410881bf22062224785888b10c6034c00382491b6a26943608cd1137d001e881888b1046034c6da86c115a6083c20e89bf09ca10eca3384b72936106c0034201850a07920dfcc21183a3054284870b002506362c2878680271cbc3a388891056224442f845d28ce1abc2a680130c8905b6005820100bd033e02f800b131e0274018805f0f86017c599800b131e0f540fe80cf13e25652067c05f2206222478588910eca217c44588631046)) (q (ReplayFast.packedGroup 6 0x48617782f90239047e00382e682230bac18f410f83a600aa086c737083e2bea080c72308c903f62dd91dd17ae460207dc0070fd103c639a86a9267101a6008806880170e1c00540ef800e3232076c0070769038600389e5186103762698b4681a70a64138835a806b145401a40cf803a5392064c5930bb5031e53a80c729ea462455840c7955253d457440ad846a2392051c61514760bcc5ad824b009a27aa04ec41f051d026e003855280db001c54b4069800e2562033c1470276017e0038da680b3001c6bd404f8fae012e24691ad2a4e2e9438c85f71481011e2888ab8808b1c9c20b88828047106408840218e4a220a00fc13b04aa082a00cc13b0135005e4458889106a3c2c4994013819602e41ba400b86b60cfc8b4400199ea0004238899c800f001c022801f001620048e0400b800e007c400800b12aa25ac4a1838500f601dc00c80130fee3f040ab850f0a4a4a3c2634013803e004400380b51a4e01147dd800b0026255494e95611002030c06080bf00f601dc96a8b650b66005c70c88de802f00446938121002d006600f8007001601144aa929d2ac20082009c01f070a004c0058007002225547e0850f1a4e01147dd929d06560ad405a801900ca008c2b4811b09a1008e00f8007253a558402280219f76349c6c380228027001c06180bf0bc6007c40080451f76004406080b500f601dc00583b325aa2d9401085b50f5e004494e836d0186030423580bf016a4b5400c807900ca011c2c3804f0dba004a023c955253a349c011cb9311bd007e0228023008e001c02580a3018202fc0128019004e34cc00f4047800e002c4aa804b02e202fc02382a329a251fc86d91b4808f001c00c8025004e4bec0b88d33000e030c06080bf016a011c4b391c28047001c025800b12aa0844022802300b2001c4b5807b00ea034c4a1893f0e8e222c44888231016211449b9297096a139421d8ef912b501660038d87250a01640034023800e008c0258007001625548e6800700be002c4aa95610cee030c06086db2ac201ec03a807900ee161c01886851c5636c415a88e703c638e202fc0071b0e001c0058955006201666998bcb00b1008e0038023009724244b5402380961d0415180670045012e02f80070046558406180b500f601d4285804b128624fc425843b087e0a3202fc0070016017c3a082a312aa019e3098673294d017e00380232ac255bc02f404b8096267a02fc0071b0e25b402580d30e062e8a025c9a11306268c025899480b324c448c898311d603244c3404f8cfa019428591b2808b44a432b80068047001c0058954801f19ec00740178cfa0dbc44780168027176c06388a5299e2a42003d129000e002c01180cf0026013c0338255008a160c30881711412507c0b28beb214603c405c9035040e0c7c0bb845f13f9011601180cf0026001c033800b009e00c4076825502461cd4022806d023e144402c8573108a13b421f8ab9104e20a440d88931f9e12943a3807d01b2081c51d81cb12550166309874104aa0254056820700b20e340e5935480b3095443680ad00b209ca022c0130046033c005804f00ce00c407680fd0cfa017c31b8045023d019e04e80690016008c0678013009e037403386710026033c011809d0b06002c027806901ba05c403380e101de4c92033c1710b06184c03380ef0c5d03863bb838f106503762c18280813b008c3aa801300d2002c027932b0026048c034806d023e144404e8573087e2ae474d8c52813b004c034809d024603b4992800b019e004c0278613000e245c0c8812d1f2a106c6558c5304b902760098069024601b408f85110fd62ae42b9809d264a002c0678013009e184c091806d023e144455c8573122e01663098059025a1a440b989c70fe23d2403285bd00550276067802304b2004c034800b009e184c3a0891700ca18040808603013a12fc0ac409d8c261d0402c81f7021901b60058023019e004c02786130e82001c2c2840d25c21ab4667838f054e0c0424884e9079a03748c540698016008c0678013009e03ec0348755004501a60098069023e03f4091800b009e03b433e8637008b10ec02240698016008c0678013009e1d5402fc67d00be52f466740458d5e144422e87391ef23e4c3c888271042172427a880b10be3c2c415847702be24449ec854c8047008c4e980230eae47340098023166601140b8874315f218d4009802316d60114599806d01fa1ccc0b8874315f2001c034801d005252f4abe892713821fd4087841b035216ec604406982e21d0c93b809d071a03bc28380e10ad2428c0bd8322808b004c011875702462dac034811f008a1d04a5086710c2610ec2df8735034235ac7c940458026048c03480fd023e14445b580451b8a20b444988231f7e5634296406980461d5c8e6806882473a2461840698046004c07e8b6b024615cc0218c310b7e299403488491f2a20244ef8b5a82470ac459940ef8a0e03ba08fcb6d1845043e6cb8c3c821b00ac0b48e4101dd04060b48c9e81fb2a5462a40ed9532316a000c0011c1a00046c18db881d32d6c48a40e1950a06741558ca0813b0164226809c819f004c599409d805605a459d9267079d017e227891a80af1c6497088b4809f05d462740238026002c0ba825a8027008c3aa8023009e00c4027805f0046004c003800b0202) (ReplayFast.packedGroup 6 0x11cc7ad80bf0eaa1782040c081020906ee30488d481c71054071414f8376053c2ef92690a3228720ddc1bb029d00960129484838b0d4c18b419b8022066a0dfc6210032095400f84c5027609dc2568205023a169c81a41bb8a320f12012c029004a2e5486141b9838e19744b087c10d39038e304890e80df038c03741b1882a21f20d7c0012692112436c402f805e1292052c0a51925058e027816282a3001c0a84123804a048a07ac32f01e906ae39789b48347001c42741a18182269a0cec7af0cc5066e003834a8333001ca1a4195800e2c2a0c9d56f18d106460038c78800b1b340024189800e192a0bec04107ed05ee03c89ee82ef18640be41758c1a384a0b9c007236104461b0811082cf1c9c20a889a8273131c1dc88a682530e5c0a085c10a7d03769318320818b182c3c940b9a352010a052c0010d75021ea35831c80930054495403b800e086200dc727184d000600d8f5d01720124052801d071a4fbc00085a904c9000605c8049003a006c052838d05fa4fbc3aa81c10002021c7ae803b018a12bc37a84fb0dde31845d093df1f0e03740b383d30371037628f8f0902723aea05cc00100361d5406281c1091a05cc27e8ba50a3e06e2052c03b1eba46dc00d8755018a459c00081c1002a012404380a50f2a2e9425a86f50df6318481580dd1f0e0d2405c81290809037616a806c81730a8403640a58eaa07040008049010e006c01d8f5d018a1224036875504ca189c06e91b722ce005443388ab003a4fbc38d85b7014a315439983630ea2106c2048f8704c601a2043c0bb0172021c63540a58eaa029470780dd92ce08d43ac40a58cea1bbc29a82a101ba1d62024cf5d0002006c3aa8048807700048e7810f0002473c052803f007612dc37a86fb05b601b2052c7550382000428d84fd0036012606280a50091043e0a0806880033d74000403d8bf201a2000c06d00361d540e080010a3611242cb8175089623e406280110f520294725803d140e06e201ec7550382000428d84490b2e00443d485b70036031421d8007141e459c00a818880031d540e08001021e0be40bb80410fe2085c4d7400182e200448db801b0eaa03148b381c100022e9401e817b003a010425992b10dea318491593df054200541df81298e3a04a42db81668313064c62a92b919b505ee3aa81c102e2006c0ba81eb08ad00f60008755038205c400d817503d6115c7c3801d007a010450a84b30dea0b52000c1710022006c3aa80c502ea55f40e081eb236e459c21d84892b7e12ac0528265003a00f431393ef071a00540bd8759150a383c2ef8c5528960004534417b910a3c2c2db841b046a10c4707868a82ef1d540e0848d021e2e9425982f718c105d60148d54814b1d5400d8265038212342448627014a147c2ec848d0c4e23e492f8743156d029605288f9080d05ce3aa81c1091a043c3d98ba505f21bbc3c4820c82e33d740364167a33e552a087c48d02ce0d64122869f021e0744363820d18c2226200dcf5d003605b61b3806c80370c7400d8755038205cc049816d03a605c20b6c5b30e3a54b43f8401b891205b403d801b06ce236c11a957500d9006e00d807b06460c74049817185de00aa00dc16d091216a403d802900360e544d78e4b0816239446d955082db4a44480817104ca21040b64171a5224edc2d885ad0e3a05cc04989b3299605c41b0800706b505c62d8929102e6024c0b84173974a12cc958811118c105b6244816d03a2236c4c081719366100418e416d920209941c38a5d081616bc9c082ef0e2a1c640158a7301260ec419182bf237505ae0038b8882d3060c034416595763c3207fc7350b7e144439291110dd62b8c44d9181206e084c071883109820ce407f854a80d301a402f4163802600541c68afd2661005e289801682bf001c2424159945a340a0abc7231e45054601987e8813b0b841bf809c828f02ec1a09554827317f42c34131971a176a04bc01b072a469404b411991d21812030c1070076065c030801102a103d6a5e82a881d3001c646801112e503163eb810481572d6c30a804d05e246e422687f08027463c01880ab24222c1c08480c500ee47a42b688f301d236cc4bb8635225600ac177801281d347a419d80ab160e01dc908810911e615b407a8031018a02540e581c5060613dca4d851f0b5644ac4f988bd287600440748587000e405207ac03101564844583810900ee1c543898917231e47a4479833b01ea071408c8489151a19f434889db152d04664f988b90b5903d6018918f01562c1c03b921102121c4c48b863500560bbc8f488f3225615b406280139f9a077405c80cd0026322400889f3026203a42fe81b0818b185448b9561149200aa055c9d30156558404a860315de4acc17688c28157051c1278253023203147888139012a0824259918f23d202ac47680f5091220546c281c707cd04e60188147032a068c129809502320314259812b231e3c441f382e90336093c8f488ed09ae15ec244847b04aa001c24291b10c9603842788ad6823304e408c40c5800e051c12a803111a61394129824f047202548c791e90ada0cec3c589f7018a10ec8d88c8d0bde211c4118f7926c203848a0864a828f00c402f801101e903a69088b07021202544eb81bb2936072c07441318a1627ca096c407137a23d2091c2290261)))) (q (q (ReplayFast.packedGroup 6 0x252a010c39900be011c01080ee808f16140744021800e2e24003927f14e22f4c1cc8737189e1c8c221875502be087c62c88e3110a02c409c400d801a0e6402f8c4f004216142c1811d1fa603bc0708443008e2ca401d804b031100861cc81911fa6001c010804e80c31d540af404f84aa4a1410582050366017401c811d0372048490e81a8804304ec0778021031226340708047023a013c01d4021827603bc08d8723013100361cc805f250a09540038c4f0e46018c3aa927f085602ac07480ef001a046c09b812b00c200840c4809990fa20942218bc880c30e64003805f189e018c05580e901de10ac93f825501720382010c0ef189e173489d860508f6543c272806100760084223910080c3147c89d85cd0eaa05a4627849b23ae13fc2538575013200ac22180610e7e498c6d18d39067a0354727400d84aa272456e8205216a06b40d981c9030200e48eb800c81d34a940db40b98a22149c1cc8c4f08862ae47568a43007502ae1cc85850d1203ba033cf23212a4602021c0fb00220652019cd330ac1005e0cd80e0802b00cc45180150066010c00b803300ce01be0c6806880cf00cc033872b0e8e222c411806f03122d6c21d936101d101be395874711123c2cab080ab025236d200bc033008602e4019806f0c2a019c0b980e909e2440c00b8f7b111206242df8f0b2372147c07040b98066185405c406f82be019e0a1803381da01bc0198067022603b40378067006600540a68443026a01a412a919d2206222c42988230346013c1968af700222b848eb817926421444ac88b4d0a5d068e01d80110345019e076818900ce05349fa945280cf03b4019806701da01bc019801500d201062c284c5003e095400c928504ee1c6432380412132081435088cf0c0a0be42d340ed84d603b207ac0f511b106de09d8adc83330e1c0cc41398d4a1abc09c41af8b0a015a0d5c151035d06260c48011026a2a3a026c61d00520be41c98163009a25d20d4c25510da13ba0ccd1fd00d1031e0088a9a8137026c063419390ca063e289839a830f144c2dd826926c1060e09d87d481bb101c2028a81038603720bfc2ef00b505de0a78f4d02a1058e1c9873c82b3089c62b4151800e251a0a7c14f253a276c33b806c829f010c33b81351535053609a8a8b002203ba094d16702c61b0207fc12901fd02ce09480b2828f063c0d489e0827b1e1c3aa86770326163a02bc05716e904e6aa18c54826b04e40a383ab026a0f7c1ee89e1027a25ac4894147876204e209ac13502730acc0364135856601a40b591830286054207bc0f721e504ce13e81c4825f0c2c1898e42825b1f9c249412992d2001c094891f120e0f7c00888ee825325a400383db123d044e95280688217001c62b40f78fda04ca05fc7190a3a146c0ee8a170bea00aa037c0f70e5601bc05f80ee81ef001c019918300d101be003803322ca001c01980691f420054340818302e603842df93a122061a94449884d00de29940cc8a5101ee06240e0815881ef440c449884d0b7e2994444882b2742229c19c872b024e06ac7118fc908b6204a037d10311262134444882b111620d49d085bf114e0ce4395850f0a3604e426385490312132c83a8f7d00de476a06ed01718c102fea04874680e701e403d80c1018633ea024c1ef0afe2c3c710822b00e603dc3aa80490c2a0234ab1810b025e25f40c3876c811b558437f802a80931d542bf8e2103de001c28c801503f60234024860502323fdc2bb81fd280a1cfc53e82e709be05fc0894049811a001c2bf807301ee07ec24b80150eaa08ac71081ef0a3209b4a5884b903ae041c86f80bf14960834368848311ea49fc0248eb4817f03dc0f780070a323cd42b88fa7078e069410a88f90251023603980070afe03dc0fd8755045638840f785190b6e17542fb81d7011a49a42b586131f4e069472082150055023600a808d041a23d4209927f19da219c81b88ab0e6e1d4c0f18bbc811b005403a91450f3a23d493f81b680e71d540f780e509b23884587857f0a3201cc32384a7011a23247b98118811b01cc03d80e503de13641158e21161e001c046873f0c32288c0f88e4112c62e6c1cb408d961e039403984a700f615fc0f784d90456388400385191ea60464096806912421dda039c0e5045638842bf81ef000e01cc03a808d017e174c2ea80d101ba1f442bc812d8e361c4c30e87b1026a053a06ec00703de039426c8e2100e602fc2ea81d70afe08ac03a879d025a174c04680d1002a49fc04c80dd16fa01a206ec73f0456388428c8e4107f607dc5468f6d028d02fe0728b0f095a15fc0f784d91c42001c28c86050232446c2bb81fd280a3d1c39f8a7d05ce05fc1ab814c80e7001c0f780e509b208ac7108b0f0afe146425985f7097202fc9cc8073002902fe07284b303de13641158e21161e15fc003851909724e64a32807301ba01e405f80c116c201aa06ec0070a322eb40e7842b24fe026439f80dc80e701cc0bb806b0d420bc45d640e581ca01a42c0820e80e701cc38d88b6841f1464973853a841b0b9c90283ad11ca315c18f41fd8af63d9c2bb40e581ca01a20cac0ed032a2d8a0fbc0070a321cfc6be8bf3072d07c630e892083df3e8403441e38d5230040c28bbe83bb18740ee41e180f225720eec2f112b9073e01588f92a5904d609a8b4102ee) (q (ReplayFast.packedGroup 6 0x48c0f684e111a1020680b840b08121c6c438407b800204140b1807b040e081415e895711f200ac205809902ea041c4ff80ad176607b40fe80e70d3239042ad810280f7252403440718736044a009c81d10d6145400b40018002004c038838700c901c6009800107560196006812a806b045c02181fb03ba1ccca064001806a004c0218071022e01940bf8757000202042049303080e0b74175871d0e2e1c6c0f6818908f644242db94a522be07ec430811328de22bc39b91ca80e301940bf82f3081200043ab406580ca07fc03882f3081200040be4071806a01940098043022e01ec000939700e2022423e813681134e5c095840905ba4c0c305915f0226064c0a6407b83fe05f2032c757036a044409b80010026010c0c0807b022e182c0328837107221846dd82dd22d210140958071071a05340c7811280f716ec000821b112a47fc0fd847b0d4a1ccc380919480cb11f48ca8a59286606540f78c18806b04443ab401394763d7408f81170256019401a8f5d0216019408f8f5d025628ec08b801303f6077409b860d0e4e1284097801700920532032c11f19f205fc03d87570396074c2fd82bd040e022406882eb00ca102c38e8393128207b201ac013032205cc0af803b1f4e07ec30686a70c1e00d407781ef002d01ee0bf81230132062403d8719039e1b5431a412382fe082a088c0950002044467c8403010206f40918229272e0f9c0e18c60837b00042018219014a33e404a8111002606f48bf81c3064e082210cc0010806539c01642178886010a09cc2dd0272551210ac3fb29bd084623d950703f5083e0318040841b164c24b41898b5e0622105c5b1031107b62d9818883cb12340c441e3891e06220e8c1d10311074e2e78188839717440c441b18b9a06220d0c1d3031105fe0e5818882eb148c0c441718a3e06220b6c7270361034e13780d2825b133c0964165a126059207ac0f5055902ee05d81a081a70a6c069409d882202720a7c7af110104be306873302ea11f4289886527765124a5b410b9f4e01b207dc4c500d103ce018804280e31d5403840c783ca01a205fd513243247e204bc5851729021e04380971b260c1c6ce4097825e07b2047c779022d021e7218d8d06163922026c143050605e2025c04d00f6024c255802b0096042404b407d8fa605c2032c395146d00060008021826a031a000c0011b8e01b2000cf5d02da0bcc08b800100ca0544021860b004200ec0db84411299008603e818900021004010808f040d01f616e82f3022e000403281510086021c200802100f9021e01d81b7121901f60a88043022e081c03e810b00750196000875505e610041a28011000e10c417382351e42021c0c4806501e5021e24985b080cb045c2c985bb092a25bc09a80be80031d5417984010042106c583814f0022001c043920501e601a45398065015201e40bb804305ba0bcc08b8001031216ec17793f301f61d44455885310c64b348af843b08f63bac69840fb8e6e207407d85810c6503ce09a80f2829f00040c48151005a06dc507887d104a010ca2980ee811f0bcc20080790cbe023c0e7410b8c1611f46dd8441102d0086113810b0041047e0a785cb02a100863aa898b023e2a1461c8020823f047c1a2831c823f01a44c5811f129100b60a88071022e010c50781b7113621340f18001031206dc0bf8ab3005a476c0b941e382a2283c08b804300e206dc00081e30bb609940bf84af09ca423c0b9417f88761de2038c0710efe01a2038c1ef02a2283c003807101b2044c0c0818d0aaa005a038c1ef02a2010c09b8181002e045c22080710312072c49e40578b0a1ab402b8b5902fd00567d381fa801b005400640c7802a031a09cc0150271051e00a814683fb00544f0402d802a00b20b5c01502d507ee00a8c54815f005405740d9802a03620fbc01514e107c600a841280ab005402a41a7802a069a0f1c015210d078600a829083bf005444741dd802a120a0ebc01524fd072600a958c838f0054a7941c5802a3e720e0c015145106fe00a9446836f005462941b3802a25c20d6c015123106a600a88ea834700544b2419b802a25aa0cac0151951063600a8bd283030054623417d802a316a0bcc01515b1050e00a8b2c826f0054609412b802a2c92094c0151621047600a8b00822f005462c4113802a2e2207dc015173d03ce00a8aa681db005456a40e9802a23fa06ac015148902fe00a8a9c8173005455840b1802a2862054c0151535029e00a8a7e81332ce40c440638a36062202cc6190f5e02ec06582f710f500560038014809f146c38c81e1017d012e45d87fa808f122c36284fb09c501062d68188803f4e040c440199f4204ec3108255254a161400c801f008206fc0be402f836a071c200822522b9008611388dd11950036006839900be008413b80ee80430e64006875502be313c182805f04aa05a409a81df0a4e00842c180e10886011c01d80a909da29ac4138807103600bc23c40478bfa029a010c00d004206441cc805f250a09540238b0714c602540e181cb009613e41bb8a8d295d012e4649034808f0e643aa815f189e00ec22380470076149c22884ed1d8d011e3aa94b1004200340c88399189e00ec223875502be001c02f84e5022e01643768527008e03cc22882e709a613547664047a50a09540d99015026e) (ReplayFast.packedGroup 6 0x26c2ca81fa801300242c08068801346bc004802b00d216040a08d4f1d9201b2015c02b006b0ac4034402b801200ac03485810282501408a806d1f4e49a2015c02b00d2050401d84ed02bd00ae0348757127207bc0248055028207ec013c15f015e052200dc10903b6265c0aa4009806a000c01a8107000e146401c813f0036558430a802b11f20fa417c83c701ea0a6476480088037001c01a8039027e00dc08381170036185c4bb8077007d006e0038035007205bc09f81410b0200dc0838519003601dc47c8161078e15bc2b88649014a124c09684db03ba04640d38eee8037045c003803500722acc09f81410b0200dc0838519007e009c1c994c3039e0f1c2b79167013e07ec00f820d00a2016c02c801b0161016e0a187270131016623e807f1b51014605c801b02f100fe55985190eee250403c81b3035207b423e803f00b603a201fc0e70e4e0d5201cc107263a438486f93970196033c0a5844f16b6477c1b84037806a041c003956f1726112415880a1235215b45ad90df12ee06ac01f8d1f289d00d6003806b020e01ec227802b006a00dc01c94bd127219f201cc03500f6112422783ab00a23e843f58037020e016402d812b011a3e9c16e87270071016601a807b0892113c1d580511f421fac89f8037000e01ac08389770a32020405e8d75078e1ca42b781fb03ea007c02991a1022e077430680590e4e075c4714081806e01ec2278035075601440cb800700d6041c4bb802b010209e4168833b06e50206224844f00a23e843f5913f02de001c035810712ee00ac137829d053207ec00480d1022e0774368860d00b235d4393856f0ae2007c10684e309ca35fc0184051820e07bc0a5403780f6001c0358107089e25dc7648035075601b201ac00700d6041c03d844f005625dc138808121be065c01a86310dee3b2402880a8806b146403d8449089e001c035810700561c5c4bb808121be3e840d28d370fd6065c13882750eae075c09a8631006a07ec57f873305a200dc9df80af03ba238a040c7170a3205bc0f7821480f72acc0344059822e047405c812903b20272023c6c1001e459a01cc1fb0072045a018c39902bd007606c80010389000e023800f00b218540188007000600740a6872519f205f40898737110a21f47cb882501fa060403d80a9002204ac1ec81fd04aa27fc0568137087e13b45e484a3256d01ee003811307ae01967ae812a80b3000c00e814d0e4a000402388830eca221442d8f0b022e00c40038513001e05f408986a900b207ec7d381df0dc50166a6483790e7501360be80f1002d011e0008199038900c6018800e8073077407c40359f4e02a200ec00f000200c43ab80c7001e00c43ab828500d1003e040800100860194007801d000606640e28035007205cc0a2872310fa2154a7885bb113621345cb81b5057a08e42f64039808607143918283009a2c6c2dd8294806b00040cc81c50006019408280810086053401c804700b21e4c141803501350166391802e808f05340078043088e04da017c89b107601ea00eccf911f2010c0008199038a1c8c032800f0006226c41d810519f200bc00e8a6f03821d5ca83847b1dfe005a00ec1fb1eba007201cc065030100be01480cc803b010c04080e30255003e00781fb1eba00ba007c01d00ca000c00781c1008e05342898757000233e408280430e4618648c895070d86053c17c847b072a0da40e28f22805f019402380390086020400081c5037602a2007c00f003b0194023814d0072000402182290886071404d818a801f00040328105001e33e400e88f90c3225f40a7400f80ca011c01c87570002041404086f10d861bbc00e809109661a5c007401d83f600740328047007233e447c836900d900760328047029a00e4001800119f204140408043003a058c277802f106e21549cd80a8808f01943ab800119f20414023851914a2016437780890ee200a411b405994a208dc0bd838a808f01943ab800300020414064805908ce011c0328003038203243ab800119f2041405b801d005218740b182f9029e070c0dc93df033a1ba4045818303a902de0008065020a1d5c67c81cd046e02dc2c787190e3a024406e80bb030501660328757000233e4082800500b2464417c81cd016e163c4a489dc814f04d405340e79a4e06b2066c61d019901960cc80648033006403440d38d5e07ea066c02b05f2228435084db00a502b630a8635089a00ac47c80d305f23ce204cc6b50e6603e49d188e28113515405b817b0372058a040c00101d901ee303870501f900e60088173002246dc07780010eae071401880430006226c41d88291d22211c0c3400382fe000a01ac0110255000e67c807b0102000c0b180350e3a05d4203840b00560d141c0403582c600040c481ed0be617ec0f28207040a0af401c802b020e27fc08181fc8007000400187190e361c4c92f400380f602043aa80010006048c0f6871d080e102c9f780ad1f1653b40008f8705ba106c0d887550112366401a408980c64c1a001c07b01020004001818917be17ec10382bd011223e42054089a75e3e2c47288f4800701ec04080010e3a102c9f7849305ea04847c588c30086081c00186348103000406681d30312048c38e847b03c6135c26d8407156e045c9f7841b130a52dc0fd407b80020414040807b03c6))) (q (q (ReplayFast.packedGroup 6 0x1400480ed004601e403a80b50182030c70c837308c6021a011c04301da002c034800d00aa002404b800701c220740958023033e1874231801f031a0be4350847b03ca14542e1815680470a0c00580550e4600b408b800b0012038402a80630b86008a006c00d00164594095401980160064021402f90fa20bc093400d801a003c0058009002e07dc0c0802f01da00c4021873500161c8c82b8afb1156018c1ae402f8302003c0c6800b0012005c04a800703ae03dc034819105ba04ec4e48367254d00962aa8112800b00ac0058005001e001c0eb800900860e640fb800d01c205cc82b8e911155001600580210086116400f818d002603b4095802500c60a0c00480e1036e01a4391802d02e616fc017899b0c12182c0fd8117000a0a5401d402f80861c8c01081b7000e04ac43e870d0e1e01c2016c72310fa3e3c2c28b9d0a76046c21d8039075100960058009004203842e1851508b2007c0c6801301da06dc003881d00860354089837b05061c8c441887d02ae46045cb80671e3e1f1c7c7847b0d4a045c30383a90d46079c35b401f8016002401080e1000e0fc40eb801f1006035200fc00707e210ac0eb800b0012008407081b7103a01a4021801d0b0a00942db801f227e151a012c00b000e075c004881d02b600840db8e910085008e1ff8060803b002c00480e102e6415c45587e502564e540da800b0e46007c2db9036800b0014004806303ca04c40f2820e802b018c00a400b804a05f4003801d005606fc0a680d50732072400580ed02261bac01e8016801700ac0038113003a03540df872700161d243f68001031a04e4a8b400b822e00740a6872501aa1aa4011812b036e219c455802d0062007401281b70392002c01f4023822e1aa400e80d5029a1c940128011015200bc005802301d900be35480d5031a55140b5402d824a0e64392889b1052238c488870703f614bc21d806d181e00cc021401d800e000c012802b073200740c681d70e4e05f40898737005a034c471402d8e6e221447187e30d4a1aa4a8b875b022d00963aa816b004246dc0a6802d01b206340c08169006e005c43388ab083e04342ab8025030900b6010814d005a00040e2802f119a005a016c021029a00b40768151042d00c600381d6805b00840958415060a053421d91b7006207243a487db005a063401fc02f0dd6005a016c3c1005a01b2018c031029900de2aa80fe8063110c079402d850652fc0214025836a16dc01f401b84fe06ec06f82110049005600d81ed13260622000cf5d002a004c00080d50002010c0958723036e21f4412814d0886121a009c00b0eaa005402180130e4600040048031036e00b40c0803b1722005a018c10f1f55004e03e800b800e004c9b48041006e0b9c000801300620bcc00580eb02b2315c1ca89f50462054c8a28146808308f40094037802608f4179840507260e548ff889509b6102403980370082074402980931281010617991ff112a136c0b28f3b063900de1798041080900c6179807300621c6c350823d006e010604288f8806f012c101403185e645b4ab98c570639004e003811702fa1aa40238009002a010c3058723000220740188011025606dc06a8045110a21f44d5918110c23c2c23d85b7017e00dc38e8013008100c600a80430c161c8c0248883110a215c4308f0b006204ac9cf80a8808f011c024c0011eba06da023c00702fa005402181170c161c8c000830507e2220c442887d0e92215c43087651e163e3c41287a30d52544c4d582dd006204ac06a939f029a00dc09283a9050e09ec019841b081206d419881f31c3a084c06b81a30f7e020c37240338e46238c383945c806300441c380bf0e6e029a00ac06500620e6400a814c80630e640a88001037e1c9c1cc80a3022e00c44338885071a00cc455885b299207ea018c015000206dc09580a300021c9c43388ab022e0534004881d009a018c3ab803123f2106ca4f805700d1005600081b70256035400a81250e3618d421d8edc802b028c08b8001036e04ac3938867110a22ac42d806d2992005201fc171031100be001803f0eaa00ba01cc70d0f2500be003811300560e6400481c900560dec01f80070732459c004806900da03b4017816d1f1e0ea414180431da219dc8e694bf02ba0174229402f80560e6439b817301da01b400480ef06f6459c39380390a2616ec03381170a2600bc78f4039833600ac1bd803f000e0e648b3872702e200e443e8f8f07520a0c02181eb014a06840f6403983360e648b381e503da06840f58043050600e201fc17d000e03b401580d5022600f6393839922ce220c3b288851e16059c3d0887d1f1e1b74004837b07ae0f640d181c901520ea41418043007a3e9c1a8831303f607e4a1f80b3004d00f67d3899103f500e6393887d1f1e0ea41bd8112806f1c341bc8709017d00ae010812a804b031408b4009807a0024012802b00be3e8401b81b700863d64095828301d900de0248756805710ec559805e804b14640348581233600f4034802b004a3e840db80091eb2010a015c03d00d23e840db800900861604072929d235e2acc3bb843b006e023a012c0091f421604559843b004a0024021851916b2071c01588f90072281c0fd4039836e1aaa01bd29d05e21ec419084ab0d4100ae0048043008e1de408b8f590d56) (ReplayFast.packedGroup 4 0x1c9c0058009002e071400881c501da004c06a812b0e4e002c00480170006063400380250019004e0be812b000a01143e3881b026602a4276802719fa07ec21d8c0e801f00140058009027a01b2006c005001601a41008172800b001402187230016002400b8137001a000400781f1172206040198069004204ac055806316e500465c887550301003e005800d001e09dc034400f801a000400281370016002400b818109d600c42ac400d8086002c00480170e460034007818d03c200440c0855502d5004600c800d81da010c00281370e46035402a800d002202a4080817d0882006a006c043000a04dc00680ed00aa04ac02182830016035400281370e46036c16e8013005a01a2009c0430e4622147cb800b0012005c38e80631456170c01994710b39003602a800b0012005c3918b910301001600280430e46002c004800d002600840db802f002d004e00e8f5d001a002c00e801300aa010c3918867105a007c0958173001600740098063000a010c00480ed002e16fc9379323133500760158399001a07c400f804300160024003818d103a075c00e401f801a002c0048023000200dc01c820f1ea2007a01cc00d004600040194037801a008c000800b001243dc00fc01f031900ce02187230016002400b80d509860632011c0210016)) (q (ReplayFast.packedGroup 2 0x2c01a800480030014003800b00de045c00180070eaa00040058009002e05f409b921700c6003400a8b9d00d1003600580070eaa05f40048017022e04dc90b806301f5001e001800502ee1d5a001c021000604dc003817d000a002c0958727038a01bc0058009002e07a40c040078006003c09b40038256) (ReplayFast.packedGroup 1 0x38003001600040048005009e03ea002c0090016001400180010c2a4b84003819b00d206bc014808c8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46274 : (runProg 6 (evenMask 217) (s46274,get4 s46274 0) p46274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h63 h64 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s46274 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z689,(R (R Z4908 u32 32) u96 96),Z689,Z689⟩,⟨Z1487,(R Z5584 u124 124),Z1487,Z1487⟩,⟨(R u128 Z2499 128),(R Z7268 u44 44),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z268,Z3837,Z268,Z268⟩,⟨Z879,(R (R Z5102 u32 32) u96 96),Z879,Z879⟩,⟨Z1893,(R Z5759 u124 124),Z1893,Z1893⟩,⟨Z2719,Z7636,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z392 1),Z4256,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1074,(R Z5325 u124 124),Z1074,Z1074⟩,⟨Z2072,Z6732,Z2072,Z2072⟩,(R u57 Z2935 57)⟩,⟨⟨Z545,Z4610,Z545,Z545⟩,⟨(R u57 Z1251 57),(R (R Z5437 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2272,Z6925,Z2272,Z2272⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z725 7),Z4962,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1572 63),(R (R Z5614 u32 32) u96 96),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2560,(R Z7379 u44 44),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z3877,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z950,(R Z5155 u124 124),Z950,Z950⟩,⟨(R (R Z1945 u46 46) u54 54),Z5792,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7727 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z453,(R (R Z4320 u32 32) u96 96),Z453,Z453⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5348 u32 32) u96 96),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u121 Z2125 121),(R Z6789 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z583,(R Z4716 u124 124),Z583,Z583⟩,⟨(R u28 Z1299 28),Z5473,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6990 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z773,(R (R Z4987 u32 32) u96 96),Z773,Z773⟩,⟨(R u36 Z1724 36),(R (R Z5633 u32 32) u96 96),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2636 u52 52),(R (R Z7497 u44 44) u82 82),(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3997 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z981 28),(R Z5233 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1987 7),(R Z5826 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,(R Z7799 u44 44),Z2848,Z2848⟩⟩,⟨⟨Z482,(R (R Z4434 u32 32) u96 96),Z482,Z482⟩,⟨(R u71 Z1165 71),Z5384,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6855,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨Z626,(R Z4797 u124 124),Z626,Z626⟩,⟨Z1381,(R (R Z5510 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2408,Z7077,Z2408,Z2408⟩,Z3521⟩⟩,⟨⟨⟨Z188,Z3801,Z188,Z188⟩,⟨(R Z808 u96 96),Z5038,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1808,Z5717,Z1808,Z1808⟩,⟨Z2658,(R (R Z7559 u52 52) u82 82),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),Z4082,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1032,Z5288,Z1032,Z1032⟩,⟨(R u71 Z2023 71),(R Z5866 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7832 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4458 u32 32) u96 96),Z517,Z517⟩,⟨Z1212,Z5405,Z1212,Z1212⟩,⟨Z2224,Z6886,Z2224,Z2224⟩,Z3325⟩,⟨⟨Z653,(R (R (R Z4836 u32 32) u96 96) u124 124),Z653,Z653⟩,⟨(R u28 Z1404 28),Z5546,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2451 u127 127),(R Z7172 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z4933,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5601 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7298,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,⟨Z885,(R (R Z5116 u32 32) u96 96),Z885,Z885⟩,⟨Z1899,Z5770,Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7656 u44 44),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4264 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1078,Z5332,Z1078,Z1078⟩,⟨(R Z2079 u100 100),Z6755,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u28 Z552 28),Z4650,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1270 121),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2290 u100 100),Z6939,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z740 71),Z4972,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1600 u96 96),(R (R Z5619 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2585 u54 54),(R Z7392 u44 44),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z309 7),Z3881,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z964,(R Z5181 u124 124),Z964,Z964⟩,⟨Z1954,(R Z5800 u124 124),Z1954,Z1954⟩,⟨(R u63 Z2827 63),Z7769,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z466,(R (R Z4372 u32 32) u96 96),Z466,Z466⟩,⟨(R u7 Z1135 7),Z5365,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,(R Z6795 u82 82),Z2145,Z2145⟩,Z3018⟩,⟨⟨(R Z593 u92 92),(R (R Z4738 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1313,(R Z5479 u124 124),Z1313,Z1313⟩,⟨Z2336,(R Z7023 u44 44),Z2336,Z2336⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z781 u32 32),Z5015,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1755,(R (R Z5638 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2642,(R Z7515 u82 82),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z329 71),Z4010,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1002,(R (R Z5239 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u7 Z1995 7),(R Z5833 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2857,Z7809,Z2857,Z2857⟩⟩,⟨⟨Z486,(R (R Z4442 u32 32) u96 96),Z486,Z486⟩,⟨(R u71 Z1172 71),(R Z5388 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2210 u44 44),(R Z6867 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z632,(R Z4811 u124 124),Z632,Z632⟩,⟨Z1387,(R (R Z5514 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u63 Z2420 63),(R Z7094 u82 82),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3534⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3808,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u1 Z814 1),(R Z5045 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u100 100),Z5728,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2662,(R (R Z7566 u52 52) u82 82),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z362 71),Z4110,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1050,(R Z5301 u124 124),Z1050,Z1050⟩,⟨Z2038,Z6513,Z2038,Z2038⟩,⟨(R u128 Z2909 128),(R Z7840 u52 52),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z522,(R (R (R Z4463 u32 32) u96 96) u124 124),Z522,Z522⟩,⟨Z1224,(R Z5410 u124 124),Z1224,Z1224⟩,⟨Z2230,Z6890,Z2230,Z2230⟩,Z3351⟩,⟨⟨Z658,Z4856,Z658,Z658⟩,⟨(R u28 Z1414 28),Z5551,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2463,(R Z7198 u44 44),Z2463,Z2463⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z710 7),Z4943,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1509 62),(R (R Z5605 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2525 57),(R (R Z7316 u44 44) u82 82),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z291,Z3862,Z291,Z291⟩,⟨Z940,(R (R Z5120 u32 32) u96 96),Z940,Z940⟩,⟨(R Z1919 u97 97),(R Z5777 u124 124),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2745 u61 61),(R Z7682 u44 44),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4286,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1087,(R Z5338 u124 124),Z1087,Z1087⟩,⟨(R u57 Z2086 57),(R Z6760 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u28 Z560 28),(R Z4665 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1277 121),Z5457,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6957 u52 52) u82 82),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),(R Z4977 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5623 u32 32) u96 96) u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z7457 u44 44),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z3885,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z969,(R Z5206 u124 124),Z969,Z969⟩,⟨(R Z1973 u118 118),(R Z5812 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2832,(R Z7778 u44 44),Z2832,Z2832⟩⟩,⟨⟨Z472,(R Z4416 u124 124),Z472,Z472⟩,⟨(R u7 Z1143 7),Z5375,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6816 u52 52),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z597 u92 92),(R (R Z4755 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z5486 u124 124),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7032 u44 44) u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z788,Z5025,Z788,Z788⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z5643 u32 32) u96 96),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2646,(R (R Z7535 u44 44) u82 82),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z333 71),Z4024,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5243 u32 32) u96 96),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u71 Z2010 71),Z5844,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2872 u127 127),(R Z7814 u44 44),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z490,(R (R Z4446 u32 32) u96 96),Z490,Z490⟩,⟨Z1186,Z5393,Z1186,Z1186⟩,⟨Z2215,Z6875,Z2215,Z2215⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z641,(R (R Z4828 u32 32) u96 96),Z641,Z641⟩,⟨(R Z1391 u92 92),(R (R Z5518 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2431,Z7160,Z2431,Z2431⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3825,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z851 65),(R Z5054 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1825 36),(R Z5741 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2693,Z7598,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4140 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1056,(R Z5308 u124 124),Z1056,Z1056⟩,⟨(R u36 Z2047 36),Z6649,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u128 Z2913 128),(R Z7846 u52 52),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z529,(R Z4548 u124 124),Z529,Z529⟩,⟨Z1231,(R (R Z5418 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2235,Z6895,Z2235,Z2235⟩,Z3372⟩,⟨⟨Z669,Z4868,Z669,Z669⟩,⟨Z1447,Z5562,Z1447,Z1447⟩,⟨Z2485,Z7258,Z2485,Z2485⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z719 7),(R Z4950 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1520 62),(R (R Z5610 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2544 121),(R Z7366 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z295,Z3873,Z295,Z295⟩,⟨Z944,(R (R Z5124 u32 32) u96 96),Z944,Z944⟩,⟨(R Z1923 u97 97),(R Z5784 u124 124),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2764,(R Z7687 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z436,(R Z4308 u124 124),Z436,Z436⟩,⟨Z1105,(R (R Z5344 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u121 Z2112 121),Z6784,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z576,Z4696,Z576,Z576⟩,⟨Z1288,Z5466,Z1288,Z1288⟩,⟨Z2313,Z6979,Z2313,Z2313⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z758,(R (R Z4983 u32 32) u96 96),Z758,Z758⟩,⟨(R u1 Z1672 1),(R (R Z5628 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R (R Z7484 u44 44) u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3979,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z973,Z5214,Z973,Z973⟩,⟨Z1977,Z5819,Z1977,Z1977⟩,⟨(R u63 Z2839 63),(R Z7791 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z478,(R (R Z4429 u32 32) u96 96),Z478,Z478⟩,⟨(R u7 Z1149 7),Z5379,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z6848,Z2177,Z2177⟩,(R u57 Z3032 57)⟩,⟨⟨Z615,(R Z4782 u124 124),Z615,Z615⟩,⟨(R u28 Z1347 28),(R Z5497 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2402,Z7063,Z2402,Z2402⟩,Z3505⟩⟩,⟨⟨⟨Z162,Z3782,Z162,Z162⟩,⟨Z802,Z5030,Z802,Z802⟩,⟨Z1765,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1765,Z1765⟩,⟨Z2652,(R Z7552 u82 82),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z4060,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1021 u92 92),(R Z5266 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2018 71),(R Z5855 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2876 u127 127),(R (R Z7828 u44 44) u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z500,(R (R Z4451 u32 32) u96 96),Z500,Z500⟩,⟨Z1205,Z5398,Z1205,Z1205⟩,⟨Z2220,(R Z6880 u44 44),Z2220,Z2220⟩,Z3318⟩,⟨⟨Z649,(R (R Z4832 u32 32) u96 96),Z649,Z649⟩,⟨(R u28 Z1397 28),(R Z5540 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2440,(R (R Z7168 u44 44) u52 52),Z2440,Z2440⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3829,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z859 u82 82),(R Z5086 u124 124),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5754,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z2713 u100 100) u124 124),Z7618,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z370 71),Z4220,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1067,Z5318,Z1067,Z1067⟩,⟨Z2058,(R Z6717 u82 82),Z2058,Z2058⟩,Z2923⟩,⟨⟨Z540,Z4574,Z540,Z540⟩,⟨Z1235,(R (R Z5433 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2239,(R Z6899 u52 52),Z2239,Z2239⟩,Z3384⟩,⟨⟨(R Z678 u46 46),Z4886,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1470 u61 61),Z5574,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2489,(R Z7263 u52 52),Z2489,Z2489⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z699 u94 94),Z4915,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1490,(R (R Z5598 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u128 Z2500 128),Z7273,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z270,Z3839,Z270,Z270⟩,⟨Z882,Z5110,Z882,Z882⟩,⟨Z1894,Z5761,Z1894,Z1894⟩,⟨Z2731,(R Z7639 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4261 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1075,(R (R Z5327 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2076,Z6733,Z2076,Z2076⟩,(R u57 Z2936 57)⟩,⟨⟨Z546,(R Z4616 u124 124),Z546,Z546⟩,⟨Z1256,(R (R Z5438 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2275,Z6927,Z2275,Z2275⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z733 71),Z4963,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u32 32),(R (R (R Z5615 u32 32) u96 96) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2570,(R Z7384 u44 44),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z305 7),Z3878,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z952,(R Z5163 u124 124),Z952,Z952⟩,⟨(R (R Z1949 u46 46) u54 54),Z5793,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),(R (R Z7728 u44 44) u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z456,Z4332,Z456,Z456⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5349 u32 32) u96 96),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z6790,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z585,(R Z4724 u124 124),Z585,Z585⟩,⟨(R u28 Z1300 28),Z5474,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2321 u61 61),Z7001,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z776,(R (R Z4988 u32 32) u96 96),Z776,Z776⟩,⟨(R u36 Z1726 36),(R (R Z5634 u32 32) u96 96),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2637 u52 52),(R Z7505 u82 82),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3998 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z982,(R (R Z5236 u32 32) u96 96),Z982,Z982⟩,⟨(R u7 Z1990 7),Z5829,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2852,(R Z7801 u52 52),Z2852,Z2852⟩⟩,⟨⟨Z483,(R (R Z4436 u32 32) u96 96),Z483,Z483⟩,⟨(R u71 Z1167 71),Z5385,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6859 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨Z628,(R (R Z4800 u32 32) u96 96),Z628,Z628⟩,⟨Z1384,(R (R Z5511 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u63 Z2413 63),(R Z7078 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3522⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3803,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z809 u96 96),Z5039,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5721,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2659,(R (R Z7561 u44 44) u82 82),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),Z4092,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1044,Z5289,Z1044,Z1044⟩,⟨Z2024,(R Z5869 u124 124),Z2024,Z2024⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7833 u44 44),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4460 u32 32) u96 96),Z518,Z518⟩,⟨Z1215,(R Z5406 u124 124),Z1215,Z1215⟩,⟨Z2225,(R Z6887 u82 82),Z2225,Z2225⟩,Z3326⟩,⟨⟨Z654,Z4849,Z654,Z654⟩,⟨(R u28 Z1408 28),Z5547,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2452 u127 127),Z7179,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z4935 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5602 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z7300,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z3859,Z288,Z288⟩,⟨Z917,(R (R Z5117 u32 32) u96 96),Z917,Z917⟩,⟨Z1900,(R Z5772 u124 124),Z1900,Z1900⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7658 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4270,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1079,Z5333,Z1079,Z1079⟩,⟨(R Z2081 u100 100),Z6756,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z554 28),Z4656,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1271 121),Z5454,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2291 u124 124),Z6941,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3425⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3716,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u71 Z742 71),Z4973,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5620 u32 32) u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7393 u44 44) u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z312 7),Z3882,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z966,(R Z5188 u124 124),Z966,Z966⟩,⟨Z1957,Z5804,Z1957,Z1957⟩,⟨Z2828,Z7771,Z2828,Z2828⟩⟩,⟨⟨Z467,Z4392,Z467,Z467⟩,⟨(R u7 Z1137 7),Z5368,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6807,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z594,Z4747,Z594,Z594⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z5481,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2339,Z7024,Z2339,Z2339⟩,Z3473⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3761,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z783 u32 32),Z5017,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1756,(R (R Z5639 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2643,(R (R Z7518 u44 44) u82 82),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z330 71),Z4014,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1003,(R (R Z5240 u32 32) u96 96),Z1003,Z1003⟩,⟨(R u7 Z1996 7),(R Z5835 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2858,(R Z7810 u52 52),Z2858,Z2858⟩⟩,⟨⟨Z487,(R (R Z4443 u32 32) u96 96),Z487,Z487⟩,⟨(R u71 Z1174 71),Z5390,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2212 u44 44),Z6869,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3231 63)⟩,⟨⟨Z635,(R (R Z4813 u32 32) u96 96),Z635,Z635⟩,⟨(R Z1388 u92 92),(R (R Z5515 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2423,Z7106,Z2423,Z2423⟩,Z3545⟩⟩,⟨⟨⟨Z194,Z3818,Z194,Z194⟩,⟨(R u1 Z817 1),Z5048,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u97 97),Z5729,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2663,(R Z7584 u44 44),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z363 71),(R Z4116 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1051,Z5304,Z1051,Z1051⟩,⟨(R u36 Z2041 36),(R Z6525 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2910,(R Z7843 u44 44),Z2910,Z2910⟩⟩,⟨⟨Z523,(R (R (R Z4464 u32 32) u96 96) u124 124),Z523,Z523⟩,⟨Z1227,Z5412,Z1227,Z1227⟩,⟨Z2232,Z6892,Z2232,Z2232⟩,Z3353⟩,⟨⟨Z663,(R Z4857 u124 124),Z663,Z663⟩,⟨(R (R u28 Z1415 28) u32 32),Z5555,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7199,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z713 7),Z4945,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1510 62),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2535 121),(R Z7328 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z292,Z3863,Z292,Z292⟩,⟨Z941,(R (R Z5121 u32 32) u96 96),Z941,Z941⟩,⟨(R Z1920 u97 97),Z5780,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2757,(R (R Z7683 u44 44) u52 52),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z428 65),Z4298,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1088,(R (R Z5341 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u28 Z563 28),(R Z4667 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1279 121),Z5460,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6975,Z2295,Z2295⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),(R (R Z4980 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1605 u127 127),(R (R Z5625 u32 32) u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2610 u82 82) u122 122),Z7458,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3886,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z970,(R (R Z5209 u32 32) u96 96),Z970,Z970⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5814 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u63 Z2833 63),(R Z7785 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z473,(R (R Z4425 u32 32) u96 96),Z473,Z473⟩,⟨(R u7 Z1145 7),Z5376,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z6818,Z2164,Z2164⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z598 u92 92),Z4759,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1341,(R Z5492 u124 124),Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),Z7038,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z795,Z5026,Z795,Z795⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z5644 u32 32) u96 96),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2647,(R (R Z7544 u52 52) u82 82),Z2647,Z2647⟩⟩,⟨⟨Z334,Z4030,Z334,Z334⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z5244 u32 32) u96 96),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u71 Z2012 71),(R Z5845 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2873 u127 127),(R Z7823 u44 44),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z491,(R (R Z4447 u32 32) u96 96),Z491,Z491⟩,⟨Z1195,Z5394,Z1195,Z1195⟩,⟨Z2216,(R Z6876 u52 52),Z2216,Z2216⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z644,(R (R Z4829 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1392 u92 92),(R (R (R Z5519 u32 32) u96 96) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2432,(R Z7163 u44 44),Z2432,Z2432⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3826,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z5060 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1831 36),(R Z5745 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2696,(R Z7601 u44 44),Z2696,Z2696⟩⟩,⟨⟨(R u71 Z367 71),Z4192,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1058,(R Z5310 u124 124),Z1058,Z1058⟩,⟨(R u36 Z2048 36),Z6713,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2914,Z7847,Z2914,Z2914⟩⟩,⟨⟨Z531,Z4556,Z531,Z531⟩,⟨(R Z1232 u96 96),Z5422,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2236,Z6896,Z2236,Z2236⟩,Z3375⟩,⟨⟨(R Z675 u46 46),Z4869,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1449,(R Z5564 u124 124),Z1449,Z1449⟩,⟨(R u128 Z2486 128),Z7260,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z720 7),(R (R Z4953 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R (R Z5611 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z7367,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,Z3874,Z296,Z296⟩,⟨Z945,(R (R (R Z5125 u32 32) u96 96) u124 124),Z945,Z945⟩,⟨Z1924,(R Z5786 u124 124),Z1924,Z1924⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7701 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z440,(R (R Z4317 u32 32) u96 96),Z440,Z440⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5345 u32 32) u96 96),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u121 Z2115 121),Z6785,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z577,Z4698,Z577,Z577⟩,⟨(R u28 Z1289 28),Z5467,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6980 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z762,(R (R Z4984 u32 32) u96 96),Z762,Z762⟩,⟨Z1712,(R (R Z5629 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2632,(R Z7485 u44 44),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3986,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z975 28),Z5215,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1981 7),Z5820,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2840 63),(R (R Z7792 u44 44) u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z479,(R (R Z4430 u32 32) u96 96),Z479,Z479⟩,⟨(R u71 Z1158 71),(R Z5380 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6849,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z3033 57)⟩,⟨⟨Z620,(R (R Z4786 u32 32) u96 96),Z620,Z620⟩,⟨(R u28 Z1349 28),(R Z5501 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 Z2404 63),(R Z7064 u44 44),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3506⟩⟩,⟨⟨⟨Z179,Z3784,Z179,Z179⟩,⟨(R Z805 u96 96),Z5031,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1767 36),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2655,(R (R Z7553 u44 44) u82 82),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),Z4064,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z5275 u124 124),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u71 Z2019 71),(R Z5858 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2877 u127 127),(R Z7829 u44 44),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z503,(R (R Z4452 u32 32) u96 96),Z503,Z503⟩,⟨(R Z1206 u32 32),Z5399,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2221,(R Z6881 u52 52),Z2221,Z2221⟩,Z3321⟩,⟨⟨Z650,(R (R Z4833 u32 32) u96 96),Z650,Z650⟩,⟨(R u28 Z1398 28),Z5542,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2448 u127 127),(R Z7169 u44 44),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z873,(R (R Z5089 u32 32) u96 96),Z873,Z873⟩,⟨Z1871,Z5755,Z1871,Z1871⟩,⟨(R (R Z2716 u100 100) u124 124),Z7624,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z386,Z4242,Z386,Z386⟩,⟨Z1070,Z5319,Z1070,Z1070⟩,⟨Z2059,Z6719,Z2059,Z2059⟩,(R u128 Z2924 128)⟩,⟨⟨Z541,Z4578,Z541,Z541⟩,⟨(R u57 Z1239 57),(R (R Z5434 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,Z6900,Z2240,Z2240⟩,Z3385⟩,⟨⟨Z679,Z4891,Z679,Z679⟩,⟨(R Z1472 u61 61),(R Z5575 u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u128 Z2490 128),Z7264,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3652,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z701 u94 94) u110 110),Z4918,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5599 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2502 u110 110),(R (R Z7288 u44 44) u52 52),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z285,Z3840,Z285,Z285⟩,⟨Z883,Z5111,Z883,Z883⟩,⟨Z1895,(R Z5766 u124 124),Z1895,Z1895⟩,⟨Z2735,(R Z7641 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4262 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1076,Z5330,Z1076,Z1076⟩,⟨(R Z2077 u100 100),(R Z6744 u44 44),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u28 Z549 28),Z4632,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1265 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2281,(R Z6928 u44 44),Z2281,Z2281⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z736 71),(R (R Z4966 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1590,(R (R Z5617 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R Z2581 u52 52) u54 54),Z7385,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z306 7),Z3879,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z954,(R Z5170 u124 124),Z954,Z954⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5794 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2825,(R Z7729 u44 44),Z2825,Z2825⟩⟩,⟨⟨Z459,Z4340,Z459,Z459⟩,⟨Z1129,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1129,Z1129⟩,⟨(R Z2131 u97 97),(R Z6793 u82 82),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z587,Z4733,Z587,Z587⟩,⟨(R u28 Z1302 28),Z5476,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2332,(R Z7005 u44 44),Z2332,Z2332⟩,Z3469⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3758,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z779 u32 32),(R (R (R Z4989 u32 32) u96 96) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1728 36),(R (R Z5635 u32 32) u96 96),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R Z2638 u52 52),(R (R Z7508 u44 44) u82 82),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3999 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z984 28),(R (R Z5237 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1992 7),(R Z5830 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2854,Z7803,Z2854,Z2854⟩⟩,⟨⟨Z484,(R (R Z4440 u32 32) u96 96),Z484,Z484⟩,⟨(R u71 Z1169 71),Z5386,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R Z6861 u52 52),Z2189,Z2189⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z629,Z4802,Z629,Z629⟩,⟨Z1385,(R (R Z5512 u32 32) u96 96),Z1385,Z1385⟩,⟨(R u63 Z2415 63),Z7079,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3524⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3805,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z810 u96 96),Z5042,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5723 u124 124),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2660,(R (R Z7563 u44 44) u82 82),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z344 7),Z4094,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1046,(R Z5290 u124 124),Z1046,Z1046⟩,⟨Z2030,Z6029,Z2030,Z2030⟩,⟨(R (R Z2902 u54 54) u64 64),Z7834,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4461 u32 32) u96 96) u124 124),Z519,Z519⟩,⟨Z1220,Z5408,Z1220,Z1220⟩,⟨Z2226,Z6888,Z2226,Z2226⟩,Z3335⟩,⟨⟨Z655,Z4852,Z655,Z655⟩,⟨(R u28 Z1409 28),Z5548,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2453 u127 127),Z7185,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3658,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z705,(R (R Z4939 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1499 u125 125),(R (R Z5603 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2518 57),Z7302,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z289,Z3860,Z289,Z289⟩,⟨Z935,(R (R Z5118 u32 32) u96 96),Z935,Z935⟩,⟨Z1905,Z5774,Z1905,Z1905⟩,⟨(R (R Z2743 u54 54) u61 61),Z7659,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4274,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1081,Z5334,Z1081,Z1081⟩,⟨(R Z2082 u100 100),Z6757,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z2946 57)⟩,⟨⟨Z557,Z4658,Z557,Z557⟩,⟨(R u121 Z1274 121),Z5455,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6952 u82 82),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3427⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R u71 Z745 71),Z4975,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5621 u32 32) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2589,(R Z7394 u44 44),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z314 7),Z3883,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z967,(R (R Z5195 u32 32) u96 96),Z967,Z967⟩,⟨Z1963,(R Z5805 u124 124),Z1963,Z1963⟩,⟨Z2829,(R Z7772 u44 44),Z2829,Z2829⟩⟩,⟨⟨Z469,Z4396,Z469,Z469⟩,⟨(R u7 Z1139 7),(R Z5371 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6809,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z595 u92 92),Z4748,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5484,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7028,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z784 u32 32),Z5018,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1757,(R (R Z5640 u32 32) u96 96),Z1757,Z1757⟩,⟨Z2644,(R (R Z7520 u52 52) u82 82),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z331 71),Z4018,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1006,(R (R Z5241 u32 32) u96 96),Z1006,Z1006⟩,⟨(R u7 Z1997 7),Z5840,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,(R Z7812 u44 44),Z2863,Z2863⟩⟩,⟨⟨Z488,(R (R Z4444 u32 32) u96 96),Z488,Z488⟩,⟨(R u71 Z1175 71),Z5391,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2213 u44 44),(R Z6870 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z637,(R Z4824 u124 124),Z637,Z637⟩,⟨(R Z1389 u92 92),(R (R Z5516 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2428,Z7115,Z2428,Z2428⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3823,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z823 1),(R Z5049 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1819 36),(R Z5730 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2664,(R Z7586 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4138 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1053,(R Z5305 u124 124),Z1053,Z1053⟩,⟨(R u36 Z2042 36),(R Z6585 u44 44),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2911,(R (R Z7844 u44 44) u52 52),Z2911,Z2911⟩⟩,⟨⟨Z525,Z4536,Z525,Z525⟩,⟨(R Z1229 u96 96),(R Z5413 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2233,Z6893,Z2233,Z2233⟩,Z3355⟩,⟨⟨Z664,Z4864,Z664,Z664⟩,⟨(R u28 Z1418 28),(R Z5557 u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7211 u44 44) u82 82),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z714 7),Z4946,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1518 62),(R (R Z5608 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2538 121),(R Z7339 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,⟨Z942,(R (R Z5122 u32 32) u96 96),Z942,Z942⟩,⟨Z1921,(R Z5781 u124 124),Z1921,Z1921⟩,⟨Z2758,(R Z7685 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z430 65),Z4302,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1101 u54 54),(R (R Z5342 u32 32) u96 96),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2095 57),Z6764,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2956 121)⟩,⟨⟨Z573,(R Z4668 u124 124),Z573,Z573⟩,⟨(R u121 Z1280 121),(R Z5462 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2306,Z6976,Z2306,Z2306⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z751 71),(R (R Z4981 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R (R Z5626 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7473,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3974,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z971,Z5211,Z971,Z971⟩,⟨(R (R Z1975 u110 110) u118 118),Z5817,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u63 Z2836 63),Z7786,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z476,(R (R Z4427 u32 32) u96 96),Z476,Z476⟩,⟨(R u7 Z1146 7),Z5377,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,(R Z6835 u44 44),Z2166,Z2166⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z599,Z4764,Z599,Z599⟩,⟨(R u28 Z1344 28),Z5495,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2347 u125 125),Z7059,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z797,(R Z5027 u124 124),Z797,Z797⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R (R Z5645 u32 32) u96 96) u124 124),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨Z2649,(R (R Z7550 u52 52) u82 82),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z335 7),(R Z4044 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1019 u82 82),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R u71 Z2013 71),(R Z5848 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2874,(R Z7825 u52 52),Z2874,Z2874⟩⟩,⟨⟨Z492,(R (R Z4448 u32 32) u96 96),Z492,Z492⟩,⟨(R Z1203 u32 32),(R Z5395 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2217,(R Z6878 u44 44),Z2217,Z2217⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z646,(R (R Z4830 u32 32) u96 96),Z646,Z646⟩,⟨Z1393,Z5532,Z1393,Z1393⟩,⟨Z2434,Z7164,Z2434,Z2434⟩,Z3560⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3827,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z854 65),(R Z5071 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z5748 u124 124),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2699,(R Z7603 u52 52),Z2699,Z2699⟩⟩,⟨⟨(R u71 Z368 71),Z4196,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1060,(R (R Z5314 u32 32) u96 96),Z1060,Z1060⟩,⟨(R u36 Z2049 36),Z6715,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u128 Z2921 128),(R (R Z7849 u44 44) u52 52),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z535,Z4562,Z535,Z535⟩,⟨(R Z1233 u96 96),Z5427,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2237,(R Z6897 u44 44),Z2237,Z2237⟩,Z3376⟩,⟨⟨(R Z676 u46 46),Z4876,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1461,Z5567,Z1461,Z1461⟩,⟨Z2487,(R Z7261 u44 44),Z2487,Z2487⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z722 7),Z4955,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1565,(R (R Z5612 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u121 Z2551 121),Z7369,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z297,Z3875,Z297,Z297⟩,⟨Z947,(R Z5146 u124 124),Z947,Z947⟩,⟨Z1925,Z5789,Z1925,Z1925⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7708 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z450,(R (R Z4318 u32 32) u96 96),Z450,Z450⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5346 u32 32) u96 96),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u121 Z2119 121),Z6786,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z579,Z4700,Z579,Z579⟩,⟨(R u28 Z1290 28),Z5469,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6985,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z769,(R (R Z4985 u32 32) u96 96),Z769,Z769⟩,⟨(R u36 Z1715 36),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2634 u52 52),(R Z7486 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3992,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z976,(R (R Z5222 u32 32) u96 96),Z976,Z976⟩,⟨(R u7 Z1984 7),(R Z5821 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2842 63),(R Z7793 u44 44),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z480,(R (R Z4431 u32 32) u96 96),Z480,Z480⟩,⟨(R u71 Z1161 71),Z5382,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6851,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z3034 57)⟩,⟨⟨Z621,Z4790,Z621,Z621⟩,⟨Z1358,(R Z5504 u124 124),Z1358,Z1358⟩,⟨Z2405,Z7073,Z2405,Z2405⟩,Z3517⟩⟩,⟨⟨⟨Z181,Z3787,Z181,Z181⟩,⟨Z806,Z5033,Z806,Z806⟩,⟨(R u36 Z1773 36),Z5708,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2656,(R (R Z7557 u44 44) u82 82),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4070 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1023,Z5277,Z1023,Z1023⟩,⟨(R u71 Z2021 71),(R Z5860 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,(R Z7830 u52 52),Z2878,Z2878⟩⟩,⟨⟨Z514,(R (R Z4454 u32 32) u96 96),Z514,Z514⟩,⟨(R Z1207 u32 32),(R Z5401 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2222,Z6884,Z2222,Z2222⟩,Z3322⟩,⟨⟨Z651,(R (R Z4834 u32 32) u96 96),Z651,Z651⟩,⟨(R u28 Z1402 28),Z5544,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2449,(R Z7170 u52 52),Z2449,Z2449⟩,Z3581⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,⟨Z875,Z5094,Z875,Z875⟩,⟨Z1879,Z5757,Z1879,Z1879⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z7627 u44 44),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z387,Z4244,Z387,Z387⟩,⟨Z1072,Z5320,Z1072,Z1072⟩,⟨Z2070,Z6720,Z2070,Z2070⟩,(R Z2927 u118 118)⟩,⟨⟨Z543,(R Z4582 u124 124),Z543,Z543⟩,⟨(R u57 Z1242 57),(R (R Z5435 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z6920,Z2241,Z2241⟩,Z3386⟩,⟨⟨Z680,(R Z4892 u124 124),Z680,Z680⟩,⟨Z1484,(R Z5579 u124 124),Z1484,Z1484⟩,⟨(R u128 Z2497 128),Z7265,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3653,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z4924 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5600 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2507,(R Z7290 u52 52),Z2507,Z2507⟩⟩,⟨⟨Z286,Z3854,Z286,Z286⟩,⟨Z884,(R Z5113 u124 124),Z884,Z884⟩,⟨Z1897,Z5769,Z1897,Z1897⟩,⟨Z2738,Z7652,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4263 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1077,Z5331,Z1077,Z1077⟩,⟨(R Z2078 u100 100),Z6749,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z2940 57)⟩,⟨⟨Z551,(R Z4644 u124 124),Z551,Z551⟩,⟨(R u121 Z1268 121),(R (R Z5440 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6937,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z739 71),Z4969,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,(R (R Z5618 u32 32) u96 96),Z1591,Z1591⟩,⟨(R (R Z2582 u52 52) u54 54),Z7389,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z308 7),Z3880,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z958,(R Z5176 u124 124),Z958,Z958⟩,⟨Z1951,Z5798,Z1951,Z1951⟩,⟨Z2826,(R Z7732 u52 52),Z2826,Z2826⟩⟩,⟨⟨Z462,(R (R Z4370 u32 32) u96 96),Z462,Z462⟩,⟨(R u7 Z1132 7),Z5363,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z6794 u82 82),Z2136,Z2136⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z590,Z4736,Z590,Z590⟩,⟨Z1305,Z5477,Z1305,Z1305⟩,⟨Z2334,(R Z7014 u52 52),Z2334,Z2334⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z780,(R Z5010 u124 124),Z780,Z780⟩,⟨Z1729,(R (R (R Z5636 u32 32) u96 96) u124 124),Z1729,Z1729⟩,⟨Z2640,(R (R Z7510 u52 52) u82 82),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4000 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z987 28),(R (R Z5238 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1993 7),Z5832,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2855,(R Z7808 u44 44),Z2855,Z2855⟩⟩,⟨⟨Z485,(R (R Z4441 u32 32) u96 96),Z485,Z485⟩,⟨(R u71 Z1171 71),Z5387,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z6865 u44 44),Z2207,Z2207⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨Z631,Z4807,Z631,Z631⟩,⟨Z1386,(R (R Z5513 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u63 Z2418 63),(R Z7092 u82 82),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3531⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3806,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z811,Z5044,Z811,Z811⟩,⟨(R (R Z1815 u97 97) u100 100),Z5725,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2661,(R (R Z7564 u52 52) u82 82),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z361 71),Z4108,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1049,(R Z5296 u124 124),Z1049,Z1049⟩,⟨(R u36 Z2036 36),Z6057,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7838 u44 44) u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z520,(R (R (R Z4462 u32 32) u96 96) u124 124),Z520,Z520⟩,⟨Z1221,Z5409,Z1221,Z1221⟩,⟨Z2228,Z6889,Z2228,Z2228⟩,Z3337⟩,⟨⟨Z657,Z4855,Z657,Z657⟩,⟨(R u28 Z1410 28),(R Z5549 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2454,Z7193,Z2454,Z2454⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z707 7),Z4942,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1507 62),(R (R Z5604 u32 32) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2524 57),(R Z7303 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,⟨Z938,(R (R Z5119 u32 32) u96 96),Z938,Z938⟩,⟨Z1911,Z5776,Z1911,Z1911⟩,⟨(R (R Z2744 u54 54) u61 61),Z7679,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4284,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1082,Z5336,Z1082,Z1082⟩,⟨Z2083,Z6759,Z2083,Z2083⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z558 28),Z4662,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1276 121),Z5456,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6955 u44 44) u82 82),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z746 71),Z4976,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5622 u32 32) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z7407 u44 44) u82 82),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z968,Z5198,Z968,Z968⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5809 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u63 Z2830 63),Z7777,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z470,Z4408,Z470,Z470⟩,⟨(R u7 Z1141 7),Z5374,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2161 u46 46),(R Z6814 u44 44),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z596 u92 92),(R Z4749 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5485,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7031 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z785,(R Z5019 u124 124),Z785,Z785⟩,⟨Z1758,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1758,Z1758⟩,⟨Z2645,(R Z7531 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z332 71),Z4020,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1015,(R (R Z5242 u32 32) u96 96),Z1015,Z1015⟩,⟨(R u71 Z2007 71),(R Z5841 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,(R (R Z7813 u44 44) u52 52),Z2864,Z2864⟩⟩,⟨⟨Z489,(R (R Z4445 u32 32) u96 96),Z489,Z489⟩,⟨Z1182,Z5392,Z1182,Z1182⟩,⟨(R Z2214 u44 44),(R Z6874 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z638,(R (R Z4827 u32 32) u96 96),Z638,Z638⟩,⟨(R Z1390 u92 92),(R (R Z5517 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2429,(R Z7154 u44 44),Z2429,Z2429⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3824,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z849 65),(R Z5052 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1822 36),(R Z5736 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2665,Z7597,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4139 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1054,Z5307,Z1054,Z1054⟩,⟨Z2044,Z6597,Z2044,Z2044⟩,⟨(R u128 Z2912 128),(R Z7845 u44 44),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z526,Z4541,Z526,Z526⟩,⟨(R Z1230 u96 96),(R Z5415 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2234,Z6894,Z2234,Z2234⟩,Z3357⟩,⟨⟨Z666,(R Z4866 u124 124),Z666,Z666⟩,⟨(R (R u28 Z1419 28) u32 32),Z5559,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7218,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z716 7),Z4948,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1519 62),(R (R Z5609 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2542 121),Z7340,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z3868,Z294,Z294⟩,⟨Z943,(R (R Z5123 u32 32) u96 96),Z943,Z943⟩,⟨(R Z1922 u97 97),Z5783,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2761,Z7686,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z431 65),(R Z4306 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1102 u54 54),(R (R Z5343 u32 32) u96 96),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2099 57),(R Z6775 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2957 121)⟩,⟨⟨Z574,(R Z4688 u124 124),Z574,Z574⟩,⟨Z1282,Z5465,Z1282,Z1282⟩,⟨Z2310,(R Z6978 u44 44),Z2310,Z2310⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z754,(R (R Z4982 u32 32) u96 96),Z754,Z754⟩,⟨(R u1 Z1666 1),(R (R Z5627 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R Z7483 u44 44),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3976,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z972 28),Z5212,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5818,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2838,(R Z7787 u44 44),Z2838,Z2838⟩⟩,⟨⟨Z477,(R (R Z4428 u32 32) u96 96),Z477,Z477⟩,⟨(R u7 Z1148 7),Z5378,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R Z6837 u52 52),Z2171,Z2171⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z609,(R (R Z4771 u32 32) u96 96),Z609,Z609⟩,⟨(R u28 Z1346 28),Z5496,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2401,Z7061,Z2401,Z2401⟩,Z3503⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,⟨Z799,Z5029,Z799,Z799⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5647 u32 32) u96 96),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2651,(R Z7551 u82 82),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z336 7),Z4058,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5265,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u71 Z2016 71),(R Z5850 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2875 u127 127),(R Z7827 u44 44),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z493,(R (R Z4450 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1204 u32 32),Z5397,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2219,(R (R Z6879 u44 44) u52 52),Z2219,Z2219⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z647,(R (R Z4831 u32 32) u96 96),Z647,Z647⟩,⟨(R u28 Z1396 28),Z5533,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2438,(R Z7167 u44 44),Z2438,Z2438⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3828,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z856 65),(R (R Z5075 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5750 u124 124),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2705,(R Z7608 u44 44),Z2705,Z2705⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4204 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1064,Z5317,Z1064,Z1064⟩,⟨Z2054,Z6716,Z2054,Z2054⟩,⟨(R u128 Z2922 128),(R (R Z7851 u44 44) u52 52),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z538,Z4566,Z538,Z538⟩,⟨(R Z1234 u96 96),(R (R Z5432 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2238,Z6898,Z2238,Z2238⟩,Z3382⟩,⟨⟨(R Z677 u46 46),Z4878,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1469 u61 61),Z5568,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u128 Z2488 128),Z7262,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z723 7),Z4960,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1566 63),(R (R Z5613 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2556 u97 97),(R Z7373 u44 44),(R Z2556 u97 97),(R Z2556 u97 97)⟩⟩,⟨⟨Z298,Z3876,Z298,Z298⟩,⟨Z948,Z5151,Z948,Z948⟩,⟨Z1928,Z5790,Z1928,Z1928⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7725 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z452,(R (R Z4319 u32 32) u96 96),Z452,Z452⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5347 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z6788,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z581,(R Z4704 u124 124),Z581,Z581⟩,⟨(R u28 Z1291 28),(R Z5471 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6988 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z771,(R (R Z4986 u32 32) u96 96),Z771,Z771⟩,⟨(R u36 Z1723 36),(R (R Z5632 u32 32) u96 96),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2635 u52 52),(R Z7490 u82 82),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3996,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z978 28),Z5231,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1986 7),Z5825,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2843 63),(R Z7796 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z481,(R (R Z4432 u32 32) u96 96),Z481,Z481⟩,⟨(R u71 Z1163 71),Z5383,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u122 122),(R Z6852 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨Z625,Z4795,Z625,Z625⟩,⟨Z1378,(R Z5506 u124 124),Z1378,Z1378⟩,⟨(R u63 Z2407 63),Z7075,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3519⟩⟩,⟨⟨⟨Z184,Z3789,Z184,Z184⟩,⟨(R Z807 u96 96),Z5036,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1791,(R Z5715 u124 124),Z1791,Z1791⟩,⟨Z2657,(R Z7558 u82 82),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4072 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1027,(R Z5283 u124 124),Z1027,Z1027⟩,⟨(R u71 Z2022 71),(R Z5864 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,Z7831,Z2888,Z2888⟩⟩,⟨⟨Z515,(R (R Z4456 u32 32) u96 96),Z515,Z515⟩,⟨Z1209,Z5404,Z1209,Z1209⟩,⟨Z2223,Z6885,Z2223,Z2223⟩,Z3323⟩,⟨⟨Z652,(R (R Z4835 u32 32) u96 96),Z652,Z652⟩,⟨(R u28 Z1403 28),Z5545,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2450 u127 127),Z7171,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3583⟩⟩,⟨⟨⟨Z267,Z3835,Z267,Z267⟩,⟨Z877,(R Z5100 u124 124),Z877,Z877⟩,⟨Z1885,Z5758,Z1885,Z1885⟩,⟨(R (R Z2718 u100 100) u124 124),(R (R Z7628 u44 44) u52 52),(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4248 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1073,Z5323,Z1073,Z1073⟩,⟨Z2071,Z6731,Z2071,Z2071⟩,(R u57 Z2933 57)⟩,⟨⟨Z544,(R Z4584 u124 124),Z544,Z544⟩,⟨(R u57 Z1248 57),(R (R Z5436 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,Z6923,Z2269,Z2269⟩,Z3388⟩,⟨⟨Z683,(R Z4899 u124 124),Z683,Z683⟩,⟨Z1485,(R Z5582 u124 124),Z1485,Z1485⟩,⟨Z2498,Z7267,Z2498,Z2498⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46274 ok46274)
