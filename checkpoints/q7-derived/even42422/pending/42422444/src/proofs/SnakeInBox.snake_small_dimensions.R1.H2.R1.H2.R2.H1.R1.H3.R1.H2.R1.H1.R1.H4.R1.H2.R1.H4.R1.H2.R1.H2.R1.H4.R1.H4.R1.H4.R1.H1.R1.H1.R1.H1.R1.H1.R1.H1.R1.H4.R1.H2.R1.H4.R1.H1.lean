import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s30303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 11074289796) (lf 1144030862041055272) (lf 11074289796) (lf 11074289796)) (node (lf 1062963875027697804) (lf 9372063008604333998182) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136355080093896) (lf 828759099868315690) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385041) (lf 900805692213133323) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 1053967664244621356) (lf 12819226791) (lf 12819226791)) (node (lf 12544182333624451366932) (lf 1103500669249847366) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007251) (lf 8560289168072744091736) (lf 2007251) (lf 2007251))) (node (node (lf 1252017190627065862) (lf 1144030862041055243) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953559197) (lf 126456722931776) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 7453376395475658784780) (lf 15101305045) (lf 15101305045)) (lf 140203773386943)) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 14227783764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 7453277323980437848090) (lf 57731139018789) (lf 57731139018789)) (lf 3457321))) (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 15704342568) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448519) (lf 134702523645972) (lf 14027448519) (lf 14027448519)) (node (lf 131407411765419) (lf 7969930285327948841008) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 123151745089547) (lf 1695903) (lf 1695903)) (node (lf 417827) (lf 109963645616186) (lf 417827) (lf 417827)) (node (lf 103367511405016791359471638) (lf 6124985642184786214924) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8523800679)) (node (node (lf 1319061) (lf 15301959780) (lf 1319061) (lf 1319061)) (node (lf 12819325103) (lf 9150539933640156676168) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862863) (lf 828753600833699860) (lf 140202833862863) (lf 140202833862863)) (lf 3260675)) (node (node (lf 14966579351) (lf 125354795368476) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 128657088397396) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 8781442900588476366880) (lf 61029942616103) (lf 61029942616103)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 12885426220) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396644407632502292496) (lf 1103500666699710496) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906676941) (lf 130854232637508) (lf 15906676941) (lf 15906676941))) (node (node (lf 1712273) (lf 900822184887795723) (lf 1712273) (lf 1712273)) (node (lf 12819259559) (lf 8412724206189379584058) (lf 12819259559) (lf 12819259559)) (node (lf 123709622493385) (lf 7674521151578461880332) (lf 123709622493385) (lf 123709622493385)) (lf 9445854497302812360888)) (node (node (lf 10537361555) (lf 837755296490553372) (lf 10537361555) (lf 10537361555)) (node (lf 106115288670369) (lf 9150639012831959007304) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212113) (lf 7010456384819777716246) (lf 123710025212113) (lf 123710025212113)) (lf 3293455)) (node (node (lf 10805813393) (lf 125351036813352) (lf 10805813393) (lf 10805813393)) (node (lf 1044953874766045382) (lf 15435874390) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 135805726941383) (lf 7969759141945038684196) (lf 135805726941383) (lf 135805726941383)) (lf 3506497))) (node (node (node (lf 1269899) (lf 3375485) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1053958868151468076) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 101166881923120) (lf 1728595) (lf 1728595)) (node (lf 1076488969238724782) (lf 999917876880851032) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7748434236364146507923) (lf 13422362635) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 112163071557696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14161633435) (lf 7010528436916257636364) (lf 14161633435) (lf 14161633435)) (lf 2007261)) (node (node (lf 86322065875085) (lf 7822284264148849655836) (lf 86322065875085) (lf 86322065875085)) (node (lf 1017928978064261315) (lf 123158993305676) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 7181492323) (lf 936831191234412566) (lf 7181492323) (lf 7181492323)) (lf 3391773)) (node (node (lf 12013838499) (lf 954873077803057192) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 9150621011627589025888) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273269289) (lf 8560181053094384680996) (lf 57731273269289) (lf 57731273269289)) (lf 3342667)))) (node (node (node (node (lf 155659) (lf 3342681) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 128649974693928) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 139654620758136) (lf 1695823) (lf 1695823)) (node (lf 61030211084331) (lf 999900283755282474) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 385055) (lf 954848892238331932) (lf 385055) (lf 385055)) (node (lf 35737416622121) (lf 15435874348) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269854716114) (lf 1103503968455868496) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2023603)) (node (node (lf 10256777031044682629126) (lf 125353654517846) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956063) (lf 139650862661696) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832803997) (lf 8559964871516177481748) (lf 14832803997) (lf 14832803997)) (lf 1153061708313116862)) (node (node (lf 6375596059) (lf 1008892084881113116) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 8486511196778003169364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134550210374361710628) (lf 7453340374375221149722) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391789))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 1333122667527872548) (lf 864793387331960876) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 14966972619) (lf 1103509461987557396) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458493610) (lf 8781695110963702595632) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214731789) (lf 139646432772107) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 9371864826031473524794) (lf 1466515) (lf 1466515)) (node (lf 48934106603593) (lf 7010429357724455305228) (lf 48934106603593) (lf 48934106603593)) (lf 16712130791)) (node (node (lf 1777813) (lf 16643981323) (lf 1777813) (lf 1777813)) (node (lf 140200551866527) (lf 1053952271081717832) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621381278) (lf 8781442893991406600212) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3449251)) (node (node (lf 35736342732817) (lf 9371981903129110954012) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933703852101) (lf 139652204838996) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214782563847118798886) (lf 936849888300892192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1053952271081603116) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 1103490771363348516) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503516619794991923246) (lf 999907981276201030) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 102260353220619) (lf 1204243) (lf 1204243)) (node (lf 855785096216887446) (lf 9371954898024021098554) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564368585) (lf 828747003226963980) (lf 14564368585) (lf 14564368585)) (lf 1040507)) (node (node (lf 6862900449933387776138) (lf 85767678689308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9445602264933595480224) (lf 8412670172889455689804) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345490593) (lf 8560009908611962896406) (lf 141302345490593) (lf 141302345490593)) (lf 3227925)) (node (node (lf 123705863938193) (lf 954865381221548072) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175328513094859710474) (lf 1117021358502264918) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 9076870068535266394310) (lf 7010555471708161441828) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195205))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243499) (lf 123151745466412) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 134703463465030) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 1071978769453793374) (lf 974947) (lf 974947))) (node (node (lf 5704491029) (lf 112159514869836) (lf 5704491029) (lf 5704491029)) (node (lf 105016045559979) (lf 8634031095177303195712) (lf 105016045559979) (lf 105016045559979)) (node (lf 120960373571738) (lf 828759097855049740) (lf 120960373571738) (lf 120960373571738)) (lf 1810621)) (node (node (lf 103914654638221) (lf 8265042150715703230492) (lf 103914654638221) (lf 103914654638221)) (node (lf 55531042054213) (lf 9150611993433217990732) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 8560289131788860375062) (lf 15772459235) (lf 15772459235)) (lf 3178785)) (node (node (lf 15235080355) (lf 13422362664) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162629) (lf 136354475212896) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 8781695104366632828964) (lf 66527500509225) (lf 66527500509225)) (lf 3211601)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 15033172008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 765688910721662988) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261609002) (lf 101166881472560) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1187979) (lf 1026906483658555403) (lf 1187979) (lf 1187979)) (node (lf 105564995960976) (lf 16643981356) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098999269854716052) (lf 1044953869060997208) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 1108019663920054450)) (node (node (lf 1237141) (lf 139646433148939) (lf 1237141) (lf 1237141)) (node (lf 12953575611) (lf 8412634141893413404744) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701911) (lf 8781343814799604269076) (lf 69825498701911) (lf 69825498701911)) (lf 17249067201)) (node (node (lf 10805829787) (lf 1144000075715493916) (lf 10805829787) (lf 10805829787)) (node (lf 113263121064130) (lf 8486529211176512684116) (lf 113263121064130) (lf 113263121064130)) (node (lf 130307766132901) (lf 8191264180520473935898) (lf 130307766132901) (lf 130307766132901)) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1144016568389681196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1103490770423824406) (lf 16040845519) (lf 16040845519)) (node (lf 7315742821) (lf 999903583229689918) (lf 7315742821) (lf 7315742821))) (node (node (lf 5436088337) (lf 5771722763) (lf 5436088337) (lf 5436088337)) (node (lf 20669939732) (lf 8486457139288823463994) (lf 20669939732) (lf 20669939732)) (node (lf 66526426882121) (lf 7674512144379207122956) (lf 66526426882121) (lf 66526426882121)) (lf 2023655)) (node (node (lf 1777849) (lf 85764860084252) (lf 1777849) (lf 1777849)) (node (lf 1581121) (lf 8634085142770878251080) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 1044936278552674324) (lf 53332690018337) (lf 53332690018337)) (lf 3195149)) (node (node (lf 10625756950164884652048) (lf 136349911810076) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107132035271) (lf 15033172054) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 8560226086891635212320) (lf 131407277777095) (lf 131407277777095)) (lf 3506491))) (node (node (node (lf 1646737) (lf 3408249) (lf 1646737) (lf 1646737)) (node (lf 59926672416781) (lf 1026932871938015276) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085556881) (lf 972867687720615972) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411994831) (lf 972888582535184458) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570224147) (lf 12483387450) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974287171734) (lf 128655343566906) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16711885001) (lf 7453205258689818394636) (lf 16711885001) (lf 16711885001)) (lf 1007709)) (node (node (lf 15944730714125) (lf 1053928081825562652) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 8302034753247350751392) (lf 828759098526138390) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277079)) (node (node (lf 15101075617) (lf 1116994970222805032) (lf 15101075617) (lf 15101075617)) (node (lf 13758980291) (lf 1144050653250650198) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266164902) (lf 101166076166180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211591))) (node (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 136347495612460) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 134705074077790) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 1044953867785797700) (lf 1007699) (lf 1007699))) (node (node (lf 14295408787) (lf 116554004594699) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 1026926274868330560) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 8781442889593360089100) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902529118)) (node (node (lf 8117288054694580748428) (lf 7822338307344378200092) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681115941660810297348) (lf 9150639015030982262860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007363) (lf 7010483408616565243930) (lf 15504007363) (lf 15504007363)) (lf 3326241)) (node (node (lf 1351717) (lf 13690830888) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 128658162139236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835916005) (lf 101166210383910) (lf 136904835916005) (lf 136904835916005)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1117018059967332392) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 1103500665357533196) (lf 6375989319) (lf 6375989319)) (node (lf 131407546245291) (lf 972878686393663536) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1302667) (lf 1144000075715018763) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 7822284280641524072506) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106488855) (lf 5534689831825006821388) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 14563942551) (lf 15033171979) (lf 14563942551) (lf 14563942551)) (node (lf 12953575599) (lf 8265096218100487585864) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424395685918) (lf 8781370836397368541204) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1157564758855778496)) (node (node (lf 10671579287) (lf 9150593952646429409308) (lf 10671579287) (lf 10671579287)) (node (lf 126457663250626) (lf 9371972926716181774420) (lf 126457663250626) (lf 126457663250626)) (node (lf 1099008066820260004) (lf 828753601639006240) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3457387) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 105558888153132) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750395977) (lf 134702523744288) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693613) (lf 114361557975108) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 128649974349835) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 9371900854828492554298) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769417) (lf 8781316788803793485836) (lf 66526963769417) (lf 66526963769417)) (lf 206716307161176)) (node (node (lf 10404224882845061103626) (lf 1008892084880736284) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926222913568) (lf 125357748158536) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600517712) (lf 8560262109091584475156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162383)) (node (node (lf 106113677910173) (lf 109955994976296) (lf 106113677910173) (lf 106113677910173)) (node (lf 128107668971721) (lf 1053967664244621398) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608413863) (lf 828753601907441700) (lf 128108608413863) (lf 128108608413863)) (lf 3350935))) (node (node (node (lf 221195) (lf 3506553) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 116554004594732) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 941365585509941392) (lf 101166210834470) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140203773452495) (lf 972891881070067792) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403111059) (lf 954873077803057159) (lf 10403111059) (lf 10403111059)) (node (lf 2039993) (lf 9372062984415078187066) (lf 2039993) (lf 2039993)) (node (lf 14832722075) (lf 8560027917512914272268) (lf 14832722075) (lf 14832722075)) (lf 2105581)) (node (node (lf 10478164980977407000588) (lf 8412553052910864777244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161600707) (lf 1144026463994560588) (lf 14161600707) (lf 14161600707)) (node (lf 9445746396616225063072) (lf 1044936278686892054) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3195163)) (node (node (lf 2885984291) (lf 1053947873035026472) (lf 2885984291) (lf 2885984291)) (node (lf 15772278987) (lf 9150612004428334268512) (lf 15772278987) (lf 15772278987)) (node (lf 57731273498697) (lf 972878685588357156) (lf 57731273498697) (lf 57731273498697)) (lf 3342663))) (node (node (node (lf 7526974222789667537028) (lf 3506559) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 1053965465221333036) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 134703462531140) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 8781695123058330501190) (lf 679987) (lf 679987))) (node (node (lf 14295408773) (lf 1026937269984591883) (lf 14295408773) (lf 14295408773)) (node (lf 846779546229620890) (lf 8634085138372831739968) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843421) (lf 936849886958714892) (lf 1843421) (lf 1843421)) (lf 141304358953183)) (node (node (lf 8117414157133615890572) (lf 112160655638556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 43435608825923) (lf 1008922871206690900) (lf 43435608825923) (lf 43435608825923)) (node (lf 1876069) (lf 828753601236353050) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 55528357437477) (lf 1026937269984591912) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510062301325) (lf 139653278580836) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117020816129425608) (lf 972878685722574886) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 15302172834) (lf 123151745466408) (lf 15302172834) (lf 15302172834)) (node (lf 8707854109071898132620) (lf 136355146301546) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080077512) (lf 7010555475006696325162) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647185) (lf 918820090991050763) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 15301640236) (lf 16040452263) (lf 16040452263)) (node (lf 12544200348022960848916) (lf 1103503967784779846) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007219) (lf 8781695132953935151192) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044682629126) (lf 123151745466379) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 128655746220096) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 8191264172823892541452) (lf 15101305037) (lf 15101305037)) (lf 1153061708850118878)) (node (node (lf 6375612447) (lf 116558702215196) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1117009263874195540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162274341) (lf 909828290133966874) (lf 59930162274341) (lf 59930162274341)) (lf 3195179))) (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 1117021358502264872) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966989007) (lf 134700107071508) (lf 14966989007) (lf 14966989007)) (node (lf 129207851638955) (lf 8560262124484747264048) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 327687) (lf 1695919) (lf 1695919)) (node (lf 417811) (lf 8412634134196832010298) (lf 417811) (lf 417811)) (node (lf 103367511432038939215052822) (lf 6272559594774731063308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8523800663)) (node (node (lf 12416458901) (lf 15435874315) (lf 12416458901) (lf 12416458901)) (node (lf 12819325087) (lf 9371900862525073948744) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862815) (lf 6494019607249497178132) (lf 140202833862815) (lf 140202833862815)) (lf 3285391)) (node (node (lf 14966841503) (lf 9371972895929856196636) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 9150639019429028773972) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 101165807730720) (lf 57731273252903) (lf 57731273252903)) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 918844280247222316) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396644407632502259728) (lf 1103503965234642976) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 130307833233612) (lf 909835988728627270) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11879587985) (lf 918836587893719098) (lf 11879587985) (lf 11879587985)) (node (lf 12819161239) (lf 8486511182484352008250) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930389) (lf 8559964867118130970636) (lf 136904298930389) (lf 136904298930389)) (lf 9445854497302812229816)) (node (node (lf 12550643867) (lf 900805692213264412) (lf 12550643867) (lf 12550643867)) (node (lf 7121298999747529801888) (lf 136352864600136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025179345) (lf 8191048005539336503318) (lf 123710025179345) (lf 123710025179345)) (lf 3326223)) (node (node (lf 12953329821) (lf 360488) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 1117019159478976598) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 8191120070829955956772) (lf 135805726941351) (lf 135805726941351)) (lf 3522881))) (node (node (node (lf 1400971) (lf 3391869) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 14227767340) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 134701986119728) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696787118) (lf 1044953873154637912) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1220629) (lf 13422911560) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 954868679890862144) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122060556353738) (lf 7453250294686092181516) (lf 122060556353738) (lf 122060556353738)) (lf 2007229)) (node (node (lf 103914386186381) (lf 105563585773596) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734143692867) (lf 9150593979034708475980) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913024067) (lf 1044917583901917206) (lf 6913024067) (lf 6913024067)) (lf 3440925)) (node (node (lf 15235063971) (lf 109956934729768) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 128657893703776) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738633) (lf 8560199067492894195748) (lf 66527500738633) (lf 66527500738633)) (lf 3391821)))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 15302172804) (lf 704552) (lf 15302172804) (lf 15302172804)) (node (lf 5436465227) (lf 1103463281961631756) (lf 5436465227) (lf 5436465227)) (node (lf 59930564976683) (lf 1044936280029069354) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 647199) (lf 85767678558219) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 15704342572) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 1103509466014089296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1859795)) (node (node (lf 1237139) (lf 704519) (lf 1237139) (lf 1237139)) (node (lf 69823216705567) (lf 9372062987713613070400) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832738461) (lf 6272586620770541846548) (lf 14832738461) (lf 14832738461)) (lf 1148553160883421374)) (node (node (lf 4228112407) (lf 1026906483659030556) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 123159530176596) (lf 127007083520195) (lf 127007083520195)) (node (lf 13134568224772871192612) (lf 8191210137324945391642) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3440941))) (node (node (node (lf 873787397950750852) (lf 3457383) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1400875) (lf 918836583665713196) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1103472078725873686) (lf 16040714443) (lf 16040714443)) (node (lf 1062978719843958954) (lf 104465953226814) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288473613) (lf 102258474057739) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 954865381355978810) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 666609715228344332) (lf 66526426882133) (lf 66526426882133)) (lf 2040055)) (node (node (lf 14564139157) (lf 16644137080) (lf 14564139157) (lf 14564139157)) (node (lf 17114325167) (lf 13422477384) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 101165002424340) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 53330676293661) (lf 128653330300956) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 1026943867054456918) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214755541699262988326) (lf 972878685319921696) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391803))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (node (lf 59926403964965) (lf 13422362668) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573321) (lf 909817292937314340) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584176538181550126) (lf 1044943977549987910) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1543675923) (lf 102263910219834) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287270054) (lf 8634103149472806371386) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16711885013) (lf 7453178237092054122508) (lf 16711885013) (lf 16711885013)) (lf 1007723)) (node (node (lf 1286173) (lf 1008892084880769052) (lf 1286173) (lf 1286173)) (node (lf 9445602264933327044768) (lf 8486457149184428113996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123709890961617) (lf 828752501456273430) (lf 123709890961617) (lf 123709890961617)) (lf 3162391)) (node (node (lf 123708011454621) (lf 1008908577555300392) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175328513094792527882) (lf 1144042956669141078) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266394278) (lf 7969786163542802956324) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227973))) (node (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 125351037157420) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 134704134553680) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 1071984267011932264) (lf 974931) (lf 974931))) (node (node (lf 5704425477) (lf 1008918473160097803) (lf 5704425477) (lf 5704425477)) (node (lf 105015911276715) (lf 116561118134336) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 7010555458514021908492) (lf 1810525) (lf 1810525)) (lf 1153055660864929980)) (node (node (lf 121506840682637) (lf 8412616103305648078876) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042086981) (lf 9371972922318135263308) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 8781695096670051434518) (lf 15369789635) (lf 15369789635)) (lf 3211553)) (node (node (lf 12013887651) (lf 954875276826345512) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 139653010145376) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757368004680) (lf 828755801064947750) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244369)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 10847144907794660253702) (lf 1117015860944044072) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302214727) (lf 792710508485935116) (lf 5302214727) (lf 5302214727)) (node (lf 109412288167125515646877738) (lf 891813893100847152) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302673) (lf 1053928081825431563) (lf 1302673) (lf 1302673)) (node (lf 12886352046) (lf 17046683692) (lf 12886352046) (lf 12886352046)) (node (lf 52232775721031) (lf 1103512765085892696) (lf 52232775721031) (lf 52232775721031)) (lf 2040053)) (node (node (lf 14563860629) (lf 1026943867054456839) (lf 14563860629) (lf 14563860629)) (node (lf 106115691405487) (lf 8633995070778330677320) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701855) (lf 6272613642368306118676) (lf 69825498701855) (lf 69825498701855)) (lf 17249018081)) (node (node (lf 10805829783) (lf 8412724189696705167388) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177416278210) (lf 8634103163766457532500) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1099008067021611234) (lf 8560199061995336056858) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3359083) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 900825483422728236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 1103500666028621846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742797) (lf 1044939579503476798) (lf 7315742797) (lf 7315742797))) (node (node (lf 5436219409) (lf 123151745122315) (lf 5436219409) (lf 5436219409)) (node (lf 169328146415636) (lf 8634031091878768312378) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332287332425) (lf 7969660049559096819724) (lf 53332287332425) (lf 53332287332425)) (lf 2039929)) (node (node (lf 972878685320429716) (lf 918820090991149084) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356162593) (lf 123158724870216) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 8560181044298291658772) (lf 53332689952801) (lf 53332689952801)) (lf 3244301)) (node (node (lf 10625756967207516225552) (lf 139648446742556) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027399367) (lf 1117015860944044118) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777063) (lf 8560262115688654241824) (lf 131407277777063) (lf 131407277777063)) (lf 3522875))) (node (node (node (lf 13422952580) (lf 3424633) (lf 13422952580) (lf 13422952580)) (node (lf 59926403915789) (lf 1053954470104891436) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085524113) (lf 1103509463061299236) (lf 123709085524113) (lf 123709085524113)) (node (lf 131407411994799) (lf 999910180299456586) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 1144016568389681163) (lf 10403094675) (lf 10403094675)) (node (lf 1107989973884518550) (lf 9371999934020294885434) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1117015867454554312) (lf 828752500785184780) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 893021)) (node (node (lf 18143888187405) (lf 10469343260) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 9371900864724097204300) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005191840) (lf 101165136642070) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293463)) (node (node (lf 8265006124671624773776) (lf 954868679756480552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129206375243971) (lf 8486529217773582450784) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870067985174806694) (lf 891813892295540772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227975))) (node (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 139646433148972) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 134705745166440) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007667) (lf 1044957166320730180) (lf 1007667) (lf 1007667))) (node (node (lf 117108525670547) (lf 116557561380948) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844221098) (lf 1035933474257289280) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241820749) (lf 855785093665898508) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902529086)) (node (node (lf 8117414157133615939732) (lf 8265060165114212745244) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681115943859833552900) (lf 9371999943915899535436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007331) (lf 7453205266386399789082) (lf 15504007331) (lf 15504007331)) (lf 3162407)) (node (node (lf 3020202019) (lf 1144026463994478632) (lf 3020202019) (lf 3020202019)) (node (lf 114912724082829) (lf 9150639028225121796196) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608659657) (lf 891813892429758502) (lf 128108608659657) (lf 128108608659657)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 1144039658134208552) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 1044912087619141644) (lf 7449731143) (lf 7449731143)) (node (lf 130307900137643) (lf 999900284157935664) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433739) (lf 105557411561483) (lf 1433739) (lf 1433739)) (node (lf 12886352016) (lf 864793388808405050) (lf 12886352016) (lf 12886352016)) (node (lf 52232641372183) (lf 5682263784414951669772) (lf 52232641372183) (lf 52232641372183)) (lf 8523817079)) (node (node (lf 1515671) (lf 15033524320) (lf 1515671) (lf 1515671)) (node (lf 12953575583) (lf 8412670170690432434248) (lf 12953575583) (lf 12953575583)) (node (lf 15101321423) (lf 6493992585651732906004) (lf 15101321423) (lf 15101321423)) (lf 3162371)) (node (node (lf 12819095707) (lf 9371954881531346681884) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 8634112170965712289876) (lf 1646665) (lf 1646665)) (node (lf 1099008067021611172) (lf 6494019613846566944800) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326257))) (node (node (node (lf 1155205) (lf 3539307) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 1008911876090232876) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750363153) (lf 101165808181280) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315497005) (lf 118759604551748) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 360459) (lf 14026940557) (lf 14026940557)) (node (lf 12819308695) (lf 1008908577555529786) (lf 12819308695) (lf 12819308695)) (node (lf 12691792317210438565960) (lf 828744804203675660) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 206716307046488)) (node (node (lf 102815008792731) (lf 1026906483658653724) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 9150611991234194735176) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517664) (lf 8560289130689348747284) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211535)) (node (node (lf 123705863954589) (lf 112155286667304) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564335817) (lf 15301640278) (lf 14564335817) (lf 14564335817)) (node (lf 131407143526599) (lf 828755800930730020) (lf 131407143526599) (lf 131407143526599)) (lf 3375425))) (node (node (node (lf 352267) (lf 3539321) (lf 352267) (lf 352267)) (node (lf 11068532859376786243596) (lf 1008922871206674476) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008921229322190992) (lf 134701315031078) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773452463) (lf 999913478834339920) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 954873077803057163) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 109964048269376) (lf 16711688377) (lf 16711688377)) (node (lf 14967005387) (lf 828753600296828940) (lf 14967005387) (lf 14967005387)) (lf 2105565)) (node (node (lf 10478164982626875768844) (lf 8633913981795782049820) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15235342531) (lf 8412724216084984234060) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 1071957876451164182) (lf 1859683) (lf 1859683)) (lf 3244315)) (node (node (lf 2886000675) (lf 12885426216) (lf 2886000675) (lf 2886000675)) (node (lf 15772246211) (lf 9371972933313251541088) (lf 15772246211) (lf 15772246211)) (node (lf 57731273498665) (lf 999900283352629284) (lf 57731273498665) (lf 57731273498665)) (lf 3162443))) (node (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452199) (lf 15033172012) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 134704133701700) (lf 51132995510293) (lf 51132995510293)) (node (lf 13651140118577370775602) (lf 8560262138778398425162) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 117108525670533) (lf 14227767303) (lf 117108525670533) (lf 117108525670533)) (node (lf 855786745484361882) (lf 123158187999296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810645) (lf 999900281742016524) (lf 1810645) (lf 1810645)) (lf 141304358887647)) (node (node (lf 1302559) (lf 9150503880653881835548) (lf 1302559) (lf 1302559)) (node (lf 47833655337027) (lf 1026937269984608340) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731139264549) (lf 7453232287984164061210) (lf 57731139264549) (lf 57731139264549)) (lf 3309863)) (node (node (lf 2751766533) (lf 1053958868151468072) (lf 2751766533) (lf 2751766533)) (node (lf 130306155323533) (lf 128658296356966) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080093924) (lf 999900283486847014) (lf 136355080093924) (lf 136355080093924)) (lf 3539285))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 155655) (lf 155655)) (node (lf 125355399856260) (lf 125351037157416) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097464460) (lf 139653681234026) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1925227) (lf 7969786166841337839658) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 918820095219302428) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1117018059967332396) (lf 16040583343) (lf 16040583343)) (node (lf 12544200349672429617172) (lf 1103509465343000646) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2023651)) (node (node (lf 1252047976952643590) (lf 123154631229526) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 69823350956091) (lf 9150639008433912496192) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304989) (lf 8560262104693537964044) (lf 15101304989) (lf 15101304989)) (lf 1153061708850118846)) (node (node (lf 2080595991) (lf 9150539909450900865052) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 1144030862041071700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134568226422340206660) (lf 999900282681540634) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3326251))) (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 16643981352) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040730831) (lf 1103490770289606676) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458690250) (lf 8781623053369664536624) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 927837191354318986) (lf 327691) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1532083) (lf 8633995063081749282874) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 6493920523659648335884) (lf 1777753) (lf 1777753)) (lf 7986798679)) (node (node (lf 14563942549) (lf 15704342539) (lf 14563942549) (lf 14563942549)) (node (lf 17114325179) (lf 1008916274136924232) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 8781415872393642328084) (lf 17114587343) (lf 17114587343)) (lf 3318163)) (node (node (lf 1318945) (lf 8634112140179386712092) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 9371999948313946046548) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 891813892027105312) (lf 61029808136231) (lf 61029808136231)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 954873077803057196) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632368042000) (lf 792723702625468452) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 936857586492899398) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 954865381221548043) (lf 14027071633) (lf 14027071633)) (node (lf 16577454247) (lf 123157785346106) (lf 16577454247) (lf 16577454247)) (node (lf 15101272277) (lf 6125012663782550487052) (lf 15101272277) (lf 15101272277)) (lf 9187586568371679461560)) (node (node (lf 12550660251) (lf 918820090991181852) (lf 12550660251) (lf 12550660251)) (node (lf 9445602264933595545776) (lf 139651399532616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490641) (lf 8559982887014198624278) (lf 141302345490641) (lf 141302345490641)) (lf 3178773)) (node (node (lf 15100813469) (lf 136347495268392) (lf 15100813469) (lf 15100813469)) (node (lf 12175202411205714526218) (lf 1144040757645852758) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143297191) (lf 8560054952304818077732) (lf 131407143297191) (lf 131407143297191)) (lf 3547567))) (node (node (node (lf 1663115) (lf 3416479) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 1117009263874179116) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 1103500667773452336) (lf 5839151123) (lf 5839151123)) (node (lf 1144045712428351662) (lf 1071975470918910040) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5704425491) (lf 954875276826345483) (lf 5704425491) (lf 5704425491)) (node (lf 11585104751532957843482) (lf 8265096213702441074752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122060556353690) (lf 7969759128750899150860) (lf 122060556353690) (lf 122060556353690)) (lf 1941725)) (node (node (lf 121506572230797) (lf 9371810766343270563868) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412161093) (lf 8486529206778466173004) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024035) (lf 7674755344256643710998) (lf 6913024035) (lf 6913024035)) (lf 3490077)) (node (node (lf 11476983971) (lf 1026930672914726952) (lf 11476983971) (lf 11476983971)) (node (lf 51132458688581) (lf 9150639026026098540640) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500738601) (lf 8560226089090658467876) (lf 66527500738601) (lf 66527500738601)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3211615) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1026943867054456872) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 666609718919331852) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 8781623050071129653290) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 1008892084880637959) (lf 647215) (lf 647215)) (node (lf 11215841098488869093392) (lf 1117021358502264876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098997070630109332) (lf 1103503968992739416) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1859763)) (node (node (lf 1302679) (lf 704523) (lf 1302679) (lf 1302679)) (node (lf 11732417495893935505438) (lf 7822338331533634011208) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 828747003763834900) (lf 1826911) (lf 1826911)) (lf 17249067257)) (node (node (lf 6375596055) (lf 1035913683047989276) (lf 6375596055) (lf 6375596055)) (node (lf 127007486189767) (lf 9150593983432754987092) (lf 127007486189767) (lf 127007486189767)) (node (lf 13134568226422339960868) (lf 7453376403172240179226) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3457325))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 1053944574500093996) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972615) (lf 134702523662358) (lf 14966972615) (lf 14966972615)) (node (lf 1071985919098699946) (lf 891817192172601406) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957261) (lf 112155286667275) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 8265096210403906191418) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 7305577262904345001996) (lf 53332287348809) (lf 53332287348809)) (lf 17114783975)) (node (node (lf 1515681) (lf 17046683659) (lf 1515681) (lf 1515681)) (node (lf 17114325151) (lf 1117002666804428872) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051161) (lf 891813891221798932) (lf 53332690051161) (lf 53332690051161)) (lf 3383707)) (node (node (lf 53330676293649) (lf 9150638988642703196188) (lf 53330676293649) (lf 53330676293649)) (node (lf 57730333745221) (lf 1035951066443415638) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608643271) (lf 999900283084193824) (lf 128108608643271) (lf 128108608643271)) (lf 3440955))) (node (node (node (lf 1187973) (lf 3252619) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 954875276826345516) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 1103496268921569316) (lf 123709085556937) (lf 123709085556937)) (node (lf 110621361574202983892762670) (lf 1071965575314260038) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1812111379) (lf 1053944576715079738) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287270038) (lf 125356808634426) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101272265) (lf 6272613637970259607564) (lf 15101272265) (lf 15101272265)) (lf 1007675)) (node (node (lf 18143888236565) (lf 1026906483658686492) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602263833815416992) (lf 8634031101774372962380) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345441489) (lf 8560027923010472411158) (lf 141302345441489) (lf 141302345441489)) (lf 3211543)) (node (node (lf 12953329809) (lf 1053944574500093992) (lf 12953329809) (lf 12953329809)) (node (lf 13893214411) (lf 16643981398) (lf 13893214411) (lf 13893214411)) (node (lf 8781695141208057757862) (lf 8560081973902582349860) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342661))) (node (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 128649974693932) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 134704671424600) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 8560262132181328658494) (lf 974899) (lf 974899))) (node (node (lf 10182981046450943836164) (lf 13690830859) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276699) (lf 9371900858127027437632) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 7453277316283856453644) (lf 6510321749) (lf 6510321749)) (lf 2089087)) (node (node (lf 103914386137229) (lf 109961632350236) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926090784102505085681668) (lf 126457528238156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 6272613645666841002010) (lf 15369789603) (lf 15369789603)) (lf 3244321)) (node (node (lf 15235113123) (lf 1008918473160097832) (lf 15235113123) (lf 15235113123)) (node (lf 59928551661581) (lf 9372063005305799114848) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 828759099599880230) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260753)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1144037459110920232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 134702523580428) (lf 6375989323) (lf 6375989323)) (node (lf 109412288176132714901618730) (lf 909828291610361904) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1433745) (lf 10469212171) (lf 1433745) (lf 1433745)) (node (lf 11879694480) (lf 1144050653250650156) (lf 11879694480) (lf 11879694480)) (node (lf 52232775720983) (lf 1103509466953613406) (lf 52232775720983) (lf 52232775720983)) (lf 2007269)) (node (node (lf 1319063) (lf 1026943867054456843) (lf 1319063) (lf 1319063)) (node (lf 106115691405471) (lf 112163608428616) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393488019486) (lf 828750302298767380) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 17249018049)) (node (node (lf 12819112095) (lf 8634085118581622439964) (lf 12819112095) (lf 12819112095)) (node (lf 126457260597442) (lf 125358553464916) (lf 126457260597442) (lf 126457260597442)) (node (lf 9003074085041039229092) (lf 828752502127362080) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3391851) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649251) (lf 918839882200645676) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 1103509462121775126) (lf 1712209) (lf 1712209)) (node (lf 7315742765) (lf 108863999754308) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187981) (lf 125351036813323) (lf 1187981) (lf 1187981)) (node (lf 20669825044) (lf 116560715481146) (lf 20669825044) (lf 20669825044)) (node (lf 66526963769429) (lf 8191020978444014092300) (lf 66526963769429) (lf 66526963769429)) (lf 1693419988264484952)) (node (node (lf 1269787) (lf 954848888546983964) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 9150593976835685220424) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332555800609) (lf 7674755343157132083220) (lf 53332555800609) (lf 53332555800609)) (lf 3260685)) (node (node (lf 10625756967207516209168) (lf 9372062967922403770396) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14564270279) (lf 1144037459110920278) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288199) (lf 8560289137286418513952) (lf 135805324288199) (lf 135805324288199)) (lf 3162431))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 13690830892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1008921229322191048) (lf 1044925281758674980) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773485263) (lf 1044946176573243466) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013707411) (lf 12885426187) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 136351925076026) (lf 1581241) (lf 1581241)) (node (lf 14967087259) (lf 7010501415318493364236) (lf 14967087259) (lf 14967087259)) (lf 208915397443676)) (node (node (lf 10478164982626875818004) (lf 1116978477548273692) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5033746499) (lf 13690912844) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005126304) (lf 936849887629803542) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326231)) (node (node (lf 1335331) (lf 105558888153128) (lf 1335331) (lf 1335331)) (node (lf 15772262603) (lf 8634103170363527299168) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 909828290805055524) (lf 1908841) (lf 1908841)) (lf 3260743))) (node (node (node (lf 112710479093893) (lf 3441023) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 1026943867054456876) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076869) (lf 134706147819630) (lf 51133264076869) (lf 51133264076869)) (node (lf 811091) (lf 8560226107782356140102) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 1008922871206674443) (lf 10537312389) (lf 10537312389)) (node (lf 855787295844221082) (lf 12885606464) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820701) (lf 101164465553420) (lf 6241820701) (lf 6241820701)) (lf 14093884496544902398014)) (node (node (lf 8117414157133615939724) (lf 8412634117704157593628) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926681115943860034904068) (lf 136353133035596) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772442819) (lf 6272631660065350516762) (lf 15772442819) (lf 15772442819)) (lf 3211559)) (node (node (lf 6778298403) (lf 116554004594728) (lf 6778298403) (lf 6778298403)) (node (lf 121509793849485) (lf 9371999957110039068772) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835915977) (lf 909828290939273254) (lf 136904835915977) (lf 136904835915977)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 126455515504802) (lf 15435874344) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449862223) (lf 1103472078591655956) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962059) (lf 1044936280431722544) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 116553870016523) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 8265006138411358617658) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 5903624713299868942348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147495)) (node (node (lf 1777815) (lf 1035953267949748324) (lf 1777815) (lf 1777815)) (node (lf 17114341567) (lf 8634031099575349706824) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 828752501322055700) (lf 17114603743) (lf 17114603743)) (lf 3187075)) (node (node (lf 14966579355) (lf 8486529180390187106332) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 126458065109076) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 8781415878990712094752) (lf 1892455) (lf 1892455)) (lf 3375413))) (node (node (node (lf 1220741) (lf 3162479) (lf 1220741) (lf 1220741)) (node (lf 1053937981793255562) (lf 1026926274868150316) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553310987325458780586000) (lf 134700912377888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906726117) (lf 122058139484228) (lf 15906726117) (lf 15906726117))) (node (node (lf 1319057) (lf 1138732) (lf 1319057) (lf 1319057)) (node (lf 12416508055) (lf 1026922976333447226) (lf 12416508055) (lf 12416508055)) (node (lf 12691900403601495457864) (lf 675616914483101708) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 136904835801273)) (node (node (lf 10671595675) (lf 1053928081825529884) (lf 10671595675) (lf 10671595675)) (node (lf 106115691323553) (lf 126457259802696) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600452128) (lf 8781695095570539806740) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244303)) (node (node (lf 12953329823) (lf 116553870049320) (lf 12953329823) (lf 12953329823)) (node (lf 15638077641) (lf 1117018059967332438) (lf 15638077641) (lf 15638077641)) (node (lf 131407143526567) (lf 7010528450110397169700) (lf 131407143526567) (lf 131407143526567)) (lf 3408193))) (node (node (node (lf 614411) (lf 3187075) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1026937269984591916) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 1103500667102363686) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1144045712696983758) (lf 1044949475108126800) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013756563) (lf 1008916274136809483) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 7822338327135587500096) (lf 1531963) (lf 1531963)) (node (lf 14967005339) (lf 6494019602851450667020) (lf 14967005339) (lf 14967005339)) (lf 2105533)) (node (node (lf 88521223397525) (lf 102265050841116) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 8486511192379956658252) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 8191210135125922136086) (lf 6913040483) (lf 6913040483)) (lf 3277083)) (node (node (lf 11208532131) (lf 1116998268757737512) (lf 11208532131) (lf 11208532131)) (node (lf 8634004080183119200394) (lf 8634112177562782056544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500755017) (lf 1044936279626416164) (lf 66527500755017) (lf 66527500755017)) (lf 3195211))) (node (node (node (lf 918820095555379338) (lf 85771235328007) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12819226795) (lf 1144037459110920236) (lf 12819226795) (lf 12819226795)) (node (lf 12544200349672429731908) (lf 134704670638148) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023669) (lf 8560262142076933308496) (lf 2023669) (lf 2023669))) (node (node (lf 954848892909928580) (lf 14227767307) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559227) (lf 9371954901322555981888) (lf 12953559227) (lf 12953559227)) (node (lf 1810637) (lf 1044936278015803404) (lf 1810637) (lf 1810637)) (lf 141304358756543)) (node (node (lf 2214846491) (lf 9371864809538799108124) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 1035944469373567060) (lf 47834058006599) (lf 47834058006599)) (node (lf 59930430971973) (lf 828755800259641370) (lf 59930430971973) (lf 59930430971973)) (lf 3326247)) (node (node (lf 6778331173) (lf 14227767336) (lf 6778331173) (lf 6778331173)) (node (lf 1062970472298815690) (lf 136354877866086) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 128108541542600) (lf 1044936279760633894) (lf 128108541542600) (lf 128108541542600)) (lf 3359063))))) (node (node (node (node (node (lf 548871) (lf 3277145) (lf 548871) (lf 548871)) (node (lf 125355399856260) (lf 126450683002920) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472298815628) (lf 9372063010803357253738) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 61030211084387) (lf 972878685991010346) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 385031) (lf 954848888546885643) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 1144039658134208556) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1103500669920936016) (lf 119311307530389) (lf 119311307530389)) (lf 2023635)) (node (node (lf 1252047977422446598) (lf 125351037157387) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 69823350956079) (lf 136352327729216) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832804045) (lf 8560289126291302236172) (lf 14832804045) (lf 14832804045)) (lf 1153061708849987774)) (node (node (lf 4228112411) (lf 9371900838335818137628) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 8412724220483030745172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134568226422340206628) (lf 1044936278955327514) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929636) (lf 17046683688) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198023) (lf 1103500665894404116) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458690218) (lf 8560289146082511536176) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187857) (lf 1138728) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 112162668904506) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 828743704692031500) (lf 53332287348821) (lf 53332287348821)) (lf 17114800375)) (node (node (lf 1515669) (lf 15704612970) (lf 1515669) (lf 1515669)) (node (lf 140200551866543) (lf 1026930672914841672) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587295) (lf 828759098391920660) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 53330676293663) (lf 126454307012636) (lf 53330676293663) (lf 53330676293663)) (node (lf 57730333745223) (lf 136353669906516) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798918) (lf 909828290536620064) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522869))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 109956934729772) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858317001) (lf 134702523777060) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438324327) (lf 972886383511928902) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202705) (lf 954865384912748602) (lf 14027202705) (lf 14027202705)) (node (lf 16577454231) (lf 9150593969139103825978) (lf 16577454231) (lf 16577454231)) (node (lf 136903762026697) (lf 6272586616372495335436) (lf 136903762026697) (lf 136903762026697)) (lf 9445854496202495295672)) (node (node (lf 12550627475) (lf 954848888547016732) (lf 12550627475) (lf 12550627475)) (node (lf 9445602264933595545760) (lf 8265096220299510841420) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025113761) (lf 7010483406417541988374) (lf 123710025113761) (lf 123710025113761)) (lf 3195157)) (node (node (lf 106113677893777) (lf 139646432804904) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291179273090748661770) (lf 15704342614) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805189808295) (lf 828759099465662500) (lf 135805189808295) (lf 135805189808295)) (lf 3178821))) (node (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1144030862041055276) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 16443179076) (lf 1745107) (lf 1745107)) (node (lf 1007735) (lf 1044957171689521246) (lf 1007735) (lf 1007735))) (node (node (lf 1946329093) (lf 112155958018059) (lf 1946329093) (lf 1946329093)) (node (lf 11585104749883086422042) (lf 8412670166292385923136) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060556288154) (lf 8781415867995595816972) (lf 122060556288154) (lf 122060556288154)) (lf 1941693)) (node (node (lf 88521223348365) (lf 7822320292945868685340) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505183301) (lf 125358016593996) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 8560226081394077073430) (lf 15504023779) (lf 15504023779)) (lf 3522845)) (node (node (lf 12013854883) (lf 1035937872303685672) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 9371999954911015813216) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731139051561) (lf 8560262117887677497380) (lf 57731139051561) (lf 57731139051561)) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 1053965465221333032) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6376005711) (lf 1103472078054785036) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261609034) (lf 855785096081817648) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 1144042956669141036) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098999269653364884) (lf 1103509466550960216) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1728691)) (node (node (lf 10805764245) (lf 1138774) (lf 10805764245) (lf 10805764245)) (node (lf 11732696719070832476190) (lf 8265060189303468556360) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690001999) (lf 7453178241490100633620) (lf 53332690001999) (lf 53332690001999)) (lf 17249067233)) (node (node (lf 6375858207) (lf 10469687324) (lf 6375858207) (lf 6375858207)) (node (lf 127007486173379) (lf 9371954912317672259668) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474425509) (lf 7969903251635556663322) (lf 128108474425509) (lf 128108474425509)) (lf 3506477))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 12482723884) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 134700241289238) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 972881985465417790) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 116553870049291) (lf 3288604689) (lf 3288604689)) (node (lf 20669939748) (lf 8412670162993851039802) (lf 20669939748) (lf 20669939748)) (node (lf 66526963769431) (lf 7453151215494289850380) (lf 66526963769431) (lf 66526963769431)) (lf 2089207)) (node (node (lf 1777825) (lf 17046790270) (lf 1777825) (lf 1777825)) (node (lf 9371810785588751483038) (lf 1144024264971305032) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690018385) (lf 936849887495585812) (lf 53332690018385) (lf 53332690018385)) (lf 3178765)) (node (node (lf 10625612834976808796176) (lf 9371999917527620468764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119311039013063) (lf 1053965465221333078) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108608643239) (lf 1044936279357980704) (lf 128108608643239) (lf 128108608643239)) (lf 3473723))) (node (node (node (lf 1646725) (lf 3375481) (lf 1646725) (lf 1646725)) (node (lf 59926672416805) (lf 1008918473160097836) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724066449) (lf 1103500666968145956) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485287) (lf 936859785516154954) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812127763) (lf 12482723851) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675349635222) (lf 126456320278586) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16711950553) (lf 828750301761896460) (lf 16711950553) (lf 16711950553)) (lf 1007725)) (node (node (lf 18143888236557) (lf 1035913683047645212) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 116561923440716) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191888) (lf 828753600967917590) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227927)) (node (node (lf 15100813457) (lf 12482723880) (lf 15100813457) (lf 15100813457)) (node (lf 129206509478091) (lf 17046683734) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076843046387410583718) (lf 855785095276511268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162439))) (node (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 704556) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 118759604838488) (lf 1728659) (lf 1728659)) (node (lf 1007715) (lf 8560289153779092930622) (lf 1007715) (lf 1007715))) (node (node (lf 10537312403) (lf 13691347020) (lf 10537312403) (lf 10537312403)) (node (lf 105015911211163) (lf 1008911876090413120) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 7969786150348663422988) (lf 6510321741) (lf 6510321741)) (lf 69826438225983)) (node (node (lf 6936696433977169445004) (lf 9150485866255372320796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681079912863791333380) (lf 128656551526476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 828750302701420570) (lf 15772475619) (lf 15772475619)) (lf 3277089)) (node (node (lf 8338730055520019054755) (lf 1026932871938015272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947084) (lf 126459138850916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196222757367775272) (lf 855785095410728998) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3293521)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 11745419427) (lf 15301640232) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 909804098797781004) (lf 7449731147) (lf 7449731147)) (node (lf 131407546245323) (lf 936849889374634032) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695889) (lf 10470121500) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 7527136375461634375738) (lf 105564995960976) (lf 105564995960976)) (node (lf 65426915254343) (lf 1103512766159634536) (lf 65426915254343) (lf 65426915254343)) (lf 2007253)) (node (node (lf 12416458903) (lf 1053965465221333003) (lf 12416458903) (lf 12416458903)) (node (lf 140200686117051) (lf 954873077937373256) (lf 140200686117051) (lf 140200686117051)) (node (lf 12913288357932668928030) (lf 7453205263087864905748) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 17248821441)) (node (node (lf 14966595743) (lf 123155772080156) (lf 14966595743) (lf 14966595743)) (node (lf 126457663258823) (lf 9150611997831264501844) (lf 126457663258823) (lf 126457663258823)) (node (lf 1099005867797004452) (lf 8560027928508030550048) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3244337))) (node (node (node (lf 4630683653) (lf 3441003) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 954868679756480556) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412361) (lf 1103472079396962336) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315693645) (lf 111063023042628) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 128649974349831) (lf 10805715085) (lf 10805715085)) (node (lf 12416606375) (lf 9150539925943575281722) (lf 12416606375) (lf 12416606375)) (node (lf 66526426865737) (lf 8559955859918876213260) (lf 66526426865737) (lf 66526426865737)) (lf 206716307161192)) (node (node (lf 10404098780955983101962) (lf 85767678656540) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 175926223028256) (lf 8486529204579442917448) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332287299617) (lf 7969930269934786052116) (lf 53332287299617) (lf 53332287299617)) (lf 3326221)) (node (node (lf 10805829789) (lf 105557411594280) (lf 10805829789) (lf 10805829789)) (node (lf 15638012103) (lf 1035953265466703958) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 8781695102167609573408) (lf 135805324288167) (lf 135805324288167)) (lf 3244351))) (node (node (node (lf 106507) (lf 3473785) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 1144026463994478636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8265082710607389065360) (lf 134702523793446) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203773485231) (lf 1071967774337515594) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 12886040640) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 139650460008506) (lf 16711688377) (lf 16711688377)) (node (lf 14832787611) (lf 7969732107153134878732) (lf 14832787611) (lf 14832787611)) (lf 2105589)) (node (node (lf 10478164982626875817996) (lf 1144000075715149852) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13624729795) (lf 1117004865827684428) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397715736690848) (lf 972878684648833046) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162395)) (node (node (lf 2617548835) (lf 1026926274868150312) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 125359358771296) (lf 13893198019) (lf 13893198019)) (node (lf 66527500755045) (lf 936849888569327652) (lf 66527500755045) (lf 66527500755045)) (lf 3293511))) (node (node (node (lf 702640716170477700) (lf 3473791) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819243183) (lf 1035951066443415596) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076821) (lf 1103500668712976446) (lf 51133264076821) (lf 51133264076821)) (node (lf 811059) (lf 8781623065464292442182) (lf 811059) (lf 811059))) (node (node (lf 14295474325) (lf 1008922874092453972) (lf 14295474325) (lf 14295474325)) (node (lf 855787295844155546) (lf 8412724209487914467392) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241755165) (lf 909828289194442764) (lf 6241755165) (lf 6241755165)) (lf 14093884496544365527102)) (node (node (lf 8117414155484147122316) (lf 8633995046589074866204) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 139651667968076) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 7453223280784909303834) (lf 15772442787) (lf 15772442787)) (lf 3227943)) (node (node (lf 3020234789) (lf 1008922871206674472) (lf 3020234789) (lf 3020234789)) (node (lf 130305886871693) (lf 136354743648356) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835899593) (lf 936849888703545382) (lf 136904835899593) (lf 136904835899593)) (lf 3473749)))) (node (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 1144040757645852712) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 1103478675661520916) (lf 14027448523) (lf 14027448523)) (node (lf 131407411962027) (lf 1071957878195994672) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433759) (lf 5771689995) (lf 1433759) (lf 1433759)) (node (lf 483379) (lf 105565599039546) (lf 483379) (lf 483379)) (node (lf 103367511432038939215151126) (lf 6051198665889813790732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147479)) (node (node (lf 14564139159) (lf 15301640203) (lf 14564139159) (lf 14564139159)) (node (lf 140200686117039) (lf 116561655005256) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321375) (lf 8560027921910960783380) (lf 15101321375) (lf 15101321375)) (lf 3195139)) (node (node (lf 12819095703) (lf 8634103132980131954716) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 9371981933915436531796) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 828759099197227040) (lf 61029942616135) (lf 61029942616135)) (lf 3391797))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 1053944579064422538) (lf 1053947873035026476) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12396576851988690042896) (lf 1103496268653133856) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906726093) (lf 127555697705028) (lf 15906726093) (lf 15906726093))) (node (node (lf 1450129) (lf 139646432804875) (lf 1450129) (lf 1450129)) (node (lf 16577405095) (lf 12482953274) (lf 16577405095) (lf 16577405095)) (node (lf 12691900407449987498056) (lf 7453160222693544607756) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 9445854497302812360920)) (node (node (lf 102814874558611) (lf 10469310492) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557171377) (lf 128656283091016) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944727638820388896) (lf 5903651740395191353366) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260687)) (node (node (lf 15100813471) (lf 123151745122344) (lf 15100813471) (lf 15100813471)) (node (lf 15638143177) (lf 1144039658134208598) (lf 15638143177) (lf 15638143177)) (node (lf 127008828350631) (lf 7453250307880231714852) (lf 127008828350631) (lf 127008828350631)) (lf 3440961))) (node (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 1035944469373550636) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229187940496) (lf 134702523875376) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144045712696983726) (lf 1071971072872398928) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161240211) (lf 13422362631) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 8633995066380284166208) (lf 34638576050203) (lf 34638576050203)) (node (lf 14966939803) (lf 828755799320117260) (lf 14966939803) (lf 14966939803)) (lf 2007277)) (node (node (lf 88521223397517) (lf 7527136358968959959068) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 8634085144969901506636) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 909809593067536406) (lf 7181475939) (lf 7181475939)) (lf 3326235)) (node (node (lf 11476967587) (lf 918844280247222312) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 126458870415456) (lf 1679437) (lf 1679437)) (node (lf 66527500754985) (lf 1071957877390688292) (lf 66527500754985) (lf 66527500754985)) (lf 3244363))) (node (node (node (lf 918820095354028164) (lf 85764859985931) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16040452267) (lf 1035953265466703916) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429731860) (lf 134705744511044) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007267) (lf 8560289163674697580624) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 14228217940) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 125357211287616) (lf 12685107357) (lf 12685107357)) (node (lf 1810589) (lf 1071957875780075532) (lf 1810589) (lf 1810589)) (lf 140204310257855)) (node (node (lf 2214846487) (lf 8265096193911231774748) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 1053958868151484500) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430971941) (lf 7453250302382673575962) (lf 59930430971941) (lf 59930430971941)) (lf 3408169)) (node (node (lf 6778363941) (lf 1117009263874179112) (lf 6778363941) (lf 6778363941)) (node (lf 990906280989769868) (lf 139653412798566) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1117020816129425608) (lf 1071957877524906022) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p30303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a9a03cc05f00f101de02f807680fb017c03e45938d2a164a2cdc6950b35165e34a85968b331a542cc44918d2e1242246c6970919122634b8488891f1a5c24746c18d261b02362c6930d891b0e34986c2829301840a44ecf86ae3b3a7f6c03f1d6d3d460608f509fd70a147b94fad8c821baa68bc57500551e363d18171908a1e320b7c1710dd205ba668ccd1029e05346574cd199a2054468b4f95830e01247ca47b78e9e1eda79cc1970a510d2e1368049030e3eb41a58f388eef1b6c374834486971ddc42687b686870d2c36e83428fc31ee43f04fe98e5e1d5e42e87568203032c0804fe7817e09d47f14fe5818e3f8e16a82989fc307f4750478382160382102c1dd040908ce3c182329fbf0b541a34ea580c63a9239fc03f00a5023e39f808e9fbb046c1694fdb899a15627ecc3b700a53f5e063842101493f560638fd3884602927e8cf6100e13f3e0e1834c8e730ccc0d7471d811e1c7439c4fcd87be11627e5cf8d03653f261aa83ca9f8f099c79c4fc5818e3f027e1c7d10fbb217c3ee4fc180c609cc0524fbf81723eea7deca1d1442191c5134fbb84ea02927dcc09701460a5208bc2d3022e0b2a7dbc09705313ed614286629f6709fc33147438e86023a7d8c093013e0a521e5c60d07950c3e377830e9f5f1ce40474f3b9e760842424c865109219ea7d6c2df06193eae199828e9f5314cc2214fa786620a627a3c015011e3d1c38f4fa5814611727d1c533081e3e6a7d0c7e708851f2e42687ca8fb31ee43ec4f619ec2023a7cfc0431f3b077c100473b8e76023a75ac08f1d6a10f27cdc08f08863ad675a87389f3302e41484f97808a3dc27cac0cf02013e2e04f8f8a9f270a2c19c4f91860a0cd27c7c8730f5721943d54f8d8e9e1db27c5c09305313e2606182989f0f1fc43dc87369f0b09d414c4f8383a215627c0c8530f7d1c9e39387f09eff1adc7bec6d510a221944314781908a1e02395c72b0ff1117e22f853a9ef71a6c35b485390aa214a3a0c741011d3de6401881b10f11fce43287f29eef0a7c15846f58d46144437a4f75853e0aba437c87110de3c727b9c42501493d7605a8f5c9ee307741004f358126026479a4f6f812e198a3c1c08f1e8e1e0a7b6c84d0eed1e6602381008213011c047879902111ea643887a89ed70abc7b4cf1b0d6d1e563c1879505191cc642f87309ecf3cdc146472d8e5a1bd27b2c72d1e393d560248f549ec705f40a7808f00de3d8639c885d0e5d3d7e055824d05193d7602f803b00ed3d6e4a781ff13393d663ec8727811e1c9c3a1473d8e7a023a7abc08f07061cf43e9c84d0fa51dee3bd88110fad3d560ed82109ea70d5424d83889ea300fc7614f4f8e621e5642f87949e9b019420f80a49e971e6404747238e46023a3a7c84d0e9d1e663a7884d0e791c8e391873e8ebb0ecc2e447258e4a1e623a5c85d0e951d4641f875c8e471c8c3a881009e930614080475990be1d623e7c85d0f9d3d1e42f873a9e8b0cf41974f438ed206c27a0c751107e1de23a3c85f0e8d082e031820a9e7f1c943bd4f3d90e620d643288349e771dec04787250e81082e13e823e8407080c00d820a9e73076c1074f37811e1e4c42e87389e6b010403b4f3385023cc60ee821c9e5f1a7c5394f2d8d361bcc795ce910d693ca600e802904013c9e379872d90de1cb4430c8610da93c9605f82949d271a6c7494f2381420cba790c6970a0e1222781cf030f51079e0f381e90d211cae39588589e3f01cc2034f1d8d363c1a77dcefb0f513c6e428879f90ca1e7a394c8530e521efc19a471d8e3a1f9c21f4f198d4a0dfc24e4f1783460cbc785c0a30a5114f636a853d1e16218a78ac6ab0d261c5416b86c29e27206439587c1066d3c460f1802a9e1f010c1024f0d8fe63c2e43288149e1306ac19b4f078d921bd23d0c7a1066e1ca43df4f0590de3c0e438879c9e030ac4768c6d51da21e8273bc4ad06fe39da77fc7630feb21543fa4efd8d4e1c1277dc871109d3be60e585588ffb21c43fe4ef785ea0bdc155823c9deb21543d04ef38a1601cc0e481749de307b413f823c9ddf0c043754eed84fa08ea775c27b04793ba632083fc9dcf18fc772c4fd07aa0ff222fc85310aa205a22ac455012e117a771c6950b261b942444ee18e1a1b0276fc4a91dbb118c23e41e183c2077c17c4edb85ea0be403181df04fa08f276cc1df04751b1e38986c68ee70a343b9885d0f251ed642e87b49daf1f542dac83f0ea116b61c985ad0b6a1a4276ac09d00553b4e36a88211da3215443341e383c2078c3484ecf884e0e42766c4310149100e28184029d971c543634ec98d521b12763c40b0881202e42e880a9d8b140c2034ec3877a014a760c6930d8d3afe34986a70d853af62a38ebb8846117275cc299013e074a75bc0bf00a53ad642e87e69d6709e433245458a8a15043754ead88423ab2758c42107660e4a757c42107660e42756c3b308b93aae36a833510c621943de4ea98a161baa753c6191d4b09fc11f4ea383ca08ea750c6b70b0e3a7e428881f90ca207a74ec2571d371b543c6884510d13a6628186ea9d2f035c06f81728897112c22980a49d2b1a6c36485cf0ba617543228e938d6e1bcc748c84f1d1f21c44374e8b9d163a365c584ab17613a2e25784b5170111ae234846b00553a2635c8e878cda0aba742c6351441) (ReplayFast.packedGroup 6 0x116a872c5a5070d14662978518a1c71a8437950e1832a029286fc0c321bb065c05250db885e0e5a86cc42108b13a2667e802f1a611efe19b87bd0f7e1e7c4298e88a1af178c59e50d58bba175c59c486f90de213a74fce9f0d6d162e2af858aa1a70f8c1f08caa8f2b18343ca50d18c1a0f1a3a8c7510e6a01ba867c81910cd3ebe01b8faea19b018c13e80a4a19718fc31350c98196033c64d50c78e1e1c0a862c57121871ac4348423184be07641228230a183106c2cf8382a17f028c04b821d0036014a84cc42721313d2e0bf8f4b020d42f61778eeca1770c0c11582f2a1730cbc176901a853702e403d42938536025414950b79dea1efa85ac311054a0bca859c34d1faa1562858c55d0b0d42be23184a708fd42a623190a8a15b144437a853b2157206443c50a9894e1bd423f87f510e9429e38a86eaa14b140424450a381a60522845d08b091142862338f20a13f119c244509d84fe3b6284dc4310cc942661ab8392a12f1fe4433509589f61242849c63120b542463f9881f0b0a19d423e508f89e60dac1f8508d828605da309c84b1072184a845c68b0b2541ee255907b08fd42262b48624a10f072c1a3508586060bd2841c4fd07aa138a840c4ff20f941fe3f98511102a14e283ec14309c941ee3fc88590d7141e63fa847ea0ef1a6c35c50758ada15ac015505589e24152839c46709c541c634384e2a0df3e0419b41c9839206ec052506d81d20562835c79104b141a62559058a0cf20e4425506586060cda831c6d50cce1ae2830cf7d0d69417e14f82e6a0bb077c11e505b80ba016c82750599efa1ae282bd0510ec5415602c805720a706ac0ab505190a61ae2827c55f0c2541362158660a09701243eb87d31e7e1cf40058210a093017420b881aa08f017c05b80a49b1700641004d5d89fa13a26a1cd43030a35726a1cd431a8206346c54d438316061c0c78d429abb06240c38d5c909b011c24d884d1dae040a822c02f008e02a482281010e961cba822c15300d90c3613183330619410e2b78624a08314140bc503f884a198206cc19901b2052281ec59f0c91155e26685518aae1b6c2a8503b84ee0a5281cc06d201606c281bc18b0f3140d6069819102ba0522800c63d200140ce0a480df09c540c601f83bf00a540be14a80a308b1345e2bb8d168b77108c294435b804e035406b83990b76170434842df86b60d64348423380b609a416f8232a05b108c1dd845ca05714ac22e5029818e0a62813c40f103540960cf80a4a04718fc31550218ad2164a80dc32f05fe406a80fc279052140761df8132a0370a9417c4315862a02927eac27703463f5280cc1a32009405e3328663202b15bc31550138a6e10f2808c35107013fae0cf8feaa01f009c1c8500d836201bc805c7310ed5402610880130705401e2168398a00b0a147665003885a0e5a800c5690c553ffe3a487329ffb10b41c84ffb853e0b827fccf751e060b827fbc3eb00dd3b0e0608ec29feb10841c84ff38a6e06c27f8c1031e8208527f7c1030b6a00527c6c531092a06c47c681029fa3126c0814f4390363d0a7e4c2850cc93ebe23c80ec9f5707841004fa98b3a0e627b2c5a31ec70d441c14f5387f601ea79dc7010a513cb631f86ea9d7f1ccc3a787989d731b54749c7c3066d21c6208843e90db1c3475f479584be09140ec8795046121ae43388190a710b463a78f4885930b2434482d08ef71dec1c1486980ae3f42432c0491e751cb6364872c90c702a47b1485f881e3ea242ec2631f550f2e02e83ca90ab01747e4484d882a3d4a422c6c91ec9210e3648e929083030c75c410182fe040241fc6c91e59185636586148c271b2c30946118d961842307c6cb0c1d083e024820e80e3015c038423180b608c209bc059026d04e602c8138870b012c1c2438380960e0a036c05700d90f1e02e83c68703012c1c0438980960e221c3c04b070d085602482148423012410842138092084a081c047020504160238104820f011c08343c580ba0f121e4c05d079101be02b806e8de31b2437842e18d9a0b82173c6cd05cd0b9636682e485c71b3417146f38d921bca37bc6c90ded200642a880090432154410483d90ca218a3f1c8650fc51e2643287888ec321943b0482f909a20ba3a4c84d0e91206e42e8fae8e37217438d47db90ba20f23e2c85d0fb51f0e3e287c28f671f143d947a78f8a1e9a3c8c7c50f211d9e3e287669033206c40c48039036200a3fcc81b0ff11f9640d87e48ecb206c3b24839908a20e2415c8451055208e42288228e4321c4390483390e220ca414c87110511ee63dc884290271ee440948098f7220223f8c7b90fe11f363dc87cc902320444204831902220c2407c83f101d201e41f88068edf20fc3b7471f90be1c7a3e4c85f0f911b5643686d490cf21ac36a486390c61b52425c8690da9211e43386d48cf7212c33d4721908e19ea00ac72100291c7e38f80148e371c6c00a4fc780923f1a7a4c0cf008e3d2237ac6c90de93bc60318ef09dd7018c7754eed80c63bb2770c6931dc11b1e34986c69d931a4c7644ed980c63b62765c6931d953ab60608eac9d7b031475e407f80be01fa03dc05f00f5165634a859487bb01941ee424380c6090a11dc063047508f6031823c847f018c11f4ea380c63a8a120c06304811afe34986be89171a5c2454ea780c6)) (q (ReplayFast.packedGroup 6 0xbca48ac287069123d60ff8258916741ac372862f00ba015c02d89170c7a22cc48a81ff04b21e2c3c78ef50fca0fc41b588f508ce123c916c0e3056948ae260854ea2b7072c8ad52298286482a835d06b0c8223b2835c91f0c5e015c02d88ed0c7e249445d905ba0b607fc835883aa44f0a9416551cb8982472a912c3170e093aa618e8ea8a44715a431e8594a4431a3c1674f71807e3dc290fc35107094876215827f0c4219828bac1db22e9486e3878706a433011407e52179caa39ac3068e0aa42b48545f8863716dd4856319863116cd128625584630941484e280848a98031a9434f86a31801435635885670b912cee07490a893bf0dac1b489de966f2cec86a8b36a00b02d4802521180760ef48b9520f83ae09b4107520d816a01f2905c46709c948262b9802a9e571a6c79586f0a40f0d4c1f083c4a30316c48c04eeb83ca3baa902c039075616041b7494d8c7e15d41e986248cbf197c0fb81fd1299197e49881ff1275197632e80a30cbd480e0e183010e220d1a900c6850cfe1a2c0f391ff84ea08727cdc26301663e6a8fec0590096124c0c48f59231547ee31b8584a2d31a742ae91690d6d47e62ae85d70d6e214440f88490d9e16128c3c5a5230d47de285817880db054c03651f582be01e28f9c6f123e33a4435c500d805e40328c7c1d7231d1ca61f18ebe8a9b1ca435d454b8a961532174c2e91db147be0bf80af021115362a686eaa3db3b5c1c44ebf805e032c0bf8ebf23d53f460c68fd080db0934036416982d21baa8f5c153015201ba8f4c02f02a203b28f3c0ed23cb1d243ad4fe9806e3fa2806c15320193ffe01780a91ffd478e2c991e18d16123a8efc5b5020d47761268070a3b7159c2c951d98a2a204c3aa51d78fe61202393c727088147563d382b4a3a71a7c35c51d18d6e3c6c15851cf83b621927aac2671ea947364378f7a867f0cfc814518f843e463a8e5c4672149472635386bea38f050c15282f4a25b44b47bb51c58cda0ac28e1c7d50fa616d439e8009020547062af86310b0d46fe2b38594a37b180c30091bb8ace1662431c05910c546e63ee87748ba31e7c15a45cd8ba21a142e651b782fe32627ffc1531ffd46d623384fb091d46ce283848ea3631a6c37851af87aa18928d6c26d1e9546ae1828f1ca3530d541e251a790b220648cf51a590a2468e3cf82aea34307f47ba5131a2621aea2c6c1ff0c7216327ffc06f1ffe03b240ac7f3102a467e276853a9e1b3c342424ee18d4e3b828cbc2ff232d3c662318f18a2931aac16b9148a33b449c157519b866a46663e1887aa32f13fc0a18172a32b3bd440b519389fe1baa8c8c5670b9d0c360c0830ca31f09844324fe9815a06240a88ff71fd245f28c6c4ff02f1462e1a8839f070146260eb918784de08428c2c01d004600a4235848ca307102c1f087df878a0db43e587dea30310bc1c9517f8ade18b28bec0cd02a204da754c6af0e090c3e17f8ea8831f063c138830ea2f706140678102a2f3011c0c68740a2ef0d7c348517584ce08528b9c0b500a545c60228598a0df41bc35d516f8d221ebe215861d06be0f7234cc70f0d3a1a7c34c890f178213e428e87070e060c0c195832d064a191432c864f157e02945e391710da61ebc2338b8109ea13cc8b747af8cda19a427284e3026a0f0c17187af0c1d45c627c869f22e218cc5aa8451039e15528b8c66d0cce19a436a88610f6620cc171860f026a0f0c273516f96aa263c228916d8392456a85ac2fd216945ae10e8021014945a6428881f0b09459e17e86eaa2cb1ab438151638cee0aca8b0c36922bf157c2c2515d8cd619b488e515b8a0a1552889c6af063a444a8acc1952199455e34d86b4a15313b485451558dce1b940ba8173008201ea84ec56920024274312515387aa101289ec567227945462b0860ea29f18e40fc828b04b545362629094a02b01940319014a2971aa48a4c7150d81451e4238ef5055d451638a84cb0d85450e7058cfd048e38728a0c7fd093d44fe26786c2a27b17cc2c9513b86061c126b0c24d19bd330614a8344997b358466083e1197935861f183e71ac1433e867853aa12f425c857513983a20d3289bc7f908f944d62799058a26719143794d0d9a2a34340a78ca69a1713e4685513190a21e7c7bb512f856244b63d3885b0d7144ae2608488a253161c893c8230f454486180805f00c24482892c0e302ed448e77a8f74923b177c2f2891c99d709241228cea9da33b447ba4dc990a21e7c7ba4cd599aa091c6e44d138abe161a685c06500c214742734ccd80c6342c666814f02a2344a666cd0b00be018c651814d1999448628281cb02e9445e032806109f6445a88fc4ef108d447623f911b856244663d387faa22f119c2745115802e008410051138e221c1a3d7c8390f5d35b642588230b09342e02f806300c2331c6b681531a15419e8338610a2231b3441e510f924e18d445e510d8bca229a879c6cd21e5442e4908631124d44260e18346a20f017c0308505220b07140ba472b8e5611fa881c09b01220a52880d079108d43fe84b847ca1fb1ba41a650fb84f6079410e50f984ea3cc287bc9f913d60d9c4f050f58cd219d424e42538f3e20f412982b4a1e718d411788610f520b82878c1eb03da1a42877c6dd0dae0aac876c69103da0be2875c52921d3024c22d50e7818e) (ReplayFast.packedGroup 6 0x12ac5da523f8cfa19fc2e4523b83ee27e283ec6e5247641f4215923e922f0c5c48b511ba2361212974c8310fad346607484f51a32162a973c1fd138d4b9619190cca5c7144437852e18d560b5c16552dd86fe177425892dca5bf051419484e50d0e1c1a93cc46324f14b7696e86b8905320a442752dd90ae4b6e41585a6a0cb0694832525b85ea1ae4181925b109d49462b0864724a14b669478b86a5af449c15a525d9032200c3fc86a324b94b56288872ca4bb118c288925ca5a70bfc27e814309ca1a2c34792d19db61662967c2a5259b1ac4167526983e249a2925c51124954b2e35c8851103e1e7c2c5847b05694aee17f814325754b2603981c102e94b1e7759226a58b1a9c38152b18d3a4ac2961c04300fd4b060e88552a47313fc17f9238a57f118c23f517786ba45da8ead1d50da94af617e90a695bb12ac25a8baa87af1584323860e82472b7492181e11dd641f417f814302ea0f5c76a84e502ee07ac343810f02460b3a95dc4e524831a043754b4785fa0a9418882f495bb0094013924092ff12d44b9c0e924f525c64b98add12e213bc4bf4add89e213dc5a3497389e613b427a897292c32b7427b89609d7306ac75c4d19904a209c3d387f91a320aca95cc4b524f54ade20f854ea4f7457493d49918d361a7c4c84d198cf2120a688cd111a32053c65c52b588de051c27252b3883e0f72958c5d70d6d4abe19286af0e0d45a68b48482902b144440a8dc2a51b4a345ec50c5854a4312956c357084e0f72749cf1d1d2621ea48bc9170e0d4aae351872ca5531b2c2af8631254f3b4c2c352a58d52174a951d25f0d714a863d690518d3641425d7c4b909622eba94fc70d23914a768de859aa2571a7c895529b84fa066c19752998182014a94bc13520bd4a5607182b0a527113c05252918d261c4c375528f895e2dea827c631209d4a362538bbca5171c3c8b252758d96158434e884924e93c0e7818ffa9df70c147bd8efb1ff53c6e7bb8f1b1ef54a2635685d2a46b48d443a5287895612dc5945285895612dc5955283896a4a0625b8b32a4ff0c1c434527d83e2166293dc6b922e721443cf87f322e549e688c847ea4ef031422e51a5a34a1aea82bd05702a91c2618b8708a40f1b24903527590a21ada8e2c83d108e214477a91c50d6d49ce0d5815aa3d747ac23f527181d20ad2937c5f123b549b619182cca4d726ac0748ba0a4d33bd415a52679c2e367c2998e1aa4cb06f416d8346a4c7191c5ef52618c8e2e7258bc4af09722c5a92fc5d110a1497623e849d073a14e292dce8f0de93f862f28fe0a4b30ce47c086b6a48b118c9225257803a081a384c7110e11429e34990a6a4ab417c7818f74a4a721bc35c525186fe169a30ac5610c8e1852927c305157d49360ef8598a4971bd4855919ea4930da476f52478ba6172c2fa8390a48b03a483dc69f20f548f63d382b0a3e347c437a523590a63dea917c9b101d22e9a915cef5056148a60c880a4a40f20f44288f7a9e97011c7a552018d9220f44289156a3fb214435a51eba2320ad20aac1ab02a947a60f2827b04851c2638487070d5a48728eec0e9035634528e4c6a70e0d2cb625984b5094e2cb28a2d1451355460e0ef8206a28b18c44d04e778c8e39da621d1450a5e14dc62146138d9618c4309517388fe45a633c82b08c27157c30951618d921a6c82c51539efa1aea8a2cc410a663232895c4af20b140e605490389f1b060c7c64233830e08ca875c41923f943962eb916880db02bc036500d81524032675c353230533566758cd4851f02cc14750d7884643aa28cc40f0a3121360c6884ca07b106c81e435b885e0d6a250c69f0941401602f9004a15f03348f440318062477284ec6e7213904e60c48138a11318c48b0506b89fa454a82dc41b21c93fde2eb90d69fb302b47fb485f8162217a42ec0af10b9215620988549ea714048954f0f89fe48f277ec4fb24513bc620592069d5300bc8f5458b8c62162a751c2db2289370e27690ae9b7f02ec7a94101808e04026bac0bf1fb1312e3888ea8982f18f48444c118b5e4802174c27d05d122ce38691c8912700ec8b948918c3e3bc23f2c70d1df91e1e13d8ea287e3186c1fb81e087df015c02d889310fe416c44841e1a46a490c03d41578c5e017402b805b245e18f445d891f03fe09643c8815703c2305c36a41e182ae48bc31e891f20d6015c02e862f00b622ec0ff82590f0e1ea491b88cf07be01640f08d7f1b7e010c0a1807e83c3055c917863d123e015c02e862f00b622ec0ff82590f0e1ea491b88cf0f2208e47878c4b0da9055e917863d123e015c317805b117607fc12c87910c36055c60886d482af48bc30d863d123e41ac02b805d0c5e016c45d81ff04b21e3c3f283f106ce23841b588fd0f0e1ea491b88cf0c0a1b9c02c815709be35d40f08f0e82af017402b862f20d6016c45d82590f1e1f941f784350f0e1ea491b88cf0eca0f7c91588b32476016402b805b112a01fc0ab80430a66370a83ec3dd00520d7483e8240a487006c00e9241847a028c1ee523f8dca1b6438187090d0e0bbc272523d8286139a91dc6e70dca48e60a184e50d1e0be291bc05900b6417a915c6e50db248aa91ac095012e08f401483dca45f48bc4925233886248c613f80a4a45f1b2c31788bb1096015c02d817104b207dc45249178d12))) (q (q (ReplayFast.packedGroup 6 0x211418182f705ea1a3c14e84e924863c0407190c2a34f12d4276936724f6418c07187a702e606948d392c6a2df050c27f916f09cd4e0e2778b4ea703077c9b2471b8e361f1c1b752c78d764b1c157537f8ace165a9bcc2ff26f141a634f9068a6fb1434383537ba6422e2a963c1f1258d2d365a6863b0c6629825a6cb4d0c6a29329bcc6fd1db64c542cc801b0dca430e0b98177016e01ea58cc6950ace430a586cb0d09de2c629bbd0630f4e4d9c1574a4fa6ee18cc31a8a4ea6ef2d7c31d8a78a62f19cc1575171974218d453150578a16190498b46fd8d1a15b498a46f985160cd2156d3430a16190417f814320ae4ddc37e82f505ee1a3c34682ad00c613a437c807522e205da9bbc2ff0286415c9ba850b0c822e0c294537581324d1a5c1c423166b0f341fe4b2d80c24dba58bcb35165a2c5c5c14db39cfa36cc2998e80a5034dac1794b7983de08d40524b3596f24a0459a4b7996f22e342588b18976701840109314966b2cd42548bb297072e0c2568b20a6e710a4215904ca64314249905371885214a29b7c2f505ee018c9b5536d80c2018c17b536b85560ab4015536980c2017c0bb50ef85ee0bd4031868921dd418e42d9062a6cf19cc3369058a643119c990536584e608f2877c711062e3bdc17b827f0e091be60a1934307a21be4877802aa6c70a9419286af26320b4a9b0c2f311221a429afc711062e1c1a9aec695055615b43484ec189960b6c760535ba6b618cc31a8a56a6b72a3c31d8b72a6b3301431a8a92a67f142499f533ba67618cc31a8a54a6af300c31a8a90a6ab17c436253538a1203dc9a8c4c909214bd607b92f4a683118433c9340a337466c379530186224c029a7c1f7055d4d3631a8a7aa697173c2e59349885e0e429a3c09f03463bda9a2c64122794d0e34a8641061d3cae28884af1e554d0694a848e83c7078c10049ad8d560a9417f89aca67f132c99540e785fe039c99ec14310294ce627f817702e607841e69046a653019421392ad264f4b240525125908e212c77a8171056609640339124a10b038c0d28172902b0a9419282f48e130a9419282f281cf205428580e70e124cdc5f18ba109da4212935c4d11d91421617f8c050d92050c43084e5178e3a3c34790850de948e6354850b028648e41e883cd09ca3bac7d9868b248d245e3de8338902b13fc09192388e13039c8b788150e122f8c48b92c526762a2c93589ab16de2c0c03581ab20a6056a48bc641122e2e8427689ab12fe300a40ad16f01ce2f8c40a8ba1258a4cec993481597c645bc07384fd0c824ca45d08c052672300c95e89ab24d62c0c0d58bc7094e205299ccba10da612d4935927aa6532f8c073916f174213b4993d26b180a1b2442387f51b862f1a969c567258f17542cb516f89fe48e409190578c824b4a4d6c2f31dd64c9a0aac6410b31039e23384fb1dfa13940738be3135a4cdc3848135091e122407189ab20ae132c2788bf3151a2c140ff8154935b039c5f187091dfa13ec23384e5026a1a5c994933b258a45bc9639339135945be38686a723924134176916ea65313ec23387091dfa139409a8641122e26ac963cc0320af1224252848f01c6415c581499fa16a0c4496340e788ce13ec24480e7133d4ad612682b4933f132c60140e79dfa13ec23380e717c64cdc24784892652129407186b3133e26ba073cefd09f64ad423384e5026a039c99d8be3258a4ce299dcb6f0c762a2a962c4f109de25da073c06507a22f8c99d86d309f6119c24484a5091e0f7c60289ab01ce190409592c4a67713ec23389ab265313c499c52c5960642d407c8113249a4ca40154917a4de245a826c70d2589245e38686a723921c0c193904c8e130bf43848711122d4ce6247848901c61294986533797e218e45455335894a4caa986d30d0cce19cc89751a39ef63a8675088510cee468a999c66d23394cc60208076a65f038c252932da4be1aea995c0f7092148ae547863917e905569158154a62748b484a522b8ec61d9c77a86d50ce60aca82bc4f102aa415c9158762a0a71d8c3b38ef50daa19cc158415589e2055245bc4af09722ca2073c69b0356458435c885110b61d843e190530672094445b80e6933f267c4a8931313594ca610b832105914c9e16c9226a64b07fc0fe89bea6473bd48b1532181ee123a98fc11f09214c7635885730d214c6e0ff81fd13894c6677582f2a6231a2c3439310a62f01d4203531585f20bd413e823ca6271a6c0ff92a2a62308642e9525983564962987c4fb213d4c3682c8847245719b491552d78d7207c492f4bab89622eaa93fc1f71419162e96b858a81cf06ac34d86b910a2216442d876110321f0c0aa90530a7614fc78480e7081e144c056927ea25344a415a497ba61a25ec2778998a61b13dc2788b62a61713242454b5b96b613bc2788974a61313dc49c4b5b96b613dc4c9530789f6119c982c045091d4c0e1458eaaa1c7191c1eb8f3d21c539de34982a50d561a4252fca6714b6291452f8e7714b14936926823ca6030b5491352ff83fe48ea97ec2a505f53a7e3188e9f22bd4bee1eb8f3d25d94be631c883ca26f457c412d137104926de0ff81fd136d3c7e2858f1e9da73b4c8af52f790221f5a97ac1c302f149362b6924c9d0f1e9c74352f386d643fa978c1a50f7d4bbe34e9058a5db191c35086f0a5d7) (ReplayFast.packedGroup 6 0xbfc0a182f506460c8418181b726e2118417c84ff055a14b452f8a790d96219c96a87f908fe038c0b99339034a2d5c7874a7995ba4a3a52fc2ad24c614b6152852c93a703dc2afc509091d14b6296855f17c5184e99985868abf274c29686310abe297c34d8fe1137e274c52f869b03fe18c48d185e30a5a184c9a98b3294bf14b45f58bc30c25288e2b8920893a714b487646138a5a184c53c81ff0c72288c0db8be70d36468c2f28a0e8c272a340db855f0c62288c29682ff02860bd417c83030456184c4e9869b1fc227dc2558a0293a74bac5c7461389fe274c34d861293a729f457e8bb503fe1a7c3df48759ef2127a410c0b10e391bfe34d92528a5b2a3429646f38dea414443a46138d7215fe428884f106a3a3c8278f1d07861434273452d952a184c37f869b0dda0bfc0a184ff26e20bd417c86870d160c0c190832304563bac29685350de613b48b0863114da28fc28887bf0afe4732379c5350d3647c452c4535895e12d452c452d89fe050c34d82ff0c7207fc37984ed104212bc29a852d1d262b8a410c7bf15d2157c7f089d28f7f1efc84292a28de707fc31c84ff02861a6c36482ff14be211c41e872d0cee2084439850d0a22161c37984e70bae191499485d317812f0e28482ff064a4d8c35780f7263e29da5bcd141109d184e54a861296af143486746ff82861bfc5114b05864a1abc53b4a9582861bfe17f82f50d2e119c77e93710dfe0ca2309ca23036e0ab45d484ed096a184c547922b22b1184e51181b7175212d427682ff02860be411584ff0d9618c442386130fea0f0c2748f0f08c214349c34a2381ce0ab45fb80e717d2288c546c143168d288e07381b725ce13b45468c0705fe050c58282f514460c0c54a883d10e61bd45384b05836e1a3c9b84a2381ce06dc6038a8d25ce13b436a879102860bfc17c822b16ae2c1483c8a2296af050c17f82f9262a006c17a830301ce2a340db8c0725ce13b442387f509fe30245bc81232186143407190a916ae0dac396866b09052de607381b7151a0bfc5d9814305ea0be41159315181207b477583031db613fc964832316f20f346ae8f0f0a1a406421686112622191c9558bc2a6331e243de4a8d8c7218c454652e781ce2e9a965c2ad17ad498e0738bf6a48f3e1c21e5239816610fa8acc1ff26ed44963e2872e8b174b2c23a84770b1543b60738be8836f0bfc99e40e781ce0ab45eb80e7036e2f8a79ec08f101e145253bc2a52632489a0e0c07523ed06de27f81430c62039c17f81c126e24e74345868f17660bd417c93151db60c0c1158eeb259206dc5bc83cd1e1e1434218842d262220e43088bea9073498c5f541b782860bfc9b8868f05f23bac11582f506062ecc27f846d0d161a1c0738631014206dc9a3883902ea139c03383c3209e20ec3c888f514fa438c53b41c189fe1a4c15682ff0e1a1bac0e086428def07fc97346118c223cf437b507983fe0a2c12b4b83a66e18d43188a82966b1f747784a5f83fe449243bc0f70996122a308c55f0c2120e67d9924681cf4e14073939c865343b498a40e789fe050c9c282ff06521a1c34782f91dd6039c9ba852917060b649cd82cf0232044c0b940e785fe050c9c283290d1e119c27f92c905ea0c0c17c822b08c22cd415684e7078648e41e6921d22b205cc0ba80e300ce039c9cf883920f221dc25984a7164d20e627f814309ce038c9cf8ecf078620e452f84ed0c25297e827883b0f2223d452f483981c613fc0a184e7094a20e29cfd3590c6a45c48548a6ea0f31b2c43b84ed220121de5cc90e3172120e61e18631209e20e441b84ed20f120e61e18ba1209e20e443b8ba90dea438c5be4b35a70a2cd49cec4ff02860bfc9b886870d1e4c5417c801b1dd6430c16c8111059d048e27f81430246139a9b8c4ff02860bfc84084e926ea4dc29cdc6870db24e5e16c86c2a5ab2e645bd86a325a94c9e2768a629da71b2c7694b3585fe050c27f84d1054a1aac16c8bb305f20bd4361827d06461b6496483f7888e2cd4052432982860bfc6ae9081079a4dd429441c18e1a1a4c187850b05fe050c94983290d1e4c9c6ae908105ee01941fb8527064e05d40e080a4a33b07fc689d19d1a254c9e15582eb272d0ca6285929305fe2ecc17c82f504fa0ca499352938a4a0f342734447888e4a4a9ccc5e7148944de1b59136a72f1f9413f823c9d231ae474886f2a72b1ab438253938f7a3e4a83fc7470fa13b7e259907f1dbd4e4621c8adaa71f12cc9c6c4a716551bf621c8b1e855b0ab49c286fca7171434181929ea7130d9487f538788fe4214867537b85b21b029bcc56725a319042c9516f85b21b1237ec6fd22dd490e9b884e88dfb0bfc0a186fd0c820a94968516f855a0b6417f814322de0ab415286ab24861b649bd86c3024a4de29c2c32513594dee17f937522aa4d9e04b8528a1df20f443986f0908b0c5c87742ad85fe050c4229367102a0ab49bd4c078d921b2c603537ba6422e9c17f814309fe0a9417a93150606006c86180e3181242a45e65367908a2fa2963c42907b9490e17c82f504fa4932422c14305fe205442251a786ca3b7a77bc4f316c1211617f81430dfa13fc156932122de1434921933b1dee0c0c8d3933b270621145d44ef785fe050c9ba82f700c63c2c77b5243a6f62d842798beb149e050c27f82ff0d92)) (q (ReplayFast.packedGroup 6 0x1d6440653b38c7e429a0dec1bd06360d0a9d8c7a71ee94ebe16a81c306854eb62668bf2a75713dc90353a98b4a168472553a794424e9631989f0a74708dc073416b832205220b4c16b02d100561a9803900293d160ca8f448d8f1b1c22e520587c248129d0c18d092a47c29cfc41923154e76206849923154e6e0608fd383463f4a9c3c41306aa0e029c2c0cd02fa04da9bec23f047607b4312537586a20e7c9b8c47906d94d8e1dd80c10a86413a7d9c6211f654d1e2b48626a5ab4b543de520b89f6482a9a0c4cb10d94cf6268886ca6733ddc88cd1191b854cde181937ca25b1a7c896533382861a3c17a52b989da4ae28ccd199226d4cae0d6871ca65313bc41e44658196119424f531f82864c2e17f82f4a5e7106c0eb877aa5cf18841ee52d58f564b52972c50901ee4c2a96fc0d1019611fa96ac29f05c54ad6264930e8e431b3414f8720a4cb1e7c366829f0e4220f427593408e571cac35a51c98b8a3f828e1c71524c901b6017806c851f099414747bf89fe1efa43bc50910ed3b0638a8ec0a2b71c5c8ad515f8c62457a802c1a3200900c60558030a0d718fc83551ad8e1a47220a0c4ff02812b4e3648ad2a1571aac38982d9227d245e02491ac8e47011c3914401808e470a1ffc4010dca0ffa3bdc5a50ef6461a129c17f23e1094685586cf04a2094c48b50ab907a211c3de8ef5256a0ce2783c53921563c1a8abc70f09f2455a965c571072147263538703050a4722964c6ad0cb61c12960c0e91eed469e27991a6a577131490952ab84f2437a949c4c52581455e28e85548a7706ac278853a90df21bc8ab4f6f812a3dba948cdcf05294a3e02f80650809406e030806509d13b7e2768ede965b0bfc03080630132026c80d8b2ca50f02d403d52638ad6164a2e1c5c30d212c3e18081cb20812c3658684ed09e62c3a92dc6b10b9d4956277912a980300ac09f936e8f0703bc3c14a5998022962435c51110d5494e1178256a4970a7c925513581ee45320fdc1fb1ee9380e0fb913495a71b343658ad29b8309147fd4adf8c7618d456f4dbd80c2018c17c4dbb8dba05e26b0c3050df12d8e5b18b8d09de2d425b1c4ed09e62d8a670ce011ac236ea66accd51c0633841268dbc99df068c17a4ce589da280266bccd71c0a33bc1248dca99af335c122824d19c9335e66b82471b81492e18282e2952b13b429f414182822a5291ac52909cd48ae0518fb69b9f09cc13c862699e7383c679824d1b9d3f660198fd8a42b077c1204d8b804a362a904c56b0b3147ce0818009103547c60658102a34709f412147a18f420aba8acc2cb023e0b4a8a0c281043944de18283369e0b3c147ba51358df242dc7ba4ed589fe3b52717ce2f1cc21bbc7324ed588de050476a9129a58e13a276ac4ff176613941ee81411da9441609e84e4a1db1ac48288690a15318ec12d508583ee4952840c28b04a941f60fb8f74a0f70b3c06d8690a0f30254049832ea0a30a9c154802aa09f108c22b4fe185060872748c69b1d213e3e34d91f29cdf13bc21c853e85cb0c147838f8f05c9389e7138e6f066636d27bcc12902dd3bf67ba8ab89d271a3c1654bf3838a15425e2ce2f1c320ccc6d542e1860a0b825e1cb4508722dda5dcc50525212ed606a80d70d212ece27f84e296ff37247bd4a9588de139252cc69d1789291e2559134862b48d48d8431386260c52224d0811e1e08d623683dc837707fc89441238246129415280e705fe050c0dd8ef305f20bd422492e483770bfc0a182f9262a06ec11a8a94948b291425b84ab148d291652c84b114892c769438b1d09622dfa0ddc0e705fe4dd40dd855096e31a6c52fc69f179d26b60ff91a28f7f050c274412382461efc0738505265524562a785590a4207223dfc123098a039a2ecc5d917f9162e2f185e513d1048e091857f81ce120638b81cb05fe0c447ef42ad86062452091c2a51706048c073850505fe050c15682f505f21204181822b00ce1efc4d6858b20ee21442bf878911ea2a2a2c5ca93180a2f3c0ff869f0b1526b68b0915915251efe5758ba914c607fc34d87be8c231b243658ba48a5b17944ed4123854a048a240c0e70a0a0bfc8824123855a120490a852d174e301c0918bc916e2118c2798a5e82470bfc0a182f91dd608ac98a81ed00520bd41818ba701ce1414091850d0a360f7427484610d0e302430886450c8e2ff45ba85cb09e6175489b4481935a120209dc2ff02764dd241bc6a310ea1bc2240cc03174e039c28282ff02860bd417c822b04fa2a5428f81bb21023c3c0b9817508c20f0c1f980e3209e20dc3fa848106d2155c5a14b5783f227f257ec2ff02862bf417a49ad935a2bf61908323152b0bfc5d980e702863bcc05283cd0a363c3a53cc1c50ab1297e5d192f316e114b617f80e70a0a190c9484451889a3f6a193c45108920292156c0e70e1e0bfc5d985050286147417a92df1e1e4aec193907d1de64a4c05240e78a5a4b2c29680e7055a297c5f98afd14f213b454a8b9295fb12bc5dc4a7994f22a561528a9494f30a9452f852d055a2e4c5dc8463036e2fd40738bf305fe050c27f82f50606492c842907a94bf0a940db8a5f15fa2a54276852d055a0bfc53c8b9916f6050c34d925a95fb2a54156852d14be29e40db82ff028613fc17a830315fa18d452e8a8714d642a4842924a95fb) (ReplayFast.packedGroup 6 0x30ae6278c2b18922c9c60e4cc186a24302641c42f1905081634a8204990747242e28029073130c60bf8499020d309620685370746110a5c3c01d07252c9e24c80ec948f0f84502860d14271fa43ee83c6940b0f849dd49d781da24be34a8693125e2e1c2558bd903fa284a497c6950d261a5c25384af13fd249e4fc8a1909562812490cc311902309464180ec923b10bc1cc491b89562c9a487cf87087d2416084840111ff00441c041bf837e154247bc1bf0aa50fe605d83f9209d23ce91a80a491d303740a448d78b022c6a468c9b713ad233631d825891971aac9bd48c785b20b22461d1e7026d0a5e33190d48413019402f801f002e018c030820901c60a5c88b80fd280213fc0ba84e905fe1a2c315910f251e0194031862b117a50dc46188cd118e12ac46548cd853e3c0447f84ab09e623a2461d437118650dc8968d0f261a13cc47948c3918e230c279927a8c171a7c5234297824208263058209222e50dc490941f11fe23bc49384f30c662334685892f052e243a466c8ef124e18cc365911711fe13cc48d912b121d22f636686cb1199225e44b84ab096a241244bc8f3095e23da14bc4ab22c1082627e928f00c201946ae868f09fa026c04c8091002e018c01086d90dce19049b482f9117a0824468889703a2342c46b8297125e0cbc1828cd4912f026c04c8091246a074c16a831d1981222623184ab08fd182e88b805f00c205bc305891d111223fc885805f00c205bc04e809b124e225c07486cb199a334427a8d108c17445c02f806102de027404d941f124e225c47f86cb199a334407484f50c1634463068d110cc6342c48d9097121d405632094429113445c48e910b286e0194030901522fe1b9431f86450c9e139c477892f0a1a1b248d88873107a13dc2798888923b2474a1b4d0f918644b44744cd180ca017c0308cd11a1e35cc0a98cca9a1f019402f806119a2343a885c62f202a442aa21c507251d443628084c109212486490910d286d51062e593dca87f019402f83fea46b027404c806500c248d268dc249048e346a6dec2fd1b7945fe032806322fd3ae62788eb8a87b0a946de543b8baa0b647704cd580be018c66a5439993e160465554378baa24ac3558091002e014c268916ea86b018c030832525f950ce0a781b0a8631f4c1c1542f813a0264294540d8d5a15bca06542d8bca07f492f8f7aa3c3141c8f08154a47b1b2c31984f71079457e8af8e9f104e19b491e542b804e11b46ae9429a79e138a4ccc98509da2662a13c6d328171794a05542589e213b44c0541f80c601948005419850a189aa0bc42b1f9130f608c82cc81db30f40768693179903b607684b528314c967dd85ca820b032c08249ff972e07f44ff527fa64a49fc53a4c7b8cee0aba61ec697170103b6a0b80ed08f231fc0768479187a31341de8c6718f6046c617825302fe1d3c074876d1fe5313634a86930c051d1e0a9865e81db03b434a869713ea07f45bd40eda82e507ca118c53188e046c61580cb04a61d343aa8747101231344498c0f005e054c0764c4d87360ef425d85371899508e34a8202a8431f3c402541f8d2a080c61b4b878d2a1a5c5c381fd13ed3df67be92b0a3fb18e48fe541d8396154aa0dc261042132263988ea8987f12946218c3f0a6214dc6444ed38c623b4aa0ccbb1038a03a44c7541794161a4c5e686950bca2eeaa0ac1cf0ab14dd601b9374a0371b84340901a9907126424a8c829e6f02cc79b54138d620b4a173c29f045e0b9a9b0c2f109ba4d82a08c64f0c4d503e5da802aa277191489d51fd83fe184a848d09123f9503632785c8a81707f430954098c9e312a955c4312555501e327904ca80b0f547874cef833a33baa01c6ad0c9e172aa00c6e50dce05d24d6c69b0c7226b29ffc69709f61baa43ac4630d461bd428884a710e94a1e01d9286a7ef0f9c1248a52a7c31ff424e4d6fa7ee35bc9f04773849a02ac3b953fd8c82166a9fdc0d301ae13929fcc6e30dc205ca9fbc15327c133160a9814d19893a4e3438e92a7eb197433084310e0d4fce13f8242a7e310841cb53ef8a0e12429f6c54f018a154a9f5c4f51079493e57a924f179d4fa62d185a51a794f9e7fa93e5803a014a3bdc41b0ef54f8e6558ca1195a106c0eb877b86a20e7c3bd53e1999e05346644967873e11e44b34d6f82a235ba9eed3e127ba28929f0d3e1142e175c50e53e18bbe17945f753df807e078a9eecbf70bb62ff2805c5e717ed247648e88a6836b02a40a98ea9201606d215fc21d057e079a9edc0cf026d4f66878823aa7af066c1779032a7ab07942d9821ca7a743c47764d41830235029e8c093014211629e7c19d0291331e02d8059198d3cde1328f37051d3f2e0bf8fcb0f311f363e68736a79b00fc10053cb81820ef422e889308aa107c2024ff381623fca9e4c5670be216527c2c0bf1f0943e6213835707313ede82583830027003400988649d6709e47db8eb29823304487c8598a0270e8c80953c78c6a192297bd2f70c914f1620e84110a714d1e31e93468c9b107432653c387aa35729e0c4f90a3a13929dfcb99098a2f6a95bc51b256e138a750c4f520b1184e75086690c253a8675086b6a77b03a427a927aa777102c21f526f8db249ba9dcc4f1219d1bce25786f2a76f1a7432386f086bf1a2c27284e906be4b1a9dac515026e)))) (q (q (q (ReplayFast.packedGroup 6 0x32640cc8c9b00b205ec15e8ca10092064c64e80b1033e32a4136808f101e1cf43e981a1196a028404f839b122e32cc2498519070e416c376859d0cca32e27b2cca919364324136944e922f0e6c1df8cb71eca32aa19fd105225a3f9c004c2bd1942024c8878c9d001232dc19f8221194e327c098873f023632cc1d98917193232b43ea85b518610cfe8878c9d217a32cc7ca87551aba32646188cad07660cfa7cac7d9067e245e0048cb7057a32841cd83bb076632cc6568cab0b46487c2498499238632d219fc0930e7e002465b943927a24ff450b4009a21e327415e8ca11f62329413080af077a3e5465a9029122e01640048c9b0332066c64c833f28a93e567ca91c3834232627cac19d1936068c65482bd19423e5419fcf41067d40a620c944919590cfe65482bd19423d4464f81d7077a027c9078215043e16746538ca5067e40a48e18600922f0af4650804902f6023c2da8d5d1932245c65a81a3033a32a47ca8c9a922f443c64e82bd19425154864819b1952514c48b545582f6040ca29c495220951460988cb2a893107420a8cb9195e0d5c8c051eda1e2090a7f2d0f9195d0e4e057912c857b0af485e910f193a0e4c09982b905aa32a47f18ca50666276a1c9d3d507261674a2485b30b7232e4656841b1956443c64e809f28a632c41de91ed195251440578ca71fca3292a29c41b06a202c41ce9451070632a43ea819b034616d48648fd11969512610c8cb71fc6329411293cd193d3f9ea248cb08727024c04f8f31043a327c00d802900a60e4c65b8225194e3f9c6524393a21e32741df8393077a32cc6558cad196230c476b939ca8a305ec138841b1e96126c65a819d19364324a27c0590e453d2e2008f4b00b651360068ca30712167487d544ba39232a2a24c0b1186230943f887549fc702fc13a8fe3194d4f8e8878c9d01620ddc1cd83bf196632ac9f18c2527370d44058840d00961fac3f887d30706167487d8ca300b609aca228742a18332ac1a890c0a3db0a04060910f193a05fca218053273632ac00d8cb506a2087424d859d23da041a758c3b327ca3ac27e3cfc70efa1f6424c921e9fe3062c023800b0e7a04247b6800f0429002e004800b1fe151160bf9444a88f09141465445993206048efc2c319513ad665580c100a63ad46568d3523be1f5275ac03f193e087c6528ca7017e04b464e8221196e007475a8eaf19613ad675a8830a3e71fac3f3874f23e53ad6205805d01620edc0298cab21a600748c08cb907263284024826f194e04c408d8cb3193214dc1d4817f1d690e4e1db85b9217e0e4aa21c01700ca02441048caf196e014c1de8cb1076e3e9c6565437817e0292a0fc18104c6206aa00c05b04d21cf27e2c26104ce32947e28ca2a78f0d5c757536980a24062502c0b3073a1fac5024fa7a6f63e9c9e38ca49f4f02c41aa840b017e434c9b48cb51f4e06040bf817d1952326464d811d00c232cc80c901319721fac3e983830b4a0b0c6504fa7a1a602fc88280b10096102c02e853720261f9c3f6881b0ede09747d381b2a6d3434c058840b0a6610f43f587d326d14f1e9e3817f27ab357464c53c7a776012c02e840b0162206c3f390bd0162309465953bb84ba097c1308265194632849ea8cb8a39f0984206804b016610c42158cb5195e01748e78c9d03061cf43e9936926f70e8c8825369a70e48d624d84931932479e08e8cb2a39f0174206804b246a479c3e9873d031a473a974c411197149ee0f481e5194607c404b80bf194a091493d83b7196e165ca1c8225138149ee0148390a3cf4e1c8e7849923cd48e60598442a46b0e8c8f3c12f1965473e08a8c98857b0af465350c18b3e32aca1c83a121824ba42f651c98572329a8c7c353195545fe02d91cea25b3274887c12d194d442e111821f196e327c2898f511961144e2d2841b0166329c098812d1966327461283a30a261faa882ccb3217b04c46535017815e060c17446638346108c06090cd050a1c0480c8065041232dc1de901708b218fc331486590ca328c7aa877d0f721924306909789be32ba432c42d0346302c13e90cd05de02f426e8c9d02fe326416393d885d31684111826105d2016c02c800b1946326c10882ef04fa1df411f87b90c0a1922174c261009221943a0918f03aa076c4088c9f1946192417490bd1dda18141759314a07b32740be8183196a137c64d4f9b9d162892418cecf195d144e3e9910507050a3e13280b3081a012c1d290970a260a3c1118ca7194204b415c8c9d1952060441890c1069e00341aa87431f361c7465787b90a660f7c81e8cb50c0a4b1a418d0970a260a3c653812d193a088c65082b9195206040598265081a012c3eb87d310221cf481e805b0c0a3bac65145138a26088c6538ca1025a0ae464e83331951144e84b859f074a0994059840d00963034146910507061f5c3e9883110221fac2f685ef207a192c9e39239088613bc97c886110e620cc849873d0612144c78e510586a232aa84bc59f074a0994059840d0f2e1e4c3cd87d30fb61fc48608387207a192c91c8443069e0d54288860507be32bc9638cb49abb046c6534d358b4a0d4420d83889a3702cc6eb4d118c7218dc52b4d0d9ade3432687c4ff2209335628583fc99a3334469a83e7196133461f583e1195d33366b78ce11a36329a624c3331b8d) (ReplayFast.packedGroup 6 0x328c2e18fd08273004c6528d5d193206341d88cad093602240648279027204240a3c61f1936009402d805d1946051c65740139aba32640c683b1195a126c04480c90726443c64e801319720424012805b00ba328c657830d0c424fca009c3931aba32640c683b1195a126c04485a52216004a186c61f19360ec46568d5d1932032416e82ef19523f443db830c828f18840a382428027412c00983888ea70ec46568d5d1932032400f8009014e203c0528cb10846107c65a884d195d187e09a8d5d055211bc07045ed81920224391451780a203040c98cb1081e32d21d8c3b1085a32d46ae8c99081206342108cb1101e03240448427195e017439143b1804e0e4428b87550fe20e6c88783b3076a32746588cab196614dc3cd85ed194a0ec46ba92e88a2f357464c85170b7b05fc89645179aba326406487988763357464c80470112032401385bd04f209d413b8273197232846548ca30316016c28b873d101e32c41c883b1196e16848ba8f3f0ea640da2e1cf4122e916f600f8009286d145e7b68fa922e90cbe9e38cae810b00241118084858f0f7427e84e48273007c00480a7101e02942128cb0811304e465c808918160aa4163846f01190b1e044825d004a087209cc27119524724044408d8b7a170a044c25d003e00246508261194a50dc6508cd11962099c6518261194a09b4654826f1972020412e80c9004a00246058431196a02240468f45065e090c1548c9d06620cec30f853320f60b1c7e58c98811b09bc65c842b195e10c465a8cd11962099c651826d1952032416e82ef193604e43af87e11de232aa044c26f197210c465a8cd11962099c651826d19520234044825d01920094376865504860b741778c9b02721d7c40985170a6644b2668c26f197200242128fc49427104421a8caf19a21e6c306835314253f960c18fa29f2b0a9c988931c9ee71044138873c9ecb32b41cd8f650b4a32849cd885e9ecb32b41a8840d07360e0c3e987eb10bd3cf66558cad06a2103402580650736203c00484291e7a32e48878c9d017e50dc7dd8fc104ee32846518ca90b4a0604a1894009e7b00242148eb584f250da2f6c80f0bda309465645ed873617b442f8cb48bdb0d5c1cd8537181648e42088cb90bda136c64f891d0b824f7a3cdc80f086a32bc668840b087917b61db8cb7044a08240f8839b195650e42f69369195117b629b880f086a21743cb879b105e1fc42f684450b3a43e46684d75885e002413c9437002e08246ba8cb693cf1254024805d0306103c29b880f04c23cf24dcc261015e075c10887751e7e1f244dc8cb5081e45e402e8830937310bc8018ecf072216c46578cab069e481465b48ff9942075c65691870efa1f6447f89b9246a32d24dcc3a7196244144078ca1195a075c8c3877d0fe2443c6128c9c91ff34d4655477ba21e32741de80c70012510c3bc8cb900a600746558f51193e3f8c65081d70ef63fd4656477ba21e32741d38cb503061dec6ae8c9909363ad23bdc77b230e32cc3be811d0fb2326424d8d348ef309e47b94663843e088c64f8f51196d146647f8fd0874f44140608423032632b48878c9d0012146465b8209074e02944dc8ca5015e279c331828304fe32a46508ca303020ccc00785a31eaa1de43b7902b0365279e6528cb7018232b465c873f193e089486049b9884603040048cb7041202946568fbb04f232849f485cd001e279a28cc0c10846064c656910f193a00247a88c9f0a323294a218cab014a3eec7ea8351073e09e46508ca9197206049798d5d1932126475a45199ea203042118193195a00246558351073e26e46578065014a329c9dd910f193a02bc64f811b193205fc24c8b35083632e4141827f1942328c10f8518966b10041c049b9832632b4655839f2776443c64e80af00ba104c653811b193205fc24c89048a3309144dc41939ffa00740c98cb71d860cfe00e8d75194a443c64e80af06ae32bc6558cb119a2102c85e8cb30a6e0ea415ec43d04432cd43f441939ffa0d5c655819307fe334465883ab1629064e7fe80c127c90646004825d04ca0216a1b8ca4801f08841118c9f1fda3292004c00f001232c4653813119660ea4655400f801232c4007840b195e0cfc6568085196605ee1da8ece810b0024658800f081e32d40d18ca9034232640cb8c9d033a432440785371eca3f2a007c009196205ec0c88c9d001e32a40cf819b034632648648cb5217a32cc24a810303261d52007c0091962203c28c80850322327415e8ca1009205ec136808f0ede003c64c81a1196a14cc0d98f658126027c198833305323292007c2bd194201240048cb1101e02140bd826d0e7a3db410a800f0e4502160048cb1101e0cfc65682bd1942028402e8059010a32bc64d83570332066c0ce8c99195232d47f8849507220ed465941938fe2217a0c8c0091962203c15e8ca102f6064c0c881951eca3262407c0b1225914662ce833f195a0024658910f193a203c1db83b5196e32ac65985370a320cfc65690f9001232c415e8ca1009205ec04f8caf19a20d4c21e87eb0fd21f9c3e587dd103648141e38267193e181482e8ca2901f0cfc65680a1072d146602e8fe4867f0cfc64c8519023a203a48bc39d2021203e0048cb1067e32640c98c9d034232d42998cb30aa20e8c2498b248a330024658840d067e)) (q (ReplayFast.packedGroup 6 0x9ac104910f193a00240c8839b076a32ac65985370886284c3f784270e4a3eec6528225288d064602990bf170d03260608eb0801f0324658800f195a106c00f8cb719560e841a883830fae3cfc0c88ca104de030400f8cb7042645d41118ca3194a09cc14a41918326248c0078cad0836007c65b80c9196232ac1d0835107061f64060804b221e327487d8ca304d651143a18393032232920c9c00f003e32dc3228209001617340c9803f03ba00ac2b886b10b91064e322801f001e1734656841b196e32ac1d0835107061f4c025910f193a327c7f18ca507260894452944504ca1cf20c8c2750529032688280c91246003c656801f196e0e94407841b009608248878c9d184a1fac3f887d307060e1c1aa8493195e32d481e842903221d0a064c00f195a191400f85cd003e0c32007c01f196e064c2108427196232bc0648ca5001e0e347f68cab07fe434c9bf943907562c42007c193003e32dc2108cb10192329410a910f193a10b465a853317be15441da800f217e328210aca1d084e32bc2108cb1003e32dc1c68fed28720ffc869937f13dd03260c98427195e01748878c9d085a32d40c18421196214cc407840904ca032445190d30e4d032614380970146007c65b8223044a328464f80c9071a1cfa0c9c01f196e064c10a8ca5044608946508f71193d08560c9801f196e08240c8910f193a002405f8fc1286e3eec65182771942016c0ed8ca90092003c0c083b3196208544078f6d1ee5064e00f8cb7041200241748ca10326329405f8fba83270ba4650910f193a0cbc65a91c91952060419981931962104465888a511463cda197c01f196e08240c8910f193a512c20e86ef10ba192c3ed879285d3007c65b82090322443c64e82e9196a060c1a58ca9065e32941c9838910b90cbe1748cb5069632a4377910f193a060c20e801f196e08240c88009017e3f046518f5522fe1df440787b919621934306832e8697107400f8cb70412443c64e8009202e329413b943685d3007c65b82090322443c64e82e9011606040be8ca910ca326a174c01f196e08240c8910f193a0d2c65283930712217465482e9082232c40c9c3b303250e26024801f196e082400587970f263db48248211231232bc0ea8c9f06ae00fc015434b803e32dc1048009017e3f04a1b8ca304ee32a47aa87750fba0d2c198829286970d2c64d84df195e105c8c783ca867f098420683a50b4648e43f587d31eda402200fc01f074e32e41c48cad076e0cfc8c04389871232949dd8d5d1932007c658910f193a203c882828f881a05fc1d18499051e003448243a7871232949dd801f1962203c8878c9d1aba32640bf804708220e9c65690bd1966309424c91f2851f0e8c14743a7876e0e9c65383b119420edc4188389194a007c6588d5d1932443c64e89e728a10ec61db85b9217e0e5a1c4d10f193a510c1d88cb90712329a1d8c01f1962443c64e80091aea0b146568fa7195d0e268878c9d28860e24655801f1962443c64e83b7195a3d947d38cb51e7a32ba1c4ccab1aba32640988cb30712126424a8cad074f064c65a4389803e32c465983a9221e327429b8411101e357464c817f164a15440c98cad1f4e0d4459a8caf0852064200fc01f0ef6329200fc01f077a03049f3401fa7760e4c2ea801f19720ef46ae8c99221e32741d38cb5083a05fc656849b080232ac69a8f4b19410b162158eb4857f443c64e853723cd0a3e0bf8499166909ee206839d1ec5051e8878c9d081a10c465a937b0a6648e206fccad1942037c64f91cf19720a3c65b93e311fd037e130804b101e102404b8513197210ac2188caf196a01741aa937b01be3edc39e85a30fa632dc1c08493206232ca06fc183225903266528393085e109c65c8caf043a07740f28c9f194608943ca40898ad2166200fc0c1196e329c00f8ca501123b0c09883bd003a32cc08d8cab23023264656839f0932278a044c425001202243318ca081130a0c2d9916a803f1dec65b4013818e1de2005c3b1195a187c64d800b0832104c84b8cb48017007c650800b196a0ec465680890726004c652827904e632e465185a522ea46e406440899aba32642de800b196a187c64d82c51aba17b464c401f801632d400f827b19460a0c65c805b011209d465283931aba326402382811952062c3a187e10193187c64d83b1195a137c42a8cae803f0afc0058cb50026357464c80890192443c64e817f003e32e40a38722803f187c64d80df076232b40138019003e0094605821d21da16bc186ccb71fc60a3c65242c580ba425a15fc00b196a007c0048cb1084604e606080a48027007c00480a7101e02942118cb08017002c65080130502357464c818d076232b424d861f1936037c06e80890192302c09c810900b601746518caf05de47a431182c50d2104e601281388027002c650802500260e4c652827502731d4c2ce821c802732a400983b1195a03246ae8c991fa21d3c0058ca1031a126c30f8c9b01ba011c04481092802328c13d814719720b3435786ef1221004e1d88cad0192357464c8fd10eaa1f643a7800b1942063424d80470112004c08494012899004e30f8c9b01be302c1c98ca504ea0afc2ce87528017004c65283b1195a04e465c85a5061a357464c818d09360224064875300160422186c3b1195a357464c80c904e6) (ReplayFast.packedGroup 6 0x31ee2828ef8984b159c0aa4c0d89e64e22605c50528392e362128210970f14049494b379f0244da59ac5f524d52c962f8914895db4fb422c854e95c74ac44289265109d284e5fe8647180505ae212845c81bb0a9406e816a8ee7087c3b94a058ac2191c2d449e783060604437496595da03a44b249e580d613dc74d825a93bf193c3c3862c93730bfc27f814321852666315862504fe1992482cd8b243123fe11c81ee90cb0bfc0a1931490bb0b341678281001521563538ea2868b0d14383430f8c7e0c3a426c317068a4d7a044c63d0111212e0fe88129063103421f47cd80660db43e6806e9027212c36a88230f4e204a416c63903fe207c3cf881398f6161a407c55b0cd244cc31347ef858a1a2c9e147ed9b9241da2f6c04b0bd91f6e25791d28faf129c18647b9860a1bd2394cd1f1b2e33646a68de30e5237923c9c3ab0f251ede1dc84548f3705fc0d842bf8ad20b14320808920d6077c02182be8a431ab429086590e05175e2eb869d1ed50d163888347068a4aac38245ab8d4a43d42d540df882e037a3beccbd1abd1dee3bd877d13dd1e5e033824719c11e5616f83908f270fac2c08b108efb43dc3bd836513c91dee4ef90f68ef313f420347538e2e459a3a8c2d522111d0e20c853109260e04a1084ba8e4f1ab43834515882a14c428a4725882a0f12337c0a121d1198e0ba804102e505de022804302ed1936423866f0b09192e02080788bb30b7c1ca40c9819217642f185dd17dd17662ec8bf68c3f147c68745ef8c7e46ba2abc1fd0aae0ad22f6ccc108363d622e4c0330152053c3a881368b8741d42cb45bd903e1e7c8b185868b73134435586c48b130434152926c8ae31b6c2034557a24e162228bc5010ab1144e0e785568887199c8a9440180ca10a486e43cb8db21b9c1a243a7889a3b121d2c2fd068d0e4e343868f05990e267f08626870f1c5c180908685cf10b417442b3853e18c40ff82e7045e23d40a882b2870709541aec78d055d0d2e34286871dc50d2631e9020865f12ac186c46306d613cc23e42e9834614a2162c3d520450afe03b809501763b9c11e42b7933213d42788b8c851b18fc073427b8db61b641fe8405042b02ec03b42138d1a1a141654211850a43820c9c3010691064636d8dba828f02c481340df86a64342064cb371fee2d0a046c65d0cca10ac3154085879e18fc821401f895e12d4571400f87363b3a006c5431d75002e0f3821c801306442ce800b0012084c6524009801606442ce80c9195a003c65c801f196e0824004800d196210940528cab050609fc1d08ca1194642f41118cb31f8e4f52006c00b032216740648cad001e32e400f8cb70412002420683a501be0a0c052842b028e32bc3f583552861002e0c8859d019232b40078cb9003e32dc104800b181602fc0608ca5196210341d28085194200341128c9f194e00fc0ee82b7005602341a7835d19560e0c65787d3140900360428ca1003e32dc05f8ca5018232c40648cad074a10348878c9d001a326415f92390fde1c9442e91de801b007c65b80bf194a030465880c9195a0e9420681910b3a003491c87eb0fa609ec655400d8322003c65c80c1196202fc65280a7012e16740648cad003e32dc8878c9d001230342958533196a00341318f3b195100360bf83a5081a012c0c987cf103600341c1419382fe0e9420687930fce20b4146843f0bde18ec92a8401070d02160648cad003e32dc0608cb1074a103405f8ca5014e025c04a81910b3a08248878c9d010a0984108833e83230324656801f196e08248878c9d032632842d18191012a025c05380bf018202146528cb1067e098420683a504230afc8db8fb683230324656801f196e064c65085a3001e32e4104910f193a002406f82111949037e65080c9001e32e400f8cb7041200241118191014a109406f8cb08323007c65b8223019232b42d1800f1972443c64e827f050a328c65481911ea9084e0648cad001e32e400f8cb70412443c64e80090423004c13c82c5053232c40528caf0662203c20683a508620d5465a8383030614cc3ea876f0365064e0078cb9003e32dc104910f193a002414190fb1fc23cc4a228ca30036327c0c980a500a60e6c8878c9d001e32e42128cb1086232d4299880f0812016c0648cad0096110c7d187ed04be1dbc65281b3066248aa0c9c05b019232b4025801f196e029c05f80c1194a32c412f8245044a10347b340c98326003c65c80c9085e01441cb41938326328c0078cb91aea329400f8cb70b8a3284111859d01920304658910f193a357464c8051042226e464f4211807e3e720c9c00f197235d4652801f196e1714650822304c216740648393221e32746ae8c9902fe145c8bf40c9801e32e46ba8ca5085e007c65b8209221e327400480a504ba0a0c13f82851942328c654822303b603242ce821103233db43cb885c8193443c64e800f19720a14654818104fe328c02d8d75194a007c65b82831942088c024825d07260324658885d0f26206c2058caf06ae2472007c01f196e0824005800f0b3a16842cf8ca1195a43ec65180c91962203c2088193193e00fc0ee8f31005602541a78357032232ac657839b148d064e00f8cb7001e167c65685a1194216740c9809524f608720c9c01f196e003c2ce859f195a03246588411101e168465090fb1946))) (q (q (ReplayFast.packedGroup 6 0x35640388e6704ca015c065818d092a0422055c21919a616fc2e38f7107624dfc0558129197a3b2406ec58b18e502ae034889319a60ec47b88ff5058602ac06e8e1d19fa34c46ac8daf049a411206ececf0e5102ae16181330b8a16fc9bf858b2156232c77084cb1d9e1b640c882e707fe18947758d0500e202ac06e8dc71a3a36546a587972089037606e865e815732ec67d818d0155037606e877b0f26089470b40dd9b46054c69540ab99f233fc67a8cbb19be33ec66783ab008e09ac7d1407180e233e40598ce880e302ac0568e1680d3086c4498cd30b7e171c2e28f7107624dfc06e8cb91d9e0e4475783ff012e0284204842d00a61c2c01e80712156232c76486d90dba0644252811d099618944b882cd1dd629dc5698b8311d2341469f8cf1036a339c52a877d10ce33743fc92df0e4621a432f8d6f00d20022434cd1b1b8d06d66798ccd0cbe258c6248d9480e33dc41c8809700a600f4016842d08123abc4498ecf07fe32e41d885c50b8e16fc669937f0b1601c408e82cd054a1e1c4344071836a341c71f8ddd1c3a33f472e80b3049a01c266bccfd02a636ba65ec03d1a7602440294cb99ee20ec49bf8cd3025e3b242c581150b8e0b3415285c50b7e224c7678eaf0f0e0ffc434c62d1b610376449937f037a45249d7834307961ddc2c58115017a048409781d109220b340298ead054a037400b80a5084e10b465c8cbd1a862c5c79b804719ae21a473e4d238dae1b8c1a64cf187fe36c2669c2b90262046c096812705aa0b647b883b126fe3e142c588931d9e0e44757842d036a1ca42a88cd28b1733c42c58b390bd2285a678cb4320162892673c9bd27322972038c3eb00e1334e683927e836b389c0da4441848a334a038c07108813376673826b04ca366c66e8e05208a04a46914ce799e2097c7068ce71b3a04a48228d2499e338946788da1025241146944ccb80ae0174665502789562ea27c3ca9305162c22736c28b152134e620583e3087a01c67c380709a0b016c02b805d19c521a66828e831cda34e473d80ad04e221a27f2c50109213d5e235848e9ad30d44025841b1ead359e23c8742891b3be42464d65a0ea34221b8c479006e0dc26b1c0b11fc9351638792c89a131a44661c46f08da00aa65ecd631ace330c6a28d091fd235a23beccbd0efa32fc1f58d6490d300bc434502189562baa80fc4ab096a280a80bc9ab0c6625e2296caff0a5a2c1a804c5f706913d8e2b48f6313312e36387921b0aa62e342a74ff7a43216627f8c4ef26112b6636486cd15b13f9e7458be9179a129c5d34d7197ae2eec2888bf89a8f2b6c4b681ab1665350624d8cc09a7f34fc0c2817f031635c269fcd3f02fa061c6a34d3f9a8234fa7aac4f501d2475241cc83917c53a067aa897909e22d8273fc42b25cd39ce0319232887f0e6c21f4e0b892a45ea176c19b05da23a26dac093014211726d9c5750aee3be26d8ce5519fa382c71f8ddd242e4fda6a4c183031a3522683cd071b6214bc6d94d3b807a503a683c5311b6506d669d8e811ce636d46838e7f0a6e0fac0da4b1183fe3b424b5cb1109ee25aa7f1ce6b275237f27e5c0c708b929e637286d914f1284e5098c089f87378c7e193869f8f18e431b8a549f8b1abc28e921a9f831e542e94fbf9e421a2c0aa4fbb89924fba7dbc4c921413ece3748fa98dce101a7afc22505693d3e13180311e9e3d7a7d3c64f20853e0634e85df0d6d3dce2f991be9edb376470c821f1bf13d9e1128f909ecb4b5419b4f638ca6410a7accf590ed90a061c9828119553d663a7917a90d30f8c20588689eab13bc27b89969e9702a4038485d8d1a2172689c29f03fa344a5f2cba909da2faa5f0cbe117ca4bb45f64f458dd21b9c2cc808906bd3d06950924a966f2cdc83b4f3f956a03a44ae426d92b603a4559426984da09a46f54f3d9d362bb279dc7af09c51bfe18286fe92e726845ca897317ed3cde34486830d1e47b2788d42909d13c1e34f8b2a9df303c407c802a996705f465949df8ade277a5c6c0c5171928163508a049dab0c3c0734c9b8952326a19fc223067d0a3e058828e9d771a8c9714eb587a250aa758c63524a53a6e27c92b68033009400c41238af2048a6f2c4f520d9378e20991a88bb319fc2ec4c0b818e05aa5c3c717170d245e38b8c0a8a27114c28945b985b216e22a0c40d122d0fe62a083f89b93031c80f4dbb80be3efa6cbc56f280535d62158fb29abf124c9cf4b2d829a4e120dec2d50379008e0118b2c94b31acc52c45218e1e14826aec4fb20e5331e02b8cc698030bfc6004d4d855241ea689c6311a2534d634f92dc9a3f1a748fc401980323b52687c635233923d631c88f4965b005c5964a598d362962228c50308a13366153931c99a313d44bf4cc1a3b247c265cc6250c5610bc9184cb7a2fa479485740b7816e47d265ac0451e2132ce0549432996309d486f4caf84fe188482e4cad87423302655c68724411766342868d0bb1288e07d80f3144532a62818641089a0ff2653c4ef06d612d48484ca58a223c1a651c4cb272d1c6e9b986608acb15742b2871a908b0bf442243458e220d12650c2130b31117e22f91d2993f17d48a54c9d9d76108c0498528993713b492e475186021d4264cd0fb05e507be10c81ee8b0b207c2ad8584870f1c5c282830121660e1a5bccb790d69) (ReplayFast.packedGroup 6 0x284466892b513f915f63eb85e5142224fc505857d0fad334e16a8cd28afb12bc34f86b910a21fcc2f2857d13cb4d4c4fe457d895e13b4108cedd0afa16049bb41cf839e08423edc63b13c91f5e359858b0fae1f6c5dd91cb13421acc5ca84ab09ea25ca261c4cd0e1e112422584c299ff13e467f43a586220e92805c4f524893d7e7ba90b71f211f5e35993dd04121f6c7af8d450d661f5c2c54f5f97761f6c359858b1f82285c5fc8aff0fb6071489a8b950956474c428885b0f3e1f0c7b38acd194e465c18180e31ebe0cd27b3cf670fd93f0616a84cd070d25fe28e915724360cb422547d78e1e141426687d70892112a3edc7db17ad205610c925a8fb7285c4bf8bbb102a1f6c5668851053e1e7c9a78a82902b0a9417f8143102a4c2c5fc83030de53ea61818ca69e270c747894fa7860a3a424bfcbd70d66162c95a897e9e4f1b247934fa38d921b2c5fa4acb8d962b2a7ccc31b01493df628884af1f1d25fea1289a112fe2e5279ecb951efa3cf45eb4f7da84a13d44c94f3d8d6612d44b94b2f8dca122258dc94309ee290a189c3132501089e10682269237246c58d4b23965e2c8a79bc5030ab1064e38b81cb03252c46115880e95c71c5c89c4387839644841c389168ca7194432980a493a72c448214241a1e2090247bc31705fa1abc8898c4b26c242d2224c52311ed0ace2ae869d15c50a16142844910aa11244e982b312da13c459987a98a3a444a197c31d18960b540098342856711244e9896d16862ce41978b290daa1e9c3c888610f521abc62582d50f262a8452582b3167e193c7be8b3c9e271abc16a83449a0f4fd438248b38d5a1e4a224c9d3050a3c4c224896d09e2341c599444988923c4c45985d516522ce44f4832f10953c4e5a18b390b16351e8fe8a4a89875054052444995b60a1459c8f37065e130c4e984a516523c4c6a3844916653cde59c828516523c4c2628b4316562ccc278832f22553c4e4e9896c9dc7193c4a683912819393e81d83469c6f393c71b83e307c233d271bce3707d633da727ccf91c9e0f9c71c4d4586563512702c3d51c0939f682882ce93a70a1423389d305092ee63278ea4961b1a2c3478fc0922b45b40e480a5017641023ebc5051229160e34f8f7e88934ee49c58eb880fb02e403e4285963e0a142248583167225b4599832f01d22ca443387f91b862caa224d0ab1dc50a16771870d0d260a1459484491daa2c3459c8f130fae2c5230cc84b13d1112614282ff1dc62ee459c86190d261c3473e84488c330c9438486190fc9112628e8f0f26e61122771cb2b1dc62ce479e832f1e6d3cf62768b329e6f3b8c58b8b430d3e2ca482c4f138c6e2c52771c2851d431c3c28e92ae9d37147484149158e1e245273ec30f024536869d88826846b14749e0823509cd347e074933896233b3c2e94969a0e233ca142c285163d160e27a84ed12d10a161428aa116722ccc525863909da2ca45884285850a1a9c2c184fd099e33fa576d03309cd160e1428b2916722c7c58a8da109e6160c3ebcb33108e1fd43eb8b2a8b071c342678aec850b2d0c59c8b1f0b06444c58f8b39050a160e28e8b2b0d3e162c59984ed25062ca4830832f8c72292a142cf070b162c7c5508b39065e0a1459984ed25062ca4830862f0c622cfc1ea90831f4e11842c18b3c850b347c34c870f15b6238c59486af19e6486c1818285065a0c9c8ab81a520de03242908cdd22da2cfc4b686311d412bb627c851d15d90cbe1978b1e95db33fc57686871d3529a687f866b20b10cbe59c8b29162a2d0c6d084f3108e1fd41978b2a904b13cc1b58a690cd219ac41291fa9c4f0c0428593b29c4b027c04982950379383631f94109c0b18fc7d34d1f89562caa2c1c69d053e3dac2c18d1e9b6317f47704da18c6e2ce26cec62305f101fe03f8043011134ee17f93330f7d339e6e78f9896531b245948b44965f12ac5974ccd886214a2594cce7199a129469d8b2916664e3458f4d4385fe464a666cb29163e350c0db8ccc9b3713f41ea82c527ae139a6a1c6d10ce619c44b680e9223934fe30085949a7713e4387851d19fe1a1c8418f3c8c3b13e428e868b0d0a138c30e8cf29a530bfc8464b2988ce13ec594848e9a4b345c3484b299652346e265930e9a0f1a9c27d84c319fd2ca65948d0588ce13148524b29a22e038c5948db3199a119c34b86af054a1a42594c6d10d961b3c5a08b31165212bc9864cff8a3a342c5c6cb8d19e533ee0e7915699e714748634cf189fa3cb2673c6cb167d3376327916499a70c749014ccf8a3a1c3c2a94ccd8d9a2a8229fcf130a7d0e663588398997b15bc316878725491cae33386710e5532ee7238df90b4a399265cc5111cc1329e17f91c6994710341c04c498e1e4e52534c637194d296e280854e919715bc32792888acb17bc34590828ac7158c2b2486984720be2426d30101b10bc634882f127b11e4e17e831726da21323bec6250c5609fc9ec472984fa3cda35fc6410a0e478a263c5f7098e1afc36c86db21151c2e3558ca28b8f142424845bf8d0a1a1c2638ee28a6b15b40ee859485cf14d453484ab14b506d68fb850b1f51065601e805281570184914406984363c9410d889319a617147b883b126fe01a416180ab017a0484097819500a63b2400b858b014a1024210842d1cd6387467e8d311cc6)) (q (ReplayFast.packedGroup 6 0x28b631a863b16250bb628e82ed2435287e56084ef1545281e36686cb15a125fe0fb89e8852f0a5c53445e9967e18d452545dd89ea13cc4bc42978ce211f2108c4b1096e2dea0eec1dd256a175410881dd0bba159c2f482970d5e3ca49a58f97236917a60ee85e9042124d636686cb14592476345851d1e7633ca257c91d200e1c0a0eec297041212bc0f88a0706060c74195893503ba177450f86af19fe25fc25292f083bb084414b84af140e2e3449a856706560cb4104852103ba0292289cf3f0569077635785d51e5208040ee851d0a264d2a49ace8b171a12bc0f88211041217546c59075126a422c5ae4bfb93fa177c5ce4935895e2e3410081dd041208446c590751e520a5c0f886af0baa365c9a59345267624d25c6c03f095d2d768398592940f12bc01f82970d5e0824794820120a207747ee49f78d5e27da06dc0db059927de16a82ca926b3a2c1c59376895f0a5c10885d5244632642ee93fd16ba0c0c18e8a1f095e0cb4104832b08961abc26682090baa165c2cd83c10ad61b948038b8c895f24d425789f726ee418c3e18335044a27f451086cb25de41a45034b5d9932177410882970baa488c2cb859b0d1a1b6482c8b4b8d5e341c382828305a5287e4ed85df160124d643285df274d21965fd863316d9170e07980fb0b8517a610485d50b2e166c345856b0ada1b9477c848e88cb1414232448d854a2192232c7171ddd117e5d980d887170e2c9c18b8a871713b477b434b8d921b2c60242978422175422f838b052e177488684c11ea62cbc1a5868f1ee2044409382ce8717117c10884650bbe0e2c5ce8bff0d921234317864116da182c5e0448d8d36177c2ee8211041217545e084ab23a64ef442d89a70f863f0428281c516023d9c56782ff028640ac33180e301de41d4246438b84222d74320862f08ca17a41c58b1f16562ca43058b14891b4b5c2ca4465926a12341088a1f08ca1a142b4872d1ee242447ee446584222d2c317864108c92d2e5a58210943f08442ea922327fa28849d284658e5a119249ac2110baa1a3415393cd0b2d1236108838b042212345ae47d7a77a24fa396c9fd0956282a379c9eb09ee24d235cc4f312651236320862f08ca1f5c25b89fc88cb27c451389fd09e6458222fc45f052e177410884650992049c24685358dca4d42232c46508be0a5c2ee82111ee200fc34a85d5099214d41a586e527be4d440888caa88cb0a5c10885d50bba429422fca1f03e20a5c257845f025a11942ef9083173a4ef44d38127232d119614b8a1f03e212bc84593770c5e296435c88510f3e0abc14e8a1f1ee20a5c25782110baa0d242c9908d0d0a0c0c7ee445f852e12bc845872d0bbe2f7c5ff8b9d0d361ae4428884f0fe61ff434d8bc10a221bcc7be845f03021192396c297143e00fc25782110baa0d2429a86410e59416610485d5009e042c2e14a1f842217542cd862f052e12bc8459059042217542cd862f24460a5c257908b14421b2c50f4b2f8b2e166c3458b2ea14b165c2cd868b0dca425e26484888a6b175429a50918606423229ac5350b251cb652c933b1422289c4fe872d141542365138fbd1d2141662ef916117fd287e8b090590d3a287a845d0870bbe2e742768bdea10f284427689fca107177c56787ed17fd3a1674289c2a0f72fec31a8a88a0670254051845a8bbb17744f485df167917762f485dd1439407e80f9032852f0a5c108838b8baa159c2cb83490d6208240278f712322172c1c6838b1f6a41447ee50779ee2165a839c62f26ed0a5e64c85d504222d7431e8297207b025c39f42979e520a5a64cd2d304210a5e2b386b126960e4410d829696bb2d741084b8f8182116a5aec567169717542c94aad9df24aea1c4d0fb071127de4fb8b4b09da13bc2ef89ea93ef27dc81e84f30bbe2d72257cb8f155a12bc4fb4b8f896a12ac5d685df14052e2636e8c9893ef2e242ef89f6955b2df42ef89f4821b0b5418d810d059114d610485d50a6a042c83a4aab955612bc5564ae5971e12bc5c2401f803e2bbc2558ae4949f293c25a8b4c9cdf06ac737448d8baa498c10485930d1615b424645358d1a1a141678535059941c6288853a8a6b14d48a041d3812e02840e945238d5e0cb429187069b8341dc42d87c310a21eac18287ed1b823e42837c0e320552d2e27684ef169541b607491009e1314ec99b8f08a05740ac65350658c6e4ca282dc4f716912b2e3668acaa0970c0497a400b8726002a824d37d0c512cc6099803d2531145e26281d10a2d22de45b8b30a0833bac980503d89da13cc4f6409381264d9a81bc69708ce1a42396c6c909da144443088670e5a433c74787fd0ff206042328eba8f33138c370869088cb22242318edd08ca127424f87991dae32b27eecfdd059540ce4fa84af13ed40c619580a4a04b0c8419180a493cb0b2c16783212049278e28384890a0e27862348ef9092117362e685cb085a4b2a3ebc9e3095627822bec5e90bc6286a2bdc3c31ab9084635987d70b1615f42f28a0b16e2084449f900b239627f2261c5211a8a130a108c5e5038a27942f284ab08c6084481891d30da2038c428857b232e273a5b8c69916e140c635c92a3225e21442c0867923ad15ee3cf829f1eea15ec424502ba0ca465a108d1d310a21fcc1085029a22610c4625457d8d66162c2be87d70bca) (q (ReplayFast.packedGroup 6 0x7dc5bf4217842e2e8a0c3c31d0d5e0d12061c0c30eed00d68988f7520be3fec01a80cd030e230a907ca1109de27c288fc0e7126a4cec53d911f14a948163198c04a40703a48b9d15d22e61ad28fdc67122a53e5e7cb8950a3f303a48e251f59d02454a8f9c5f326fd2dce41e92010d962dca890c8e9224147b68609222a3cf0674052499987aa17bc4cc842507f9478e2ee920688fb11f48e392011751477e5ce8b8106fe2c7a7d3cfa715d547663008596945728ac27b894093831a6c3648f7b1efe21444e092f90c6e26ea4e0c9c10c7627ba660c18d1981470e8e18a2ea3af4c9c53d49bf937e13b44de4e6d9cda28928e9c6cd15692de634f8b78a39f3d746da51c98c9e4d1a818c32d20610c9e2a1832722770cac90d49d38ade274a879c9451292469c4a14e6d9cda2c1a32bc25726321be232ac6570caa0292809d0f32276404a14dc0430535471e5a7863b14c5470e31d8aa6a35f46bc50b431f8e220c7c96451bd96da18dc5f750b788ce247485b51b9a51a2e5a37dc3d509fa4f0c273868b0df617ba8dbc68b0c4946be31b89f0a353270c31d89f0a13b3ee4a1b4d41831a35025c7c3d521390f061e0841f171d02860508148a31f463c54840f99a16294c07c864f14d9467600d8076978b0ba45e24b518c56189432b8ed8930b29945a8806b1309082e752820b0e09463e31d8b749a2325c48a94aed88562bb25b5cd1116d546265e584ab1749431e94290c6a04f409c5e74bb78d3e1a745db5187886226628c0c21507f93e9e5d491331f4e2ad2841caeb09562bd274dcacd0c7228ba55dc22b0fdd2aae55584ab096a2aea6cdcaa709e62ad230ec51d0c3a3a6c6cd9082958313b4560517f958a13b455a4a9d953a13b454c4b6b96d618ec5435099a132400c6ae45658a1a19142b2496192c2454a88ed11d152145f62548984a2f341d42cc4db58dd21b9c20384051b6a45b60608f4ca2c7074c93b5145828613fc89cc46d07b613a289bd13309da20e2899cba924c22e8287ac68f21e944b68968bf68ccb025404b8664a1df1b2487741bf99de06fa5a4cb490c6e18e4526512d8c6e2dd25b4d12d16d22e5a5a4ca5d0c762d22897c63f204608ec3124b6986ca0da45b4512d86ce0da45a8512b8e261b0a894c5b30c4d449e5b084b5169d448692184e49f8f3f1c541863b16cd447631c8bf69837017c0328091013a306a7e5cfb91f95446e7409060818f031c2118458a15301ac854510f942210e44f8510b80e61172884c63f220b141c20250ffa1fe16842d18e4ca1ff37cc2cf8dfea1ef397471f83eb19f92f2600e83949747023431340c381864a4211dc27f04752d06313862900ca345a2e2c5c521b52c7658e8bc9174612a45a0502f818e40ba87ac68d06c143c680190db209943b627c8234a1d317c48a550e188722dd286fc0c508b5437613c8660a1a703ec8da482990521ada67dc94709ee2932679c5610c8e4bb424985a6839307243314aa3954613dc4ac4a6d8a461abc27c8ea10a3a33cc576842b07ba08d4013814894a71abc67940f98a4614846a2832719f60292078d01523c2055407880f920e929265298a6114da469c52450d192a203a4530464d8d6e2144429881f0c99333e27c8cce8ceb19d424150cf86ca2ca2539c50d17e5299e53384ab14e5432699d8f7e977f2e642558bbea18f2e042588b1ea18719047ae83a6a1831acc30050bd89e62dda48dd3bd12f10846108891aa16f1ab41768690a167147494550af8c8246f49fe50a588ce44a49055091851629ba846c6011cc5422e07d80f320e9420e343921aa0e713c48a950698c6a2902833c63314690a5e31d84f306ca0a5a82dc46324e93e5e31989449ea7342c7a944498e1e1122412c4b510491a260588f9685db1a241764c7b8e2e31ea28bc7170a2d34a627f8d288b7f17dc2df4eb589fa3ad200cc0270031148e3878522999715ac968472980b2332a175c2eb0e51416623491b28ee709843b950138d96419a523c40b148d06260c493b487df45141f74797850e1e5a28ac1830a293fc6057941e828f060c0a34f97881a404a00ac05d00293b463668ed08b2b19042ca42ed8d1e0bb49e04c919922454a591cb23096212dc5c24be797ce13b45d24f83973213b45ed4f7d95a6454a60dc45d07fd2d7e365861109562f2a379d2c50de613dc5af4aa58d9a1b2c49a8c1b12b601ac5524f6789da283277bc6ad1ded3d4e28e85210e1e4a2c32d916c9e772e542f289fc9ddf13347774ef78cb6172a777c7171f05114638b81d108a133fe3568cfe9b2f1c4418b87269933038c8da493b927613dc4f74bf589ee26825c6cb8d130613c45c54b8d89da13d44cb4b65972a2d762558bba96a72d543198bc68bbb17745a784f713052bde022849095cf11ac84b4ae595ca12d49754add828a2b74273868f19dd2b760a284e8939b1b3436589cc94fb2abc2798aa293db2bdc2768ae693032d744c0498795ba4b624c0d05b130125f652b84ef14f925864b0898709e625f24b0c4f509ee2d4a4afc96109ea13cc4af49339fe227b4278893296bb13d42798974967f011401549958c6a2fd2189c2fd06251bce96289948d731bcc27a86b8933b267427b8b64923b13e448e4b1389ea03a488d4a698d662c5a48ec6851239290e58a84f712d915ee286857a945b28b452186331491) (ReplayFast.packedGroup 6 0x14140ee81c514b23dfc09f850d17e6154c36c85990d1615ac9598bb2827f296435b884f1d1e15ea085c08901de01f40ee863305ce04fc7d38ad32676454c27981c5099a29e4229810b22a904fe0ee808901de01f417385050b323e9c569933b22a613cc1af810b826a2a9c5d18f4115c103be319808905ce01f422540e185fe0a9409f80ef02163a5c070444b80460bfc1528ca702860c8c19082f90896133453c924c8cd702b469c463380fa077452c86b710ae20ac044933b218e18cc5698fa722a613cc5aa8b7716de2c549288b6c8c67022435982e70a0a050c1af91d88af7366c5d18f1d2356408492740359b362e8c01a84f31df62b8201ac6bb10a21eac3cf803485cf15ec33581dd0c66022417389170de60f5e503915285cf0f5c35782e7286a0a94233903726ba15ac461466b8cd60f5a42cc8bd22a518ce044933a87af0f5c2bdc4a5261e0b9a1ebc08903ba1aec42883d70c664cec2bd463385ce0f5c03e808903ba1aec42c88190c66219448bc6cb23e921963798c99261918ce319920516062d4c80b907117c515ee7408b7287af0b9c8e5891716ee245c173808903ba1aec4288835109e3a3c4328b6f16da4edc2bd83d690cb245c044886516de15843238b531a6a2c5248bc08903ba1aec4288917180a48f44d9491794b2022435981dd0d76215c415891722c213dc4d58a43131e49444d349178c5e4a7245bcbaf116d230e77c91b490bb2b7c8338a3e909b038c8a647778d921b2c5e546e98d9a1b2c559448188c61c82173c08903ba0b9c4b8933b0902199c33986cb0d6e21448e8879f21a24d3c504893f201627ea173c2e70cd7022453644819efe1a7c34e898d23f22df214bc6b309a62c5c0ee807d052e25c435786bb22a6418c42888590d9631443e187f3103229240fb8a0f13b23c2449e429792e2293c5a68a2d0d76480c4288f970fe618d414b897685cf02240ee933b05ce296435b88510bba20f49038b5e85cf022499d81dd0bba0b9a19ed20122a6199c33986cb0c220cf458989ae8887454c333833c85cf110c173433d8d6a21448308b73219e1842173d06124021b2c3089203135d043626d8624818f028c791407d80fa47cc03e810d26a6031a139c68b2116157a086c0c719a601f47e0808903ba039c52c810d15ca2aac1738345203d04360738ad326760e2c83040c780fa47cc03e92b5021a0c7452c80c712e2022418881dd0cd625c424042418d162172086c07d256a031c745807d01120b5408682411ee61b9c1e591031e2509068148c4b0d5e1c4416a93f521ba3282086c07d23e6031c4b8808903ba09040868ad314b20cf2086c2fd287a42d487d810d04e64272120c0c712e202240ee824115a6296435a8851267620f2120c2d5068642d487d81150591031e03e91cb0482022418e80c703ba1774335c509240e409a284cb4d09562d4a120c07d0482230a063c07d2396031a240cad3067b41845a6848101d2405a063c07d011207740638311063a2b4c99d85dd24024184335869d23e62e7c83689a8818f031c03e82418e2e0b540e883470dce3dcc55240c79a2202240ee933b11860c44569877680fb1acc03e80c7162e043e252930e818f01f4063831d1186043c86340c780fa1294120833d018e2b8c53440c798f6031c48b433d81120cf428482411f621ba42b386b1109a2cba374c07d094a142435986e8867b1424120810f8a021c5c03e84a5220640bc7dc8a5b0ab232c419e834105923a4c08792128a13431c03e424184821424571d28709151426044807d048206f468286b30a122b8c2b386b1165f119c27d9121206d2b8e35984a50dd31804597450985aa0a9469f84671631090603e86b30482417c58b42418d6601f458b86b300fa0904252871705aa2b8c0e886e90ab22cc406c8f4484830bf45718b1680fb0904669807c848301f49908240891714248254481a2e62d32120c07d01124cec0ee824101ce0e2c7be4241848201f4817848122b6143438b81dd0ea20c0c437848b174742f45d4407d848201f488186b31e261b9c94e407d80fa0224426933b03ba2b4c8fa8c1117460902608c08900fa2134569933b03ba1dda245c08915a64cec0ee8b7120c101f6120808909160224120807d1746077499d8e81218242d49b28eeb005204347dc852907ba35725d1cb87018e145a552c3470dce16642cd8c110425122e388831d0d5e312c13c93f480fb022499d8241091601f40ee86b30c022a943bbc5dd22a5122e12080890d6642d49b2856d23b1090612083010d660b5494e86d91f9d0906846824117460c7462582d50eee0d0c1e591bf0b660b247498119021e122a5d1d08d03ba02244268ad317464cec8fa4ba38d662e8c94e4241a11a159c16a8241063a0f2c2cc4d11863a230a120d08d0112213499d81dd15a634445d191bb211907be15381ee847f1ac4775823f1d4a09040518b0c909b1ac41528311216a2d1c775884d28254236359908d0db24a72846d08d22370c0416a8fce8b87476434585c30abd423616a8089211a1c4418e86af1896341c650c3cb05063282846d08d1a0a2964359808926760b540ee8d3f15a6446a860cad314b24182846c2d50d66430426981dd211934fe17e831114ee0f2c3428d3ea1832e8c860859aa0bf0c045714ba38dce2b8e16a8ae29187074416a8342868b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3edc4bd46b98c721ae24b8c1fd255125ae57d84ed15d525662bc927f09da2d5c0fe89be929707fc0fe89c2928b18e44e1400b8d561a4c00582c892771b64373834c92732fa42778b74874b0a941888c3d074924ce5958b45167625b2435c6c910d519a6835866922163b9a10ac043042924c67678404923b10e476f472b8d5e1caa48bc9b109ee2dd2485c4cb1e2923fe5f490e1168523ee283918122091ae636481ff0d7111f615386af03ce11f247bc3d5225d230e1e79048917b339450a486f95d213b457c486591261cfc0608406864f148c3578326907f3ab41ff47bf9df246ca395c325244d100e28281c51fb501ce31f84030c4a408c0398e728df7461c31245c98de60bfc2f6868b0b911bce31f850b05fe1bcc92085ec8de7050c37d444f889e3c7a35cc84726464a9a334c63f01460f3c824863f079e109466a446b88d63492292c5250cb24592319c94d219608e401545ed87aa1efa2e4c50b07aa17bca028add199904f628583d5027a139a2c2c02924ad0ee61dc84888acb080c03e42ed907e159443742b380320acc5b3813f8b0a0064159813f16b607742df80e3236a17b209fc01905662fd400c82b303ba14ac2c286330cd21a7c7bf86cd0b7e402c07185c90d5e077415980191d420bb409f45c9a40e17249df90948cd307742df80e301d245345bd463383ba481c4c589a30d3e3dfc3668ea112b116f615585bc8bdb1acc5b289728b93481c2e48b9886cf0dac24142b385660d9c2c2940b12661caa2c2c0191f8d0d9e68282b383ba0acc8fe85c285670acc0ee80191f8e17b48fe85bf01d22932159c2b30b0a18dc1b384ef09ee2194a05893886cf161400c863703ba18cc1b38285256a0ace15985850cd23a844b8466983ba18dc8fe940b0de5161615982a50c6e077433484f70d7247f446190e511ee43940ee88bd03ba26bc4d28f7b0d6221442c2903691ef0a944a786b10ade40da461c1dd23fa13dc27783671296472c58d46b9a84e1ae2395c1dd0e5522f64c88e9e90cb1abc17646ff9df60c1458846698c6e502c0ee85bf01c646d431b81dd0c660dac9038a00856718dca0582b285db24741769036856718dc0ee801923fa184c33486ff0d2e219415988bd09de13dc4a590b71eb522f631b872a90cb07748fe863714561cae64c85be8dff07748fe86370b861bce319836b137919a60ee863723fa19a436686f309ee24c2379d1fd240e3cbc7bf466992824eac518464d84560b82319c64d0cd2199c6b645eda3fa25122e4c0e90b7d170e67d84f309ea25122dfd1c50cce19cc8e845bd8aee23fa2bdc4fb214915ae368872a888718f422141ef8ae607ba263c56f1c1913062348f20894316fc26343a1874217b2246c353148d11f618e89f6889723dc5a3444381463d8a1ebc6a3194908fe0be85c880fb01f4388831d03ba1d4411f435f8d3e282a173c4b7240508fe00c823f1f8e502c171d1fd138508fe03e8019047e0a5c50b80191f8e2d6c5668ed103ee2a0a14bc2fd287a3c4a11fc7a900f908d63278c48827f25645578abd0956480a085c2d5074903be3018c7280fb006403e80ef16d607748fe940b138d03be03e801901de3f1c0ee89ad13863dec42881fd193216f2077c1dd1ef62144364807d003226b407791af046903be7e3940a80fb00645fc81dd00321b2434d8f7b10a21e7c0778a83047e3f1c7bf807d021641f4173407d803201f40ee8f7b10a21e7c14b813e847f2a0c35881dd1ef621443cf869b0d9208fc7e38f7f12764d3c83e829d154640dc85a856f208108fe11f813e81df07747bd88510f3e1a6c364801915060b8c0778fc700fa042c83e8f7f05cf2a3450f40ef80322a0c17181dd1ef621443cf869b0d920b9c7e380ef1efe130449d81f726250b9e00c8a8305c6077434d86c90d6617fc7e38f7f127626744b581f7213237841bf8bba85c707747bd88510f3e006409f823f052f3f1c9038a8d20fa29f211fcf7b10a21e7c34d86c913023dfc5a4863b12ea07dc9384235937626f4279883c827f27bc4fc84f3138101f6262807c821728344f784ef138103be5ad883c80fb0e1c9438127161d00d618091928033006408780ef0ace00640ee86bb10a21e7c358846709f640dc247829d2529006607791f3218e03bc8f980ef011201f4085856703ba1a542cc86e50dce00d435d88510f5606dc11f81ef027e0e2c00c86b10d2a07146a285230a42441c7a98fc5046a02946cd80bb0606463409a82e301ea0a746b2413f80fa03bc08580890ace16640ee8035036e4cec1eb4035827e0d7c1c586bb10a21e7c173814b0a561aec42d87c3109e1ff46cd803500b60a5c59b83051f221bfc4f380af1086099420e8f43008e012c47d84a112150d7e3588695054a039c24681431632071410c9155067b025c7b78b0c827f4cec221813e85cf2ea427989f3155241f452b4297960608bc520413f8d7621443f991fb08f9042e07791f3218e0774077808923e6159c2cc86d9021603e414b410ba676177419e40ef82160b9c9a9813f01de022417381dd0d76214c073933b223e0e2c8a9937703ee273209fc0ef1d15042e359860102160b9c88b85c2821747b4077933b0d6607743008b170d66134c1c58c9081df0b9c0778089038a294c7e29157065640fa077c2e7226a01f4077808915a64cec08584a505ce) (ReplayFast.packedGroup 6 0x2b0455747b9972e13b45ec4751956e13b456346fb8b92039a33acb9509da2f5a151d34f056a0a8c3e186f91f2606047ff84ed2019194e2548f188c331c5c3a845e98472048a2b1c7f90ce9136672e8e891caa19ac67e42958c06037211bd12500dd073683a92d0838f030c0734145838e0292061d0b5046e0a946de831105aa38940a280c3052a0d0c0e683d901490a5685a8237054a36f47dc8e25286d051616a83110529030e18882fd216a08e4152814513e60b541098e931b7a3c4c06186fb09c5135e98d8562828b15bc35890b5046e0a946de8b47028a13641ec84e1014a1a4436b84d689b342d411b831105aa136414ac6d90796135c14a44d9854a36f485a823909b2330c5a381452086013432944d9968e051435882a50ade36f434886df0dae410c32984d7839a042a061cb47054a135426b84d901861ac42b7879881870bf436d83110dca42d411c82a513e60b5408582130185158e50c81f7150914e64ca8a86893f42bc00c430986021a543888980850b068c86641fb8e2644fa0f2c6a926a9044e0fd811316860794550828503e23dd43d3885b1e0e1ada142c1e51542044c1848b45050a2d0c24f8019053e3dd48d287a7094a216c7df86b70d3229a224fc97f149507961848b4503ca06dc4b6430982262d0c4d6830915b6044c5a18f7b10a21e7c24f81f11eea2a840f28a8d12d9127e0898b431ef621443cf849f1542292c83e89e8893f044c5a180190c8207944b6850b0d2a0c2456d8753093e15a4073449f82262d0c1f4c15500310f5e3228a088613044c5a18f7b10b61f0c4f48a4b03ca25b437c8d610606329c55041e583f6044c5a1814b03ca0acc0f88a4316520c241d2c6d51d0e3dfa184c1e514ae2c520fdc11303ba2d0a0f2c113168607740f28b1f09ea07ea0f2c113168607748da80e303c909167818f7683cb07940898b430b7e13c46828b3283cb07942f441fba18e480a0f2c1e51672052c15f41e582262d0c0ee8d46822742ac59981e503f62ce40898b4513d207f4122830716562a8478286f4848b27a40898b4521562ccc0f28adb16561bd443d87c30f71079618182451542044c1838adb054a1aac0fd8b3911c62ca416c90ab244e0b345998b2b01fe0c2436186c50dba175417981e5074a2c7c4f18b150c6e13bc30c43a596662d1459585110d46129c231849f194e20044b688170a750c260898b450a221a8c07f81fb16722ca425284cb163e13b4231849f0ffe4be452543078d561c5416b83a51e2909161818113168a0c1456d871521562ccc3a8890b14ba2caa0fdc2d90d5642ac59981fb06062cac1228adb0e2a1d4478a890b12da0e9458f80e926722a82122d0ab1666044c5a28b2b0a221a8c0fd83030d560b6447088df16520c14183830915420a9491382cd01fe091425284cb163e118c276849f106e1ffc40087f3107a205c76e919f0a724f141f4932a848b1b0c9aa8b8883f709140898b4521562ccc47088df16522cac35186f510e61e7c3f9887515b60c4478a8b2512162a842528b3d13d22c7c14f81fb08c627bc2768edd25be20f442483d707d2158a43ac113168a42ac5998b2b0dea21ec3e189e90f731be45254245a1562ccc35582d902262d143dc8adb048a2a8415282cd01fe2cac43a8d1b163d1ee68558b3302261c543a8890b12662c7a122d0ab1666044c5a28a5b0f3a1eec7c8829f055e2cac3dc88730f563fec1228a4a94b742ac5998113168a3a3c3dc8b2a94031aa4500411394b62a845368adb2156044a536c6a705ae1e4a089cb3314b62a8415283250d4e1c3438582d9163e06dc43682cd12da046408991dc94bb2c7c68f896c94b71c34355828505b2280459e886d094a2cac9a08b1f21562ccc4f4933901d6039452d907d1495296e352846309da238446f8b290f3a1e943d387210ff21b5476e856314af18ec52549bf85ae26fa51ed1990f7126b659c8285168a26b4525477385161dca4d6c1dd13591e3685d8e9c8b2b165400c477383ee3ac43c6907c841f27ec57f41d783ae087c3b98261041d15c636c8570936f075c3b9821f283516862d08223143923464db88d103ee28f2527caff134206ac5eb480fa47629722afca230abd1bce37989728c9b13f431f89988bdb19dc326880e80e70bfc27f863f07aa17b4a028add0d021a2c2a28072888740042218ed8949b3b3c9f883fc94931c5c50fc695143d0e262d890da842f43ec10b8388948f030405a83fe90630e7441845198e961f3c24d84190a3112be531828b15d50b7e16f84ae947f282c516d09115e9195e145865693a7193c4e94a2ba2ee4aca50fc6411d312856355912a941f1b6c87e4a0d9be610646fd4a0983ba210a500c5f10d8127ee50b828b150527de8a08fe10fc927ce87d914105e527be5958b3310ea2d1206dc0db0d21279e80190f9072a0d6427149d9a1f24fc466a49cd83e202224b9c6410ad2022435fc3d516a10ade4b982b68adb1afc2b692d0938f12b431d843910d51afe6658ef90d7d270664d88790f7126fe1808186937b03c400c49af88ce26ba4ddc645135244da4d7c697260e078a4d4c5690bdd26967998f3105061f924d1c5f70b7126768348b02932315bc3c39128931700fc08e8e7c9303142c7d6497ba7ba17ec6e649778526162c3018dcc92eb2fa42768ba692ab2994074895492e7)) (q (ReplayFast.packedGroup 6 0x4446fc8df31a9e1264041806f0e661cbc3a7851922f6095c6fd4083832a033c15e82d1020e0fcc66d8df1076637cc0948df90222353c24c80830152462c6cc87d502ba16d432b42d1819e19ac08342bd8002053c0908d99032a033c1d98df3025237e40888d4f09320ef46fe8107083e116c15e8e8b179a2cd476586c50d0a4b4416882e1175a06ac4c642e18bb6293a168caf30bb62bc215ec9371f36280c76581ab13a9041e08881291bf2353c0678195020e12641d98df2820f353c6fa81950736033c1d98df3270e1f542da812118623662067c0cf1be1040e3e7874b0702004408140cf825237e46fb819507360af46fd81211b32051c0c180b1081e14bc24a81071af2033c7058f8d0eaa052c3f886750879041e1688675087a1fac3a7810685a3052c0b082e119b50af627681471bee04a46fc8537016206541cd87370cea0b446bc84df05790b461ae8df7025237e429b8cb319b602c439b8675032a03fc1cd82d10fd610f42088dff200a0b221aecdf70e6e19d40ca81291bf214dc058839b06ba1dc239bc17f1bee04a46fc814b1fe61db43b5874f0e623f6466d81611e9235e233ac00107be0fac3258cda832b00040ca466b8002107c22d4657a2f635e22f6c499165513b60908d98888b02b4487806e87970fac3e642e187d6491c7ec414f82524c3a003cef11be900060038df900020b840608df7014e02d405e8cdb1b3214dc6f883eb0796053c15ecdf508160af21e5c0b519b603046fb8df107d6001c6fc80bd1b3214dc17080a71fb21cdc1aec7f10889051e0888d4e800f00040608df7014e001c6f980b519b602f46cc8df107d600cc41887e90fba1cc4053806f1bc60d72003c2e1076a044a000c0c11bee37ec0008533000d00066fd80011be602d466d800700ae012c0608df705c2358c27680c11bee103c05f8ded04be37ac0a387e90fba1cc41e58df506aa0f8c1e243cb818237dc04a8621079600c482e8db889db37fc2f68057009603046fb82e104ca358c003400189da37ec0608df7081e000439b87f1028e17b605f8dec800337ec00085ed1bea0d5c04880bf017a37b46cc826504be37fc6f58e7f07be00c475484fd1b7234849fd81df167d17b60608df7081e17b43f487dd018237dc7788df08bdb0b840608df7014e10f41f18cdb017248e46f64001800213b605a8cda828f0b8406092391bed00060008007817a3662000c057018237dc6fd840f05c2025427687c5028e000400380bf1bda17b46fa83e30cd60f1c12682470c0a36e482e8dea8bdb014476744ed85c203046fb80a70fce10f41e5c3eb1be10b860608df705c20e2e6fc83a91be10d760a78df485c303046fb82e11bfa0eac6f842e186ba0e6c1c48dff018237dc208835d0736029c7678df11bea01741f0812f017e02d408e8d991bda336c6a782e104ca011c0bf8f6086bb03046fb8df3073a37c21a2c11d1a9d0b8675481291a410b5e1f38df0829f053c12bc4df1af107e661486ea82e31a4c3868ed4803f007c1c58b8d0df607e412b88bd17ce0f2c0b84257971a0e2c37d917f210e07e416b83cb04ad0b5e843835d23ad07e68438be509da0d142ea82e1071618fc16b91d70da625ac33a8d61060a07e43de87bb103e1eac74785ed0b0d0b861c583d505ae475c4d490010c8a08ac4b5828b1ac20c143de919b0f5619b417044ed87161ffc5c64345971a0e2c37d917f210e195c1e584ed23ae0a2c1a483451ebe2f92276d1d717ce0d761828e0284af0b5c4374171959213b455c401f803e0774a1d8974803f007c1ae869507162e344ba870d1daa45fc3a890870ad20e2c16b91d70da607dc83e87a302e20b141158257051625aa3a8d08710020f2e16b91d70ee625aa1aed1d70da60d741e587b90ea207fc6d090b0879719d43498b8d07161c3476a881723ad0d761c591d7171a0d740ff83cb17fa1a4c386880f053e3dd43d18171106e343c439483799e241ac0338163157623d2407cb8d07161bec42443cb87162e341e587ff8df645fa1e5d1d7053e343c1c58e0510010d761c582d723ae2e344f6887b0df638143ff835d0ee60f2a00fc01f210d195e16b896a803f0e2c1ef82d723ae2e340fb86570df62a747ba87a710b6007c35d465783ee0a2c15186b70cda4d3c3d1878104510a8e14581f70da6214442d87890f3e0a8c12d45df85fe0a940a18ca705f20c0c115865685af0b5c1c5434592b249fc276880e85af0d1416b81dd11be2e348eb86fb0bbe20dc45e91fd16fe3d9c40745df868a0b5c0ee88df171a1bec43a8f7b10a21e7c2ef434591c20d1427593450c822192221c3d508852386612834491bf334c5c6487b97a613b45c84345868a421a43ad4271f05177e8eb86d3281641f43ff4345868a0b5ca138674868b2e3437d917f171a0c245f282d723ae21d45ef85df068921d65c6830917ca26ec16b84ed17f63cac5c04751971a2d8c37d875085af0b5c4ba8b8d0d2a0c0438a898107150b5e16b867487973d9c4fc435d97aa13b45c942d7971a13ac18082d7214e25d216bc9750716475c0ff8b8d0df618fc8bf829f100208bc16b83031ff10b5e1ae828705ae0f2a439cbdd09da2e6a424cab109da2b0a41bc9cb09da27221aec29f23ae07fc1ae8eb08f173ac4891878a902f07fc36990b1104e1e9c7ba917e90032e842768be28fff) (ReplayFast.packedGroup 6 0x11e46fd800f1bea00040558dff200a406466d806107ce3ffc0668d78815700e46908df1006e37ec0d180010156108c8668deb001a06940078df504d602b47ea806100be35e40b78d0d19b621f41f38862815b003c6fa8deb0c1a37c40008ded015a0ef47a88db904621e143f08fcd01bd02b66f5826b001e37d43068df91be237f41d680ad1be60ecc08940ad995a167c97b40ab800e336c0068df91bee02c46fd800f1bea00e4690838b015a37cc6f883e101560f849ba40ad8002017c80c8dff0346003c6fa842d219a37ac2468df0801b37ec056800d01fb001c067400d9bf602b4000800c800f00e46908153000d036605480cf9126336a056c3bb015a37c40078df51bee0f840588df3044220c2056c3b5085a0e4400e800100a5003e0678cdb015a366401c8d2102a6001c007814702b9033e0678df302f6003a067c0ad1b324a1c1f98df707be37c407e8d7900b205f40808107019e0364032800104ba02940d18def04e209a46ff8621233a08f2083c039015a366407e8d7902fa016406780d9250e0fcc6fb83f507be37c4032800102e60bfc080825d014a068c6f7827104d237fc3108ea482030e74206804b104103f626f80cfa50e0fcc6fb8df1073a10340568d9901620f7c6fd8533087a1fac3e980ce81b30f3494340cf80de1502056c12f001d022e7e8849b0eaa1f64808400f8072022c66d8df1000234840078d79019a00ec03b814b015a36646fc8faf0e8a1d5c09b8185048d02b601c8d211bf2003c6bc80cd1f5e1d24083400f801e033a055c7cb0fd61a22007c0ab1bee022c66d8df90a5e02b406c815f1b32060c05881b10ee21fc4007885e81b302b40458cdb1bf200e4690920d1be24fbc23c8982815b022c66d80ab1bee00ec6fc852f081e019401c8d210002052c90683df1be200dc23c83a9015a10f43f587d30e9e1f2c6af93a106da37cc6a7834f084e03641cc905113c902b60558df71bf200e4690852f081e02c46cc81151a9e125466040ab8116336c1f992868117022c6cc80fd1bf6095c0458d99007234840a981070e92053a045c08b06ae3abc0458df1084e37e401c8d211bee001c1f581511af204546a780cf015a103c24a80aa811737c46f98df9011604546a780391a420e7c11f810104a73af46fd408b9bf20e6c0808435077a37c46fe808b048f04546a7408b9be60d4401c8d2108f2012c0d2802f00ae000462c80cb093208fc6fd8197048e462c90f808b21fe47c47f78e730e9a1d541508deb0f9220240ec83710bae12f2123c479005e1f443ea87c9100e0db425d84ef07da14f211fd3a11dae357a080cdf31bf200e46908df7000e02b40a88d79022a353c26f8dfb0a5e103428c8fa081fb00e46908df90152060c0a98531000e06c43b68df10fa6357c07e400f8746003c6f940118872044a003cdf7007234846f88fd90e661d3c00383a91bf204bc08e8d990202353a003cdf71be23f6439787c50072348401780111bf208fc6f983b51d9e001a008cfd90e661d2405684791f5e00441e5423f881a0fac1ce84448157015c01c8d210002032c0c6810923e209743a680ab0e623aa46cc416780723484129874d0e620b5c754414787be0fcc0a38df119b61ccc398805701521d3c11f8d79278e059a11fc0391a42033411f416789be059a0b6c2531a9d059e6f9804b007234840008dfb141a060c037873b23e209746a781991e99057620f8001077611620a7c0391a4205340668df91f5e37c20a3c0391a420f7c1f98ea919b5041e01c8d21019a05f43ad813681fb4f1c6f940d7815e1ce206acd5f20fe3eba041c0cb1fa101be249849b068a37e201cc14701fa03540698d79010604a40138025029e37cc6f88df900de315c0908d9901ae37dc2a886750162041c1db8dfd06b6401c6ff859d279a21c46dc87eb007216043a787cb105e0dd48bd84ab0bd5041e0a78df3010604a40908551085a403a06bc0fd004e053c7578df281ab035c06a8027029e37cc6f881291bf2315c1cd83a9075a041a07ec12900de00f498780fc829f053c000806f02ba4cc466d415d82da04a46fc8df1073e020c0b38df7089a04440ae416d828e05b46fa800100de192c66d8df107ce04a46fc8195873e12647e1416d800201bc3258cdb02ce37dc1bb81291bf2020c29581111a9e12640b68a0d0a8e366412b8f59196505b603781291bf237c41cf80830a56126480887d50b6a201c8bd84bf1af20acc069921882cf04a46fc8df1073e01bc041852b081a19d4056843d0fd604443e9939d1a9d05762f68d4e820f37dc6fe84210b5901be0838df700de336c0b38d9902c235e40be80830a56052c05881b10ed61d649ed8146820f01bc66d816102da020c2828c57020e0fcc1fd854509cd041e0378cdb0082000403d406f9be201bc05484ec80df01bc0948df880df01bc0a340cf89be37ea037c0cf093237cc0418033029614ac083806f0e6a1dbc3cd81c51b31041e1f583e71bee4f1c6fa40cf810612941c380330296041c3ea8735019e3f640378df31bee0f7c210800107661162083c14b010614ac2da876f22f61e6c6bc815d1b31033e1a8839f006614ac9ce8d5f070a0e049c38df71bf61674045841b1bea151c6ff8d99207237246f68247243a37aa041c1950736033c6f88107057a052c16883df07e6336c01981290766))) (q (q (ReplayFast.packedGroup 6 0x5767949348829f0d94595414d8d421a945e841478c76211a09bd0ff1fc5041e81292fc820b1bdc50d81f7150d040e26b8c468203197c93f81ab11a103f626b8ddc81bf13d490140d996162fb40d589b481ab4b4480a827281170c7c04540cf83ba1ada05bc6f3057d02c61528afc815b0c1417640ab88a2044a045c5670c7a472476c8598810f1a7441485a881030c14504406f83ba160a01dc06f0076080c1498081041e2a0c57f8a1703ee25ec4bb86b1010e1aec8d2854d1b96215c14e830322b21e041134087a56a2d92040c06f0076080c4a582e30102021c30181131bba04c46f384b114dd021e3098b831f8e18bc520808710a2216c3cf85d10f864684071808b1f7629ec74d8a6319a240ac4a9408b889a3b92043c6b70d3e29ba040c03b00de47f203cc5030a0a0aca037c1dd00772a441498e6d0406135c4bd897700de0824622911d0a5a289403c84eb0076130c2668c091ebe2b542ef89b1122e13d48508ba680f3289436a8e9d26063b443e187910f4e08ac1818ad51f26096c15a82a502a60bcc17f89b080df135c5fb8a911cda2894416877f045100ee00f9353056d00e69a68be2806f0b6499e40158a3a44ea007c7112449003637386d91c9e24ea002c09504f24c92000c0051bf200046fb800f1bea00e46908df1006e0ea423c8cea800b00140978d98800300146cc812f000a36641238df91be200341d980010e7e36e406780391a42032c023800f1bea0d4c01b80051b32017401d871f0e9a005201dc00f1bea0d4c1f380391a4211e401b803b03ea0dca01dc0391a4200146cc87c70e9600569d08252801b00146cc81151be600146cc8d4f001a12640978df8801b37cc0078df5001a00543a687dd1bc500566a78039020a3482006cd4f001e37d46f983df1be20f9c66d80391a42032c0078df5082600146cc803b241a02dc097814b1af237e40c2839f09323ebc0818744800f151c8274005800a001c07e4005800a001c6fb85330162003c6fa8415007234841cd800d1be637c401b835307c210f43f583b50f964dc46fc400d873637c40078df506aa00140038df70a6602c420a83e1087a1fac00a87d31945001e00683bb000e003c6fa8df106a6001401c8d211af22cb43af87e1015a1c92003c00d1be200140c1800f1bea00e46908c57000e14ac0378cdb007636fc03c854a80df0f9c8064007801a001c0078df500723484002841503060174000845d084237cc02580d90e7a1d3c08e806f02d901e60b18f5c801b37c40028df90072348423c8531010e201403c839b001a12ea03ccdf9010e201401c8d21001e37d40028df1010235e420a84790a620d4c00080790116145425d880d073e1f746f983c508423f32045c50d001e315c2498df308423fd41cb8359218a117a043c00f1bea37c4002841506a600043e787c51016357c1e285151be60f7c00690d8810303340a68faf23ca2cb2003c0050002001c006801527ce37ca00ac06f000900361d983bb1be6124c6fc4007801e37d46f88353000a00e4690800707360ecc1dd8df31ace37e2003c0071a9e00346f6825d1be200e46908015019a35e403081991fae37cc595839f01bd00560038d4f001a37b47f68db9010e02046f880050306003c6fa80391a4200040458deb04d209ac0ec8def1bfe00547f58c0b0ede018402f852b198a06c2045c0071a9e00346f6825d1be2001401c8d2100c6022c6ff82711bde067c7eb8df30156035406fc11d1bf102ae01c8d210296054c7ae8cda8117003c6fa8005082a00e46908013181606642958d79029a0622006c00104c6097c1328def1bd637fc0318fea800f003c6fa8df1000a059c66d889300723484065800f1bea10541cd83b3011637ca002cdfb001a003c6fa8005082637cc2058df7082e37fc0038df9007234841d98df108f2400c7fa83891d9246146fe81dd164101e601c81a50265001e6fc839b1be20eb403c40059be200146ff800d1bf2001c1cd839f075a37cc03cc3891bf9001e0028dff015637bc0068dfb034a00e400080df0202001c13480791ce504060068df9001e37d401c8d21020237dc6f8847907c2051a080c04b1be637e401c8d2107663fd46f8918508f2236206fcdfb001a069401c80b1015202bc6fb8cdb1bda017c0098079834204ca003cdfb000a37fc21880ab1bde06040068df9001e37d402e80391a42000439e881b0f961da40038cdb00be00ec06f814b029a01e46bc83df033a029413c8ded066606cc29585371bee3ab46f993751be1037e0c0800f1bea017440d8769000e336c39e87cb01ae3fcc6f68df7242237f40808df0800f060401c8d2102a6001c06b81af1bda0cc46e440059be200346fc800f1bea00e4690847901be00140258df3026e336c083814707be0f849068df70b8e0ecc46c4147801e37d41a980391a4200dc3ef413787ce3ffa06fc00f1bea01740558def030209c401c8d2101be041c66d80a907ce322439d41078736224a06fc00d1bf202ac6f780391a4211e46fd80df016202a40578df719b637b401d92111b7e37f408087c70f9e32b46f983b31fda0fe46dc859b0922235a080c00f1bea0d4c01c8d2108f200dc1b8836d0b020f7c14d8db881bf003c6fa805d030209c41a980391a4211e401b873d0f960db4056c3df07ce4a1c66d40ab807234840068df91be2) (ReplayFast.packedGroup 6 0x132c7518ec1144e1a1c2ea86b9142e12847908113138e27c20d2c19f02f60c1c4e7803701c6013c508890b03b105ee4e180f7127e013c50884f1006e038c51292b913fa07742df91fd2352285c07881f102f5067e0cf8e85033e1b3c07b89db009e284449f81ab09e200dc07188a7034a36cc4e191a9128a094450b815b02aa49a43b141a5809e284401b80e301ee27f495c8a250d26067c31791a9128a13f450b83490ad217c47fb89990d4e2ed20cfc9db009e284407b893f006e038c27890530356056c0cf8a210d9609444e1419f81ee24fc01b80e3009e28444ed81ab09e2414c0ad89c301ee019c49f806b20d627c207bc0f7034e06dc4e740f781ee289c0d691af142e1b24027920f13e200dc0718f0110ce19e43fc819f034906b651386c9009e069c4e780f7241e00dc07191a901ce211c77a89cd0569069e02780f7241e00dc07186cd053e46a478040f7809e284401b80e3034e03dc4fe81ad139d07664fe81ada672282a0d3c04f0df5069607b89fc81d7478401d4037a36a013c00f8037144a27f407589db1422334449f901f03ba1aec42d87c3205628940ee86bb10a2273c8888a2503ba1aec428879f139e3dd40f8803b01123a120bec6b11322274a075c037144a013c50889fd19a224fc80f801f0602077435d88510f3e1eac54689cf22223dd40f881c300fa142c4e1817304964a5a072c4d11e2900de07280371346285a01bc037144e1b2402780e5003e25144a588130baa16e201bc03701cb27f40278a11141603944ed80eb127e03a46e187fb0f4e0c1c96089ce81d703944ed871513fa282c23181130d26013c00f8a1101d6289c36486a3037e326c4f888791c4e3b5475d8a21139e219c14f86070cf503ae07289db114e26fa072c9fd1416118c0278a11022612cc00f81d9127e05f40d281a7035a465c4e786cd03ea03944f891a9181903960f88a0b009e28444fe81131382289c38686a706624ce407580e50d9a007c0ec893f13860a4c4a581f3142e19049e48a1d13b20dfc1108867049e0b64709422193860a7c4fe804f142212cc00f88a511461fe44018edd0ca60d8c28780890b323d1c5108e850ab608b480941f5939e27f40278113003e3dd476887a50ff2469c4f886691d0905f60278a1113fa007c0898a0b03b224fc25986930442289c38681f5044e0c0c94f817d0a1a273c8cf91951ee9089e0278a110a7e1e84887829f02e2273a0fac9fd0226013c508801f1416076449f8221144e12cc45381f103ea1ef43e087f31032469c924919f152a27c450b850d086a190482b814122f108860278a11141628f40df89cf0df627c20fac04f14220cdc18183390d26007c4fe870d253e05f428689cf233e1b3440c8867049e270a0ecc1ab01d207646e187fb0f861d9c3d38339066e49cc7a782b483b312cc2788e6f06ca3c320e7c0851dc502c603980b081af060406b41bf86ca24720cfc4f306cd02b634280ac83370aa43c140c58186267a003c0c5000d05362b9881482671a740a6407380e6172207fd0150ad90216328808481eb1a8467940ad8cfe0902027c04f127e13e48558a251416402c4fe8467098a1222027c0ad0336133400a8a27226a14148558a250d360664027885101c607748e880511e36273c17f829d01ea1fcc4fe88a714161cb44448e6309e63b0c4f88ca714f206fc19083f6809f066c0e290ab144a077405684cd226a27f40998a0b0e5a013c07f84631cc62de47618a72815b42ac5128113226a27f425b8015144e07740cc8851103e1fcc50591a713e202b4510908903ea285a0cdc1d9039e066c89a86b30076067c0fac64103ba270c4fe819b13b60664427822103ea3a3c34d8f1b1b821bfc23987208443066c4ed89c301621cb46e089ce815b066c4ed80ad03eb01cc4e741cfa26a27f44f891a9039e076616c8a24839f13cc0ee9207033f0054513419b833e066c89a89fc833f42ac512819f0226066c4fe84c5141612c40e782b301e2180c2c581d185aa398a0e7c19f0226282c25881d10e2e07c40e78a270fda042c4e741cf833627f428b84c50a0207444538449065d067e0cd89fd170e145c21184c50a02067c49f88a708a2114c4f882b309ee07c457b8ae70052077c1898ed1139d066e0cd90ab1449066e238872d0fae11c43968b711416067c0cd87170602077435a88510c1627c450f8a17105a270a0d9c3650225067e0cf8945142d067e27c862f0e2e1a548b386eb1d0a46a42b48b8f02a9066e36487a9144d06660ee8f7a8313007c1738b8a81170c74970400f8c9e1ab4007808a817718fc77280bb20d505f617f8d431a76050c69483f105ed05ee15a87a710b60d7c35b416da61e4cbc8da41678ad20b147cf906a827b3e1c51341399a5e1af469b40f998120c145834015827203e400a4139802a42cc32d85211a163d4c09e868f0c3e04e209ec0151a163d4c67f832702ce00547a9813d2166196c28e870f19ba1c9c29086ad1a1643b4515819b0dc624520b3c0150a3a3d4c859865b1a161c3c39384f909ce066c2908138827b00540948cfe802b294c0b6915702f6333c28e84cd002a027c9e88661027a059a00ac6af02da455c685817b002a04e20bdc51d09f2107c212896882db3f14529851d0e1e4abc2918d0b09f2071457681ce82cf1874330413f87be04fa0afc5f30691)) (q (ReplayFast.packedGroup 6 0x39c34986ab05b20a9417f805500b2017402b84ff263e050c19183211b06332417c83d9208e08e431186631a11058602c805b117e4214454415782ae016402d8161125a235446782e50d4624320b0c157123224b4288890c82af1a9c386815726e605840b1929f209a46b40b4832d02c905a6310820a82cb015405280b5198d058e0b0815700b2016c0b182d91af9058e38686a70d26082c31087e509b64f4a0b0c1570e1a1a9c34981610416188482687e509ba4f4a0b0c2690e1a1a4c0b1816502c205c20abc70d0d2609cc0b4816302ca1bac0ab933f003d05a611d870d0d4e1a4c02c805d00b635fc10593d304fa05a4824815708ce007a0b4c05d00b2016c6bf823b1dda077c6bb81ed03d61e1c6bd870d0d4e082c13986930e023a9c5dc8d9102d2339c6b98d81043e360c1468d8f0a622282146c9230e1a1a9c349805900ba0b7c35e8d8d0b46364a11dc2730e1a1a9c349805900ba016c3f2828d1afe36243c3820b04763a9c4488d7b03be05a46738d771ae6360410f833311350a3694f82730e1a1a4c0b1816509ba1bac0ab8877003d09ce38686a70d26017402b805b19c61ca41058273253e1f9426e8ea711221df2139c70d0d4e015c02e805b19c6082c39486931dda4f4c0f584dd1a06501c67b82df057634041498cbf093633b4516889e84d3015c02d82d919bd06fe1ce811282e31bac8da801f02ad05660fb889c81eb03d4494814f899e3c5207ac05900ae03d449486930e2a3c540ac814f09a2132c48188dd003e2e2c0ab92bd006a13f444788eb1bca3bfc8d3414f82b23c5438a8693029e05c495e803509fa09a444c888309a2222c0df888082e305c40ac426989fe13ec443414f85fa3c5438a84f102ae4af49ff84fd029e240447284d111e2236c4e388ae829f13c478a84a500b2015c0748de50ec61fd42428dc309a2053c473417182ae13c427788ed051a09a20acc8cf246e0a7c3d68ef511764d3c45240f5923224a40ac8171112a13c407a426b8b663f8207ac8950d4e016402b8ea314da03d491b829f0f5a1ec477a87651bca4d3c44e40f58d4e3a8c02c8057118a03a46f28eff01e909a6320863f07dd05c634987110602464c0ab8855003d05660ac815709de13c443f826910761ecc91b88ad02e222aa134c6e70dca22b418493b3116a424c45c41598d261c4401a889510aa13c402c805704d60564134876284d703a447e42698fea3bd478a84a5056219e423f88ae81eb1a9c78a82db09a21e4c46088c501ea2322133c57904bf1acc01d42578146230a129c1dd23f909462268f36849f0c647cc424b9ee20002123d305040d09067098e2d06663692118cc210dd5065e0cb8ecc842302547d241f383ee07f454141a983fa07dc52841738b2217f20adc1fd0461043e254811281eb12a495f407987ba3c42037c10f00f212ac5d080f503e601e4255815b02e618c403740f583e601e4255815b01ea05cc5c9824700dd01e60d480f503e605cc0ee8241178e091c125821112123dfc1d28bb703e201e4261424b9da625c42df847913e9090607a817303ba2f1c1209207048f18c45b24241977e2e143188ed308f216fa0d4c1f3002a1dda0adc0150c2103d612381f302e607748638b710482092c2268451195219049a28ec521060f0c03386b710a2215c42787610f3e1fcc41a882b1d1e03d45c0898f178e2f3c5e080e91bca15843238615140a169c976815b22d2099c0d490ea81eb07742558ba9174203d45ce424b84820d2c123817303ba0acc28481f10749091e12390c7048207cc34a81dd0c5e1194284844d275a45c428684ab26b24734058924e848f431c120817303ba091c0b981dd240e4622123c6cb1efe0e9452c81f123e5090600a81f39d164ad412080e302e612940ee88b70b7e18c40f980f703e20ad43d3885b0d6e1a7c59584b9176109062529094846307dc53541f3822612e4120417382e608c4123801504960774359913517021a7c35b884f1d1e07cc58e8ba5089a11449d68ae90a1a46ac8e68fa9156507ce123824b03ba1b4c00a8173226a08c45c0869f0d6e214441a824f164611349d6850d03e6299c8fe8bbe849f091c12581dd02e644d41188b810d3e1adc4278e8f10ae20ac25880f502262e749a2825082e708c4123824b09d611d425b84ab16561134127864119524d14a1f8f1f079a43e40e28403275a1b7428f84df014a05cc12e8111024e354c71c8da3051e38d2127cb5d095607745e3847708ea457a118c24f046209465b294270349093e123824b046200540ee801903e2093c128825309561a7c7b48efc84a72e142798b5884a30bfc0a182a51db5093e00c81f1048e092c0e2823103ba3dec428879f056a3dd407191971b3508c6118824a83e732a49a283c303e644cc8a8424b8496129498790c684971294987824b0956091c00a8ba90496093c2ee84ab174209445b29345173909460ee86470ac21a7c0cc831510ae124c96d424f8da6502c396424b894a4c3c4c784f51701091e087801e84832eac089423d9eee2b12118c4eb266908b62d88ffd209908ae1458a7a844f087c6e842219eea2b120fac4ad10d507ce0ee9133062a2e7a0ecc66d019d06b607481a783fa0ad42ab85630f4903de7df8018809f18dc277884a806f05ec0cf8a0b138603dc49f804f142213c401b80e310aa) (q (ReplayFast.packedGroup 6 0x1b9c1a486b1160a29dc06682c32322172c1c68fb4819b47cc35882a5059e08649e640a9a3e6159c2f980a91ee2496a054c5f3015218f48ed40a9876a17cc76480a9268a4ab472a83b31cba38fc1f08b74815302a42b385f320ee496a054c5f301520ed473140a9869201ba053c6b1054a0b2c18181dd0ace031414980a70be638742e583d70279029e2b386b1014e16548c8815d0b95029e24f81130d62031414982a505960c0c9668567014e3a5409e8e131c220e741cf8f51023a3882053c2a50d2a40f43ca40879ee2180c24f8a910d620314736829302f607dc7b88dc6810710c479c40798bf603942fe407394021b649e440378c72204a018d0ab003d005e67087970492371a003c0ed1841000e4498cfd000e029c06080bf017a397470e8037009a00c409480171b5e398c29b8cfd1d9e395420583e300061fa476340038fba1cc41e280031e9500c6003804d006e02f46d780bf0182224c67e8d31006201cc8228d5880e7397408e8e630a6e3b3c71f83a909b100de7258007018200da036c3a3022500c670e8cfd002f09348a18f9d1bb9001e013889319fa014c39f803d1bba38fc69880071cce005c725841901061ccc3b680311cc604740978d591a9236bc66b80cb093602a403681af02123874198825d052100c61a88479073e08fc3a18d59022a36ba00bc0071cce014c01e873f112600c400b8e3f1a62398c67e8073022a35649d0874d0fba3b3c72a83e706a61c92039ce3f1a62398c23c8cfd1b5e060c298900d07be43dc09f84210d8e46d44c24031800e399c029803d1a6238fc00e801b112633f40978cd707223abc0398e5d1fd2361a00bc053003a00c41c8400780a600740038ffd1c95001e4498053003a00f400b80071c7e01e472e802d1cc604bc9b1816f0a16070437384df080900b61cf8112802f34c471f8cfd19ae054409781151b0e398c6ac84df1caa0f9c7fe81951c95001e029801d010e001c1c88e4a800f014c01e8d311c7e00b400b801b112633f41a880791cba001c6d780a9019a361c26f8e5508260f9c11b83c4819b224c67e80530036005c71f803d1a6201e472e80071b5e021c39f80cd01a6398c08e93631ab20f7c75f40d3894a11e41cf86c71ffe04fc4b74007825e001c73189e312cd021e21684231c9600de03c8e5c8063014c01e8d311c7e224c67e80311b0e05bc09781151cc6356423c8185196d00c60a580a300a600f46988e3f0e7e377400b801b112633f40398e4b00f2397401b841f1cce39541f380830e663aa40188daf1c3a070c14840838fa61d3c6af8e63023a020c6ac4079837e38fa039c409014638fc67e8427085e10b42108e551cd6399c72e90f706a63f6439787b50f8a0f1c302921704860bbc16e818f1c6501760aa85fa80b749e411e40599e52362c03c4057a2320ad202ac6ab22dd00de21191e6804f00dc07a802710a2055c067869d1246058402a87bd00ba0cd4181823500b2077435d84a50cda015c02d838303e207dc07b88a1096a227202ec15702c6015202cc05501ea009c42880cf0d3e07748fe890680ab03d40138851019e1a7c458403781ea009c428819900aa033a013c027006e01640ac88ae80b305840f88089006e1f8c139825900b222d201bc037004e22ec02cc1ff123d00de3c4816101ea15a41f481f1006d009e013879f01ea076415740558d3e244201bc15700ae016c45d9081006d009e3d59237119e01cc3cf8041004e03d403982b305fe058402a91b50286451407d80f326d621a4015402780e61e7c013804183e2326415a402780e6058401383d502c2442402091b4804f01543cf80730476141c0b0863f0d2e0164014802708d213044a683d30aea0d8423588fb07fa17041d789d880b30154039850702c203ac02c82391eae016402a816104723be202cc67700aa07bc02c8165198e034c043802a80b3058402a805900ba016c6bf902301a6345a0b2c16100aa0f3c043802b01e6034c03b8f35012a05920f7c6770a0e01547ab808781ea07740b08055004a16f42bb81ef0c6608344918645010d03ae0ab80f500e61e7c19886b30562038c075423b8d1e0a7415880e3236501ce11d827304d207c4146807303e21e240ab80f50d66015c02d8255051605ea146c78902ae015c02d88af04aa0a2c44e42738f12055c02b891f04e622bc8a7889c84e7247c3c4805700b623d4039c8ad00b21eac3b0816100ae48dc6f288ab00e621fa134c08902c108ee42d87c301ea0f7c11d827304d2006448f426980b21eac3cf87890ec2055c02b81f104d248dc6f282b5115641bc43f427387be1e2407a88f9003207c4457826980ae016c466423b8fc6096407a81dd23fa22ba0f5c2a50e120bec36e84dd0e4d05c62b386950d5e028c32d821b1dee4a242f9879482c305c442887890475055e07a81eb03ba055c35d88d502c2030c037415781ea07740f588d502ae502435b869d1245058607a81eb0332058446941eb83d6235212cc05d00ae18dc84741eb83d621443c480c30477249445d80f50d66015c02d863504b207b60fb817a83d7233c42887ab246d05c607a815783ba01bc35d40f581ea235445d815702d307dc0d2415782ae058e14581a482af055c494805900ae016c12a878f0eca41546f281630e1623f20abc1571129058e389891882af24a407a90ab02ae) (ReplayFast.packedGroup 6 0x2dc00a801f011207c40538157057e471a0abc0cf10a21e7c04481f1006a02dc15a80e9002a007c35980a702ae254a0d7c6010b2506660198166832b20f436780a6831f1b3433986cb04da0ac20b3c015016e3cf4129816682e30aac43440b7836e05c405b8973031d02de0cc80cf10a21e7c00a819503e2088425a801f016e07c49bb41958332005400c81af1f8e1b340ca41af80322b1455381dd104a2b320ccc0151716474c06788510f3e2ad47ba81f100322d3c8328b9482ab12dc0aa4195819e214400f883c82e3005400f80cf10a2039c0b88195170620f20cac93504a62b2a0b8c01501ce281c00a80e7003e033c428883d22e206140ca81711516033c427907b0ac2034c5374195819e21443cf801501ce061483e81a4820f033c428879f03ba00640f88106831f00d412f416f948a037c4a789490ca6250a0b3ca6314de402c4a9416590a2033a0acc131000504668a485b31895005e6708017088233a207ec20301f9035e03c8ee0807300e425a91708177121c987406383ba268406f8b94806b334c14b80350aca3ad48898527002a0774625806301761a5c233847d0f7d02ee00a81dd00c6007c06b80bb0ca9035e0378b83031e454a031c06100c6445c44b87ef003e2e0c42c4035852e00d406b8015019e21443cf81dd003207c400f810782b202de7ba91c2806b035c00a86b3006a134c3889345016e0b54357831d1896341c14182c9023240a486e8342806b1c440b385d502de01bc01a85f3063a1aec428879f05aa1abc6258d070506084c16583e9053a07c4157403582de059c3888695020e00d40b2831722ce1abc38384d51089010e021895b0c6a2502021c29f00864d3c31a893c808701bc0218949128e416c4a741658d660594300418f8d9a1b2c374826d0ad5061e31a89aa82df05bc04441818d6600cc300416f802a035c3888695020e00d40b381f11d1617540b786bb10a21e7c34a8f75089625720b7c1670baa005406b81f1016e3a2c00f80df238e05620b3c01501ae1acc7f381dd03a1041e00a80d7003e18bc320863d0032077403785911921028695683c080b313ec2338f291b160164050857a81af26f498384670d2a1abc0f140d38d4a1202054c1311315029e0ee8158811f02cc20780d2806f07fc01b40879e0219e488040778302098c06b876f011d010e4a880df14c100ce06788510f3e05bc0c38171015200cc00c81f1056a038c02182ff028626e427f81768087033c428879f003207c4157867310a607742ee814712f2037c5a740338d6205bc34a8567054a1a4432080a70c82159c2cc803302de4de404386410d2a159c35882a50d2244540b384fd016201dc6848043126210141e684e1020e3bac65785d2820f1ac408392fd05720cf20b8c16f0ace1ac4152903702e101de358801b0432077c19e8077080e101420f84e1020d05c60b8816f030e07740588a6301be254a0b8c0330d6205bc0628187019e216c3e188510fe61e7c0ee801903e205c415a80e3031e4ddc8e380df205643ca0c7d02b0b8505c651a8a371472469c51940a7864a05c40f5859902ce4172043c6b3010e029a062c2d50189061e25285670066033c428879f030e0fa40f882b50226038c25884b91fca2ec20c3c033218d05be0b786410ace033c428879f030e49f47ba4187945e061c35981ec830f05940b780a9030e2ad406788510f3e007c0ae83011491061e019816f0d6642bc0b381dd02b20616517863515a105be06788510f3e05bc00c81f11eea2a9a0b7c0cf10a21e7c00c81f11eea02a401987f3156a2afc8d3811282cb02a406788510f3e059400c81f102c50596320856724fa02a406788510f3e058e7ba85128153159c35880cf10a21e7c05440338ace1ac406788510f3e00cc054c3e903e20abc14e9036806702a42b383e903e200cc2f99345019e21443cf8163054a0b540b283491db6050c157867312be033c428885d10790596373913c82c7033c428879f03e20b547ba8a2915322a5c54d82af0c7619cc30540a982be058c03783310ace0fa42f993450152033c428879f03e20ad40ee933b0526056400f84cd1cf6388c738847b07ca12bc4f54163819e21443cf856707d207c415a80e30a6a44f2067c0cf03ba1aec0b1816500de1a7434f869917822eec5d8815f09722caa0b2c0cf0d3e094c537416383ba3dec52f80ce82c3051c5bb415d89e63dd44e782af0cda033c7ba8a9f1eea0a8c5174159874a199c3398f6a82af3a2c31d8157033e18d40ee932d0d7621443cf82af0cda056407484af171649645754159807602dc4d54157a38e449c48d415589722e2a013c0271fdd05460138f42827f009c6b44109804e0e8207dc0271fe103de0138f4681eb009c8f740f3804e1c8a075c0270e39023e013808e81a7009c3a04007800e31b2066c4310e020ba2054d2ad21aa10ac79483dc8067159c2bc86b10b3a0e6c9a285f3015208240ee91f30b260d2436c86e71402033490a80d3030e03ac0009191255a39b41498e111c0238548ba83530eea1f241d992871c6e33a4019836e81d7159c2f985930dce02a410480d3030e47cc1a486d9140207749a282191e5239b414982011c22010c67480eb1c2a14941ee40eb87ce2dd2069d1f31ee217cc2b3834923e61a5435891910b960e347da8e9327bd03362b385f30b26))))) (q (q (q (ReplayFast.packedGroup 6 0x153c6468c8709362ec4621812d18d9001ea118013026201dc00480510d2a1a4c34b8007014a02f41db8c5318fe11e44ff40bd80ee014407180130d2a1a4c08d84d71855029602886950d26135c627400780a2004c00286930baa029405e8c65189e001c11282b9025a0b540bd89dc817b029403b80510026046c07680e3185602f463c8499185d029603b800900a20ecc0528153190603ea0a9c6930d2e11e45d340fb800a1b5c00480510d261a5c62d8c6304463e6c201922e817b1a54349869708f216045cb40a58d2a1a4c0528c4e80ef004c03b807c814b31f42c08bf6800f3174647867f0cfa1a4c64085cf000d01f609880fa80ef00240098077077a04b409380cd0332307203bc0510026001437086950dc61b5c34986df024e307460f81f9044a28642c08c228013508c4498013024e04c403b811300a21b8437186930d2e05e403e8009014a30dc6078c4f02a645f407640a580a21a5434984d68013001460e8c1f049a002203ec1130d261a5c5328955184e12a45384077825a004a028c013025a406c03b80bd01c6055c06788510f3e004c16a8051023604c4322850d03ba0c542188697008619f434186e30dae40641698f7105060294677819d27f20acc4b2825102f601f44eb8efc82f7001463b8c65066631020abc0bd00ee143434b80430c8a1a54089815502ae3e3c2be4157817a044c0aa8013000a1a54349813118ca323c2ff8893284616742d98c19189e26dc62e4155896203b205ec0130dc21a5437186d70d261b7c05e81130262049c61384b702aa180c0fc41558d2a1a5c2f18b94817b077405e8013024e309c03b850d0d2e010c32286e10dc61b5c36f81f9062a0ef42ac8ae4817b04c40094077802602f403b813102f503ee0938c2680ef01dc37086e301c605e4449801302620e6c03b814b017a1a5c0218645000a1a540aa8157031231946208c8d190e02cc0c1840f18862e2c0d887690ee21fc421e836b12262f6c07d8e9082ab0ef41d9819680ef02f40098155024e01dc1de83bb0766063c0cbc1dd192a323c642849301d9063e37086950dc61b5c34986970dbe309c0fc81e30bca3e6a03bc0130262004c05e869700861914002815702f606246328c41191a321c059840f18862e2c074888d133601dc74841898d2e11e461f8b8a82f7049c34b80430d2a1a4c613901f03c650b4572415798fa30fc34b8e8c82ab02f434b801302260554077813118fa1a5c0aa8695190e310c1d58b8b06d2055a05ec0130dc21b5c09885528027004c05e811102d60ed4639800518be1a5433f867d0d264f740d285cf044a3dc4623416b822231cc0028c5f0d261a5c6368f9b0332088c1258c468223319c1df8c6d076e31a41de8c6b000a317c37086e30dae1a4c34b86df033e30e46918537171611e41188111185a3e6c147849905122bba05ec013017a31cc077816b071231a20b5cc6b02260e7463340ef818205aa05ec0130d26044c34b8c67075a134c6364013802631ac05e811301de0eac63340ef817a1a5434980ee817b004c37086d7017a31cc1df819f0ab102f60028c5f002631ac29586950d2602f41da8c6918ce0cfc0008f71188e16040ee8bf6817b001462f801304121b8436b86930ab2153c05e819705060004111817a80271a5433f867d0d26045c1de83b318e6063c08b83bd18e6319c1dd8c6d000a317c7b88c47044a004a08bc6950d260a5206ec6930d2a0372081c3a90225033637086d71fb501f625580ec80d307cc0d240138b021a543498697124d001e2d18bfc800b01f400286950d26180c00280690026171488180068027001433f867d002603349a5801d1d6d004e0349103000a1a5434990db0bfe001e64280071f62004a034c00502261a5434980690bfe032405f805318fe00741ca8c85073e323c0988c7280d30334002867f0cfa172c91f80bf00a6007403440cd800a313203ec0050d2a1a4c2c540078226322c1ce8c7e800b440c14982d5000e001408b86e30dae0d1c08582c3203a0334071831b1872076437086df0206033c03e885108a2111c3cf8c6b047a14cc0c483fd18e210a46dd410382060a4a066c0450409001e0038293000a1a5403c40078526045c00286e10cfe19f434186e30dae07b41a383b7077a0efc2e98eef019a0b3c6368c6918e20444249800683db0b5414941eb8d261a5c7f341e3930e46e20ecc293022e1b8c36b82771fbd070663b82b918d9045e0e08f8904ee09d433e8683022d07061a08005033f04541db83bf024230b46348c6d0932001a0ccc6950d261a5c7cd892f03fa261c5de4005817e00120c7c5cf27b90016002818f020500160c7819f0009063e05f81dd033231cc0cf8131031d067e33f86df1b9e0a62081c2d50205066616a8c7283131b7c3bc4005a4563e2c34a867f0cfa1b5c34980a504ee09e4002870527ba06220c7c06f03ba323a081c6950d26080c08141898d2619745098c9682cf2fc43238bf881ab180406a40b78ac2034a053c1fd262e212a021c0a703ba010c0b380cf10b61f0c00a803515d6010c5c581ab067212bc0cf4043802a02dc05380cf10a21e7c0ee8199003e06240c780431079062635780a703320c9415281890e0a341c5a5828302361caa0c4c0a7054a0c9435786dd0e123bac7ee416780de037a053c0a702cd055e0c48992814f) (ReplayFast.packedGroup 6 0x164031800901aa00d400993590c821acc05890af02a62b4c0f880cf10a21e7c41e815d1df9002602c80630d6601d400492b5236a405401980451b1618040e64075806a004c9ac81a500ea033c428879f107a052e33986cb269e2a3a03ac1650da24d644d993eb17510166009803500c600640f88b7700ea016409e811f819e21443c490a910b61f0c3cf8f75056a038c58489b320562b5a03ac03500c6004c5bb80cf10a21e7c00c81f1151e48f47ba895702ee28c202cc0cf10a21e7c031801903e2004c01a81a51eea4d3c339806f00b205dc56b4059802600d49ad8063003207744b0930700b23e7485a401380ea018c3598013056642bc009807500c6430c159401380c6004c0c092b500ea018c009814b0301004e03a80630a5600d40ee81511e5201bc019865d072a042c482811f2266037c009933b23c505468e5814b8d361b240ee90c30bba4322057ca8b20fa2b4203ac0750296004a03ac1dd00c600640f88b7f1ef6214c364810b02ee2a9c6cd8147145d004e0318641021602bc65483a7089a019422884cd21862fcc05880750a1a136c26f817b033605b483a8012815f018c35990af00c6190427c852b021607747bd884f0ffa215c3c08035034a1acc0f8806f0066279c300865d015e241408f913303820544377816f12c60a2c114415192c607747bd885b0f861be44a9411f862a3a0c7358e791a7a106408f8d411ad502be01a8063006619740f8852b021607740bb8153038a0a4c0b68315108638a473c8db70306106413180af009605420b6c063006607747bd88510f3e1a6c3648035226605745bf81851efd042e08581258332018a085c063003207c40cf4063831206c44d08063036200d40ee81a50312080c085812502f205b4543417989e21b4c905850d0566141c23384e907a20f0c0ee817902db07dc0b64179a22e119c0c48a8114ea4bec0bc8a7e824b00d40ee8125019e214c0c48fa30a72211a092cb83240d042e0d882030566018c0e8801d0982416475a83d104f60494085825e83a3018c23381d900de077435981e300c22ab426280ed0bfe074401d41e3806a06247d18bd700de07745c1907283b34ad4031c1b100de062403141c185aa000a0d8c1a504be07040ee8f7b10a21e7c0c4857f036241f454141c1806a06245fc41b183122b320cfc1dd02d900d601a86b3007606763578043033a26bc00c419d8332010a0bbc4ff028605da06ac6b3256a035202ec05d0b29066695a86b30066065e30080fe82ef0bfc0bb8faa831f157c066418d993217420c5c1291e410556180850b02a906261298267019e21443cf881f03ba252c8e08a8b01863dd451740ab895202aa0bdc1dd062905e60768aac82d716bc2db80cc82af03a453140db8112198206ac03301a9001600280da82ab00147964153800a119209fc0050ef904c600282f0825b001465a4121800a0c3a08dc0050f29045e0028752822300147ca4109800a4f4a07dc0051a9903c6002832881db001466c40eb800a079a06ec0050dd503360028690817b2a4c5378a7b0a224eda052d1711079028635586c0811f126c722407d9c06069203bc1f705161e34755405186d2044a009c1f107d1002607882b2800f1abc3c9400580a204b43708005094a1b5c09380070ab207ac00240078026002400280070dc21a5437186d70d261b7c1de83b3247e4f746428c35164e07e2028c009000e1a543498077077a0ecc91f805080ef1b5c36f8009000a129437086950dc61a4c34b816b18ce0334201819f024231cc118922f08f23cea009c009000a129437086d700260ef408d81150ab20442009c0070012001425286950cfe19f4349811b022a31cc0b593dd0eba0332004c6950d2631342c58117024e044c00286e10d2a1b8c36b86930d2e1b7c63f81f9073e05546428b69112624c2002c6950d260014301800500120efc08d8c6c800b0024002811d18ca323c0098009023a323c00386950cfe19f43498f712881002634a8693001201dc03e858b191d01f662680778736001c0048c93000a31941328c330d2a19fc33e869300ee0edc1de8c8118fa321c05985fb0b3a174c09f818b038101de0048693191e1a549ee8007000a3194647867f0cfa172c7b88013989e08940d2400980260024003923f0d2a1a4c0988051a7ba31ca01ec0c10a8640b2009c3bf18990026004867d0d060ed480181310252004c1d882ce80270024003867d0b9a3dc444980508013004c00380050dae00243708131025a049c03e8c9318ca30cc6468c410aa6032c132841d1d5a03d424d89208027001c00980090d2a1a4c01e83bb0766023c647403d81ba004e00480c1077a3d4437086950dc6224c029803d00a204c4096807d189e30640098c4080a31b7c37186e10d2a1b5c6368c47046230540978c39002705e43a340098d2a1a4c00480770026014400386950d260ed4642808fa47e4f7203bc009000e001436b867d0dc219fc341868119263194619854f191a321c6408265083a011c0c6808f016620443cc90f91d9e16741cd83b70c9203ac30283df014100260038377001248fc03b8c9318663234647849b0b3e2f0203bc0090262001c0028c75185a31c46358c7318ce317c132818d01660422028c6e10dae1a4c34b84d3025e1552004c6950d260024009c3bf0c05002636b86e11866)) (q (ReplayFast.packedGroup 6 0x13cc03b4015802a007a02ec1230236017431783d5182e15a4315827f09fa166477284051db2008c10a40638242018a035c0e70a5601ac3668123017a054414f9147108e21840f887f501e2019c0678fe7061a3b7400481b3011247cc05780b7029903c6073852b00d6054409186cd053e326478040e7802a02a2035c085017a0a5c0358015013101ae073829300b2069405881f70fb601ac9618c4481cf0a5c08a40998132039a070cd8b18490376034858b0c063772061c059017a13dc091809b23aa1f6c006811481371b2400a80a480d701ac1498115018501fe09180bd00b2054404d803b034a0a4c08a863d03ee3b440428023016201fc03580c398261f6a04dc151024601640d281f70186066204cc0990c7a008a04cc03b038e00ec04d807b0186026204dc15300750266321802280f71b6431f8062808b3ca4022407780ee0692011c143036e13fc03d80910132026c04e802302a623ca03dc2ff09fe03740a0811100f605c489c80e10d1e11bc17a82f9005609f40e440e185fe13fc89c817109ca152433180e1005502d6345868d1b3a13a203dc2ff00f61a2c346868501e101ee0a0811105fe13fc06e807b1e1e13a42a4868f02ea0bd417c80b5050901ee0a0811102a60bfc27f80dd036e0514272813b0a9205d4331819d05f2066c9b5809507a201ea0cec2ff03c23bcc1e890cd26dd05160a0811105fe1a3c23682f91db64c541ee85e90b320022088c2ff09fe06dc28d84e51e1e1a3c1e183d9084e10ac17a80af00ba4c541818111029a438c052414185fe13fc06e81b701ce05140a083d91e1e13a421891b6828b0bfc9d182f905ee1a34a0c414189fe039c89c82ff02e205143318c0126d600ac17c814101260a120a2c719037205120cdc2ff05f20bdc0d190b883333b440424087810e19c48f540e3a7ba0534004800d023615740dd80588173277c465400d909a00340a78146801b038c58786190602072c2828717001a0cec88d400d869a037405c800c832f07f40044183830606920cac3d509fa44bc27484e3004a4f3a0c9c4fd07aa139a089c37b022506361be811283130de408941878876044a0c2c4370225060e2f081128303179c089417b875a044a0bcc37f022505de256811282df17d411641618c7e095a077c47102c1011e1de80ee804f011c013416d8dda3ef2002c2a9000905860648153003d03260b7816d0192058488b846701da13144f140c982de05b40b28161002a05b495a8113029a13ac0bb89e7020e1974064837f019d05de0b69117236a36cc32640c98bf2032473c416f817a13dc058416d80ce13d40584165a56a065a0b0c0b109e202a2086d27f11a23ae432f40818d160432037c06f045e02020aec1f5022500260048bf681fb002407e40f9801203e20a8c0091271036600480d8829b00245fe414b80124c6a0a3c009245d049600488fe824700248c7411f801244b208dc0092239045e0048ad8822b0024736410b80122f82083c0091425037e0048c0681ab002449540cf80122f32066c009160d02f60048b74816300244d840af8012300a054c00917d102960048c08810b002456a40818012274203ac00914e101be00489c480cf00245d340638012048c9a18bf680bb00249ab405980122a42022c6412411010e177929a80733dc4054403582ce2fba009c2a5019900260218009011200d40228443008a002404481f1002607740838035008a366c5bf8ba2802700e48698043006a004c004856907d23e749a38665007200242b483e926a61cfa022c009008a02240bb8038808b0024061825e807300e4021c0cf10a21e7c00481a503121acc01d8a83018641f45664039801215a4009819d0c9a00e40d281f7019e21443cf82b5033a0abc339885303ba010c2ee8161240e051c8e380e912f1010e01c81a503ee067a01cc0090ad2004c0d286b3008602245448953007207c47c0815724bd010e02182b303e2004c0d28a8912a629ec7c08cd110a206345314043856607c400485690c7a004c0d286b31512254c7c088510f3e0ad40718157221a06ba01cd2b50c024b42019ca8905162c0200cc503022d004e00982a7054a00242b788f700660062009c0330026006635985650075004e0098019089a3b9c00440198066004c95a80430312033c4278e8f001215bc2f7864517f235c48d8401380120214358811b0ade00cc359803b0c06030c0a688f68013042c03180330012006400990b521f60c4403182d504260b2401c9381022a0d0a01cc6b300ba0aca004c00900de00e2004c0cf10a2002400f803515a6029201cc1a5019e214400c81dd01be1e7c4ae907d12a5006600980350012018c0d28033151a2b4c067884f1d1e21443cf801f015e20f431a80bd20f5004e00481a5002600644ce8045007245c49de8059030a039c0c3895280b3033c42d87c303ba35840408efb0c122a2a022c019024a4cea00cc1dd002600249038019236a007a00cc06303ba004c9038045003207c406788510f3e48b2022c009024a007a009c009019e21443cf803500c606949ac813d0026052c41e8199003d004e9ac80cf10a200640f88195003207c44be811f16ed002603180590c8201141d380670a064a3c004844f089a3ba40098035034a033c428878900ea0a1c09e819322b610a41274075a6b22a4c0fb825a808b) (ReplayFast.packedGroup 6 0x257499c898280af00dc02b800901ca01640a7800d00d63c54252830700de03a40428087132e269c0b186a308c605e428893e10f3901be0048059029e2e2c072801f001a01ac0428f3f02c6477c768879d22e2471c3fe8569010e0024006806b1e2a129403e8511093a11840ca405780b207dc0ab806b12a500de006807900dd0036004806b00b2327c874914b0baa0694006814f003e2e2c4cb8bd700a206b200ac1bf1a590036004800d229617548748c9f006e0164295801f034a00545dd8051034d0056004933900ae0c1c00a403780120164295801f001a452c2ea90e9000e2ea45ca86b914c50036004914b0baa43a402c800d003e01ac04386c901162e5401b8a6281171b2402c800d003e03a44d0803712a5021e003806b00b22ea407489b2810b01644c780e91701018e0048f15025e00240a7800908aa01ac38a80c108ba028c8e78fcb0699001e0048f150252002404290e90406018c00380871dc23c5425280a50272022c6eb40a58012021418f80631dc242ac78a87150f6e3f2c09788931b6a0d32042c00900c6001c04380591dc20694878808501d2055c8ef81f71c8a3d446e9408580123c54094800900c63b84042800721563c5469787b71f9619040978a0f2795022e02c80e925fe055a042c0d70011001e0048435010a016400880a50116298c00390f123be02a432081a503ee374c27e8864815300246d880078012016421a8085002202940458007156a1b345318ee10baa42ac00f90e9006e2e52045c009010e3b842ea80592156007c0038f15094a03a48ae80a90cee19e414e829f08fe312c04587f70c8a083408c882b0b522b3a054c009010e03a4042806b1e2a129458982b100a21e943fc8dc309fa2eec3208f5d080d02960438059169e03a40038aa7010a4ce45aa409b9e2a12940948138813318bc0be8b82810f002477085d500b2001c035808712ba260c14f80630132268487490f1134e06940bc895303ee4d3c6e9879d02e6163c0698e350ac206cc4d586bf12f102660048059130642ac00f8f15094a014476e87f7104616344a9408780d6263a042c00900d602148558996810b00248558059000e2b145c5801f1e2a129407492c100ff1e943fc847f08c62ec203ec6a10d462f02035c1c300d501de2888bde80eb1dec71c406fa2920022035c0090e2a0c041a3834d04ee3c92034c8931ef1018e072800880b3242c0044045802229ea020ce411cbe06fc726403b801249bc500402382ee28fa00ac1a503fa2b32007d0ab001300ec011800900b202c40b480c2801300ec00a846709f6002484b8124801300ec0918023019201ac0078009029a01040af8074808300ec03580df0012053409180230192005400786d50f4e01dc02091f2801300ec0918023019201ac00480150b3a04cc02280af01be041c2b088611d1e20cc30783c31aba143408586f101b214f2022c07f00770054233818b2369008e9908014801f00ec004c0150046018c0358507001e011400488b3108a365c26e8489025646d2022c6ad01c230948da8045202a02ec09640098046018c356800f0e22005410580af256a080c034858b0c063714037800f015e005400492b50b16344c042400f80c601ac00a92b50046073c007860280c70054682806280f7006420040778246032403ac0a5019e0574054406380461ac406281a500c601d43208151022e18bc36a87a7010a41f402c407580c61b9400a802300ea03b412392b505aa037203ac4670029018e00a806308ce01da033c4c913c1018e031806709d6047c03a819880ef018c03b8125212e005203bc0150046018c16a807708ce03b427d8067048e01d46eb407788ce13ec358845521ae19bc1dc848f1aba482c032841f214640d424490e714460d0c1d7818f0582496a03ac1970349019e011913d253a0054011913d0ace1ac44498fed0e7e3dc424582d5037a024c07d81492415018e01180150a0e4ad403188651849018e00a92b50c06162c16a80fc80bb05e4722402380464ad400a402380ba008c0a686010306018c911865d020e37a403385d90b2d019e0a681830c02069473c817903ee01d2031c14d030618040118f29072a018c03b8067001a34cc0938e4a80ef05340c1860108aa049473a806782f2033a031c0ff00290176011801502ca01aa011c0e3029a4f742fd80090aba01a4101811b18aa161c953882701921e9c04c8f750109006604f8f0a802b035400a806305fa006478980a4803301dc0318023003202a400f806700ba1b2443387f9019e051c6e1406380ba021400c801f00f9006603b8063002a019c3208019010a03bc067800d1eee1e943fc8463015611fa031c077002a019c0048063016201ec04280190c7e052c0578d1908a2014203dc0630192033c0048463001a3ddc3d287f908a20144241406380121c5c006830100c6072c0aa805902960214057822f0f160ab41224077834a019c05e84f300ba01ac05286c90daa1e9c00a805903ee41f415a8085028e00340e3401580ba005403380b100ee02bc365805902d23d5203bc03b002a051c0588067019201744e68f55010e026c7f3401580ee02940358023002a0212011c07b0045005603b80a5002a017403eced102d2016203bc0cd0dda019c02e8077010a03e4042807d00b101de364805900460bfc152807b017a))) (q (q (ReplayFast.packedGroup 6 0xb4036804f00f201fc0d28033005a01b4011804901061914067859f0b4a000487d80870126006403d8f311baa0214071894b02cd021e733806f040603d44a58dda8107033c6d68da7003210a403bc2e900ee14a2024c1a5001214dc024407f9c2a386c214809321ae01ec08782e90a52008c6cf8e1f1c1e0684138828f1aa101e60278009092601fc70a80790046107c86f8d9f0a622ec203fc04f006e002203cc52f1761013e016804f00460ef406c406d80e602ba027ce13016600b400480cf009e14dc2978da51c92024c79c808300f610247268e4301ba01b421f8b6d0fd21f741e4864716ed01b672183e11c69013e0d28e13009308ac02a402d801200b422a802300da040c4498e351d9e38dc5aa817716c100b64498009019e013c024806d005a3274011404f9d9e20fa016c02d1c7a00dc70840499836002471a810302f6008c0018ec30036278c0858101170100de24980fe8013002402e80ef1c32080c6ec894b01e9002606780091cc2024c00c810f00fe39940d280371c0e013c02480871ca202143068c04809f033c0048e610126006403f810f1cca034c0d280371c0e008c6378079010e394406288390c1a044c0478e6300ce013c36c86db07fa2dba027c011009e01bc01a40379c3243ec00080371eda168401f81df1cc601bc10340c5982e021487d8f6d007e460a043c0cf012610a403d8bc4810b18a431686d90d0a019a03cc0cf001239840878e6501a606940118c6f00ea015408986471cc601e47738087018a01bc027808481a7033c0498019285e16ec7e980778342002a004c0cf00122f0403b8bfe806f1cfc7b640098226398c01b81a5019e197402b866501a63db439f80090405015e06790fb04d60a0c04781e9011a1b6403340378a1a033c73281151c8e32ec01b8e2f0c8e450416181e9011e355c033849b0db2085c5e340378226398c0678037019e015a01bc06f006d04560898e6321f2023c03386d90db6045471d8e51019e108401183fd07c22d845aa851116ed04561db83968227175408241119c5638441998da2821f006484d410d836600445c5410b821e05dc5c54107932e00444bc4105811e01aa010c0250042006c68b82390c4d04069c78bb0800f001c0864033800e00ca004d009001102860508008818f001c06340ff800e28fa021c007008503f60b7800881f3001c8b140f7800e04f207ac007041d03c60038a4e81df079400440ed93ee0022073ca150011039650080088017002c00440e393460022070d0f10011037e65e800881bb2cd400440d98b72002206bc8c7001103560038f8481a7001c75940d1a80e0022067c86d00110336003907881934dcc00440c5800e4e42061d04d001102f673b800881773b8400440b7800e3c5a058c7e5001102be76480088157134400440a9899e0022052c70d0011026e3898008811f1aac004408b8d520022043c00715c102160038afe80ff001c14c4079800e2c0a03ac007160101ce2fa800880df17dc004406b8d8a0022033c6c30011018e0038a3a80b7001c51a4055800e2bea024c007161100be16c8008804f2694004400d801a260a011c0090046134402a8009000e008c2fb80271bae0a4c4688e17129627ea013c009004617dc101402380b640f4011806300ce00ec1cb8e450002012408e8129112604bc02e8d551a5e33e40388da91c2e032c017817f04c201ac0138189022603d2035c05b007e0754100402781ee063401340678406016a031cf7100b7016c70b805d800e0a4a02dc009000e018c0d2805b00e6375c112821f1cba000401983b100b9018e0d28dd703ee29ba02dcdd70012001c01184cf099604740948893025e35546d4810100d206d403a815b00b6137c767808f1cb5016e71b81a880470024003805b03ca1aa41018dd703f63964149927f0046385a02dc05b00ce000403580631bad01ae02d903d072d019e00483b100a9018e4498cf900c602fc0eb8e1680c7016c5e4805280b7391472c802d1c710166265800880af001c1018105027a0a4c6e5403782f22f3a018c067212d00360d28009001a42ac5c5400d801a001c00482d9170205dc57581ab00621aac01b805717521c3477080590a1a1c1c38191ad255e0c0c55a853f053e3d9437e87a1026a2d3c0fe819309fa2e5427385f10e3501660038b8102ee2bac0d5853b103a1f0c7c98a6280af001c00482d902ee2bac0d586ab147a42b455a8303054a047416640378012001c295886d1b562ea40e98f391971003600384af000e002457581ab0a5600c416c89a3172a00dc0068a62806f001c61d884118c100c60188008801b4be49c9400780120b6c0d2800900ae039418391490baa01ac03f8187030a00dc00382b51eee07dc51740078012039400680071e2a129402c87a30f3a1e944158e8f0ffa1fe46e18b9d23be2ea455a86a50a223aec37a849d0b56128c137830b01a203ca01bc00901ca00dc02b805b00c601640a7801f1e2a129403c87a50ff22e04037847e80ff002407280632292015c04d40798012015c1838f77157d01be00480e5001a3c542528679162606cc0378d2f037e2d54696864109fa2932037c00902523c52035c009060e01640a7801f1e2a12945c5807f0479016e004830700b2053c00f806b1e2a12940378b8b00b62622037c009060e01ac4c7805900d6) (ReplayFast.packedGroup 5 0x411200ec1a5001204bc094811d03e634746a58ddf1b2a032c0bf841104ca03ca00dc6410061006604791e9059e0bac16440139aa634ac67a90451b4500466b781068007004c00480ab011e047444980ad00060a942c480bd059e0a0485f90fb22d602fc00880c1148e3ecc27082f88023002402c80ab0061002e0df8dd28007002408e80ad025202ac449812f0026023c00180d7059a0e4c85f90fb054e0e5c0058fe123fe025404f8019002e014c00e82110046011400d80630022016a00dd0cb07fe06d447482c68007004c00480ab019a031c001845d001202ac449811d015a014c00d803f0ae217f405040038012016400980ab1126047405680cd00a6006c01f91410002031c1cb8303003e115c2fe8fc9006a000c02081370d92168403a91bd1d5500fe004805901561664044903b0c82468c0184013801202ac047803f023a014c7b880ad008e0b2400980cc808f0a047988caa808b09040df8110806f00f402380c2806b2fac22a8bc3004500ce1088455025e224c0948db523ed00c622a8023008a005c52a402d8bfa02ea014c0ab001100860548009805a00241de81048013002404580af00e6019c02e8032801300b4047806b076e023c035806f0baa039c02e80230042002401480871c3500a607380cf003201da004c20300120174297927f1ba600dc6e3402181ce017401083c3079a00a2010c08f00d601bc0108b8301ce033c32e85d500ce1b6c024807d0866143484f86c9003e43bc423816d006a3bd40534021813a023c035806f0406019c36d86d901ce0174024807d009e0a9402580210c8a015c16585bd060600c400f83fd1f8e3c9a010c2a50146023c03386dd0db61b640678021043a0b2c3128085008602d2025c0e70095013e051808f00ce1b64073805d009e41240b083c30051013e06780c7011e019c36c806b00ae10ac7498213027d012e1e183cf005100b6073805d005901160088045021a01540d2828b1c21012602480cf01ce012c5f58bcf094e4ad45d440498092012e07380088093039c0678beb02ee033c5e74033813600b2014c0cf00f200a486b90330cde45b47294029819e0024016806d009e01e403f802301661034019802900020984024804b0126043c72b807b0852020c294828f0342356a025ce691ca6197430b87af1aea0232024c0cf001200b4036807f00520004025809f003239a4729865d0f5e35d4a0b86051c1238c40ed82331b0a033c04780fb244e3a4c035814900de4b947e3801f01fe03dc24b90ee8053033c0148019050639a2014c06d21f6087400d80250052023c033806b0db2015c5a08e57258e39a2019c0cf0012)) (q (ReplayFast.packedGroup 4 0x82c00d40038002000c06188930012003c05d8037004604a4002812f023a023c0138039059e43d41e884df00d20042001c001001204740568003005a0034195808f002a0b3c153801d012e0134330802b07b643d200ec89300020c94007873f007d005601390bf01b500360048001011e003408e80d7072603ac076400d8012000405d80b10b6604741644005802a34aa000c0210001000e012808f01f6450400240018006023c0048001005200ec02c811d025204bc0198893008201a40da819100c2028401a800d0b5e086c0188043072604c2006c003000200a401d8009023a04a4097806900c200d402c8033112606d402080d7008600c2000c0090156000400180c101f20024094803d0076007402c811d001a224c0d2873f00a2004c0fb8dd0803b35c40788dac8003000c01d800900b20034022800101d22682000c00900b2003400f801d00a206940008181035a265a000c009025e04740018041034a06040ac85b30002035c96780b7019a499c39f8226808b000c0048059001a04bc094803b1a2a03c40288d2a803b000c01d8009025e04a400e806100be01946868e3707fe221200ec009023a00d400e804181aa3c9413b80d6806b023c0048585007100764498071034a008c004812f0252047400e8dc71a4e367c6748d5103ee) (q (ReplayFast.packedGroup 3 0x405d800d0006038407e838f206202fc004800d0002000c07080bb01fa0d64002838f014a40c4072858511263b3c02c800f148e00c2002c001064a023c0844003800200341928303001202ec00780a5006e0474094812f0046224c020800301ca00d40029031002200540da801b0032005c04c89350026001c005401b91961e1c263401580020c9400480590176003c01880190c36232c068864f058202040b540118002002408e8041112601640078a47006202e400c400580120164000800f0192196406f83ff003200c2001c009023a00040068325005a02b444980410006002402c8001001e029404780890b32) (ReplayFast.packedGroup 0 0x2f001202ac007800100be0194048809d1836117471b88ee8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30303 : (runProg 6 (evenMask 217) (s30303,get4 s30303 0) p30303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h86 h90 h91 h98 h107 h109 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5156 u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1973 u98 98),Z5868,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7633 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4075,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z5299 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u58 58),Z6638,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2952 121),Z7849,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4587,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u126 Z1542 126),(R (R Z5644 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2386 126),Z7016,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3257⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1787,Z1787⟩,⟨Z2576,Z7347,Z2576,Z2576⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,(R (R (R Z5187 u56 56) u84 84) u120 120),Z974,Z974⟩,⟨(R u71 Z2010 71),(R Z6130 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2761,Z7723,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),(R Z4163 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5529 u56 56) u120 120),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2213,Z6888,Z2213,Z2213⟩,(R u57 Z3029 57)⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z4684 u56 56) u120 120),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u91 Z1590 91),Z5670,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2435,(R Z7097 u28 28),Z2435,Z2435⟩,Z3323⟩,⟨⟨(R u71 Z749 71),(R (R Z5044 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R (R Z5783 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2620,Z7443,Z2620,Z2620⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5244 u56 56) u86 86) u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2054 u56 56),Z6334,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z2815 126),(R (R Z7747 u28 28) u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4375,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u91 Z1378 91),Z5566,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2279,Z6912,Z2279,Z2279⟩,Z3119⟩,⟨⟨(R u109 Z632 109),(R Z4923 u86 86),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1649,Z5703,Z1649,Z1649⟩,⟨Z2482,Z7179,Z2482,Z2482⟩,Z3388⟩,⟨⟨(R u76 Z795 76),(R (R Z5067 u84 84) u86 86),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1865 u98 98),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2656,Z7508,Z2656,Z2656⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3873,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5273 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z6495 u28 28),Z2083,Z2083⟩,⟨(R Z2874 u120 120),(R Z7763 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z436,(R (R Z4503 u56 56) u120 120),Z436,Z436⟩,⟨(R Z1469 u30 30),(R (R Z5605 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2339 109),Z6973,(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R u126 Z3205 126)⟩,⟨⟨Z683,Z4981,Z683,Z683⟩,⟨(R Z1706 u98 98),(R (R Z5735 u56 56) u120 120),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u57 Z2518 57),(R Z7267 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3452⟩,⟨⟨(R u65 Z845 65),(R Z5128 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,Z5845,Z1925,Z1925⟩,⟨Z2676,Z7550,Z2676,Z2676⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5161 u84 84) u107 107),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1977,(R (R Z5872 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2723,(R Z7649 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z314 7),Z4084,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1187,(R (R (R Z5304 u56 56) u86 86) u120 120),Z1187,Z1187⟩,⟨(R Z2183 u98 98),Z6678,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z519 u27 27),(R Z4600 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1563,(R (R Z5651 u56 56) u120 120),Z1563,Z1563⟩,⟨(R u126 Z2393 126),Z7051,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z720 7),(R Z5022 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,Z5769,Z1791,Z1791⟩,⟨(R Z2584 u58 58),Z7364,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z5222 u86 86),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u71 Z2018 71),Z6162,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2769 u125 125),Z7732,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4187 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5541,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2244,Z6892,Z2244,Z2244⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z4723 u56 56) u120 120),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1595,(R Z5676 u107 107),Z1595,Z1595⟩,⟨(R Z2452 u107 107),Z7127,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3333⟩,⟨⟨Z772,Z5050,Z772,Z772⟩,⟨Z1829,(R (R Z5787 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2635,(R Z7448 u28 28),Z2635,Z2635⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5254 u86 86),Z1082,Z1082⟩,⟨Z2058,Z6374,Z2058,Z2058⟩,⟨(R Z2848 u56 56),(R Z7751 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z387,(R Z4387 u107 107),Z387,Z387⟩,⟨(R u91 Z1388 91),Z5571,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u76 Z2283 76),(R Z6922 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z646,(R (R Z4928 u86 86) u107 107),Z646,Z646⟩,⟨Z1656,Z5711,Z1656,Z1656⟩,⟨Z2490,Z7200,Z2490,Z2490⟩,Z3415⟩,⟨⟨Z799,(R Z5105 u84 84),Z799,Z799⟩,⟨(R Z1895 u45 45),(R Z5812 u107 107),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2660,Z7513,Z2660,Z2660⟩,Z3633⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨(R u7 Z1143 7),(R (R Z5278 u86 86) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z6542 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),(R Z7767 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4520 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1475,Z5613,Z1475,Z1475⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6982 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R u126 Z3209 126)⟩,⟨⟨Z692,Z4995,Z692,Z692⟩,⟨Z1726,Z5741,Z1726,Z1726⟩,⟨(R u121 Z2538 121),Z7290,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3469⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1936,(R (R Z5850 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2686,Z7566,Z2686,Z2686⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R (R Z5175 u56 56) u84 84) u120 120),Z940,Z940⟩,⟨(R u7 Z1987 7),Z6055,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2741,(R (R Z7689 u28 28) u98 98),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z318 71),Z4099,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R (R Z5310 u56 56) u86 86) u120 120),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R Z2188 u98 98),Z6695,(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4619 u107 107),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u91 Z1580 91),Z5657,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2407,Z7067,Z2407,Z2407⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z733 71),(R Z5028 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5774,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2599,Z7385,Z2599,Z2599⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5234 u86 86),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z6206,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2777 62),(R Z7738 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4219 u86 86) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5546,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,Z6896,Z2250,Z2250⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z4904 u84 84) u86 86),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1606,Z5689,Z1606,Z1606⟩,⟨Z2461,(R Z7135 u28 28),Z2461,Z2461⟩,Z3373⟩,⟨⟨(R Z780 u12 12),(R (R Z5054 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1850,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1850,Z1850⟩,⟨Z2645,Z7481,Z2645,Z2645⟩,Z3595⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3859,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1092,(R Z5262 u86 86),Z1092,Z1092⟩,⟨Z2071,Z6387,Z2071,Z2071⟩,⟨Z2863,(R Z7755 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4412 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1392 91),(R (R Z5581 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u76 Z2288 76),Z6940,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u62 Z3182 62)⟩,⟨⟨Z657,(R Z4933 u86 86),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2502,(R Z7238 u28 28),Z2502,Z2502⟩,Z3427⟩,⟨⟨(R u76 Z803 76),(R Z5113 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u109 Z1902 109),(R Z5816 u107 107),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2664,(R (R Z7523 u28 28) u98 98),Z2664,Z2664⟩,Z3644⟩⟩,⟨⟨⟨Z270,Z3881,Z270,Z270⟩,⟨(R u7 Z1149 7),(R (R Z5283 u86 86) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z6558 u28 28),Z2136,Z2136⟩,⟨(R u57 Z2943 57),(R Z7813 u98 98),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4555 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1490,(R Z5619 u107 107),Z1490,Z1490⟩,⟨(R u62 Z2364 62),Z6991,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R Z3232 u64 64)⟩,⟨⟨Z700,Z5002,Z700,Z700⟩,⟨Z1736,Z5748,Z1736,Z1736⟩,⟨(R u121 Z2547 121),Z7298,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3475⟩,⟨⟨Z864,(R (R (R Z5145 u56 56) u84 84) u120 120),Z864,Z864⟩,⟨Z1949,(R (R Z5857 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2694,(R (R Z7589 u28 28) u98 98),Z2694,Z2694⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R Z5181 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1995 7),Z6086,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2749,(R Z7693 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z324 71),Z4119,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5511,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2198,Z6884,Z2198,Z2198⟩,Z3018⟩,⟨⟨(R u76 Z579 76),(R (R Z4663 u56 56) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1584 91),Z5665,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2426,Z7081,Z2426,Z2426⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z742 71),Z5040,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5778,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R Z2611 u98 98),(R Z7413 u28 28),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,(R (R Z5238 u86 86) u107 107),Z1067,Z1067⟩,⟨Z2041,(R Z6310 u28 28),Z2041,Z2041⟩,⟨(R u62 Z2790 62),(R (R Z7743 u28 28) u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4239 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1372 91),Z5550,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2259,Z6900,Z2259,Z2259⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z625 u45 45),(R Z4914 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5695 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),Z7168,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3382⟩,⟨⟨Z787,(R (R Z5061 u84 84) u86 86),Z787,Z787⟩,⟨Z1861,(R Z5803 u107 107),Z1861,Z1861⟩,⟨Z2649,(R Z7491 u28 28),Z2649,Z2649⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5268 u86 86) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2079 u120 120),(R Z6411 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2868,(R Z7759 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z424 65),Z4473,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5586,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u109 Z2330 109),Z6957,(R u109 Z2330 109),(R u109 Z2330 109)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z677 u30 30),Z4973,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1700 65),(R Z5724 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2506,(R Z7255 u28 28),Z2506,Z2506⟩,Z3443⟩,⟨⟨(R u1 Z817 1),(R Z5123 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u109 Z1911 109),Z5841,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2669,(R Z7527 u28 28),Z2669,Z2669⟩,Z3651⟩⟩,⟨⟨⟨Z295,Z3885,Z295,Z295⟩,⟨(R u71 Z1165 71),(R Z5294 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,(R Z6602 u98 98),Z2151,Z2151⟩,⟨(R u57 Z2947 57),Z7832,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4567,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1498 u125 125),Z5634,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6996 u28 28),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3243⟩,⟨⟨Z704,(R (R Z5009 u56 56) u120 120),Z704,Z704⟩,⟨Z1766,(R Z5754 u107 107),Z1766,Z1766⟩,⟨Z2560,(R Z7322 u28 28),Z2560,Z2560⟩,Z3503⟩,⟨⟨Z877,(R Z5151 u84 84),Z877,Z877⟩,⟨Z1965,(R (R Z5861 u56 56) u120 120),Z1965,Z1965⟩,⟨(R Z2713 u120 120),(R Z7593 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5158 u84 84) u107 107),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1974,(R (R Z5869 u56 56) u120 120),Z1974,Z1974⟩,⟨(R (R Z2718 u84 84) u120 120),Z7634,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4079,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5300 u56 56) u86 86) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u58 58),Z6642,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2953 121),Z7851,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4595 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,(R (R Z5647 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z7024,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z714 7),(R (R Z5018 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z5759 u107 107),Z1788,Z1788⟩,⟨Z2579,(R Z7356 u28 28),Z2579,Z2579⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z977,(R Z5188 u84 84),Z977,Z977⟩,⟨(R u71 Z2012 71),(R Z6138 u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2764,Z7728,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5536,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2214,Z6889,Z2214,Z2214⟩,(R u57 Z3030 57)⟩,⟨⟨(R u76 Z584 76),(R (R Z4699 u56 56) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 Z1591 91),Z5671,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2437,Z7107,Z2437,Z2437⟩,Z3324⟩,⟨⟨(R u71 Z751 71),Z5046,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,Z5784,Z1823,Z1823⟩,⟨Z2623,(R (R Z7445 u28 28) u98 98),Z2623,Z2623⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,(R Z5247 u86 86),Z1075,Z1075⟩,⟨(R Z2055 u56 56),Z6338,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z2821 u86 86) u120 120),(R Z7748 u28 28),(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4380,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1384 91),Z5567,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2280,Z6915,Z2280,Z2280⟩,Z3120⟩,⟨⟨(R u109 Z635 109),(R Z4925 u86 86),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1653,(R (R Z5705 u56 56) u120 120),Z1653,Z1653⟩,⟨Z2485,Z7185,Z2485,Z2485⟩,Z3390⟩,⟨⟨(R u76 Z796 76),(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1871,(R Z5809 u107 107),Z1871,Z1871⟩,⟨Z2657,Z7509,Z2657,Z2657⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3874,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5274 u56 56) u86 86) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z6502 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2875 u120 120),(R Z7764 u28 28),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z440,(R (R Z4504 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1470 u30 30),(R Z5608 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6976,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,(R u126 Z3206 126)⟩,⟨⟨Z686,(R (R Z4988 u56 56) u120 120),Z686,Z686⟩,⟨Z1714,Z5736,Z1714,Z1714⟩,⟨(R u57 Z2521 57),(R Z7270 u98 98),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3454⟩,⟨⟨(R u65 Z847 65),(R (R Z5129 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R (R Z5847 u56 56) u120 120),Z1928,Z1928⟩,⟨Z2680,Z7555,Z2680,Z2680⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u7 Z1981 7),Z6030,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2729,(R Z7650 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z315 7),(R Z4087 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R (R (R Z5307 u56 56) u86 86) u120 120),Z1193,Z1193⟩,⟨Z2185,Z6682,Z2185,Z2185⟩,(R u121 Z2961 121)⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R (R Z4609 u56 56) u107 107) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1569,Z5652,Z1569,Z1569⟩,⟨(R u126 Z2394 126),Z7056,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z722 7),(R Z5023 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,(R (R Z5771 u56 56) u120 120),Z1794,Z1794⟩,⟨(R Z2585 u58 58),Z7367,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3530⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3789,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1023,(R Z5224 u86 86),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6178,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2770 u125 125),(R (R Z7733 u28 28) u98 98),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4199 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z5542 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z6893 u98 98),Z2245,Z2245⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u76 Z588 76),(R (R Z4724 u56 56) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1597 91),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2454,(R (R Z7129 u28 28) u98 98),Z2454,Z2454⟩,Z3337⟩,⟨⟨Z774,(R (R Z5051 u56 56) u120 120),Z774,Z774⟩,⟨Z1830,(R Z5796 u107 107),Z1830,Z1830⟩,⟨Z2637,(R Z7449 u28 28),Z2637,Z2637⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1083,(R (R (R Z5255 u56 56) u86 86) u120 120),Z1083,Z1083⟩,⟨Z2061,Z6379,Z2061,Z2061⟩,⟨(R Z2850 u56 56),(R Z7752 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4388 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1389 91),Z5573,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u76 Z2284 76),Z6926,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z652,(R Z4930 u86 86),Z652,Z652⟩,⟨Z1657,Z5712,Z1657,Z1657⟩,⟨Z2491,(R Z7205 u28 28),Z2491,Z2491⟩,Z3422⟩,⟨⟨Z800,(R Z5108 u84 84),Z800,Z800⟩,⟨(R Z1897 u45 45),(R Z5813 u107 107),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2661,Z7518,Z2661,Z2661⟩,Z3635⟩⟩,⟨⟨⟨Z267,Z3878,Z267,Z267⟩,⟨(R u7 Z1145 7),(R (R Z5279 u86 86) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z6550 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),(R Z7768 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u26 Z460 26),Z4527,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1484,(R (R Z5614 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2348,Z6983,Z2348,Z2348⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z693,Z4996,Z693,Z693⟩,⟨Z1729,Z5742,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z7292,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3470⟩,⟨⟨(R u65 Z854 65),(R Z5138 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R (R Z5851 u56 56) u120 120),Z1937,Z1937⟩,⟨(R Z2687 u56 56),(R Z7568 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u27 27),(R Z5176 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1990 7),Z6059,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2744,(R Z7690 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z5311 u56 56) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2194,Z6698,Z2194,Z2194⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z576 76),Z4649,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1581,Z5659,Z1581,Z1581⟩,⟨Z2411,Z7070,Z2411,Z2411⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z736 71),Z5036,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1814 u67 67),Z5775,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2607 u98 98),Z7386,(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,(R Z5235 u86 86),Z1049,Z1049⟩,⟨Z2024,Z6218,Z2024,Z2024⟩,⟨(R u62 Z2780 62),(R Z7739 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4227 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5547,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2253,Z6897,Z2253,Z2253⟩,Z3071⟩,⟨⟨(R u76 Z595 76),(R Z4910 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1614,(R (R Z5690 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2463,Z7156,Z2463,Z2463⟩,Z3375⟩,⟨⟨(R Z783 u12 12),(R (R Z5055 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u68 Z1851 68),(R Z5800 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2646,Z7484,Z2646,Z2646⟩,Z3596⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3860,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1095,(R Z5264 u86 86),Z1095,Z1095⟩,⟨Z2074,Z6394,Z2074,Z2074⟩,⟨Z2864,(R Z7756 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),Z4419,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1393 91),Z5583,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2289 u107 107),(R Z6949 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R u62 Z3191 62)⟩,⟨⟨Z663,(R (R (R Z4934 u56 56) u86 86) u120 120),Z663,Z663⟩,⟨(R u1 Z1666 1),Z5716,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2503,(R (R Z7249 u28 28) u98 98),Z2503,Z2503⟩,Z3428⟩,⟨⟨Z808,(R Z5117 u84 84),Z808,Z808⟩,⟨Z1903,Z5838,Z1903,Z1903⟩,⟨Z2665,(R Z7524 u28 28),Z2665,Z2665⟩,Z3645⟩⟩,⟨⟨⟨Z288,Z3882,Z288,Z288⟩,⟨(R u71 Z1158 71),(R (R Z5284 u86 86) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,(R Z6562 u28 28),Z2140,Z2140⟩,⟨(R u57 Z2944 57),(R Z7815 u98 98),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z473,(R Z4556 u107 107),Z473,Z473⟩,⟨(R Z1495 u125 125),(R Z5620 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2365 62),(R Z6992 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R Z3233 u64 64)⟩,⟨⟨Z701,Z5005,Z701,Z701⟩,⟨Z1737,Z5749,Z1737,Z1737⟩,⟨(R u121 Z2548 121),Z7301,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3498⟩,⟨⟨(R u26 Z869 26),(R Z5147 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1954,Z5858,Z1954,Z1954⟩,⟨Z2695,(R Z7590 u28 28),Z2695,Z2695⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R Z5182 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1996 7),Z6095,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2755,(R Z7694 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z325 71),(R Z4139 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5512 u107 107),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2207,Z6885,Z2207,Z2207⟩,(R u57 Z3019 57)⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z4664 u56 56) u120 120),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u91 Z1585 91),Z5666,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u109 Z2429 109),Z7084,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3317⟩,⟨⟨(R u71 Z745 71),Z5041,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,Z5779,Z1818,Z1818⟩,⟨(R Z2612 u98 98),Z7423,(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3551⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3809,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u86 86),(R Z5240 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2048,(R Z6311 u28 28),Z2048,Z2048⟩,⟨(R u62 Z2792 62),(R (R Z7744 u28 28) u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4243 u56 56) u86 86) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1373 91),(R Z5552 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2264 u12 12),(R Z6907 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z628,(R Z4915 u84 84),Z628,Z628⟩,⟨Z1637,Z5696,Z1637,Z1637⟩,⟨(R Z2477 u64 64),Z7170,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3384⟩,⟨⟨Z788,(R (R Z5062 u84 84) u86 86),Z788,Z788⟩,⟨(R u68 Z1862 68),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2651,(R Z7502 u28 28),Z2651,Z2651⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5270 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2080 u120 120),(R Z6418 u98 98),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2869,(R Z7760 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z428 65),Z4475,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),(R (R Z5595 u56 56) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u109 Z2332 109),(R Z6961 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z678 u30 30),Z4975,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1701 65),Z5732,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z7256 u28 28),Z2507,Z2507⟩,Z3445⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u109 Z1914 109),Z5842,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2670,(R Z7528 u28 28),Z2670,Z2670⟩,Z3661⟩⟩,⟨⟨⟨(R Z296 u86 86),Z3886,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1167 71),(R (R (R Z5295 u56 56) u86 86) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2154,(R Z6610 u98 98),Z2154,Z2154⟩,⟨(R (R u57 Z2948 57) u58 58),Z7838,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z484,(R (R Z4577 u56 56) u120 120),Z484,Z484⟩,⟨(R Z1499 u125 125),(R (R Z5635 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6998 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3245⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨Z1767,(R Z5755 u107 107),Z1767,Z1767⟩,⟨Z2564,Z7326,Z2564,Z2564⟩,Z3505⟩,⟨⟨(R u26 Z878 26),(R Z5153 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1966,(R (R Z5863 u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7594 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5159 u84 84) u107 107),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1975 u98 98),(R (R Z5870 u56 56) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2719,Z7639,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),Z4080,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5301 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2162 u58 58),Z6646,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4596 u107 107),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1557,Z5648,Z1557,Z1557⟩,⟨(R u126 Z2390 126),Z7032,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z716 7),Z5019,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1789,(R Z5760 u107 107),Z1789,Z1789⟩,⟨(R Z2581 u58 58),(R Z7359 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R (R (R Z5190 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨(R u71 Z2013 71),Z6142,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2766 u125 125),Z7729,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5538,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2242,Z6890,Z2242,Z2242⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z585 76),(R (R Z4711 u56 56) u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1592 91),(R Z5673 u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u109 Z2441 109),Z7117,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3326⟩,⟨⟨Z758,Z5047,Z758,Z758⟩,⟨Z1824,Z5785,Z1824,Z1824⟩,⟨Z2632,(R Z7446 u28 28),Z2632,Z2632⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z5248 u86 86),Z1077,Z1077⟩,⟨(R Z2056 u56 56),Z6359,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2825,(R Z7749 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4383,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1385 91),(R (R Z5569 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u76 Z2281 76),Z6919,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3121⟩,⟨⟨(R u109 Z641 109),(R Z4926 u86 86),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1654,(R (R Z5706 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2488,Z7186,Z2488,Z2488⟩,Z3412⟩,⟨⟨(R u76 Z797 76),(R (R Z5071 u84 84) u86 86),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1893 u45 45),(R Z5810 u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2658,Z7510,Z2658,Z2658⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5275 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),Z6518,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2876 u120 120),(R Z7765 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u26 Z450 26),Z4515,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1471 u30 30),Z5610,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6978,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,(R u126 Z3207 126)⟩,⟨⟨Z687,Z4990,Z687,Z687⟩,⟨Z1723,Z5738,Z1723,Z1723⟩,⟨(R u57 Z2522 57),Z7278,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3456⟩,⟨⟨(R u65 Z849 65),(R Z5132 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1929,Z5848,Z1929,Z1929⟩,⟨Z2681,Z7559,Z2681,Z2681⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5172 u84 84),Z917,Z917⟩,⟨(R u7 Z1984 7),Z6031,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,Z7684,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),Z4093,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R Z5308 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2186 u98 98),Z6690,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1574 u27 27),Z5653,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2401,(R Z7058 u28 28),Z2401,Z2401⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z723 7),(R Z5024 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1797,Z5772,Z1797,Z1797⟩,⟨(R Z2586 u58 58),Z7377,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z1025,(R Z5231 u86 86),Z1025,Z1025⟩,⟨(R u71 Z2021 71),(R Z6194 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2771 u125 125),(R Z7734 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4211 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z5544,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z6894,Z2247,Z2247⟩,(R u121 Z3055 121)⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z4727 u56 56) u120 120),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u91 Z1598 91),(R Z5678 u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2455,(R Z7130 u28 28),Z2455,Z2455⟩,Z3341⟩,⟨⟨Z778,Z5052,Z778,Z778⟩,⟨Z1832,(R Z5797 u107 107),Z1832,Z1832⟩,⟨Z2642,(R Z7450 u28 28),Z2642,Z2642⟩,Z3593⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3854,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1088,(R Z5258 u86 86),Z1088,Z1088⟩,⟨Z2067,Z6382,Z2067,Z2067⟩,⟨Z2851,(R Z7753 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u1 Z392 1),Z4408,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1390 91),(R (R Z5574 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u76 Z2286 76),Z6934,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z653,(R Z4931 u86 86),Z653,Z653⟩,⟨Z1658,Z5713,Z1658,Z1658⟩,⟨Z2497,Z7213,Z2497,Z2497⟩,Z3424⟩,⟨⟨(R u76 Z801 76),(R Z5111 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u109 Z1899 109),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2662,Z7520,Z2662,Z2662⟩,Z3641⟩⟩,⟨⟨⟨Z268,Z3879,Z268,Z268⟩,⟨(R u7 Z1146 7),(R (R Z5281 u86 86) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6554 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2941 57),Z7792,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4543 u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1485,Z5616,Z1485,Z1485⟩,⟨(R u62 Z2360 62),Z6986,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3211⟩,⟨⟨Z695,(R (R Z4999 u56 56) u120 120),Z695,Z695⟩,⟨Z1734,(R (R Z5744 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z7295,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3471⟩,⟨⟨(R u65 Z856 65),(R Z5141 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1943,Z5852,Z1943,Z1943⟩,⟨(R Z2689 u56 56),(R Z7578 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z943 u27 27),(R Z5177 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1992 7),(R Z6062 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2745,(R Z7691 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4111 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5312 u86 86),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2196,Z6702,Z2196,Z2196⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z4651,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1582,(R (R Z5660 u56 56) u120 120),Z1582,Z1582⟩,⟨(R Z2423 u45 45),(R Z7072 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z739 71),Z5038,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5776 u56 56) u120 120),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2608,(R Z7401 u28 28),Z2608,Z2608⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1060,(R Z5236 u86 86),Z1060,Z1060⟩,⟨Z2030,Z6226,Z2030,Z2030⟩,⟨(R u62 Z2781 62),(R (R Z7741 u28 28) u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4231 u86 86),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5548 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2254,Z6898,Z2254,Z2254⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z599,(R Z4911 u84 84),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2467,Z7158,Z2467,Z2467⟩,Z3376⟩,⟨⟨(R Z784 u12 12),Z5056,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u68 Z1853 68),(R Z5801 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2647,Z7486,Z2647,Z2647⟩,Z3606⟩⟩,⟨⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R Z1097 u30 30),(R (R (R Z5265 u56 56) u86 86) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2077 u120 120),Z6395,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2865,(R Z7757 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4459 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z5584 u56 56) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u109 Z2325 109),Z6950,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R Z675 u30 30),(R Z4935 u86 86),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1672 1),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2504,(R Z7252 u28 28),Z2504,Z2504⟩,Z3430⟩,⟨⟨Z811,(R (R Z5118 u84 84) u107 107),Z811,Z811⟩,⟨(R u109 Z1905 109),Z5839,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2666,(R Z7525 u28 28),Z2666,Z2666⟩,Z3647⟩⟩,⟨⟨⟨Z291,Z3883,Z291,Z291⟩,⟨(R u71 Z1161 71),(R Z5292 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2147,(R Z6566 u28 28),Z2147,Z2147⟩,⟨(R u57 Z2945 57),Z7825,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4563,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1496 u125 125),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2367 62),(R (R Z6993 u28 28) u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R Z3234 u64 64)⟩,⟨⟨Z702,Z5006,Z702,Z702⟩,⟨Z1738,(R (R Z5750 u56 56) u120 120),Z1738,Z1738⟩,⟨(R u121 Z2550 121),Z7308,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3500⟩,⟨⟨(R u26 Z873 26),(R (R Z5148 u84 84) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1959,Z5859,Z1959,Z1959⟩,⟨Z2700,(R Z7591 u28 28),Z2700,Z2700⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5184 u56 56) u84 84) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1997 7),Z6114,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2757,(R Z7695 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),(R Z4151 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5514,Z1235,Z1235⟩,⟨Z2210,Z6886,Z2210,Z2210⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z4676,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u91 Z1586 91),Z5668,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u109 Z2430 109),(R Z7085 u28 28),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3318⟩,⟨⟨(R u71 Z746 71),Z5042,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R (R Z5780 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2613,Z7433,Z2613,Z2613⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3818,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1072 u86 86),(R Z5241 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2052,(R Z6318 u98 98),Z2052,Z2052⟩,⟨(R u126 Z2803 126),(R (R Z7745 u28 28) u98 98),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R Z4244 u56 56) u86 86) u120 120),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u91 Z1375 91),(R Z5553 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2266 u12 12),(R Z6909 u98 98),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3117⟩,⟨⟨(R u109 Z629 109),(R Z4917 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1640,(R (R Z5699 u56 56) u120 120),Z1640,Z1640⟩,⟨(R Z2478 u64 64),Z7172,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3385⟩,⟨⟨(R u76 Z790 76),(R (R Z5063 u84 84) u86 86),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u68 Z1863 68),(R Z5805 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2652,Z7503,Z2652,Z2652⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5271 u86 86),Z1129,Z1129⟩,⟨(R Z2081 u120 120),Z6434,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2872 u120 120),(R Z7761 u28 28),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4487,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z5598,Z1447,Z1447⟩,⟨(R u109 Z2334 109),Z6971,(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R u126 Z3203 126)⟩,⟨⟨Z679,(R (R Z4976 u56 56) u120 120),Z679,Z679⟩,⟨(R u65 Z1703 65),Z5733,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z7262,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3446⟩,⟨⟨(R u65 Z840 65),(R Z5125 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1920,Z5843,Z1920,Z1920⟩,⟨Z2674,(R Z7529 u28 28),Z2674,Z2674⟩,Z3663⟩⟩,⟨⟨⟨(R Z297 u86 86),Z3898,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u71 Z1169 71),(R Z5297 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u58 58),(R Z6614 u98 98),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2949 121),Z7844,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4579 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1530 126),Z5637,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6999 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3247⟩,⟨⟨(R u7 Z707 7),Z5011,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z5756 u107 107),Z1770,Z1770⟩,⟨Z2572,(R Z7333 u28 28),Z2572,Z2572⟩,Z3506⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1971 u98 98),(R (R Z5866 u56 56) u120 120),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7595 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1976 u98 98),Z5871,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2720,(R Z7648 u28 28),Z2720,Z2720⟩⟩,⟨⟨(R u7 Z312 7),Z4083,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1182,(R Z5302 u86 86),Z1182,Z1182⟩,⟨Z2166,Z6674,Z2166,Z2166⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4599 u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1562,(R (R Z5650 u56 56) u120 120),Z1562,Z1562⟩,⟨(R u126 Z2391 126),Z7034,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z719 7),Z5020,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,Z5768,Z1790,Z1790⟩,⟨(R Z2582 u58 58),(R Z7360 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z992 u28 28),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2016 71),Z6154,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2767 u125 125),Z7730,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z334,(R (R (R Z4180 u56 56) u84 84) u120 120),Z334,Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5539 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2243,(R Z6891 u28 28),Z2243,Z2243⟩,(R u121 Z3045 121)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z4712 u56 56) u120 120),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1594,(R Z5674 u107 107),Z1594,Z1594⟩,⟨(R u109 Z2443 109),(R Z7118 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3328⟩,⟨⟨Z768,(R (R Z5048 u56 56) u120 120),Z768,Z768⟩,⟨Z1826,(R (R Z5786 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2634,(R Z7447 u28 28),Z2634,Z2634⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z5249 u86 86) u107 107),Z1079,Z1079⟩,⟨Z2057,(R Z6362 u28 28),Z2057,Z2057⟩,⟨Z2836,(R Z7750 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z370 71),Z4384,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1386 91),Z5570,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2282,Z6920,Z2282,Z2282⟩,Z3123⟩,⟨⟨(R u109 Z644 109),(R Z4927 u86 86),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1655,Z5710,Z1655,Z1655⟩,⟨Z2489,Z7193,Z2489,Z2489⟩,Z3413⟩,⟨⟨Z798,(R (R Z5072 u84 84) u86 86),Z798,Z798⟩,⟨Z1894,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1894,Z1894⟩,⟨Z2659,(R Z7512 u28 28),Z2659,Z2659⟩,Z3632⟩⟩,⟨⟨⟨Z247,Z3876,Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5276 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z6538 u28 28) u98 98),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2938 57),(R Z7766 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4519 u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R Z1472 u30 30),Z5611,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6981,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,(R u126 Z3208 126)⟩,⟨⟨Z689,Z4992,Z689,Z689⟩,⟨Z1724,(R (R Z5740 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z7285,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3458⟩,⟨⟨(R u65 Z851 65),(R Z5133 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z5849,Z1931,Z1931⟩,⟨Z2682,Z7562,Z2682,Z2682⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u27 27),(R Z5174 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1986 7),Z6046,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2740,(R Z7688 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z317 7),Z4095,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),(R Z5309 u86 86),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2187 u98 98),Z6694,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1579 u27 27),Z5656,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2406,Z7062,Z2406,Z2406⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1803,Z5773,Z1803,Z1803⟩,⟨Z2590,Z7384,Z2590,Z2590⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R (R (R Z5232 u56 56) u86 86) u120 120),Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z6202 u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2772,(R Z7737 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z342 7),(R Z4215 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5545,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2248,Z6895,Z2248,Z2248⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R Z4728 u56 56) u120 120),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1603,(R Z5679 u107 107),Z1603,Z1603⟩,⟨Z2459,(R Z7132 u28 28),Z2459,Z2459⟩,Z3372⟩,⟨⟨(R Z779 u12 12),Z5053,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1849,(R Z5798 u107 107),Z1849,Z1849⟩,⟨Z2643,(R Z7451 u28 28),Z2643,Z2643⟩,Z3594⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3858,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1089,(R Z5261 u86 86),Z1089,Z1089⟩,⟨Z2069,Z6386,Z2069,Z2069⟩,⟨Z2862,(R Z7754 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4411 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1391 91),(R (R Z5578 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u76 Z2287 76),(R Z6936 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u62 Z3181 62)⟩,⟨⟨Z654,(R Z4932 u86 86),Z654,Z654⟩,⟨Z1659,(R (R Z5714 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2501,(R Z7217 u28 28),Z2501,Z2501⟩,Z3425⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1900,(R (R (R Z5815 u56 56) u107 107) u120 120),Z1900,Z1900⟩,⟨Z2663,(R Z7522 u28 28),Z2663,Z2663⟩,Z3642⟩⟩,⟨⟨⟨Z269,Z3880,Z269,Z269⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5282 u56 56) u86 86) u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6555 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2942 57),Z7794,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4544 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1487,(R Z5618 u107 107),Z1487,Z1487⟩,⟨(R u62 Z2362 62),Z6988,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3231⟩,⟨⟨Z699,Z5000,Z699,Z699⟩,⟨Z1735,(R (R Z5747 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2544 121),(R Z7297 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3472⟩,⟨⟨Z859,(R Z5142 u84 84),Z859,Z859⟩,⟨Z1948,(R (R Z5854 u56 56) u120 120),Z1948,Z1948⟩,⟨(R Z2691 u56 56),(R Z7588 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1993 7),Z6079,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2748,(R Z7692 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4112 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1232 u86 86) u120 120),Z5510,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2197,Z6710,Z2197,Z2197⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z578 76),Z4659,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1583,(R Z5663 u107 107),Z1583,Z1583⟩,⟨(R Z2425 u45 45),Z7076,(R Z2425 u45 45),(R Z2425 u45 45)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z740 71),(R (R Z5039 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5777,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R Z2610 u98 98),Z7409,(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R Z5237 u86 86),Z1064,Z1064⟩,⟨Z2035,Z6294,Z2035,Z2035⟩,⟨(R u62 Z2789 62),(R (R Z7742 u28 28) u98 98),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4237 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1369 91),Z5549,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2256,Z6899,Z2256,Z2256⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z621 u45 45),(R (R Z4912 u84 84) u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5693,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z7163,Z2472,Z2472⟩,Z3380⟩,⟨⟨(R u76 Z785 76),(R (R Z5060 u84 84) u86 86),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u68 Z1854 68),(R Z5802 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,Z7488,Z2648,Z2648⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5267 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2078,(R Z6410 u28 28),Z2078,Z2078⟩,⟨Z2866,(R Z7758 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4460 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1427 91),(R (R Z5585 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u109 Z2328 109),Z6955,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z676 u30 30),(R Z4936 u86 86),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1698 65),(R Z5723 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2505,(R Z7253 u28 28),Z2505,Z2505⟩,Z3441⟩,⟨⟨(R u1 Z814 1),(R Z5121 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u109 Z1908 109),(R (R Z5840 u56 56) u120 120),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2668,(R Z7526 u28 28),Z2668,Z2668⟩,Z3649⟩⟩,⟨⟨⟨(R Z294 u86 86),Z3884,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1163 71),(R Z5293 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2149,Z6586,Z2149,Z2149⟩,⟨(R u57 Z2946 57),Z7829,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4564,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1497 u125 125),Z5632,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2368 62),(R Z6995 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R Z3235 u64 64)⟩,⟨⟨Z703,Z5008,Z703,Z703⟩,⟨Z1765,(R (R Z5751 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z7314,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3501⟩,⟨⟨(R u26 Z875 26),(R Z5150 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1960,(R (R Z5860 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2706,(R Z7592 u28 28),Z2706,Z2706⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R Z5186 u84 84),Z971,Z971⟩,⟨(R u71 Z2007 71),Z6126,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2758,(R Z7696 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4155 u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5518 u56 56) u120 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2212,Z6887,Z2212,Z2212⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z582 76),(R (R Z4683 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1588,(R (R Z5669 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u109 Z2431 109),Z7093,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3319⟩,⟨⟨(R u71 Z748 71),Z5043,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,Z5782,Z1820,Z1820⟩,⟨Z2619,(R Z7434 u28 28),Z2619,Z2619⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3823,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1073 u86 86),(R Z5243 u86 86),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R Z2053 u56 56),Z6330,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z2806 126),(R (R Z7746 u28 28) u98 98),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4251 u86 86),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u91 Z1376 91),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2267 u12 12),Z6911,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3118⟩,⟨⟨Z631,(R (R (R Z4918 u56 56) u84 84) u120 120),Z631,Z631⟩,⟨Z1643,(R (R Z5702 u56 56) u120 120),Z1643,Z1643⟩,⟨(R Z2480 u64 64),Z7173,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3386⟩,⟨⟨(R u76 Z791 76),(R (R Z5066 u84 84) u86 86),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u68 Z1864 68),(R Z5806 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2655,Z7506,Z2655,Z2655⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5272 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u120 120),(R Z6494 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2873 u120 120),(R Z7762 u28 28),(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4501 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z5604,Z1461,Z1461⟩,⟨(R u109 Z2336 109),(R Z6972 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R u126 Z3204 126)⟩,⟨⟨Z680,Z4980,Z680,Z680⟩,⟨(R u65 Z1704 65),Z5734,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R Z7266 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3449⟩,⟨⟨(R u65 Z843 65),(R Z5127 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R (R Z5844 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2675,(R Z7530 u28 28),Z2675,Z2675⟩,Z3665⟩⟩,⟨⟨⟨(R Z298 u86 86),(R Z4055 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u71 Z1171 71),(R Z5298 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u58 58),(R Z6622 u98 98),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2951 121),Z7846,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,(R (R Z4580 u56 56) u120 120),Z493,Z493⟩,⟨(R u126 Z1536 126),(R (R Z5640 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7000 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3256⟩,⟨⟨(R u7 Z710 7),Z5014,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z5757 u107 107),Z1773,Z1773⟩,⟨Z2573,Z7337,Z2573,Z2573⟩,Z3509⟩,⟨⟨(R u26 Z882 26),(R Z5155 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1972 u98 98),(R (R Z5867 u56 56) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2716 u84 84),(R Z7596 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30303 ok30303)
