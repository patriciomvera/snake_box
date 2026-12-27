import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s16908 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 118759604551760) (lf 548871) (lf 548871)) (lf 6376005711) (lf 3244301) (lf 8412724198492798189612)) (node (lf 10478164982626875768844) (lf 53332287299617) (lf 3424599) (lf 136351925076026)) (node (lf 26941055082509) (lf 61030076801099) (lf 116553870114827) (lf 128657088397396)) (node (lf 846779546229620890) (lf 2007253) (lf 8412724189696705167388) (lf 999910174259494924))) (node (node (lf 9887652997285959254020) (lf 51132995624981) (lf 3391773) (lf 1026926274868150324)) (node (lf 2617548835) (lf 15772475619) (lf 3457383) (lf 9150593972437638709312)) (node (lf 4228259887) (lf 7315742765) (lf 12885426187) (lf 15704342614)) (node (lf 17114341567) (lf 1693419988264583272) (lf 123151745187880) (lf 1044936278686892054))) (node (node (lf 10182981046450943836164) (lf 66526426882133) (lf 3211569) (lf 1117018059967332404)) (node (lf 29139809902597) (lf 61029808136231) (lf 3473785) (lf 128649974693960)) (node (lf 1387172460461703188) (lf 139654017663206) (lf 774704900767809564) (lf 126459138850916)) (node (lf 1663171) (lf 2105581) (lf 14227767336) (lf 828755800930730020))) (node (node (lf 14564139157) (lf 14899888330) (lf 3408193) (lf 8486457139288823463994)) (node (lf 58827831877675) (lf 66527500754985) (lf 3506559) (lf 1144050653250650184)) (node (lf 16711688377) (lf 2007267) (lf 1026906483658752028) (lf 909809593067159564)) (node (lf 1630402) (lf 17249067257) (lf 11543150636) (lf 999900283486847014)))) (node (node (node (node (lf 1597603) (lf 1044953873154637912) (lf 1597603) (lf 1597603)) (lf 7449862223) (lf 3244303) (lf 126455380754476)) (node (lf 12617752724) (lf 140752589668568) (lf 3342687) (lf 12885491776)) (node (lf 11068262641749675245580) (lf 109412288176133265261412394) (lf 425995) (lf 139652204838996)) (node (lf 12953559213) (lf 8121147479) (lf 126454307012636) (lf 828753600833699860))) (node (node (lf 1543675923) (lf 12544308438262509879316) (lf 3522845) (lf 136347495497780)) (node (lf 15235063971) (lf 15772442787) (lf 3539307) (lf 126456722931776)) (node (lf 7449600047) (lf 1941739) (lf 14227767303) (lf 17046683734)) (node (lf 175926223028272) (lf 136904835801273) (lf 1008908577555300392) (lf 101166075904032))) (node (node (lf 116558702747794) (lf 53332287332425) (lf 3473717) (lf 1117021358502264884)) (node (lf 11544076450) (lf 128108608643239) (lf 3219847) (lf 1053965465221333064)) (node (lf 12416606375) (lf 1007733) (lf 1053928081825529884) (lf 136354743648356)) (node (lf 14161600707) (lf 140753864851644) (lf 1026943867054456872) (lf 891813892295540772))) (node (node (lf 10537361555) (lf 6510321749) (lf 3547567) (lf 1026922976333447226)) (node (lf 129204227498147) (lf 66527500509225) (lf 864776894657298443) (lf 14227783764)) (node (lf 32439015923739) (lf 2023635) (lf 102265050841116) (lf 12348293132)) (node (lf 57729796874311) (lf 17249018049) (lf 8412580083304722071596) (lf 972878685991010346)))) (node (node (node (node (lf 2483200005) (lf 8560262136579375169606) (lf 2483200005) (lf 2483200005)) (lf 5839167571) (lf 3227925) (lf 139649520484396)) (node (lf 6375596059) (lf 1859683) (lf 3514795) (lf 116561118134336)) (node (lf 103365704237220) (lf 131407411962027) (lf 102260353220619) (lf 15033172054)) (node (lf 35738356244527) (lf 17114800375) (lf 9372062967922403770396) (lf 1044936278552674324))) (node (node (lf 12013707411) (lf 1098997070630109332) (lf 3457321) (lf 123151745466420)) (node (lf 12013887651) (lf 13134604257418583777378) (lf 3359091) (lf 9372062987713613070400)) (node (lf 3959857203) (lf 1941677) (lf 704523) (lf 125359358771296)) (node (lf 1153027620231151800) (lf 9187586568371679461560) (lf 12885426216) (lf 12348686368))) (node (node (lf 10256777031044682629126) (lf 136904298930389) (lf 3391803) (lf 105565599039546)) (node (lf 1368103) (lf 9076870068535266394310) (lf 3441021) (lf 1053967664244621384)) (node (lf 12819161239) (lf 974899) (lf 7084324429206577840156) (lf 139653412798566)) (node (lf 15369674947) (lf 14093884496544902529086) (lf 1117018059967332392) (lf 1071957877390688292))) (node (node (lf 1286173) (lf 69825498701911) (lf 3375445) (lf 123157785346106)) (node (lf 128654404575394) (lf 15638249700) (lf 5771689995) (lf 123159530176596)) (node (lf 11585104749883086422042) (lf 1728691) (lf 105563585773596) (lf 909820588183601164)) (node (lf 12175328513094792527882) (lf 3219847) (lf 94563771940908) (lf 118759604551728)))) (node (node (node (lf 106507) (lf 14295916691) (lf 3326231) (lf 12482723892)) (node (lf 53328528793629) (lf 15504023779) (lf 3457381) (lf 1116998268757917760)) (node (lf 1062952877763674276) (lf 1071986469458493610) (lf 1144016568389681163) (lf 15301640278)) (node (lf 69823216705567) (lf 2089207) (lf 11543085096) (lf 828753600967917590))) (node (node (lf 1220629) (lf 103367511432038939215052822) (lf 3457325) (lf 15033172020)) (node (lf 29139809902627) (lf 13134604257418583777316) (lf 3375481) (lf 1053958868151468104)) (node (lf 1466515) (lf 69826438324303) (lf 15435874315) (lf 9371999954911015813216)) (node (lf 140750441906360) (lf 1007725) (lf 116554004594728) (lf 1044943972181000224))) (node (node (lf 1777815) (lf 136354476007636) (lf 3522875) (lf 12482838586)) (node (lf 26940786663461) (lf 66527500755045) (lf 3359103) (lf 1117021358502264904)) (node (lf 1107986675349635222) (lf 811091) (lf 8412490002516081475612) (lf 139654620758136)) (node (lf 43435608825923) (lf 1153061708850118878) (lf 17046683688) (lf 891813892429758502))) (node (node (lf 18143888187405) (lf 17114603743) (lf 3490133) (lf 9371972912422530613306)) (node (lf 26941055131685) (lf 1925227) (lf 11543085067) (lf 8634103163766457532500)) (node (lf 105015911276699) (lf 958549) (lf 116558702215196) (lf 12348686348)) (node (lf 15772246211) (lf 3514795) (lf 8412670155297269645356) (lf 108863999836230))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 127555697705040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7449747535) (lf 3326221) (lf 123156845821996)) (node (lf 103364630364308) (lf 12986944728738600517712) (lf 3490135) (lf 139650460008506)) (node (lf 59926672416805) (lf 61030076801067) (lf 5771788299) (lf 9150639019429028773972)) (node (lf 12953559227) (lf 2023543) (lf 123155772080156) (lf 828747003763834900))) (node (node (lf 1206980094170578948) (lf 12544308438262711230546) (lf 3440925) (lf 12885426228)) (node (lf 11208532131) (lf 15504007363) (lf 3391851) (lf 8486529200181396406336)) (node (lf 7449485359) (lf 7315693613) (lf 1144019866924613643) (lf 1117021358502264918)) (node (lf 17114325179) (lf 1693419988264583256) (lf 426024) (lf 8781695096670051434518))) (node (node (lf 10537312403) (lf 53332287348809) (lf 3375413) (lf 1144039658134208564)) (node (lf 55528894308389) (lf 108203214782563847118798918) (lf 3506553) (lf 704584)) (node (lf 11363716796102272647188) (lf 16040935654) (lf 85765396955164) (lf 9371981942711529554020)) (node (lf 1728707) (lf 2105533) (lf 1144030862041055272) (lf 8560054952304818077732))) (node (node (lf 1777849) (lf 14899888282) (lf 3440961) (lf 8634031091878768312378)) (node (lf 90067113590792198824411146) (lf 66527500738633) (lf 3539327) (lf 1008922871206690900)) (node (lf 2039993) (lf 2007251) (lf 10469408796) (lf 765696601867108364)) (node (lf 15436669122) (lf 17249067233) (lf 1116987273641361452) (lf 1044936279760633894)))) (node (node (node (node (lf 13020446866) (lf 1071975470918910040) (lf 13020446866) (lf 13020446866)) (lf 53331750412361) (lf 3260687) (lf 128654404042796)) (node (lf 2214846487) (lf 140752589668568) (lf 3408225) (lf 1116998268757803072)) (node (lf 11068532859376786292772) (lf 109412288167125515646877738) (lf 139646432870411) (lf 9372062998708729348180)) (node (lf 12953559197) (lf 8523800679) (lf 128653330300956) (lf 101165002260500))) (node (node (lf 3422724115) (lf 12544308438262711230484) (lf 3178785) (lf 1026937269984591924)) (node (lf 11476983971) (lf 8634112179769926238370) (lf 3342701) (lf 128655746220096)) (node (lf 35737416605737) (lf 15906726061) (lf 14227767307) (lf 1144050653250650198)) (node (lf 175926223028256) (lf 9445854497302812360920) (lf 12482723880) (lf 101166210138144))) (node (node (lf 1237015) (lf 66526963769429) (lf 3506485) (lf 1144042956669141044)) (node (lf 15302172834) (lf 131407277777063) (lf 3375485) (lf 15033172040)) (node (lf 12819308711) (lf 1007735) (lf 10469310492) (lf 139653278580836)) (node (lf 15235342531) (lf 2089087) (lf 15033172008) (lf 101166076264484))) (node (node (lf 12550643867) (lf 6510321693) (lf 3162443) (lf 12482953274)) (node (lf 129205167038635) (lf 136904835916005) (lf 1026906483658555399) (lf 1117009263874195540)) (node (lf 11585104751532957909034) (lf 2023603) (lf 864776895194464284) (lf 101166075904012)) (node (lf 57730333745223) (lf 17248821441) (lf 105564659515436) (lf 1044936280029069354)))) (node (node (node (node (lf 188423) (lf 8781695123058330501190) (lf 188423) (lf 188423)) (lf 5839151171) (lf 3162391) (lf 954865381221548084)) (node (lf 6375596055) (lf 6913040483) (lf 3539297) (lf 1008911876090413120)) (node (lf 1062952877763674276) (lf 131407411765419) (lf 1026922976333217803) (lf 1117015860944044118)) (node (lf 35738356244511) (lf 16712130791) (lf 864785690750451752) (lf 972858889278717972))) (node (node (lf 14161191059) (lf 52232641372183) (lf 3195179) (lf 704564)) (node (lf 15235113123) (lf 107598678076773038304280612) (lf 3391859) (lf 116554004594760)) (node (lf 3557187603) (lf 1957999) (lf 15033171979) (lf 9371972933313251541088)) (node (lf 1153027620231151800) (lf 1040507) (lf 116553870278696) (lf 118759604551712))) (node (node (lf 1237139) (lf 15101272277) (lf 3440955) (lf 9150449853951027707962)) (node (lf 88859811084653856798556166) (lf 9076843046387410583718) (lf 3473789) (lf 15301640264)) (node (lf 855785096216887446) (lf 1007715) (lf 774704902646890524) (lf 136355146301546)) (node (lf 1876181) (lf 14093884496544902398014) (lf 15435874344) (lf 8560181053094384680996))) (node (node (lf 18143888236565) (lf 69825498701903) (lf 3391829) (lf 9371954898024021098554)) (node (lf 128655344107691) (lf 136355080093924) (lf 327687) (lf 9150593983432754987092)) (node (lf 105016045559963) (lf 1108019663920054450) (lf 1008892084880998428) (lf 12348424204)) (node (lf 1663171) (lf 3260675) (lf 11543314476) (lf 127555697705008)))) (node (node (node (lf 221195) (lf 1728707) (lf 3195163) (lf 1116994970222805044)) (node (lf 53330676293661) (lf 15772459235) (lf 3506533) (lf 8412724209487914467392)) (node (lf 129754989961380) (lf 1062978719843958954) (lf 954868679756480523) (lf 1144039658134208598)) (node (lf 11732696719070832476190) (lf 2023655) (lf 1116987273641295912) (lf 101165136478230))) (node (node (lf 29139004465171) (lf 1777753) (lf 3506477) (lf 1144037459110920244)) (node (lf 55528894275619) (lf 15906709733) (lf 3408249) (lf 14227767368)) (node (lf 12550824099) (lf 69826438324271) (lf 15704342539) (lf 136354475212896)) (node (lf 5033746499) (lf 1007709) (lf 1008922871206674472) (lf 1071965570347876384))) (node (node (lf 14564139159) (lf 14967005387) (lf 3309887) (lf 1116994970222919738)) (node (lf 57727649128485) (lf 57731273498697) (lf 3383707) (lf 1144042956669141064)) (node (lf 1107989974287171734) (lf 811059) (lf 8486276978811053899804) (lf 1044925281758674980)) (node (lf 47833655337027) (lf 1153061708850118846) (lf 864785690750517292) (lf 909828290939273254))) (node (node (lf 10478164982626875818004) (lf 17047486687) (lf 3539285) (lf 126456320278586)) (node (lf 26941055131661) (lf 61030211084387) (lf 1144008871808172043) (lf 125358553464916)) (node (lf 102816351084699) (lf 958517) (lf 1008892084881113116) (lf 118759604551692)) (node (lf 1933514) (lf 3383707) (lf 8634031084182186917932) (lf 972886383511928902))))) (node (node (node (node (node (lf 1335443) (lf 130854232637520) (lf 1335443) (lf 1335443)) (lf 7449731147) (lf 3162383) (lf 125355869110316)) (node (lf 12617752730) (lf 12986944728738600517664) (lf 3277151) (lf 105558888218688)) (node (lf 59926672416781) (lf 109412288176133265261609034) (lf 125351036878859) (lf 9371999948313946046548)) (node (lf 12685107373) (lf 8523817079) (lf 125354795368476) (lf 101165002129428))) (node (node (lf 1206988890263601156) (lf 102762974726248130400632852) (lf 3473693) (lf 123151745351732)) (node (lf 11476967587) (lf 15504007331) (lf 3441003) (lf 125357211287616)) (node (lf 7449468971) (lf 1639370194860933164) (lf 589831) (lf 1144042956669141078)) (node (lf 139650863194298) (lf 1693419988130267224) (lf 136347495333928) (lf 101165404782618))) (node (node (lf 14295408787) (lf 66526963769431) (lf 3391797) (lf 15435874356)) (node (lf 55528894341157) (lf 108203214782563847118798886) (lf 3539321) (lf 136347495612488)) (node (lf 1387172460461588500) (lf 17047609578) (lf 864776894657396764) (lf 128658162139236)) (node (lf 1859779) (lf 2007277) (lf 123151745466408) (lf 101166076002340))) (node (node (lf 1269787) (lf 14899822746) (lf 3506497) (lf 116560715481146)) (node (lf 90068884478223274941366282) (lf 66527500738601) (lf 85765396856843) (lf 1026937269984608340)) (node (lf 16711688377) (lf 2007219) (lf 8412553052910864777244) (lf 101165404733452)) (node (lf 15436669122) (lf 17249067201) (lf 8633913990591875072044) (lf 1071957877524906022)))) (node (node (node (node (lf 1409392645) (lf 1071984267011932264) (lf 1409392645) (lf 1409392645)) (lf 184724396580942) (lf 3293455) (lf 9371999926323713490988)) (node (lf 4228128799) (lf 17181712606) (lf 3440993) (lf 8412670166292385923136)) (node (lf 11068532857727317475340) (lf 109412288176132714901618730) (lf 864793387331960843) (lf 1026943867054456918)) (node (lf 12684992669) (lf 8523800663) (lf 136349911810076) (lf 101165002522644))) (node (node (lf 5570224147) (lf 14564368595) (lf 3211553) (lf 14227767348)) (node (lf 12013854883) (lf 1876069) (lf 3285391) (lf 136352327729216)) (node (lf 1369121227842879528) (lf 1941733) (lf 1144030862041055243) (lf 8486529217773582450784)) (node (lf 175926222913568) (lf 9445854497302812360888) (lf 1116994970222805032) (lf 12348424224))) (node (node (lf 1252017190627065862) (lf 66526426865737) (lf 3522869) (lf 16643981364)) (node (lf 125355869642914) (lf 128108608413863) (lf 3391869) (lf 1117015860944044104)) (node (lf 12819308695) (lf 974947) (lf 774704901304713244) (lf 128658296356966)) (node (lf 1745091) (lf 69826438225983) (lf 1144037459110920232) (lf 972878685588357156))) (node (node (lf 12550627475) (lf 6241820701) (lf 3260747) (lf 8412724206189379584058)) (node (lf 129205167022243) (lf 136355080093924) (lf 10469212171) (lf 1144030862041071700)) (node (lf 11585104751532957909018) (lf 1859795) (lf 864776896133988380) (lf 101166210138124)) (node (lf 1663051) (lf 1157564758855778496) (lf 9150449846254446313516) (lf 108863999754288)))) (node (node (node (node (lf 319495) (lf 8781695132953935151192) (lf 319495) (lf 319495)) (lf 1745107) (lf 3227927) (lf 1008908577555300404)) (node (lf 6375858207) (lf 7181475939) (lf 3391845) (lf 1026926274868330560)) (node (lf 129753983303844) (lf 1071986469458690250) (lf 1053944574500093963) (lf 1035953265466703958)) (node (lf 69823350956091) (lf 2040055) (lf 954857684640038952) (lf 8781695095570539806740))) (node (node (lf 12013756563) (lf 103367511432038939215151174) (lf 3309867) (lf 139646433148980)) (node (lf 8338730055520019054755) (lf 13134604255219359170596) (lf 3506547) (lf 1008922871206674504)) (node (lf 1532083) (lf 69826438324327) (lf 1144037459110920203) (lf 126458870415456)) (node (lf 140750441922748) (lf 1007723) (lf 5771952168) (lf 127555697704992))) (node (node (lf 14563860629) (lf 16711885013) (lf 3473723) (lf 954865381221662778)) (node (lf 15503515811) (lf 9076870067985174806694) (lf 3506557) (lf 15435874376)) (node (lf 1107989974287270054) (lf 1007699) (lf 7822194192156302082076) (lf 139653681234026)) (node (lf 15302557890) (lf 141304358887647) (lf 15704342568) (lf 101166210220070))) (node (node (lf 18143888236557) (lf 69825364418591) (lf 3424597) (lf 8634103149472806371386)) (node (lf 128655344099490) (lf 16644907238) (lf 327691) (lf 9371954912317672259668)) (node (lf 103916399648939) (lf 991349) (lf 10469572636) (lf 111055640854540)) (node (lf 15772246211) (lf 3285391) (lf 1116987273641525292) (lf 1071984262045827120)))) (node (node (node (lf 352267) (lf 1728659) (lf 3277083) (lf 954868679756480564)) (node (lf 1297089471455674396) (lf 15369789635) (lf 3539301) (lf 8634085138372831739968)) (node (lf 3288719403) (lf 1941613) (lf 1008911876090232843) (lf 15435874390)) (node (lf 12953575611) (lf 2039929) (lf 105557411659816) (lf 101165136740374))) (node (node (lf 46731190509587) (lf 53332287348821) (lf 3522861) (lf 1035953265466703924)) (node (lf 29140078370853) (lf 15638241445) (lf 3424633) (lf 1117009263874179144)) (node (lf 12550824083) (lf 69826438291535) (lf 16643981323) (lf 139653010145376)) (node (lf 5570617411) (lf 893021) (lf 1026937269984591912) (lf 1071984262045827104))) (node (node (lf 1515669) (lf 14967005339) (lf 3350935) (lf 954865381355978810)) (node (lf 1333122667527872548) (lf 57731273498665) (lf 3408255) (lf 16643981384)) (node (lf 1107989973884518550) (lf 679987) (lf 8633850931400998748188) (lf 134705745166440)) (node (lf 47834058006599) (lf 1153061708849987774) (lf 954857684640104492) (lf 101166210482214))) (node (node (lf 10478164982626875817996) (lf 1843297) (lf 3359063) (lf 128655343566906)) (node (lf 24741897609229) (lf 61030211084363) (lf 102258474123275) (lf 9371972926716181774420)) (node (lf 855787295844221098) (lf 2040053) (lf 1053928081825906716) (lf 127555697704972)) (node (lf 5436465227) (lf 3178765) (lf 116559775957036) (lf 1044943977549987910))))) (node (node (node (node (node (lf 1597587) (lf 999917876880851032) (lf 1597587) (lf 1597587)) (lf 6375989319) (lf 3211535) (lf 9150611975841031946284)) (node (lf 103364630364308) (lf 12986944727638820388896) (lf 3318163) (lf 1008911876090298432)) (node (lf 59926403915789) (lf 109412288176133265261609002) (lf 425991) (lf 136353669906516)) (node (lf 12685107357) (lf 8121147495) (lf 9371972895929856196636) (lf 828752501322055700))) (node (node (lf 9961593105864873558022) (lf 12544308436063486623764) (lf 3490077) (lf 589876)) (node (lf 12013838499) (lf 15772442819) (lf 3457387) (lf 9371972915721065496640)) (node (lf 7449468967) (lf 15906726117) (lf 589835) (lf 16643981398)) (node (lf 1581121) (lf 141303956185305) (lf 954865381221548072) (lf 828755800259641370))) (node (node (lf 14295474325) (lf 66526426882121) (lf 3424565) (lf 15704342580)) (node (lf 125905692565667) (lf 108203214755541699262988326) (lf 3187075) (lf 139646433149000)) (node (lf 12819308723) (lf 17047609574) (lf 1026906483658653724) (lf 9371999957110039068772)) (node (lf 13624729795) (lf 1941693) (lf 704552) (lf 1044925280483147812))) (node (node (lf 10404098780955983101962) (lf 14094516378) (lf 3522881) (lf 9371900854828492554298)) (node (lf 102815948431523) (lf 57731139051561) (lf 837755296490422283) (lf 1053958868151484500)) (node (lf 1531963) (lf 2023651) (lf 8633913981795782049820) (lf 909811792090447884)) (node (lf 48933703852103) (lf 17249018081) (lf 102266124582956) (lf 101166478655530)))) (node (node (node (node (lf 2483134469) (lf 8560199086184591867974) (lf 2483134469) (lf 2483134469)) (lf 1728595) (lf 3326223) (lf 136350985551916)) (node (lf 6375612447) (lf 17181712600) (lf 3490145) (lf 8634031095177303195712)) (node (lf 11068532859376786243596) (lf 131407546245291) (lf 954865381221548043) (lf 1053965465221333078)) (node (lf 1564735) (lf 7986798679) (lf 139648446742556) (lf 999900282278887444))) (node (node (lf 10403094675) (lf 14564368533) (lf 3162407) (lf 1144030862041055284)) (node (lf 15235080355) (lf 59930162520101) (lf 3482023) (lf 139650862661696)) (node (lf 1466419) (lf 15906676909) (lf 125351037157387) (lf 8634103170363527299168)) (node (lf 106115624304824) (lf 9445854497302812229816) (lf 1026926274868150312) (lf 108863999754272))) (node (node (lf 10256777031044682629126) (lf 66526963769417) (lf 3359035) (lf 17046683700)) (node (lf 15302230181) (lf 131407143526567) (lf 3416479) (lf 1144037459110920264)) (node (lf 12819259559) (lf 974931) (lf 6862963500321660567580) (lf 136354877866086)) (node (lf 1876163) (lf 14093884496544902529118) (lf 15301640232) (lf 1044936279626416164))) (node (node (lf 102265051635858) (lf 1826911) (lf 3342673) (lf 8486511182484352008250)) (node (lf 102266125508770) (lf 136355080093924) (lf 1144000075715018763) (lf 8412724220483030745172)) (node (lf 11585104751532957843482) (lf 1859763) (lf 8412580074508629049372) (lf 101166478606348)) (node (lf 1486230763019452426) (lf 3195139) (lf 954857684640268332) (lf 12348686384)))) (node (node (node (lf 581639) (lf 14295916739) (lf 3277079) (lf 1053944574500094004)) (node (lf 35736342749213) (lf 7181492323) (lf 3424613) (lf 12885606464)) (node (lf 129754989961386) (lf 1071986469458690218) (lf 12482723851) (lf 1053967664244621398)) (node (lf 69823216705583) (lf 17114783975) (lf 1008900880973791272) (lf 828752501456273430))) (node (node (lf 7748434236364146507923) (lf 103367511432038939215151126) (lf 3391789) (lf 1026943867054456884)) (node (lf 1351717) (lf 13134604257418382426148) (lf 3252619) (lf 1026937269984591944)) (node (lf 1466531) (lf 61030076833871) (lf 15301640203) (lf 128657893703776)) (node (lf 140750441922744) (lf 1007675) (lf 589864) (lf 1044939574134423584))) (node (node (lf 1515671) (lf 16711950553) (lf 3506491) (lf 102260353335354)) (node (lf 15436406946) (lf 1908841) (lf 3539325) (lf 15704342600)) (node (lf 1107989974287270038) (lf 1007667) (lf 774704903586414620) (lf 9372063010803357253738)) (node (lf 1630279) (lf 140203773386943) (lf 16643981352) (lf 855785095410728998))) (node (node (lf 15944730714125) (lf 12913153249393488019486) (lf 3473749) (lf 125356808634426)) (node (lf 1417261) (lf 16644907236) (lf 139646432772107) (lf 8486529211176512684116)) (node (lf 105015911276715) (lf 958565) (lf 8412670146501176623132) (lf 111063023042572)) (node (lf 1925323) (lf 3449251) (lf 954857684774584364) (lf 972881985465417790)))) (node (node (node (lf 614411) (lf 1744981) (lf 3375389) (lf 1008911876090232884)) (node (lf 1335331) (lf 15369789603) (lf 3424615) (lf 123158187999296)) (node (lf 3288719399) (lf 7315742821) (lf 1026926274868150279) (lf 1144040757645852758)) (node (lf 140200686117051) (lf 13872496543863466164312) (lf 116553870114856) (lf 972878684648833046))) (node (node (lf 46732801187861) (lf 48934106603593) (lf 3178801) (lf 15301640244)) (node (lf 55528357437477) (lf 9003074085041039229092) (lf 3449251) (lf 1144030862041055304)) (node (lf 1387172460461703204) (lf 140203773485287) (lf 17046683659) (lf 9372063005305799114848)) (node (lf 1630403) (lf 1711434936395595868) (lf 1053958868151468072) (lf 828753601907441700))) (node (node (lf 1777813) (lf 14966939803) (lf 3375425) (lf 8412670162993851039802)) (node (lf 1400875) (lf 66527500755017) (lf 3441023) (lf 17046683720)) (node (lf 1581241) (lf 111830139851395718072385586) (lf 94568469331996) (lf 101165002031116)) (node (lf 56630687899719) (lf 1148553160883421374) (lf 1008900880973856812) (lf 972878685722574886))) (node (node (lf 10478164980977407000588) (lf 53332689952801) (lf 3408215) (lf 9371999934020294885434)) (node (lf 59926403964965) (lf 61030211084331) (lf 105557411659787) (lf 126458065109076)) (node (lf 855787295844221082) (lf 2007269) (lf 10469687324) (lf 909835981346619404)) (node (lf 5436465223) (lf 3195149) (lf 11543429164) (lf 1071965575314260038))))))
set_option maxRecDepth 524288 in
private def p16908 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7408e840c918b028c06b48c387160f420b4c3b702d20fba219c4330971207640e83a091830a5415b48bf891e133245ec2bd019522ee1f183d891730a8c45bc39b06e522d6183818f01be05f2231c84108c522ce0ce813502f922c60c781b2915f0a4c15948ad842208f411248a9842222a2455c27107a60a1424784e0915308f41e9822508ea137a453c3e90791229612888a0914711e426648a1842a08c244fc31f09ad22760ca816e913701ac0434897870a0a6c0fb8261112e0c5244cc271048a0a1244bc33304de0f3a258c4b109420c2a44ac45310821102445c24111160892449c29b062922460fb8260911f01ac131488d853e002a445c47909860e8a444c4750449221e1c283a2910b0dfc437429d853e0a74005407d84d601f2441c24b0445220610a826090ff06141e4487d907606aa43dc047046121e601f807e90ef10f40864875831e06aa439c41d083d217607583169063132c098841d02e120a6264839e903303ac0be468b826205c226bc01f003a135a342c4c9074501f600d8019013601f226dc4730745135e14a830a89ab003400984d5009a104e20983fc89ab01e4010448785420c52208c3270821072e15484868393072c0e48372885b0ca418d409d813a008c1ff842c89a707140ea441185360c6a200c41108011346098816a899f10fc425816a898f00240654003809e20c4001442b837e07820c0c405085504560c080c8822304541e38110897f0ca41e444b7905a0ada25ac32b022d12be1df8467035507160e281c306e5056e1f0882882a7054c1b5815a8003007c00043fb87660fea256c3b31031129e342868a809b022c0264409876e102224fc3b310b90c361da830c86130ed4184430b876a0c2a183c3b5060d0c161da8304856b0ddc15a42b786ee0ada012c0190049008600c802081a70054069404f8026013a011c0190045050e1bd814282830dec0a0414586f60512113c379044d08ae1bc822a84530de4114422586f2089209fc37b027d07c600f81f087430dd41d043cf87660f3a0b5c3b702d505c61db817082df0edc0b7416d876e05b21d2c3750749088e1bc822287a30ecc1e842b986ee0ae2158c37705610ace1bb82b2892f12fc24f4481897e1202248c4bf092d11ae26784b4886f133c21b4421899e1082208c4b708211016263840488d3131c235446788d2119a22cc46908b11136234844c887b11a421e442988d210a2247c491091d11e62488478884f124421344a1895e129a24cc4af09411176257849887e7136c1f9432588ba0c92244c45d091111be22e846e890b12b424243bf89ae0efa266c4d5077d12d626683be8963134c1df44ab89a20efa1afc4b506bd0fce258835e864b12ac192400387e6000a21fc37b087d0f4e1d983d290730df441c42bf86fe0afa1d5c37d075508c61c08230875b0df41d643b186fa0ec21d7c37d075d071e0e381e090e30f8c1e4486f865a0f22243c2a70015116e2248439895e10e2089c331022506de243845a835f06dc1e181ae809b00a4026486d8186207a435c0a3019512ce02980368817057c0d940278816009a02bc05702b9103e2078026880b101401343ef899e12cc1af40678006009c03383ee886b121c21a4869814a045a433c0a50191101e203802681c70074071448386ea120a432c12b0359218e0ca81a890c31374228c4cf08a120ee239846289b30e84264c3bf0976133c2664431895e10c21fcc3f908f112f641d828489070e141d04473897e12f2206c40d004d11b6241849109c1113e267847288830dec098814087a70e3413883d2887f04c409f443389b6136442b440986f604c421f40e581ca009c033843280a3004c013840900a110fe09f884b02d9107626d844e88370dec09f885507410ffe26483fe825b10fc09643fb87f60f4a20bc101025910561ff84c9088107be0f780268813105425b840883df07bc2054413898e104a1fac0c30bc10fc6061870c83df0fd420b804c80cf1324203400180ce106c20e83f107ea101c2368027000207ba215c42b0139217e26e84a3899e128a21fc027087e131c202485d870a0f4442dc817073d216600480c887f713641fd84cb89960efa40cc3851031212e425844e815b02b4057837287f30fe42614857870a111a422c845089d215625d8445899e1112429c38f03be08d2428c39506fa0fa40b083ae909f026c0d5444787660f4a1fbc44703560fdc231484d89b2212e26d844290930504415c3bf1056111a1d1c375074511d625f8474908f0e441ed484589b612e2421c47108fb136c23e42ab85560dca420c4bf088d0aae0028007055520fe05980f0907b0a0c41dc4bd097e123241cc3e1075920de1bc823f0422088a0c0c0a7014a0602217c12d085e131c21f483587ca20ce0c483c8906312b420b482f86ee0ae4416c3bf092e20ae25f84d08153029c0548372841b183c0c2868083fb07f4106482986fa0e441d7482785ee0bc41c9837283c706fc0f1436386620d8c412c18d0791208e0c583c8861f0c3c0794821815603ba40fc37507420acc40ec4bb092b133c24a481b86c60cc41e4481987420f4440bc4b90d33136c26c421984321bc4349c2410e210866122824b0dd1085e10b821900151a1e19085d48d0b1a1412282470d0d1a16342824f0d251a2e34c86a104861a2a1cfc375073d) (ReplayFast.packedGroup 6 0x4fa4f6c3210c0527ae0f082d28a8f09c4122854693d301ac4f3c135034605fa4f2c135034605f24f1c461035920be062882e93c304040a249b587c226d24efc74505c61b5a4aec7450646182a470c95d06960d5c47049dd8906207e40f84bb06b6246a4edc351122527661ad82b693af00e44eac2551141274e1bd8423085221041df8357028101ee135807a93a3091412786c0939f0314061859691f7210447d49cd87360a941b949cb818a030c2cd495d86ea257238fc38707121c7a414c3751051257634284ab06a225724e4c29705851c36123870c938f02f42e4485f866a0c1442f88c291f30df409a839506e520f641e88f6903b0c7c40e88f88f070c8c235449b91f21e0c24d4593818a030c2c9482d905a23e24e2c44d06a204fa4e1c0bd0b79235e46b822a934f00fc13689a71181270613883ce92f70e540b081548587077c16f824705852236108897a85870e8c260849905851bbe44682be8dcb1b9437749bf88f224524dec187137701ac04249b9826a0e6c0ac48c7918e0dca4dbc2e3128526d61c883d893470e1c4d149b38306229a4d8c24104961c32182c297066a0c124d7c183026a06740bf49ad849626ae01f897c895f026c25749a7893612742268479134e050a4d4c24b12fb0d3c4be4117830a045a4d3c35d0451269610e806d04c5268e16c83a08b7f030c2df49a18896113423c83bf06aa08a24cfc1a3133b0e641ee494d807e2534114468586f61a124cdc31f08d526661da8295063e265e41682b292b314244ac8536932b25c424f499385c6189a259c0450965136e1c284da93230624453470f849e091c387495587c225524a4c3891291263e032868a931b092c44183a493170df41f383c88dcb091437249798072019404343df83460f7a441c4bb089e220a1f7c3b5052e0e1c1f7897887bf0e641ef484b909613424c4c3b7119f0dec4674845832a120c42284d0930f110442a848292c3258426f498584820934360498384820934361498184961a4a4bfc2410c6525f61d1894f89761114227894e92f72354112491d923a0e923c7c3b30f1d25e625d83a0925b11ac25584bb108224b41d0497781360202451c8a3045125d619a873492e70cd437f4971866a1912359c245049e1aca436c2e510d92596108896491170844445496f849608aa453c37d114d25b6345884b087d25ae21983a292d30a5c19a830c92cf09c41424635871218d24b2c03f11170e244454963889a05024b0c4730905257e2c6803f0e0d257642081408f1f11ac25d84828813065420447858f1a1e1413f878e92b700fc11588d5028912c61bb84b092b30dec258407b813601ea4abc03f01361e124aac39107b9254e04d86ac8d8b0924125823d0d8925462c5831f0b0912c61da831f0961253e112894d86ba0502418c3b7106112c614a84b0929713241d24617876e0ed430b464b87660ed43254949848a1a1247fc63f063e191a44bc329112d009616c88fe801f003c0124943863e23e2256c3750959008e006802291830c7c46048ed82ca23b2456c26911590136009804c91270f944a1483f864e224a188c311107d211e1f08846895312a428448778036007434544d7818a0432254c32d0a6e0c7400c801d06620ca429d84f909ae031443b84a8928f04d40aa4945833e0f6a4a1c1a11209250614d8327057d24fe1b88158927b0f8c1ee485b87360a641684561807e22a22acc21504c51536152800a8a8f0e1442d83ce81e302ac078454386520a9c0fa83148a8315042a1854d018615622a1c0bd017e15822a0c5410a8e03142a1493b831624e61f281b291ff0e1c14988ff074124de14982d9074212ec24a83ef07720ac2010c0790041231e1078222886b0f3c40b83a2813b003404e405181160142071c0e3086a231a244c1ad050e123c232402182020082011c0790045027603c809c8083003402040258202009220cc277091210621fcc3f9074924d61c483a292670e8442a81408573237c15c49318866120a497c06b026a05fa496c351028124ae1fc839e92530a6415f4927888a0512020c079008124961d28295063e23fa491c385079d24860fb8314923f065442b491d8976246e222813e9233030c21f48e391c60e92200c0c506460ae2020c0230802010241cc3911071226e0c3889a91cb0c8c47248538422214a477c39502c223ba48bc32f0791245610882229227237c09f49118352243e23384e2921b06340444843846e210c111490b85320b4a484c36d06e202d2483c135030a05fa482c39907b521f643e83a492070f8c480c279051922ce0c188b291ff12ec24a82b091fb060c1e4483387d620ca47dc35b028523e614a82b0869f0d3c1a888d891a70e640d088d291ef0e141cf48a984d222a247ac18d0662045a479c253114120ae1bd882a91e30e4c477c3e9075923b61f48255075d23ae1ba824f04d61a123f5c7eb0efa03ec3f948e984ae0eba473c1010edd239605f82b8917f22fc142478388f2088a3afc33307a101d63c2878300ea1d7a471c4bb088a1102470c141089a13141d148df88ba1122415c82b087d237625d8445087d236e14a82b291b3089446bc14111ab113423d48d387ca0f72468c3b708d5233e09888489113222425548cd8156035a465c34d06b208d2083c37b088a11ac0838144919302c40598372918f)) (q (ReplayFast.packedGroup 6 0x23744434a8f848a24d2546c19507a52a2e03581a4857304c415c483d849e082c139883c95130e3c46582c681f703ec3e041c983920782543c00500121bbc0ea495b84da256a542c3eb11f92a0e1cb83dc86a712ac1a982b095030cac4c84a7f83920792490c3291241237e00480ee8367030c0d9814489af092c4144119865603ac0c28118856b030c098841a8367237c15a41b187820f1c0d84171830606ca0a1c36906e2055a03bc131063e03140b880e109ae01dc0a14a7d8086243253dc1cd14f3002c53bc2a901da29d60fb842c94e707340054a71866207ea537c329090d232605680d6859b0b340f14037843a00da435c8c901e910160468121080901e610c85d680eb01e403a45af86fe21aa244c26b091116762ce85930b5d29b60b18152819b075400480cc94d700240ea4a6984220904112482586622092257c26b095d1c2e098870a94cf0b5c0b18838845f08bc0ea42d1872e0a8416846ef865a1bba4b1c943103a12741a8896294cb001c10d8a6380de099a530c3bd14a30b945284a5f84d609a42bb4a5d808e243235ac18502fe039c35a417f801601b40bf417b82f60dca52dc1330076050252cc26b08d5273e24a891b92360d6c15a46378b4218dc05f85de938f131c0ea4601939e271c30043f187e21712264c4c91345294e1918a5281a7047c069482d863e20b20b8c13101c205c252bc0c30e3d27d60bd825d13e929561c0882494a7031440f414f86e6053c16a42d1867e0b42528c0c3103d293e19f8892949b0cbc15f4a4b842a2242504c33f136912ce10a813500da12ca4eec385064627723b2c381079111b6108838d07a609c411e846c85bb11f411a407980f20b743b2442f820210ba03cc0790ec91e961b48a08881f0234207476986f209b423547658ed201cc3b242dd80ee1e9216cc2d905ba175a2d2c5d10b4a03142cd4641817a02fc32042d99496173c16c85d294970b84172874085bb1d2416e874e94930b9c3a44855848e0e24174839f10aa27ba523c8c901dd29160f68260851f094c1474763803a006c3b14a4387ce0a3a520c29905d60afa141c20904060a0a51cc327147125ae0fb82668e671bf41298732903f207c1a6896a903f207c1d0497d807e09b44be4a3f81aa032245fc26b117d136e12284da947b0e1c19a83ce94770ca445349e383f20982209c24113c6221a059c0f301de02cc18a404d8826013251cc29b062d28be5178460946f09540ad4a358882235646a88ac946709a448a485d854221724d4c2691351243e4878a149463084411a89e108fd28be228816d826205b2516c45102d528ae1b7836702b1289e1db813107e5278e25d89e1889e245240cc18510312176195885c804300340104937865e289a33fc3b30cfd24ae1ca83e702c623a20f7c377126d041e00981ee820b24ac1dc8105020e278a495c46b0956118442089e103591e0e1bb878291ef00fc220472b84a608c2385c92b14290a1604d826b050910ce21988f68dc31cac370823f0e1528a60c5808885a70e6c1694a27853e031c15f4a2581c22272511c0e1021528760988a1c91e7011c4794a2184a62042060c0c1087d284e05e8a128cff0edc1da867e943f03e426848e7878602223f3c1950d651f063f388e70f81170e13485c2943b06540b6477b8f9a1dec08087f0814f029c0644a1b800a032250cc1c10015013e014804e8c37186c2f143f787ee04fa50bc15500b6057250ac19503552136426843e94271acc231843e8fef1fdc40383cd101528461b489ea941f0e6c4308372941b02f44b64649817a10fa30dc61b01c219224c2c29b0636219c15f4861826e21821f7c37507dd218609c800a87470e141d14435870a10d2223c195088e21840b746cf84de1b6a1fcc9850d9e0fe2505c667087e18ba504c37102a920c61bd8830930b1b8438582490e7d1b3e126824b0d9d195e1268656806706540b54031806200cc1b9496182c6055238fc8dd09051b9e1d084830e3d1b6e4b089228bef18cc12386268be31b6c12387248bdf17bc12682410be117be2fb82470bdd1ae64c286b9048e1b9a15cc2b9027d281e1c28a0587121ca24eec0c513b90b8e17182e50b6d280e0c781b494030ecc1da870493ff183c062864c93b702fc2e0494986ea25224b5c9db05651536151854c88db11b411b44df870a25aa26dc3d309b6137a4ecc2690c59244e122824b0bed230648988c08923124442089d9027d047603589ae81c7047407149e981be0ccc1834485830e27a213bc8d50451009e013848504ed25d64ba873c92bb2574190831f0c0927f60238255046127ee19a860893f3058c1d7499984d217f2416c3b51059223e13d888e92df031446dc91311b524ae2318140916f0b6c457481786ee26621d1c3a3102e0f423abc23d0d851bd6137818f12a9052e0a5817c8de7058c1d846eb87660ed43ab46e3871224ac41b46c586fe0a6445b46bd8e020c842fe43f98dea093c35f422787f2089a359c12b03511a4e34986c50d661af2366c26912dd1ad609e817c8d271ad434986cc8d6b1b8c37982470d691b36366823f0e251af637582430d7927de1ba846a92970dd44a5417f82fe04f609d813d001521261bd884893eb05f4188837291871d541908610916b0a5c19a88b5118527ce3a983210c1d27c617583b0922324441e849ef817a) (ReplayFast.packedGroup 6 0xdaa183c6d7052a21b42db427784ee1102128c3070d7d01ce0398a6883df238436941c7838e121a0cfc19f03060e64469889313ea22ca0c8c381104503d613584d880ef07bc07a88ed01ea064403b857504d60a34365407781ea189c0c885750dba1b4c128837702f20efc226843d099610740d0889302be1d7c2a18659031217cc03b86d7067e132436a454382be24e2128c0f511c20624128428b86860f6a128c0f507ca07bc18e876481eb07bc35b86dd0da609440c8828b03de15d455c86cb0d8609ac1228179129203d44ef834984de292a128c68903de150c369834907c222fc128819106ee08ec0bc882d157215cc36548bf863a23840c2876486931b4c2a181ef070205e441682530dba1b0c365826b12920c74470834913bd20b60c885748a8707bc12a823b14921b4c32c86dd074a12ec2228627123216da168c33f0a86078416846f5873227a20c8c1ef008e226c0c846c7807224320c8c1ef03221ade1f084bc8d0b07dc36345f590c205620c8ca490be904b60c98191040204b232dc047114117d60f78215073207bc02386d3039a218452e88e10be9044e0c681128c530db41b8882c8beb0e04118837304760a44158849d08ba113426083a50cb618a421f80c50be915ce45f86f5095d07be35d81ef0d6e278c34285730da615d43658627153623844ef8a79830a29e254dc03f02f2133423c88ad0d851a16495868493c726f40f7468593c61a1436e85750d96106431346858d8607bc4f186d3030e2a6c34288e114f2277a54dc2690d951a164f186930dba0e240bc86850c4d29e607589e493c707bc1f18279133d277e18f86d691c30c8c2f94889807e28d216ac47914d107be35d86590d6e23840f785730da61b2c16a857502f20cc4313803f0d86084411e8889063e1b5c4c8c1f703f515ce13682690ae507be470865903de0f841be88250da61b2c16ac5f3064609a40bc82d50c4d23860f78257051507be0f786dc906b0cc441a41b5831206d20f7c6bb03de09e436182110712292436582691302220c1cf41ef954a292435d86590da6240c3658269130205e4414831d063e1b5c0fb88911562083c0f786d491b3037c47a475786622642146c27905191b460c58a3a8d8f0ca455841ef8c4e04c40f74179876605e436f430784821b1a0bcc30704760a2c0bc86cb0eae1aea0bac29b02ea12fa183c1790d761b4424283068da30eec1ab83550aea189c01f88d882eb29d40768175157d1b0655e89e3001505e610a830702f207341d5c96b00da29e21a4c0eb153621fa0bcc179042a1cac4508255076a1b6436086c9151e074c1da86d107760ee41a484bb08e612544ef835282f30c1c4708ad507220f8412a821507560e0455b81f706e6099c09e817903a22b5c42348e191c22b6613c83e304a60a22470c03911c22adc183821507020e6409a837291c30eec1da83b90c8e1b6436486c1048a238245dc27911752b5e19f82f095ab0ed436b493b834224ea145c27905152a0e19583c8860f0edc32c416b872e2a0c1ec818f066605ac1ad830695a71fec3ef82c110152b461c08870925f061c4974acf848a03d2566c18d15970cc408d4ac992420db4448475f83061d7a563ca47063526864668946914726840a0835706ba228a25ec395097918de14f80a3057d1806300863693bf277c3a94a4994920b8e17186d305d2173a524c6dd1492175a3b5c0f90ed5216e0ea832d125116be21580a30b5e231442d82cf01960e6c0e78ac590c22afa45ec0c901ee135242dc0a3118a22f442d47678032007c3b346af8c2204ac3574ac3830a05f2560c12b0c1d2afe1b98abd843a086c00545c58482092c2e2485b8146216c065428b87c60a2a4f4c3c707820c740d189e513d20f6a55dc73d0eb2193c20c870895731a242ba809b0d95013e119804e896b061407584b492eb25d439b4ab7854e0aa453248dd91ba0e7a16ac0c51055071e0e382d4953b2a743ac4ab5831a163249ec39904f224f2416c1c905a9105e1bb882c882b04840078415082d24b61ba892c95670f74247826f05092ac619f8486955f065441d4a2f945e06aa41dc1ab1076120a50ac09b14292a561b78a9491b704c406188da919f09b401f88ce955b1c24134873c95572aa433246638cc6191a554c569007e1862331c567007e198a3aac755063e1d2a4a9c73b12a61632204c0b708112a9e0398a149357188c32784df832a137a1b5c5850c7e1bec4d5874886cb0dac1b2837110d52a961c486c294cb01140054a57847e2a924e0c38d138107ce0f98a6494470c845114a1185ca295a4e6c36d139921e6136887893f30f5c1a2476380321d8a46dc31f11b526861bc89a089370c7c24d42c387120b0a0f7c38703dd273610d8a1092df0c844b749ad826e273220cc26d13590a361f5828c809f1064027493f86d224fa244c09b091112f612a89f881eb12f449a40a5814a03d2552c269137d102e0c5840a954723340be40b581aa02d252ac33114a91e3e1ba878e95430cc443f491786fe245a54fc2eb11dd2a763a783350ea510be06c842e953707dc1e0831b06320db41ea8260953302f405f863e8d6f0ddc1bc86b6862b0d1c18a40e5803a039250dca1b00912a5e07680b4952b23240ac4a9385760bc2476c39111d913661ba84d88ebf067c49c434d85220d343af83169523))) (q (q (ReplayFast.packedGroup 6 0xc5a2fac0590be9190e2c388b10c8527661bc837b0c5923e60e78860916300fc37e487b943207ea3e3c18513cd045e52482f70f8d03ae0758116902f1cec34fc2690e0d0e8e19183a28bbb030c40b45a1831216821fdc271071a22c41fd459593b218e2264c69f04d21a42151c2ad0c0209a44ed859501861772017c25505460df410a88a110f626b447c84c9005d0fd657c83f50b312be605f80c50b452bde191859894570b245154143872a0df40a1815295eb0ca44c84af3842a2b7a2b0c6c30c4e1b7c2b085748b7716ec4e04819826a2062578ca7903460a2a577c39915dd23ee12a8850905f09ec44845cd86520c521d1c3b3018a173209bc137073202b41d1465d8c72186432e86328d3b07dc21645cd86ee23ea2e1c5c30b9919761db865c8c770c8c417462f8c7609a4317468f8d1e09a434e4593855a164a4b8c9710c8d121e1cd8861142e055c06a848695df068c4a34aed888a11444bc4aeb80c2243247dc4ab11f607e24bcc44112f205b2416c1f710592ba62b1826d0c59127e24f8aa508650eae0e68215075525464a8873708321c02573c3230bc12b9606185488d9f0854154c92111220ccc367413b82760aa2571c4bb098a1114228846706b127861ce89e106d519e61d9867895c30e243194a978542283a4d7c0df006524b6496834b06ae24ca154c2a9152d001e10a8006816b0a9405a436f85320dba0bac37f02e90e8e0d083a285ab09b416a419f833e26ba56fc485111d1d760c485428e1f294c2cc46e38306150a195c3810655195e17b875c86570cac4194655897612544724629849a1b8a120c6550482195a10bc37f042a26b410b4345868a18a214fc18d122d08c61bf8373053e08c2364c70f0d9126861cc8185034626844f24add84221d9a54ac36d1529253e0188048816b04dc05a493984a620b2318c2f5149906d61f581a1036916860d089388b3f168426b859e83230f940c8439f807e0d3c4a7839e8c4b27a431882470c490c560fb831495b71bfc37481df0d75185630a8940829723340a5499987d60f222cbc9990c0516562cb82690b292b0656085d68e471c8c2ea491392ea25cc489824b0df52b5e14e8abe94730cfc51c41c78542071a560cac10d59024e14285b0809f024c027497392e61cc2532c753063e1d2225bc377096d260e4c18a6495ab0e241c38714922725cc1918912958b19dc19185e68cdb09a43364ab98ce209a43324ab783961d1a059c34701652a961378333159125d6552860e92e70c8c30148df854e09a44ba42a78e1225cc38041f5854e237c0fa442d81de10b24cbc3e7075d07e61bb8996800f001c0fc8a62862f0b2c18b41f583ea10b2553c27b04c519e61db8678954b0c8c3a44723863e173a381c00703a91b661a38316819b0af406646b98d721c8c381823f0db12a8e48a85fe95370bac47848bb873222ea548c4951285272645c854d141d20a61c489c88cbb0e24122882886b32874553844085cb12ec239849505c908a61ac8228885f084421746558caa091c32e4a658dd2091c35d4615873a0bd22efc3210bc117762ee82690bbd184e30982690c29297e0c786b4948b0ed41ba899a944f14cc03e84ec931b04ac2ff45db84d6252a2c9c5930b3a02fc2ed4985864217aa1f7c21107dd242607389089107077c3fe476786f6289a377c1cf0ddd0a3e1f5828e86cb006c3b3417782ee0d92415c269131904161bd8104885f09a44414353823e10ba172c37706a50ad617282b489af09a426b4739876e20aa376c32713090da61b4862884a30944123824d0dd91c1639c82690e0928b616f894a8b9309a42e44a1f922a15fa503c03f14d127d62e582450b8d27a6122863293c7278c2bc826b0de1278e134826d0b05278637d82410e3126c631c824b0c591a3634d82690d191b964d886e491af09b401f88d6905b20b4450476586621d924e8ca2d09b925961c283d092930dfc196887092530edc1da867c921702f42db42d591ee00fc16a844a8bcb0edc1da85e491db2aac0a248e18b820b8437f43a3873205560af8154837f0a6448581bf13d5010e30c864f0746188a01bc053008600da45ac3eb10451d3609a88b48dab0cbc4194305860a09bc52245b392fa152a171c5b3049a170216fc2e305bd1a1e2e582690b8118de34385988b8b1d34190860885bf0b7c2db82e10da90b7e17482df0ba516e62e285b8842f074410b42e385c6073c17182d7053218dc49b839b06fe2b1231bc2e3065a18da10bc299042d18de17182d712520a641cd80c910b218da45fca650e5518de31b89ea91670f0c551436f86de22ca053c36f014d22ce1b388b2814f029c15f48b39166056214fc29f14c922ce31b80d690db221c2628467097611440ca8a91143e218a264c1c114c90c661db84c88287050c46440b381660c62364c9d10d9120b610a802f94c600bc1334747870208541b942178702085c50745bb93c2137202bc05702a916e62dc82450b7516d610b8231039a2992151c2a506da0a8c53282308b6716d412085b28d7f240c5034675876e1e0a2c0c15f127505c60ce81708ae709b44b24463887e118c43142d381aa0b4a01bc069006d150e0d08542874706541d144cb87660ed43a344c9876a19d2243c053001510d61388245086910f637d8487087a1cc2243ca5f04da160221ec39d0496) (ReplayFast.packedGroup 6 0x1cc2052cacd014a23d2074c9a5053629d407686c0813b0ef41828a3c811b0a6c53a80e9157a225a020c9ef028a04cc23386b310ca023402082690139102630e82690c3d0ec611f88528657257c32642b5959a0af449b429f83961732116c90d00721104221841d11b21342114c21511bd02160428acd00ca10220f7c3791145074623c8228835f0dfc4c241a986f623420cec22d03a905e62d281790c82272c2f1417d833a057c0d741798ba21904303416d90e621e207cc18b06fe0f9443740f587ce23a2055c39313e1012e07a816d0cb2012c07c86df0c4e01dc05585750dba05f40bc818d03a6252435d86cb0d8e26a20bec131123a074c481821882f317cc485862682db03e436f80ab090a15d207cc04b0dba0ad431380ab0aea012c36e84830976111407c8659130e00e448685f30c9216da07cc04b0dba03e434484830976113c1bf80ab0aea012c36e832d150a1b2c0e986bb0d9a00e444d40f9815615d407c818f032a05b207cc0ab01f209f402586dd0906131423385270a4a12b4498883b0352048c104808f030103e602586dd0906131423380f90b6e012c0d383cb07da02ac2ba8a11015615d435987e7031e05b6497865881f3012c15a86dc815702ac31340e3877e271426c40ab80961b7405580e281eb012c16f86dc815702ac0e986d281c70b7c02586dd0d7609b407140eb90961102071c983073d02ae02586dd055a01dc16f86df090612e434c80ab0d9603ac4b28857066609bc0718ac913bd038e02586dd055a01dc36f82df090612e434c84bb129a1aec05586cb01d6215c137896504120e0452985f30662131423384a308a2149440f80bb042a2244440855910661b0c36b81ed00ca1a2413a8295061605b407181a881d7012c15680770dba1b7c16f84830976253435d8a530be60e14075881d0dad03ae0c7832b10320742055c17900960ab403b86dd0dbe0b7c24184b90d32294c2f9838501ea277c055818f10322772055c04b0dba259455288568097189c49586cb009603e436989570dbe16dc06180ab02e21b0c32c884d07a502ae07c86d3015615d431385b70186255c36f892b0d96012c34486c307a61374271844508ce05143598039076102ae038895712561b2c025856112561b2c02580f90da60ddc4ab86df02f2095442884bd0d120f0404d84af0c42277c0f780eb0cb1012e0c7829f0cb2255c0b88689026a0e540b1892b128e055c36586c30096102c1d783c302fa02ac23685b50d7511b636586df0d8609c41c6823d042208dc49784810aea1234142440b92ae1b7c138838d009603e436981790476095402a86bb04d20844313823708fe25343c18575076324342f9417187d205840b8429f831e255c36f81950d12189c1f4892b0d96102c47d88890d8503e60b1892b0d9603e40c786c3053e1a241f4840b11f6189c2ba81710d7600fc51a8658853f24ac36589570dbe1b0c138838d01f2063c1ca8163032a196409a894702ae012c14f823b04aa1aec108826910850a7e1d789f11165074634481950cb103e64ab86df12561b2c36183d309ba113c07c868910a223ec11d8a330d7503e64ab86df12561b2c36183d309c2123c271846704e20e540b180f9075e16dc11d86b3050a17cc14f857481f3069c4ab86df12561b2c36183d309c2123c13880f90786074435d823d11520a1401c85751516020a0e8c9570dbe24ac36586c307a6138c233839502c609541d885b703561acc04d85f314fa15d207cc92b0d960e540b189570dbe218c34480f90cb204d40ab804b0d8611b435d825503a1218e49586cb12ae0fa420588fb0ac3158435d40f992561b2c4ab86df13d6110c22f8863142a15d43138131027e1b0c54684dd08a213444bc80f9031a17ca4f5c92b0d96255c36f8699151a1b0a1d6c3930759255e31389eb0cb2288c344892b12ad288e0b0875e92af1b2c4f58659026a068c1c883e1097a058c35d848502b6055c2ba805512ad222635d88890ae927ae31383e100ee058c0ad823b0d8628dc35d892b0d9616dc51a803f0aea27ac3248a11853e17ca4f5c269127726fc225490f82c224ea310c6c3060f243c54642b580ee0b7c36f86d30c4e18842f98307056a02dc38f84b50cb1277632c8a110b6d0c1e03b86df070a1b4c31389df060d0ad603b86df070a1b4c31381190cb20ad42db494d889e111442dc26d1299116e095845a8c430b7c4ee45e987360a640e781d313d628fc42d445b817a288c22d86488b3b2bfc352435388ce113422c835881a7031c00540a181420d4c06c80d28b27164c2ce8621017a17a2526c2eb1499270e352858501361cc22fcc5f9138618aa484c9ad01aa2422583c381152d0d361ad89af069923061f588848dc3031409888c084a3094437046d9919a1b62582c5fd02561a42581c5c7131b263434b41c7867e071a4cbc395132d0aae09c82aa92430c9c4904b0185be12b21d6c2eb07592bfe2e7812b0c092bf61368a3095f7039c05a4a7d865e063415e811a926f073c53e893695f30d0c4da4937926e002a531c37d07c22092503c26d140d28660fb86ec93b70cb414d831493a327441e84985864e22d2490c29b0db1237e0fb8a628f4b295c2708a8c893f0b7c24f882f14ea063c41087a491630ccc46f8231853624820e8c21503a2218411846ab930a1aaa18bc2a11042)) (q (ReplayFast.packedGroup 6 0x18e4012861905be0e9425d80010ac62ba4261848f097211f42278073032e00f44b38632807b0e14012862d0a120264319821114d209c421a803d046e0a0c083407385be0e9425c869907a618ca013c647004a186416f83a5097600042b18ae90056177c2628467089e1144099832d06fe18b4283850904fa20cc311816b0c9e010c26f8aaf032a0ce419d82ff012e05bc039802682d724f40cd88748057191c1da8a2c800318cc30c864702660ad42f080e1036201c416f83a50976128c22883b5065a0dfc012862d04220e2426b8639116a188c0c88627044e00040218829012a09e40b5864480030e24012862d04220b7c1d284bb08a212e432383b506ea0ccc102830111760fcc327802b09be289419d827500010646185830906b60ccc01988bb0c9d04ce31f863307122bd4323806985be2072012c39d03a600940db832900d202540c88a55014501a63278025036e0e74099806903961b3a0dbc1bb036e193a0ddc90303a618fc32382df0c7227a4492419f83be2882012c1d3004a18fa08bc18f120d0096012831d042a158c1c0839d055a2b9c47f84b505be20b444880070c3208ec137842b074a2a5c26182ed091e045c13c88331355045e322862705be18e4142862302be220c31940258ac60e04012864f022e188c41a82df051a067c32e826b0c7100962fb8215110e12ec24a8381039a074c31f8993128600943238a970c8906de16f83850c8e074c40e863e8337158c04a809b120218e208bc117120618e208bc56304d6026c3198095151e2b3c262826f08ce06ac0c7899c812b0dd4283850907960f8c1f286390c4606ec4f482df074a12ec26184c5091e119c08b856304d6026c142887d050e06b413780950242080420681b70336234410a889103a623fa08bc11703770f8c4d8862d0c720b7c1d2842f0c6506c632388ff056a177a099c2df0c99045e02388e68227026c43e83a5031e2acc261410f947220841b48a468217195c4194087831a021c08940f985fe02fe0ca8b008147033c051859d0c0a173c31f80bd022d028e05f80a307ea03e42f0810b139e12ea085c3a1071217fa07cc0a3017e03e4085865515c20e82085c0a3017e294a07cc70f0b4502fe16f80a39582033c0bc8116809b27b439b402387ca2512010c1e70095003e02587dd001e1f7c0f3842b0fb1003e21587dd0fb2005c0ff81e90faa1db43d587e3003200841ff800f0fca048c203808b00b21e62010c02300be1e22007c76d0f561f5400787db0382017c02c87890f3201340518021057a1efa007c7dd03fe005c0dd876d0fba00643d587d5017e1efc00783fd080611a4202846f03e21f5c17c89f90fc209fc0fe40bf857a0bdc052c255138d028e11780230f1101e605289e3137a028c03c85c30e0a0b84085407993c626f455c8687014601e415182b9021d01e634380a300f20b8420440a38d0e2ab40d880f905ae0c1419480a300f20ef426481330fce065405f846108be12542288699069a0aca182c1f7014601e411884110666037c264812b0fce0654230891108a20d4401941b1860a278a07cc9e3137a2ae434381b105c210e403c812b01ee286407c8aad08c6165221cc0790e0a10260ca8a130c8d0b8615c85948547028c347410b8ce609a433340a5814a0b7c5338816814b165415189e3137a2ae405286870536028c03c83bd017a1924224843914ea037c085812b0991029634380a50573028c03c845b09910a8e15185950266278c4de846d00f10a8e2ca8079077a0a8c06282e10572278c4de856085c3278c1708305937a2ae2170c079026225bc34280a48547028c03c89e30d1a151c4de8685060a133c22d85748363028c264410f81461022020c12b017a0ef425d84c5086e1114020810e81f301e407b82a30c0209a42fc40a3814606c416f859713c601e407b89bd07760ef407c85270b860e142cf8a530e3e17242fc40f985c2028e0d882df0b2e278c03c89bd073a028c31783f9074a12ec22285c30c9202f423f40a3893e028c07c40c981ee0af42f440a380f203dc42c829906fe032450780a3019a273224fc9e301f20a641bf839b0b2e01e407b89bd03620e7447c8abf0d2602d4079815f093d165e2c089e28a8f1cb413486f681f31a1c07c82e1836204cc530859481f3278c4de8ab913c603e455681b100f2151c39a82e1090612ec22286490b29151e4f180f9155a22c40d8826911c2151c37441b18b2a06c440b89e306fe062c1f4886e836306c409945758b9216f2267c72f04d21be20d8c9e3031606c445388168363205c03c80c513c626f41948ab90262029407081b1031e133a0d8c1610361158633082690cdd149e2d482690b4d11fe50582690ce511b606283bd115e1274226843f1571029638082690e6d01e64f180790b2e0474052859706c707dc53843058cda197a043c08701be263a03cc30506c61a7c03c436380f2165c23f8269077a18b4528868680f30c1439d83050b2e01e44f1846d07da0d8c447446d890a278a03cc59708fe0ef403c861314a216a203cc3050b2e11fc4f1846d077a18e452880790a4b1b1c471447f93c60ad4099446d85be205a182c3050b2d01a6034821d12d50c164f1818d1376278c531830488170e544b0430593c606342648ab9060a09a439e80850c710c160c6862d010a1c22099c6fb04d2) (ReplayFast.packedGroup 6 0x12c1238714817702ec12782450d8502ee03c823b05be228401c86c90c72258c0e980998e1a012a049c4410ce1020e21f8670810300142da870280f700fc024c0c3028a06cc0e8844a808f030c008403b892a030c48d4011800e00c40b885ab002200e42d1810b0b9623ec0414031806216642d1810b0b96004401c85d71352170416f8a53012500c600385a3002200e4018844102fa16aa018c0110072042c2e5844b08f200c40e185c0806311342628381000e06242d1803b0a96042c2e5826b002200e441a85d9076606dc0e987231476065c2eb40078076152c08585cb002200e42d8809b008e001c0188637010201ec0328049088a118408b81aa8093168c0238031002200e40038637030a0c740244081800e011c0188637030a0c742d180110072108c4208049828a011605b811a8063011c0188099096a001a018c10b0b96168c0088039007617044d485d706fa001c023831d096a2bdc0fb85cf0dda0a6c1758049062a0e4401840078076168c2d8810b0b96152c04d8011007216ac38585d9073202040418045000e218455b40818b46042c2e580110072011c39185c7146a06ea023c10b0b96168c01d854b04d6004401c8047131216aa023c5b10216172c01d854b002200e42d1826b13a601ec032809b01020dec02385d5076a12bc082818f120e1662023c0470022011453d40478b4600ec2a580110072042c2e5826b03de170201dc10b0b96168c0088039137a011c2e0803b0b55020e2e0803b946a171a008c10b002200ec579808281332bdc049c1d30b9d00ee00880830216172c2a5803b0bae0b7c4508215096608ec2e383a50096130c24780990bb209c40be8092813304d41c083990346285c0e280ad001500ee4ea8082802316ac1db80830702168c08585cb09ea13cc07f85d705be040c1d288e3097612e4261844508a2123c096843f016e00440e985cf01760fd441a80870bb2152c1c2826b0bb600ec15787670b8e012c109843512ce136c41e81290132019a096c08301fe175c08182df0b6204b40e980a2825b042c1d284c508ce130c24785ab0b46172c27a84f301ee14942a5826b01360a1442781ad025a0a1a081c10b13e903fe04188fb0106074c2e785c7009616ac08585cb0b6203fc486854b01360c1c35b85d881ff020c0e685a30b5604c42cc8af707ea04fc224845d116e08542e98b070dc21752041c10b00f2168c08185d70b82020c2e584190a9616e444d85d705be0e9425d85a30b5606a42d185d705be0e9425d84450b5610fc05b831d0b6214942cc80a30c6e21b44a086150bb20e6c18b81c68107168c08185d70216172c2e084190a9616e403c818b05be0e9425d844508a204742d581a9087e02dc0438599010603fc4c741c3915a171a081c5c10b46042c2e585c7020616c40e1854b007e22b423d844d02e223dc2d541c3820616c42e085c70422012c08580790b460dec2e581c30bb20ecc1c68a5709c21b444de89c10baa16ac266813105f60d7a0e1c103121e16c2081c5c10b8e042c2e580790b4607a42a5889b0b5607c405b85c70216172c2e0804b0f4a17642d183b700f207a42a5837b14c616641fa85cf065a29042e981e303be070c266810302c61fb20f8c5ab0b82042c2e5804b049201e42d1893b087d07a604d803f115a11ec2338429089a06b40d58977082a05120e1c10b0b9617041248079137d06760e1819c82970d9c0a541e7870220ca0e5c2a505a506d614c8a4c835f00043264093849e024a0cdc37f15ad052e1b08a94829305240a5410b8336152c48185d91256175c2e3838505be042c09a85a30ae617041c084b3042a27240e9829f0b9e20742ea410b9206176449585d7032e131408585b10336152c2d583530b45066e49585d711e6240c2ec82df032e12ec2d1849515ea17544a185cf056a042c2d88599137a0b8c43685aa821724ac2eb804b0b46042c2e082530b8e091c0e982f71492043e0af88088217042c49585d68217087c17185b30d7e0fac0c5810b0baa0b7c442881d0b9d042e085819b07d624ac2eb810f0b9e0dfc19381af11fa152c46785aa821f043c16f870e821f0b7c1f58189021e06d440d836105521762085c31d0396173c3918af71502175c16f815f0215072e18e83eb06fe009447e88b50c6e16ac2a5828d1432276c0e982eb0b8e170416a85d68377074c2e041b786f611ac42484bb0262065c2d581710bad066e1d9828d0bb1038e1ba80e2832f0b7c241416182c216820c8c647076a266a0bfc3e107222bc2015c1a112f5008e19f8397004600aa0bdc25d02f505e635785d882d71e341d4879282671d640ca86ac821f06245414097830a1d3204ac5410c02026c2c9407382f21f3a021c26d073d00f6358873f01361642015c37f067e0e5c087402785be0e82012c37f0da90006012862d000201e431982df0c52189a000c903000218cc01385f7126a12e434c813304620ccc3278043124609bc07440278266189c319832d06fe009431688b515d20b7c3144001804a18b44bf8025026600044de8ae90c8e0ed416f837f1296177c55080950c9e061409a80271586039c0e7817e804f04d416f864706fe063c219899504de1b140e789a5157a034c484400185be191c099837f004a00042b18ae90056177c0138639007a193c04a8399106a044c311403d804e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ee3e080fb01fa1f12077c2230af1034e21587fd1006034c010880881a71ed43be805900be1e843c884d50fe61df407b81010fd6219c3e740878366032a03fc88d012501f646a8144803f0e54379401d8072021a00dc273067a1b6a00ccaf5003201f416f853b0036227a00cc53b00fa0b7c00c801b894a11cc03f401980fa034c0d38019003614e41cd85370a7e0a640cb84bb08a2081409a807d137a1d1c29884ed0a5615cc000401b803e00744b4853e8033006c00e81090976114400c818f034605bc28b40198a6e03bc29c81090976128c228842101a6007c00e8019025a0a5c0a3830b06660c8448284f907c6053200cc53701de14e408484bb0946114421b842101a614ec284810d00320a5c27c86f5030a2b440a6c2b5144d051e00f801d029903be08484bb08a205b40d1817b01de1b140e9820f00fa068c0c78069089e114400d801d120601e4111816f0a1d03be03e816d00d20e7400e80ef028e05dc3f4890304b105b608484bb02da114421b84210033006c00c852b0a761424086887910ee13e4276851700d6241a0b6c1d30a6d03be08484bb08a204d40e9817a81a701f40b6819701a6142c290817d01dd034e03e82df02da14840698a4f07420e1c29c40ef837606d41bf807d02da065c16f8521073a14641d281c701de08ec01c8189065e22844cc83f8837701f40b681970a42070c0be81e90376142a0f4c16d0a4201f452789a30a7106ee00d801d037613da0e1c07d02da034a0ddc519018625b20dac07d02da0b7c0da83890a5d06d61d0807c82db05b4290417b8a0a21dc289416d82fa05b2086c07d073a006400e8321021a00c605e803082db145c25d845110ee000403e414d852e0c32096c64710ee1452084c07d01a70b7c03fc069074901f60e1852100fa01fc27c407d80fa1424058c0bd002101f6284807d0256004203ec1f10a7a006c00c801d021210ec213807d10f2053425e852a80ff034c096850b025a01fc29e80b10386240c1f084e509fa13fc31c818500fa026c3b284270a02119443a81ba825b034c29f807f0a7a0df4481839107c205b4338818513ce27940d1813514f2267c12e817b025a102c167828a82db14f41f084bd02da01fc0e181b50a1a143c03e803f084611d44568510836b12a429e83e106fa21fa0b6c07f01a614f41be80b109de139c1f084a910fd01fe0f880d30a7a01fc0b681b50a6a229401c81fc836b240c31c89d7038d05b603f801b003206d4481863902da1bc20dac0d30036006429681b508ae109c43c850a836b034c0f4407f81a601fc29e801b003a01f420f841d10ee05bc0c781b50a02142c0ddc07d0852124c4aa826f0a0608f414241b581a614f435b850a80ff14f405881c3003600640dd84e904d613fc43b8457084e21e403f89d70a35034e0e180d30a4105b60b6887681a7006c00e81b503e201f420f841d113a034c25a851683e302c427641b58a7a24ac29940d38a76034c0e181b503e20802102c01b003a145c44e85208403006c00e84fd113a13fa0f8c1b501a621dc28b41b581a6007c00e84550942227c4b485390a12145c29b853d003600741978a41016e25b20a6c3e70a65034e0e185210a7a0614198898b029a087410d80d2829b0f2c0a6853d030a0cc44c5806d154d053629e81850662262c0a68079039a034a0a6c01f003a14ec06984b1039e14da069c53d0162007c00e84ed0a6614ec513826b084a12c4250853712d2034c0da40b18a7a070c49589bd016103be00d801d09f6142c50684f6816302c400d801d01de14fc2908517088e0e3429840ef816214cc29f82710a6102c60f880b101de05344da8763062603ca0a6c0ef016207c400d801d029a058c3d3414d87220df412d8a4681df02c41c881f106fa08040798313136a097452340b183e20e441be801f003200743b8836501e602c44aa884704ba0c3c1888ac681630e4400c801f003a1dc4079836506fa03bc52380b104ba1e04504877714fe05343bf876104661dd44c684f08403006400e81630edd07fe0c689ba83e307c410a89fc83fb071c28541f180f20d8c29d82b5003e00744ac41e990ee142a0dac1b50a71070e0e1853d03a3095c42841c7912a21da0e1c53d038612a44d941c38386145c28488770262114c4208a8109f227bc27a41c38386006c00e853309da145c29d826b0a1220c4190875709f1070e1f4837d0385071616580d68387062c25483c88377148c481851c836f0e74051408185be0202050c2c10141024e0498638836721a408d412d90d6068c1ed411787ea1812085c94b06ae042a041c0830c71042e09f8000820b299415a89f281ff02f40618604817708fc025409d85b6012a034c983013a02ec0e980690e420c7c38c406980d20b7c3c78725082e1c6a05dc903043203fc01c806905be1b24312892d063e074c05d41038d86093c3884099813201da07fc23b114102ee0258099849e026204ec24700950206529800080d302ec1ce890300d21ae42f880810096091c0e98716810308ec1ce80690d72228401c83bd05be0e140cb84bb092a0ac41ad89330c8d01a6040809d070a01a204ec0bb120608ec16f839d04a2228401c89630c6a01a2040c0bb1206260c04081d30096091c38d40818476260c10a8381032e12ec25c84a30d32027407f8217135a020453940ff83a6) (ReplayFast.packedGroup 6 0x1dc01384bb088a113c00c8057000e216c32340079206001c01384bb00f2291202bc9030106001c03b807900ae0ed406a8ae50c8d015e4818083000e0ab403b8027035212ea00cc9030106001c1568077004e12ec03c81a9076a03542df8646800f01dc16f80c900da001c0408000800f0e740d78077004e13142338903011a0e64348806d0de2026c0d581ad0242063c26084990976111425c82df0032296c38080070dfe14a414b8b05070e015c332843f0182064c3b380b901b20b141638337037a019a02bc135030a26840a4805680db020c00085791206020c03b80270976111416f801900f20dd403680e7027602d423540e7873201dc00c81a3051601dc09a81a307320f0c4f280f100ad01b60418399004e12e425d801901d2068c09a87c71586039c036819a81d3111407480b702720a442b48589021615fa074c43f0ad10206034804280ef020404180270976111400c83990c2a02dc000843f028a2aac118817507aa03a200cc03100ee06d434280270976240c03c837503221a1401384bb05be0064548870080331a1401384bb089e125416f890300ee00640418079106e010c4db857c836b020c481839d003201e41b540d587720ed406a8646835301e41ce837508d60c7c4a881ae82770edc1ab83b50c2e198c0a040c992060b7c04180c881fb01a44be4081804e12ec2228903011a020c21e8081000206d40038a7901862464555892681931b940644083890a04ec04182b501fa07d414d890300f20e641bf80270976113c4308981118d03f601384bb088a00042fe81c30cc9020e04180fd004e12ec22280010cca1b1c22040fd8bfa020437d4083873a06bc01384bb08a211144818079010602dc07e81a912e619c400e8092835326a401c890d036d03f601384bb06ea06a4338846b06aa0b7c4154083804e12ec2228083004e12ec22282df01fa04fa09dc13b056a04ec4818485038d00661268018838f0e740e381af05be1bec33b81e90e61071e16f839d1252071c0d7831f0e021cdc33e81e9849614920e3c027097601e44fb413b86ea240c03c8027097626f409d81c712ba11aa0e3c5e501020c6209dc9bd1252240c4de8375073a01e401384bb035e11ac35e817b038e04ec30580270972171414b810b0bfd071e01384bb088a0e744de81af02f6070e3248010836f02340db41bb8bde010c2ad85570762154a0dac5fd0bfe15cc2af41a18976009a031c06301a5055647782cb112503ee3e080fb0ed61dca039c0cf00e504e61ce8630809b013412586bc826f0b7c064c5850002010c37d408d8eba1604371808d03e60e640d080c90702085409b81390702057c2da800b090e0aaa09cc21507020e6434282291192014c09c815c8193240c16f8027097611141ce8155158a000448980c9022e10fa0aac079004e12ec22782df06ea11ac17283b706aa1b94111865e811b074c481839d04b205541f2837f065a208c47e808c816b02d42b383210a9d02d609880b513de0c842a440b580d202d42ab855507de156a046c39d011a0bd20d3c3210b1506061ce803105e9055648181d3073a1a4c16f810e82170e3c56e40e380c617d206ac2df01c503261de86750df6010c2c240b58aba010c2fd403183a60e6c05a813b000206041bf8299026a0dcc10780c901ee009c25d844f088a0b7c1ce89030d0a01e411186bd0062042a064c39b016a0dfc14c81350192055414c80c9073602d409d80f703a606041bf813506e6083c01384bb089e11cc1ba80d5157e01e4076822314021af425540c9819204ee05a8299073604d43a381a681ab0dfc14c839b026a0dcc10e89030336035409d8344834f065c00080b503020b7c4de85fd0086157a0cbc39b053202d41bf8135157e031e0638afa8303074c4c140b58002009c25d844503a6023405a8241087e02dc56682e3017a17ba05ac001004e12ec222839d030210fc018808d0002009c25d8181088a10fc05b81d3032e01e40988451065a0a6415a837f073623e44818abf116a184405a89af0bd5065e0008027097611140c0843f011a0ad40e9844f032e2a8c2fe4181811a0ad42f381810002065e1ce80308303000404681d30302009c25d844500f205dc0c588c08303074c332802709761114000844f027e0d74111417b8bce0c8433e408d83a6260c0e9808d0cca05ec05b8001004e12ec14c88f906fe0e6c2288abf01aa02d406f84d1031e015a0aac0b5157d023601384bb089e073c00082df02aa02340e980791206010c2c7415585320dfc111820f141d023616f800102f602dc021818102aa065c046856d10da155a0aac29902f602dc47c800106fe009c25d845107362afc06a80b501be13440c78154832f0a6447c800102620b7c021837f07362afc05a80df108a15142b588550aa2023614c81cf06fe283c47c83cb004e0e6c25c8699011a2afc06a83448303000416f80430ad105ee0e98001004e12ec2228103887e23b2013c02705be0e940bd83891206040a0bdc2df090628140134177828a00e4486843f0b5604fc1a88027087e194421f80410bcd038e071834b06ae106a0b7c37f129d006612786f080070064001416d803206020a6c019081d019e00c806680a3006402841078032041a0a3c3d704f504b615e87ca81df113c077410d875a0f045204109925601e207ec35d1055)) (q (ReplayFast.packedGroup 6 0x157c018804182720a740af8053029500de0198113002e02140088031023a0ad433f802709721a6425d844500f20dd4000806b08d60c8407485c480670e740898017010a0fb4020832f006600dc01384bb06ea11ac09d867e80670104042804d03a60ad40198690809b010404282b5022602141ce81af004e131423384bb08a211140198071009a0d640e98708809b044c04280170082013404740338226021400b8041009a0e740d7821f009e00cc55489a90ce101360c2804c809f2aec2c7404d873a07ca020c39d002e0044020804f035e1aac07c804d0d7a25f402d817b137a069c2af405b804e131423382df0fce02fc42282ff0c15013e16f80410f1e005c07c80788083005c01384bb088a044c042801106ea230c02d846b006f074c03c4017802e0104042832d073a00c417a80a7006e013a00bc39d00220b7c0898085002e0104018802709820bd4218832d009e1bbc05b81b502f20372027c08503a6044c00b8041118600441ba804f004e12ec222846b00b70d5c1da860d13de192a027c1a10776230c2c787690e11010600b808502260ad40e98069073a1c242c7897d035d005e02d808504fa044c16f839d0082074c1968017039e01a4018834103ca0bd454382bf014e0d9c0cd805306de020c02780611029020e16f897100860a9a020c0850302016c020808504fa044c16f885900d200c41a081e501f2286c0278971054e010c00b406b8c16192433e405b810a0094020805b000201ac1de808300662aa4445866a80670b7c24184bb08a2111447b81310b1600cc2b84083810a000402082df0906131423384bb08a211140388083011e0212035c0850002010402d82df0906131423384bb08a2111403580710106023e0e986648107074c1ac869080e3074c2bc406b870a0ecc16f84d9090612ec22883750ed2162c2b88569130e287405f884504420c0c0b4405b810a010416f848309721a6425d84a3076600ec0cb80c700b61da42c580970b11016e042803b018e000402083bd01fa104c2bf4041810a01c415a8017810a0e7400b832d002200c417a82bf014e0db41b386ef006e014c0a5815f00b6063c041815c802f0214196827d01f20b7c24184b908fa12ec222811300220e7405b80690062078c17a8341002e286c02782a712e204fc1ae80d300b60f340dd8571008203ba02dc57105be120c26284670d66157a027c6db102a20344098795040e016c02787a2802f044c0428031068202dc13e82df00d606d408786db095a1fd440987bd011e081c090801702d9043e042803105be120c25d8445070a0ecc4b881770e3e05ec26c40f983a6021601d81670b0a03e40e680f9042a021403482df073a045445f8253028a0bcc08780a2822b0214089803b09961cc403482df12ba176a07cc16700d200ec09b408582ea059c08a8085007607a4017803b0b0a09b44f04085807619dc0b3811501f200ec16f8483097611141ce8585035e061c47b844107d61bec01c808481f30b7c241818901f2061e01d839d0b0a06bc57186a482ff2b8c32f411582ce045401d839d0b0a05fc20c81ae82ff04540b3803b0b0a0b7c24184c508ce0e740178677142a1a9417b80d382be034a0b3c167023a05fc0ba82df0076000433b848309761144222801c82ff00440ba82df090612ec222803b137a03e431f86490c0905d6089803b0e95059e1ce80a3004e12ec2288445007618fc00e81ff01f300ec33b403381f200ca08ac03b0e61044e02b81130076240c3984113800e074c08a8113000e01a410f82df007618fc01785250ced044e01d85850076001c0348399043e0b7c000816702260f0c38c802f071219dc46e80b71595059e046803b0d490456046839d00ae028a035c06b030e045201dc03b000104961f6817481cb062c0db40758e7202dc566402f8392031c37d8719009600bc3a081df071e0a5c0f181e90e620ed410a8adf0b0a03943a482ed05b20b0c475833300ea0bf41ef87c704be203a072c74102e205fc092834100ea1eea017c1e9076a00bc072412594ba270a072c749004e12e434c84bb0e6218fc1bd8719026a059c10a812515be161452c86b501ca068c3aa41e980961c640de874103be0614198898b0352078c17682d9068201d440941bd842a07340a288be818f07240e9804b018e06f437f829712561c1c00382a703d106f61978185032e262c38340c78392074c0f8813503ea06f436280c7157906f60bf8341054e0e5409a816315b606f43ff41f5830a1c1c00381f387da22120f8c04b03a605c43838197011a1bfc153829703d30b0c37441c98e8a074c380403b804e12ec16f803b0021071e2f0803f0bf9007621f8441016e0072041c083119106f60418a7e836f020c25f41b5810622d20d4c08310e1064e04181c88323020c542414f8106053a0bac0831049052604184d2828b020c4d6413b810621fa056c0830159049604188b88153020c054410b8106209a07fc083079103c6041837281d318442ff860304e228f2073c6bd08d5039633b8a5f07a5035604183eb1049032617888ee8183284c0084091890612e434c84bb08a22874422891f017e0244092820901c902d60418aa0810b206c395408386fe0e041e2808183aa07040fd4077835e03fc00840758e8a0cd43a5406d80be01d202bc1d3000d00660c68084800f) (ReplayFast.packedGroup 6 0x1274226843f0dc6010a009c04d003602641d980dd05b20bbc009818900020a4c0428011025607e418e81e301fa021c3e9401b81ba0b64177801314ba002a009c001052601dc06780b9035e1d6c15981f9093a026422689bd087e010a005c0750036060c00585430099002e00d89bd0026014c03c803106f2002c1d984cd08f2021407188ac803706bc0218031003601841db800b119d006e02183b7002601e4018837900160efc2268459003600740d7401b8026006c000804300f2002c0d780c70e71006e005803106f2010c0098079056a0edc0d783bf089a025a009c01b00ea06bc018832d0322010c00980b10109006e0d7807507d600c4000801b00c202fc0218191016a0ca406389a700b502fe00d8099010a06bc058c211007209da00dc1af07d600e406a818b137a039400d804300b6038450180ea80eb06bc03a80bf0062026400581ee80eb002c060804d01be06bc4de804300ea030402681af01be002c39c81af0162006a060c1af00d20f2c4de804301ce010c11680c10035037e4818078811b0ca40fb82a114de0c6c19980df13a1011604780428017002c013c0b900020c7c1b1805a804b010c0298069027602dc183400b804a002c02d8321063a00c4042801b004e014c076808d035e038c022807c81db002c013802500a60214018814d035d0096005805b0642021400d8027004a0184076804312060134073838d02ba0f4417f8145035d057603484dd09c61114228846706b206ba076c08f07c602d2005c031010a057414d83bd063a240c0fb804d107e0c6c05d81cf071a0ccc06f891508e21a6420e83cf04de04841308065043a002c07680430d1606ba0aec08500620a6c1de831d00a61a4c0fb883f06360ccc06f81cf122a03a4238804d083a2ac40d780dd071e03f4518826f02420984032821d0d16002c0768042829b02fc51a40978386006a047c4b5029a023c04b800106ee26f404c84ab035e011c248414d835e074c4de8061006206141978085017601144ad414581c603aa09dc3cb0086039c11681ae82731ce40214137811e07dc5584039851e00e40e880e2807300e45144133852a031c25b403584ce00d4037412b8002030c0d7412983ee10b4133800500dd04860fb82648097076c025411d83ba012a08ac1d90095044e105804a821f07ac025410585ce012a07ec1df009503e6121804a81d308f407c4013843e03a2001c013000503e613485ba81d302640da8078813303f404c81bd01f102ce12985b4813303e44818113020a012c07480dd010a077c0f18099065207dc059409981320d04087411383a603f2082c0fd03a603e4481804b01ba04140f180990682043c0ef8084820b0eac07e40e981fa03e408281e30096061407480dd010a077c25a80990682074c087c2ed05b2204a082c04301f2240c026810500b603f407c833103ce240c06e83bd021e07b4073885e821f03f449c80f8820b03f407c8253105903f6018826d00c103e6030826b00a503be0e081d48153105c02d40418152032a01dc03b01c20102074c33103510006000874880e7000403940e7800204ca01ec0010079038e000832a81bb00043a740d38002186a063c00113fd02fe000895e817300044ba40b78002254a053c001156902660008a9c812f00043754091800227ca047c00114c90236000820c810b0004393408380021c4a038c0010ca501ae00086a080d3000435640618002163202dc0010ea5015e00085ec80a7000439d404f80021ac2026c0010eb1010e0008680808300042d6403b8002166a018c0010e0d0096000802514c9009e00081048037000430740178b5e038a003c13501e1000602080430076013c000804d031a001c018839d05b21d2c33b81af0d4a1b9c0ca8aed0975001e00b80010cb6001a00bc031073a0bd416f8062800300c41ce82f5002e006c0e98007128202dc008804b05d2000402680310dce12ec22284b50205006e00b801b000e009c01d808d00a60264261848f0e62161435283490509014e00d8ad9000d006e00d8043807600c41ce804b05e6078c02187190076077c3a0404385be057c3fe401b8036013c01384bb089e000401d804300a61594503866880a7009c02184bb088a000401d844111ee190c02b856e8037009c261848f05be00ec0188ad5009a03dc00b82f9009e19e402980610d4615bc28f869500b6012c34d88eb003609ac21a84db064a2264094814c80c3009c01d800100ae2b8c33b405b80620e7402582f303c6091c0cf4057804e12ec22282df0002013407b801705f2004401d84eb0aca10fc05c809080a7087c018803b073a1d0c2c386a70e36073402582f303ca091c0ef88110e66026c3dc404f802e12d4026c0010082009c25d8445002200ec1ce80a30c0a05f432486768083005c14d803100ae173201bc60902561aa2018c037120601041b882df0062005c150803b05521d2a021c03b0dfa1a44315817f0aed00de00b804106e220bc0188017073a00da020c0170736064c02082a100620e7405182f702fa072c34e404186c6005a01bc2f705a1005e07c80168067287c2bc4017802e05f40194017802e01a401b4017804e12ec00b8079022619fc1ba80e7010a00042228665087e02dc01880330082021201bc011010a00cc01384bb006e000416f8043088a15a421f8649016e))) (q (q (ReplayFast.packedGroup 6 0x17c3d88095005b02243818a6b078e21ea013c01901ee1de402c805f0f3a1e3426a87b080330004013839301560ebc1e083c30056046c0008013004e02ac1c983af07820f0c01587cb01ea200430080190fdd00ae04380ce804f078c3fc80011002043c0ad87790026200c3f7834705e2201409682bd0202028400788cd022224840bc89fb0c15009612a8000804703f4394401d8022000400e892b0de10076009800102c61ba407c8691013600741ca862d0f66008c38483e11072009413783dd07b2267c0c78665026228bc1fb80650186048437d82eb06850096009800105ae0f8431686e901f21a4404d801d072a0a14245848d09261114240849708ce21940d581ad0bfa063c1ed802710320cfc012402780020b5c31687010bba1bec01782eb004b040c56d86ff01b22a22011c0130002058c07c869101360e5418388ab0cca063c09a805902ad00760848000802700040b28011000200e4009802b0046214411d801d02e223bc16b803b007a009c0898033005a11040a086650cf61a0c1a88024805b0004009802b10a208ec00e84490886112c24c869908fa11e445686ff15b61c24332838f04e227041e98235151208e40938199005a041a019c001007200ec00e81d100f2214411d8043089611e437480410449009e00088ef072a00e40198013004e214411d801d02d601540a5816e8087000401c802302e2110433540418002008c428823b06ba235a01ec00102e200740e8807910a208ec378803d012500ee0008171003a074403c802710a208ec01d86f100fe15ea01dc00102e2009c2bf801d004e008c2b48a350af100e60008033007206241f48916807300cc01c8001003a074400980270046214411d8171007600fc02180450b061624081838d042203f413882dd088500ee000801d03a21bc403c8013004e008c0218aab02062b6c39c84430d7a11f414d80450002004c0138851047600ec1388235041e04a201cc023003a02f40e380270abd00ce02080138002009c011801d153623c416b80110026074403c86f10b0601ec3984013800200cc47882d7153600e400e827d00f20044011801300921c62009c001004628d403e8171002500e6000801d04fa01e4019801111e20b5c54d802b00461c2437d83a3008d00ce00088f105ae2a6c00e803900f2009c0118011008a0ecc01986fb0c76011e2ee85fd15021c02019c0010766010c00e8011007201e40118851047600fc1088585018618ec2af80e90066126c199847b0b16113442e8102808b00ac0138023003a1c2401f858e80870074011857f007e1ba2020c0c9000100ae0008043003a20e4011802b0bfa01040f18adb008a0042020c001003a00ac011875f0cca0edc02185fd10720b5c4958079153618ec37d402b8002008c020883905ae007449580790ebe214411d803f069e011c1ad835d025e04c41128893005611dc19980d102aa1264162867a808f0004011804110a208ec46b40438eae0002020c00110720b5c00e80270046010402185851536078c2c4801101fa1d742af8045817a03343e44043800200742bc892b00f2008c428823b122a11dc22e840102c2157a020c0270afd00f62258479044a0844388403b87160e3438e403584e21cd2013c00107d2062c0dc40238002008c368818b003a0fa40b281d100f218e42c0864f036218cc4ec83fa8047008c013863f153e0002013c01d0c5a009c0008851047618cc2b18645071e03f4469826f15f9009e000802703a218e2013c0230c9e18cc000826910a208ec1c680e904e228c401380fd0c79009e199823112e1008e00081650046074400e807910a208ec319862d0422088c24d84770c8e117400888e515021782012c27101fa2bf2011c00105ae02744788644803b23ec000401b80020e4c17581be803303e458140138022030c33b400b9256000600d8027007606bc0118035000200640124001800223cc0054001937a004c03881310082013c34b801d000201ac2538271007a015c19180c5027e1124221845d08fa232c15b403d80260104092401d8016007452e8022806b26f4021401d8046292401e8045003a0104047800b0132000401281af02620bb40548215054202340fb8383006a03c2022c03d0082004c073401d8082023c00e8042807b0104022401d808e00740ca80258082013200ec041011e007402080130349007600e80dd03ae004c020808f00a6072c053800b0f6e026c059803d004a020a029c0410026072c005876501660fb2020c04101ba0074020800b05da0b6401181e30ffa014c575865a80a7010417682d903c6014c00980b70f71014e56c800a80830e5c0298023001608540208acc80a7004c0518331026e00ea023c01300d100ee000803b013206bc0238138807726f404c80010076016c52484168077008c08c8a770195008e05180138016014c3ae801300b602441da81d30002008c4de80990265008e02980130eba03cc02d80cf00ee292417b87c30076004c02d80530eba01dc0008a4901e6033c17b87c301a6236c021401380a61d7400982d100460bda029c00b051e002c0e982f71492014c0af807280a706bc0058a5d00a60264524800100b61774008405384f6292a018c0fd0ff1007607e80848027004c00dc1d30015004e16c80130eba01dc0d780dd00020a4c3ae80b90566) (ReplayFast.packedGroup 5 0xa003c01d04be1c0c013800700de002600081fb078e017c0444005800600e4515814a8007004c004800100060014012805f0059000e00480050002009400680150006161401f863e8007000c0008059001200440828063059601144dc803c802b00240008025001a01e402f8005004e08ec115814908f604d4226809304f61e12001c0090006001600d85af00a9000e00180270002131c00b40038022000c000805f00b200940118021002a0012011c7c50f161eb43b9879b15321352010c7870f2e1f443d480290116080c0918106802b0cc4040400980420004012802700b2017c011813502b2055c46680d70012044407d889b03aa2a1c196801501fe05cc036855e8047000402c803d008d0086000802700b216bc0a5802102a6001c01e4021918a24fa00fc05900010076012800080330bc401c401380660002002ca99022d000602580130082000c13d8005004210ac02b85b50502010c00089c70c720fc43e440138026007400c83c3078201343f8802b0f9a046c1fa805080270104009827b100d004e02080130e3a00d43a84013802601041a3401384de010440581e30ff62b4c00987f7066a035c0a880af004e1e7c00c823307821b6439040138082008a000c001009a0af40f1802f0006007c0e78012803f2a4c08d83c3003d00be017828880a7096c0fd401f804e007a002c0270002003c00c83c1078606cc004800503c2000c025804104f6004e00987ed00421fc2009c04100a6004c021880704e2180c0ea82bd0ef5015e3d980210f5d010e05d80f90de100160008009000a228402b865b008609ec2ac806f027a08540e9800505e21534085405780ba010200fc00f0031000600f800080ab0434000401380262c0a029c01302f10146009859c809f2be4000404d81560002025c997000101261d68000808f050c000404594da0002021ca43000101060ad8000807b004c0d2403b936a000201cc839000100de42380008067095c000403187c20002017c3e70001009e1ca8000803b0e4c0004019875e000200ac3a70001003e0b18000801b00742bc4003803200bc018801b03c61fe4007801500b2017c3ce878d0ef21ec43f78029001a022c08f8027000604540258050804f006402c879d0f62017c3c68779004e027c45e400380ce047400140318002009c0528018805f16bc013c7ef0002004c0178011004e04343e580db01b200cc401800f006e0b34018402f80221f2c31980bd0bfe00bc019c0010022009c08687cb01b2003c4668110805f004c000802700321f2c0088633017a17fc12b87110d2e08ec24482b50afd009e3e580270002004c00c825704aa)) (q (ReplayFast.packedGroup 2 0x402c88f902b1001600f801d14d6000c01c8005006e07140a94005800a000c00e8a6b007200ec0e2893f000e098a002c0010856000c00580050032009c0a3819d029d001e001801d0e0600c40038009133e01ba004c009003a03ba003c25d00060074381803904be001c006800905922bbc037400d8032) (ReplayFast.packedGroup 1 0x1e000c01c8031004e001402482bb0002035c056899100a6013a000c005004e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16908 : (runProg 6 (evenMask 217) (s16908,get4 s16908 0) p16908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h100 h102 h107 h109 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u72 := (R (R (R u68 (R (R Z190 u66 66) u67 67) 68) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u110 := (R u126 (R u109 (R u102 Z2382 102) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s16908 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z7759 u28 28) u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u7 Z1986 7),Z3375,Z5292⟩,⟨(R Z678 u30 30),Z2472,Z3719,(R (R Z5584 u56 56) u120 120)⟩,⟨Z1088,Z2731,(R Z4275 u90 90),(R (R Z5783 u56 56) u120 120)⟩,⟨(R Z1498 u125 125),(R u126 (R u121 Z2997 121) 126),Z5036,(R Z7024 u70 70)⟩⟩,⟨⟨(R Z268 u8 8),Z2143,Z3452,(R Z5346 u90 90)⟩,⟨(R u1 Z814 1),(R u121 Z2544 121),Z3789,Z5636⟩,⟨(R u7 Z1137 7),(R u62 Z2781 62),(R (R Z4459 u56 56) u120 120),(R (R (R Z5811 u56 56) u107 107) u120 120)⟩,⟨(R u91 Z1586 91),(R (R Z3093 u28 28) u64 64),(R (R Z5081 u84 84) u90 90),(R Z7255 u28 28)⟩⟩,⟨⟨(R Z462 u12 12),Z2245,Z3546,(R Z5406 u90 90)⟩,⟨Z878,Z2632,Z3862,(R (R Z5676 u100 100) u107 107)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z2872 u103 103) u120 120),(R Z4904 u84 84),(R (R Z5854 u56 56) u120 120)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u126 Z3201 126),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z7502 u28 28)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R u109 Z2342 109) u110 110) u125 125),Z3615,Z5546⟩,⟨Z1032,Z2675,Z3885,(R Z5707 u100 100)⟩,⟨(R u91 Z1427 91),(R u121 Z2951 121),(R Z4946 u90 90),(R Z6911 u70 70)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R u126 Z3291 126),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z7594 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7764 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1997 7),Z3385,(R (R Z5304 u56 56) u120 120)⟩,⟨(R (R (R Z704 u70 70) u80 80) u110 110),(R (R Z2501 u104 104) u110 110),Z3757,(R (R (R Z5595 u56 56) u100 100) u120 120)⟩,⟨(R Z1097 u30 30),Z2743,(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z5787 u56 56) u120 120)⟩,⟨(R u126 Z1541 126),(R u57 Z3021 57),(R (R Z5048 u56 56) u120 120),(R Z7097 u28 28)⟩⟩,⟨⟨(R u1 Z389 1),(R Z2161 u34 34),Z3458,(R (R Z5361 u90 90) u100 100)⟩,⟨(R u65 Z847 65),(R u121 Z2551 121),Z3809,(R (R Z5644 u56 56) u120 120)⟩,⟨(R u7 Z1149 7),(R u126 (R u102 Z2806 102) 126),(R (R Z4577 u56 56) u120 120),(R (R (R Z5815 u56 56) u107 107) u120 120)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3117,(R Z5108 u84 84),(R (R Z7401 u28 28) u80 80)⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z2253,Z3568,(R Z5413 u90 90)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z2643,Z3868,(R Z5689 u100 100)⟩,⟨(R u91 Z1369 91),(R u57 Z2934 57),(R Z4917 u84 84),(R (R Z5860 u56 56) u120 120)⟩,⟨(R u65 Z1700 65),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z5172 u84 84),(R Z7524 u28 28)⟩⟩,⟨⟨(R u109 Z632 109),(R u62 Z2360 62),Z3620,(R Z5553 u107 107)⟩,⟨Z1056,Z2686,Z4071,(R (R (R Z5758 u56 56) u107 107) u120 120)⟩,⟨Z1464,(R u121 Z2956 121),(R (R Z4976 u56 56) u120 120),(R (R (R Z6936 u28 28) u70 70) u80 80)⟩,⟨Z1824,(R u126 Z3303 126),Z5241,(R Z7648 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7828,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z2086 57),Z3415,(R (R Z5311 u56 56) u120 120)⟩,⟨(R u7 Z720 7),Z2507,Z3763,(R (R Z5614 u56 56) u120 120)⟩,⟨(R (R Z1123 u70 70) u88 88),Z2758,(R Z4387 u107 107),(R (R (R Z5799 u56 56) u107 107) u120 120)⟩,⟨Z1555,(R u121 Z3045 121),Z5056,(R Z7135 u28 28)⟩⟩,⟨⟨(R u65 Z421 65),(R Z2185 u110 110),Z3512,(R (R Z5383 u90 90) u107 107)⟩,⟨(R u65 Z854 65),(R Z2581 u34 34),Z3833,Z5652⟩,⟨(R u57 Z1242 57),(R u126 (R u102 Z2818 102) 126),(R (R (R Z4611 u56 56) u107 107) u120 120),(R (R Z5840 u56 56) u120 120)⟩,⟨(R Z1654 u88 88),Z3121,(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R (R Z7448 u28 28) u80 80) u104 104)⟩⟩,⟨⟨(R Z519 u27 27),Z2280,Z3591,(R (R Z5518 u56 56) u120 120)⟩,⟨Z917,Z2660,Z3876,(R Z5694 u100 100)⟩,⟨(R u91 Z1384 91),(R u57 Z2941 57),Z4924,(R (R Z5867 u56 56) u120 120)⟩,⟨(R u98 Z1746 98),(R Z3233 u64 64),(R Z5181 u84 84),(R Z7530 u28 28)⟩⟩,⟨⟨Z652,Z2407,Z3707,(R (R Z5569 u56 56) u120 120)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z4155 u84 84) u107 107),(R (R Z5771 u56 56) u120 120)⟩,⟨(R Z1472 u30 30),(R u121 Z2963 121),(R (R Z4988 u56 56) u120 120),(R Z6976 u70 70)⟩,⟨(R Z1897 u45 45),Z3320,(R (R Z5249 u100 100) u107 107),(R (R Z7693 u28 28) u88 88)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u121 Z2119 121),Z3430,(R (R (R Z5337 u56 56) u90 90) u120 120)⟩,⟨Z762,(R u121 Z2535 121),Z3780,(R Z5623 u107 107)⟩,⟨(R Z1127 u70 70),(R Z2769 u125 125),Z4419,(R (R (R Z5804 u56 56) u107 107) u120 120)⟩,⟨Z1569,(R u121 (R u91 Z3057 91) 121),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z7217 u28 28)⟩⟩,⟨⟨Z440,Z2214,Z3531,(R (R (R Z5400 u56 56) u90 90) u120 120)⟩,⟨Z866,(R Z2586 u34 34),Z3858,(R Z5668 u100 100)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2839,(R (R Z4699 u56 56) u120 120),Z5849⟩,⟨(R (R Z1658 u80 80) u88 88),(R u62 Z3181 62),(R (R Z5148 u84 84) u107 107),(R Z7472 u80 80)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R Z2289 u100 100) u107 107),Z3596,(R (R (R Z5529 u56 56) u100 100) u120 120)⟩,⟨Z971,Z2668,Z3880,(R Z5703 u100 100)⟩,⟨(R u91 Z1391 91),(R u57 Z2945 57),Z4931,(R (R Z5872 u56 56) u120 120)⟩,⟨Z1766,(R Z3258 u125 125),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z7590 u28 28)⟩⟩,⟨⟨Z663,(R u109 Z2430 109),Z3713,Z5576⟩,⟨Z1077,Z2719,(R (R Z4243 u56 56) u120 120),Z5775⟩,⟨Z1485,(R u62 (R u57 Z2971 57) 62),(R (R Z5018 u56 56) u120 120),(R (R (R Z6996 u28 28) u70 70) u104 104)⟩,⟨(R u109 Z1914 109),Z3337,Z5271,(R (R Z7749 u28 28) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7761 u28 28) u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1987 7),Z3380,(R (R Z5295 u56 56) u120 120)⟩,⟨(R (R Z701 u80 80) u110 110),(R Z2475 u64 64),Z3722,(R (R Z5585 u56 56) u120 120)⟩,⟨Z1089,Z2732,(R (R Z4279 u90 90) u107 107),Z5784⟩,⟨(R u126 Z1530 126),Z3018,(R (R Z5039 u56 56) u120 120),(R Z7058 u28 28)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z2157 u34 34),Z3454,(R (R (R Z5349 u56 56) u90 90) u120 120)⟩,⟨(R u65 Z840 65),(R u121 Z2547 121),Z3803,Z5638⟩,⟨(R u7 Z1139 7),(R u62 Z2790 62),Z4467,(R Z5812 u107 107)⟩,⟨(R u91 Z1592 91),(R (R Z3094 u28 28) u64 64),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z7292⟩⟩,⟨⟨(R u76 Z467 76),Z2247,Z3563,(R Z5407 u90 90)⟩,⟨Z879,Z2634,Z3863,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120)⟩,⟨(R Z1312 u28 28),(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R Z4905 u84 84) u90 90),Z5856⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u126 Z3203 126),(R Z5156 u84 84),Z7510⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R (R u109 Z2344 109) u110 110) u125 125),Z3616,Z5547⟩,⟨Z1044,Z2680,Z3886,(R Z5754 u107 107)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R u121 Z2952 121),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z6920 u70 70)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R u126 Z3293 126),(R Z5206 u90 90),(R Z7595 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z7765 u28 28),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z2035,Z3386,(R (R Z5307 u56 56) u120 120)⟩,⟨(R u7 Z710 7),(R (R Z2503 u80 80) u110 110),Z3759,(R Z5596 u100 100)⟩,⟨(R Z1098 u30 30),Z2744,(R Z4311 u90 90),Z5788⟩,⟨(R u126 Z1542 126),(R u57 Z3029 57),(R (R Z5051 u56 56) u120 120),(R (R Z7118 u28 28) u88 88)⟩⟩,⟨⟨(R u1 Z395 1),(R Z2162 u34 34),Z3469,(R Z5376 u90 90)⟩,⟨(R u65 Z849 65),Z2556,Z3817,(R (R Z5647 u56 56) u120 120)⟩,⟨Z1193,(R u126 Z2807 126),(R (R Z4579 u56 56) u120 120),(R Z5816 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3118,(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z7413 u28 28) u80 80)⟩⟩,⟨⟨Z493,Z2254,Z3569,(R Z5414 u90 90)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z2646,Z3873,(R (R (R Z5690 u56 56) u100 100) u120 120)⟩,⟨(R u91 Z1372 91),(R u57 Z2938 57),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z5861 u56 56) u120 120)⟩,⟨(R u65 Z1701 65),Z3211,(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z7526 u28 28) u104 104)⟩⟩,⟨⟨(R u109 Z635 109),(R u62 Z2364 62),Z3661,(R (R (R Z5556 u56 56) u107 107) u120 120)⟩,⟨Z1058,Z2694,Z4097,(R Z5759 u107 107)⟩,⟨(R Z1469 u30 30),(R u121 Z2957 121),(R Z4979 u100 100),(R (R Z6949 u28 28) u70 70)⟩,⟨Z1826,(R u126 Z3306 126),(R (R Z5244 u56 56) u120 120),(R Z7650 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z2097 57),Z3422,(R Z5330 u90 90)⟩,⟨(R u7 Z723 7),(R u57 Z2509 57),Z3764,(R Z5618 u107 107)⟩,⟨(R Z1124 u88 88),Z2761,Z4399,(R Z5800 u107 107)⟩,⟨Z1556,(R u121 Z3046 121),(R Z5060 u84 84),(R Z7163 u104 104)⟩⟩,⟨⟨(R u65 Z422 65),Z2207,Z3519,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120)⟩,⟨(R u65 Z856 65),Z2582,Z3835,(R (R Z5663 u100 100) u107 107)⟩,⟨(R u57 Z1245 57),Z2825,(R (R Z4663 u56 56) u120 120),Z5842⟩,⟨(R Z1655 u80 80),(R u62 (R u57 Z3125 57) 62),(R (R Z5128 u84 84) u100 100),(R (R Z7449 u28 28) u80 80)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R u76 Z2281 76),Z3593,Z5519⟩,⟨Z940,Z2663,Z3877,(R (R (R Z5695 u56 56) u100 100) u120 120)⟩,⟨(R u91 Z1388 91),(R u57 Z2942 57),(R Z4925 u100 100),(R (R Z5869 u56 56) u120 120)⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z3234 u64 64),(R (R (R Z5184 u56 56) u84 84) u120 120),Z7550⟩⟩,⟨⟨Z653,Z2409,Z3708,Z5571⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z2716 u84 84) u100 100),(R (R (R Z4177 u56 56) u84 84) u120 120),Z5772⟩,⟨Z1476,(R (R u121 Z2964 121) u125 125),(R Z4995 u100 100),(R (R (R Z6982 u28 28) u70 70) u88 88)⟩,⟨(R u109 (R u102 Z1902 102) 109),Z3323,(R (R (R Z5255 u56 56) u100 100) u120 120),(R (R Z7695 u28 28) u88 88)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u121 (R u109 Z2126 109) 121),Z3443,(R Z5338 u90 90)⟩,⟨Z774,(R u121 Z2538 121),Z3782,Z5632⟩,⟨(R (R Z1128 u70 70) u88 88),(R Z2770 u125 125),Z4431,(R Z5806 u107 107)⟩,⟨(R Z1579 u27 27),(R u121 (R u91 Z3059 91) 121),(R Z5071 u84 84),(R (R Z7238 u28 28) u88 88)⟩⟩,⟨⟨Z446,Z2242,Z3533,(R Z5402 u90 90)⟩,⟨Z873,(R u98 Z2598 98),Z3859,(R (R (R Z5669 u56 56) u100 100) u120 120)⟩,⟨(R u121 Z1279 121),Z2840,(R (R Z4711 u56 56) u120 120),(R (R Z5850 u56 56) u120 120)⟩,⟨(R u1 Z1672 1),(R u62 Z3182 62),(R Z5150 u84 84),(R Z7473 u80 80)⟩⟩,⟨⟨(R u76 Z582 76),(R u109 Z2332 109),Z3611,(R Z5530 u100 100)⟩,⟨Z983,Z2669,Z3881,(R Z5704 u100 100)⟩,⟨(R u91 Z1392 91),(R u57 Z2946 57),Z4932,Z6395⟩,⟨Z1767,(R Z3259 u125 125),(R Z5195 u90 90),(R Z7591 u28 28)⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z2452 u79 79) u103 103) u107 107),Z3715,(R (R Z5578 u56 56) u120 120)⟩,⟨Z1079,Z2720,Z4251,(R (R Z5776 u56 56) u120 120)⟩,⟨Z1490,(R u62 (R u57 Z2972 57) 62),(R Z5022 u107 107),(R (R Z6997 u28 28) u70 70)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),Z3341,Z5273,(R Z7750 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7762 u28 28) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1993 7),Z3382,(R (R Z5300 u56 56) u120 120)⟩,⟨(R (R (R Z702 u70 70) u80 80) u110 110),(R Z2477 u64 64),Z3754,(R (R Z5589 u100 100) u107 107)⟩,⟨Z1092,Z2740,(R Z4291 u90 90),Z5785⟩,⟨(R u126 Z1535 126),(R u57 Z3019 57),(R (R Z5044 u56 56) u120 120),(R (R Z7072 u28 28) u80 80)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z2159,Z3455,(R (R Z5356 u90 90) u100 100)⟩,⟨(R u65 Z843 65),(R u121 Z2548 121),Z3805,(R (R Z5640 u56 56) u120 120)⟩,⟨(R u7 Z1145 7),(R (R Z2795 u38 38) u56 56),(R (R (R Z4501 u56 56) u100 100) u120 120),(R Z5813 u107 107)⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R Z3097 u28 28) u64 64),(R (R Z5086 u84 84) u90 90),(R (R Z7297 u28 28) u80 80)⟩⟩,⟨⟨(R u76 Z470 76),Z2248,Z3564,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨Z882,Z2635,Z3864,(R (R Z5678 u100 100) u107 107)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z2875 u87 87) u103 103) u120 120),(R Z4908 u84 84),(R (R Z5857 u56 56) u120 120)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u126 Z3204 126),(R (R Z5158 u84 84) u107 107),(R (R Z7512 u28 28) u88 88)⟩⟩,⟨⟨Z599,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3618,(R (R Z5548 u56 56) u120 120)⟩,⟨Z1046,Z2681,(R Z4059 u90 90),(R Z5755 u107 107)⟩,⟨(R u76 Z1439 76),(R u121 Z2953 121),Z4973,(R (R Z6922 u28 28) u70 70)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R u126 Z3294 126),Z5231,(R Z7596 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7768 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z2054 u8 8) u38 38) u56 56),Z3388,Z5309⟩,⟨(R u7 Z713 7),(R (R (R Z2504 u80 80) u104 104) u110 110),Z3760,Z5611⟩,⟨(R Z1101 u30 30),Z2745,Z4371,(R Z5796 u107 107)⟩,⟨(R u126 Z1546 126),(R u57 Z3030 57),(R (R Z5054 u56 56) u120 120),(R (R Z7132 u28 28) u104 104)⟩⟩,⟨⟨(R u1 Z402 1),(R u98 Z2164 98),Z3470,(R (R (R Z5379 u56 56) u90 90) u120 120)⟩,⟨(R u65 Z851 65),Z2560,Z3823,(R (R Z5650 u56 56) u120 120)⟩,⟨(R (R Z1205 u8 8) u56 56),(R u126 (R u102 Z2815 102) 126),Z4587,Z5838⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3119,(R Z5113 u84 84),(R (R (R Z7434 u28 28) u80 80) u88 88)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z2256,Z3570,(R (R (R Z5415 u56 56) u90 90) u120 120)⟩,⟨(R (R Z915 u66 66) u90 90),Z2649,Z3874,(R Z5691 u100 100)⟩,⟨(R u91 Z1373 91),(R u57 Z2939 57),(R Z4921 u90 90),(R (R Z5863 u56 56) u120 120)⟩,⟨(R u102 (R u98 Z1743 98) 102),Z3231,(R Z5177 u84 84),(R Z7527 u28 28)⟩⟩,⟨⟨(R u109 Z644 109),(R u62 Z2367 62),Z3666,Z5566⟩,⟨Z1067,(R (R Z2713 u100 100) u120 120),(R (R Z4111 u56 56) u120 120),(R Z5760 u107 107)⟩,⟨(R Z1470 u30 30),(R u121 Z2961 121),(R Z4982 u107 107),(R (R Z6961 u28 28) u70 70)⟩,⟨Z1871,(R Z3315 u120 120),Z5245,(R (R Z7690 u28 28) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7851,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 (R u109 Z2115 109) 121),Z3425,(R Z5333 u90 90)⟩,⟨(R u7 Z725 7),(R u57 Z2512 57),Z3776,(R Z5619 u107 107)⟩,⟨(R (R Z1125 u70 70) u88 88),(R Z2766 u125 125),Z4407,(R Z5802 u107 107)⟩,⟨Z1557,(R u121 (R u91 Z3048 91) 121),(R Z5063 u84 84),Z7172⟩⟩,⟨⟨(R u65 Z430 65),Z2210,Z3524,(R (R Z5389 u90 90) u107 107)⟩,⟨Z859,(R Z2584 u34 34),Z3840,(R Z5665 u100 100)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2836,Z4671,(R (R Z5844 u56 56) u120 120)⟩,⟨(R (R Z1656 u80 80) u88 88),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5129 u84 84) u100 100) u107 107),(R (R Z7451 u28 28) u80 80)⟩⟩,⟨⟨(R u76 Z576 76),(R u76 Z2284 76),Z3594,(R Z5522 u100 100)⟩,⟨(R u91 Z958 91),Z2665,Z3878,(R (R (R Z5699 u56 56) u100 100) u120 120)⟩,⟨(R u91 Z1389 91),(R u57 Z2943 57),Z4927,(R (R Z5870 u56 56) u120 120)⟩,⟨(R (R u98 (R Z1762 u66 66) 98) u100 100),Z3245,(R (R (R Z5187 u56 56) u84 84) u120 120),(R (R Z7578 u28 28) u88 88)⟩⟩,⟨⟨Z654,Z2420,Z3710,Z5573⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120),Z5773⟩,⟨Z1478,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4999 u56 56) u100 100) u120 120),(R (R Z6986 u70 70) u88 88)⟩,⟨(R u102 Z1903 102),Z3324,(R Z5256 u100 100),(R Z7732 u88 88)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R u121 (R u109 Z2128 109) 121),Z3446,(R Z5342 u90 90)⟩,⟨(R (R Z780 u8 8) u12 12),(R u121 Z2541 121),Z3783,Z5634⟩,⟨(R u7 Z1132 7),Z2772,Z4443,(R (R (R Z5808 u56 56) u107 107) u120 120)⟩,⟨(R u91 Z1580 91),Z3071,(R (R Z5075 u84 84) u90 90),(R (R Z7252 u28 28) u104 104)⟩⟩,⟨⟨Z447,Z2243,Z3534,(R Z5403 u90 90)⟩,⟨Z875,(R u98 Z2602 98),Z3860,(R Z5670 u100 100)⟩,⟨(R u121 Z1280 121),Z2842,(R (R Z4723 u56 56) u120 120),(R (R Z5851 u56 56) u120 120)⟩,⟨(R u1 Z1674 1),(R u62 Z3191 62),(R Z5151 u84 84),(R Z7488 u80 80)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R u109 Z2334 109),Z3613,(R Z5542 u107 107)⟩,⟨(R (R Z996 u4 4) u28 28),Z2670,Z3882,(R (R (R Z5705 u56 56) u100 100) u120 120)⟩,⟨(R u91 Z1393 91),(R u57 Z2947 57),Z4933,(R Z6562 u28 28)⟩,⟨Z1770,(R Z3260 u125 125),(R Z5198 u90 90),(R (R Z7592 u28 28) u104 104)⟩⟩,⟨⟨(R Z676 u30 30),Z2454,Z3716,(R (R Z5581 u56 56) u120 120)⟩,⟨Z1082,Z2722,(R Z4259 u90 90),Z5778⟩,⟨(R Z1495 u125 125),(R u126 (R u121 Z2992 121) 126),(R Z5025 u107 107),(R (R Z6999 u28 28) u70 70)⟩,⟨(R u7 Z1981 7),Z3372,(R (R Z5274 u56 56) u120 120),(R Z7752 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z7763 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1995 7),Z3384,Z5301⟩,⟨(R (R Z703 u70 70) u110 110),(R Z2480 u64 64),Z3756,(R Z5591 u100 100)⟩,⟨Z1095,Z2741,(R (R (R Z4301 u56 56) u90 90) u120 120),(R (R Z5786 u56 56) u120 120)⟩,⟨(R u126 Z1536 126),(R u57 Z3020 57),Z5046,(R Z7085 u28 28)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z2160 u34 34),Z3456,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120)⟩,⟨(R u65 Z845 65),(R u121 Z2550 121),Z3806,Z5642⟩,⟨(R u7 Z1148 7),(R u126 Z2803 126),(R (R (R Z4503 u56 56) u100 100) u120 120),(R (R (R Z5814 u56 56) u107 107) u120 120)⟩,⟨Z1606,Z3114,(R Z5105 u84 84),(R Z7333 u28 28)⟩⟩,⟨⟨(R u76 Z479 76),Z2250,Z3566,(R (R (R Z5412 u56 56) u90 90) u120 120)⟩,⟨Z897,Z2637,Z3866,(R (R Z5679 u100 100) u107 107)⟩,⟨(R u91 Z1368 91),(R (R (R Z2876 u87 87) u103 103) u120 120),(R Z4915 u84 84),Z5859⟩,⟨(R u65 Z1698 65),(R u126 Z3208 126),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z7520 u88 88)⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R u109 Z2346 109) u110 110) u125 125),Z3619,Z5550⟩,⟨Z1054,Z2682,Z4067,(R Z5757 u107 107)⟩,⟨Z1447,(R u121 Z2955 121),Z4975,(R Z6926 u70 70)⟩,⟨Z1823,(R u126 Z3302 126),(R (R Z5232 u56 56) u120 120),(R (R Z7633 u28 28) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7821,(R u1 Z41 1),(R u1 Z41 1)⟩,Z2083,Z3390,(R (R Z5310 u56 56) u120 120)⟩,⟨(R u7 Z714 7),(R (R (R Z2506 u80 80) u104 104) u110 110),Z3762,Z5613⟩,⟨(R Z1102 u30 30),Z2749,Z4383,(R Z5798 u107 107)⟩,⟨Z1553,(R u57 Z3032 57),(R (R Z5055 u56 56) u120 120),(R Z7134 u28 28)⟩⟩,⟨⟨(R u65 Z418 65),(R u98 Z2177 98),Z3498,(R Z5381 u90 90)⟩,⟨(R u65 Z853 65),Z2567,Z3830,(R (R Z5651 u56 56) u120 120)⟩,⟨Z1235,(R u126 Z2816 126),(R Z4599 u107 107),Z5839⟩,⟨(R (R Z1653 u80 80) u88 88),Z3120,(R Z5121 u84 84),(R (R Z7446 u28 28) u80 80)⟩⟩,⟨⟨(R Z515 u12 12),Z2259,Z3589,(R (R (R Z5416 u56 56) u90 90) u120 120)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),Z2652,Z3875,(R Z5692 u100 100)⟩,⟨(R u91 Z1378 91),(R u57 Z2940 57),Z4923,(R (R Z5866 u56 56) u120 120)⟩,⟨(R u102 (R u98 Z1744 98) 102),(R Z3232 u64 64),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z7529 u28 28)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z2401,Z3696,Z5567⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z2714 u84 84) u120 120),Z4119,Z5768⟩,⟨(R Z1471 u30 30),(R u121 Z2962 121),Z4985,(R (R Z6972 u28 28) u70 70)⟩,⟨(R (R Z1893 u38 38) u45 45),Z3319,(R Z5248 u100 100),(R (R (R Z7692 u28 28) u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2117 121),Z3427,(R Z5336 u90 90)⟩,⟨Z761,(R u57 Z2518 57),Z3778,(R (R (R Z5622 u56 56) u107 107) u120 120)⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z2767 u125 125),(R (R Z4411 u56 56) u120 120),(R Z5803 u107 107)⟩,⟨Z1568,(R u121 Z3055 121),(R Z5066 u84 84),(R Z7205 u28 28)⟩⟩,⟨⟨Z436,Z2212,Z3528,(R Z5397 u90 90)⟩,⟨Z864,(R Z2585 u34 34),Z3854,(R Z5666 u100 100)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2837,(R (R Z4683 u56 56) u120 120),(R (R Z5847 u56 56) u120 120)⟩,⟨(R (R Z1657 u80 80) u88 88),(R u62 (R u57 Z3131 57) 62),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R Z7459 u80 80)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R u76 Z2287 76),Z3595,(R (R Z5523 u100 100) u107 107)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z2666,Z3879,(R (R (R Z5702 u56 56) u100 100) u120 120)⟩,⟨(R u91 Z1390 91),(R u57 Z2944 57),(R Z4928 u107 107),Z5871⟩,⟨Z1765,Z3257,(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z7588 u28 28)⟩⟩,⟨⟨Z657,(R Z2423 u45 45),Z3712,(R (R Z5574 u56 56) u120 120)⟩,⟨Z1076,(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z4187 u84 84),Z5774⟩,⟨Z1484,(R u62 (R u57 Z2970 57) 62),Z5015,(R (R Z6995 u28 28) u70 70)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z3333,(R Z5268 u107 107),(R Z7737 u28 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z2136,Z3451,(R Z5345 u90 90)⟩,⟨Z811,(R u121 Z2542 121),Z3787,(R (R Z5635 u56 56) u120 120)⟩,⟨(R u7 Z1135 7),(R u62 Z2777 62),Z4445,(R Z5810 u107 107)⟩,⟨Z1583,(R Z3092 u64 64),(R (R Z5078 u84 84) u90 90),(R Z7253 u28 28)⟩⟩,⟨⟨Z459,Z2244,Z3545,(R (R (R Z5405 u56 56) u90 90) u120 120)⟩,⟨Z877,Z2608,Z3861,(R Z5671 u100 100)⟩,⟨(R (R Z1310 u28 28) u30 30),Z2862,(R (R Z4727 u56 56) u120 120),Z5852⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5153 u84 84),(R Z7491 u28 28)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R u109 Z2336 109),Z3614,Z5545⟩,⟨Z1023,Z2674,Z3883,(R (R (R Z5706 u56 56) u100 100) u120 120)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R u57 Z2948 57),(R (R Z4934 u56 56) u120 120),(R (R Z6891 u28 28) u70 70)⟩,⟨Z1773,(R Z3263 u125 125),(R Z5201 u90 90),(R Z7593 u28 28)⟩⟩,⟨⟨(R Z677 u30 30),Z2463,Z3718,Z5583⟩,⟨Z1083,Z2723,(R Z4263 u90 90),(R (R Z5780 u56 56) u120 120)⟩,⟨(R Z1496 u125 125),(R u126 (R u121 Z2996 121) 126),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z7016 u70 70)⟩,⟨(R u7 Z1984 7),Z3373,(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z7753 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16908 ok16908)
