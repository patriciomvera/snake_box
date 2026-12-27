import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s33814 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 828747003226963980) (lf 90117)) (node (lf 14966579355) (lf 1035944469373550603) (lf 14966579355) (lf 14966579355)) (node (lf 119311039013001) (lf 864785693569187884) (lf 119311039013001) (lf 119311039013001)) (node (lf 1108016365720846502) (lf 8412724220483030745172) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 85771235721244) (lf 96767089967126) (lf 106507)) (node (lf 2751782949) (lf 1117024657037197323) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353737) (lf 981884780365316150) (lf 132506252353737) (lf 132506252353737)) (node (lf 131957436235982) (lf 1130493675550572552) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1812127763) (lf 1080958477897957420) (lf 7969759141945038684196) (lf 1812127763)) (node (lf 62126769446953) (lf 8486484144393913319452) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426865737) (lf 1117010363385823290) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 1130514567479771162) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14564139157) (lf 954868683447631936) (lf 130855440597066) (lf 14564139157)) (node (lf 4362575901) (lf 1080973869248479272) (lf 4362575901) (lf 4362575901)) (node (lf 6376087639) (lf 109958276939848) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 16846274670) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3309929) (lf 96766418878476) (lf 1597573)) (node (lf 12953329821) (lf 117657073172566) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 94565114150956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584129097) (lf 8855446079352376918102) (lf 7584129097) (lf 7584129097))) (node (node (lf 702640716170477700) (lf 94567328481320) (lf 87971265249306) (lf 702640716170477700)) (node (lf 783720904639398026) (lf 7084324429206577840156) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 8486484158687564480566) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107185) (lf 1130491476795719692) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46731190509573) (lf 981884780365135879) (lf 999900283486847014) (lf 46731190509573)) (node (lf 1466419) (lf 94563100622888) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 1117019159478976570) (lf 14564368585) (lf 14564368585)) (node (lf 2105565) (lf 1130534359092019232) (lf 2105565) (lf 2105565))) (node (node (lf 85231410240267290920763402) (lf 105560230330379) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187618913386528) (lf 1008923970718318632) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332689952801) (lf 9150566955237920948296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 81372987424776) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 8191291194421656813580) (lf 4630585349)) (node (lf 15235063971) (lf 1117012563684425818) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947084) (lf 864791188308705334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 58830516477995) (lf 1080983764853407834) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695883) (lf 119856096297000) (lf 936849887898239002) (lf 1695883)) (node (lf 97318390292645) (lf 981870486714007580) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 105558217064506) (lf 119311307530437) (lf 119311307530437)) (node (lf 811091) (lf 1130491477332590612) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 105562444922938) (lf 7969876238833885413418) (lf 10537312389)) (node (lf 3691307031) (lf 1035927976698888232) (lf 3691307031) (lf 3691307031)) (node (lf 12765561280206010400794) (lf 1035933474257207360) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3285391) (lf 1130522264866586662) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 1035937874786959432) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 125351439925288) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441489) (lf 1008922871206674508) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506491) (lf 828753600028393480) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3473791) (lf 936849887495585812) (lf 73735)) (node (lf 1368103) (lf 125353654567012) (lf 1368103) (lf 1368103)) (node (lf 1071978771065200842) (lf 8043645207327418089526) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7315497005) (lf 1117019159479009382) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 94561892663307) (lf 7674638256163890004000) (lf 3288604689)) (node (lf 385067) (lf 9150485866255372320796) (lf 385067) (lf 385067)) (node (lf 122610110881943) (lf 1035937872303685690) (lf 122610110881943) (lf 122610110881943)) (node (lf 958549) (lf 138001058545686) (lf 958549) (lf 958549))) (node (node (lf 7896026205551422750854) (lf 126450682773515) (lf 13154844740) (lf 7896026205551422750854)) (node (lf 136902151184567) (lf 954868679756480552) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321741) (lf 981890278997311552) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 1130525564072607792) (lf 3211535) (lf 3211535))) (node (node (lf 990878240020267148) (lf 9329000524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276495052932) (lf 8855256905078282829868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007331) (lf 1117018059967332428) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 999900281473581064) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 8781343810401557757964) (lf 548871)) (node (lf 35736342749213) (lf 1080980466318344203) (lf 35736342749213) (lf 35736342749213)) (node (lf 118761216090248) (lf 7822320301741961707564) (lf 118761216090248) (lf 118761216090248)) (node (lf 1108016365720846502) (lf 9150593983432754987092) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155211) (lf 981870490002604060) (lf 936849887629803542) (lf 1155211)) (node (lf 26940786647049) (lf 85765799608348) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069898670280) (lf 100062672289846) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1080995317645164718) (lf 138001058430984) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 100059450884107) (lf 7969876235535350530084) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 8855446047466539712540) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136903762043093) (lf 119853881704506) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315055288) (lf 1130525562596212762) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14564139145) (lf 981890277923356679) (lf 130856380121176) (lf 14564139145)) (node (lf 532539) (lf 123151745384488) (lf 532539) (lf 532539)) (node (lf 123710025162959) (lf 8265096218100487585864) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473693) (lf 1130534361910591562) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3457387) (lf 909828289194442764) (lf 1597575)) (node (lf 15101075617) (lf 1117010364661170262) (lf 15101075617) (lf 15101075617)) (node (lf 119860593516682) (lf 9150539918246993887276) (lf 119860593516682) (lf 119860593516682)) (node (lf 6778593321) (lf 9150611998930776129622) (lf 6778593321) (lf 6778593321))) (node (node (lf 139275) (lf 9060171816) (lf 6494019610548032061466) (lf 139275)) (node (lf 1417261) (lf 8855211860285916020764) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 8855446061760190873654) (lf 14698602707) (lf 14698602707)) (node (lf 141303419117745) (lf 792710508083281932) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1243039678521843716) (lf 1008906381418037302) (lf 114360350015526) (lf 1243039678521843716)) (node (lf 1466515) (lf 94565113888808) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 900825483691229248) (lf 16711950553) (lf 16711950553)) (node (lf 974943) (lf 138001058660388) (lf 974943) (lf 974943))) (node (node (lf 87421711769747) (lf 1116998269764829248) (lf 87421711769747) (lf 87421711769747)) (node (lf 140750441873584) (lf 1117010363385823272) (lf 140750441873584) (lf 140750441873584)) (node (lf 12986944728738600452128) (lf 8855446071655795523656) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375405) (lf 6272586614173472079880) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 8781325800401094754324) (lf 4630683653)) (node (lf 15235113123) (lf 1035951066443415563) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 963870381587251254) (lf 5436465227) (lf 5436465227)) (node (lf 13355929156955920744490) (lf 8855464099248444571744) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1433759) (lf 125353386082344) (lf 7453367395972985421850) (lf 1433759)) (node (lf 97318390243469) (lf 1080949679992553500) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 1008911876090232890) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023651) (lf 1130514567077117972) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856606773254) (lf 5100748811) (lf 8781587021274110623786) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 105557411708968) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 8265096213702441074752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 101166479220778) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736230924) (lf 116557292929100) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681115941660810297348) (lf 1080990361923141672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 1080980466318344268) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3350935) (lf 8781397851398063046664) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 109960223064075) (lf 118757188632596) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 1117018061242564708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750395977) (lf 864791191127326774) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 137998105485324) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 900814488306286603) (lf 972878685319921696) (lf 10805715085)) (node (lf 909359) (lf 1026906483658948636) (lf 909359) (lf 909359)) (node (lf 1108004270019068054) (lf 119852807847994) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147447) (lf 1130522263792844822) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860629) (lf 9329000506) (lf 14899675230) (lf 14563860629)) (node (lf 2039993) (lf 1035933474257109032) (lf 2039993) (lf 2039993)) (node (lf 6241755165) (lf 8486529200181396406336) (lf 6241755165) (lf 6241755165)) (node (lf 3326223) (lf 138002669437008) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 136348770959436) (lf 2214846487) (lf 2214846487)) (node (lf 5436416069) (lf 94563100737580) (lf 5436416069) (lf 5436416069)) (node (lf 125909316706469) (lf 131948912394316) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539277) (lf 111059801817096) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 6494001588452941152268) (lf 286739)) (node (lf 10625756950164884652048) (lf 1117009265149542484) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829174317131) (lf 8855337969871575646252) (lf 58829174317131) (lf 58829174317131)) (node (lf 6913040425) (lf 8855473099850629562452) (lf 6913040425) (lf 6913040425))) (node (node (lf 1155085) (lf 1035913685531148316) (lf 114359276273686) (lf 1155085)) (node (lf 1400875) (lf 981870486713860124) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906933904) (lf 8412670160794827784246) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946257) (lf 1130522262853320712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403111059) (lf 864791193341919286) (lf 828755801064947750) (lf 10403111059)) (node (lf 132503030833297) (lf 8855473069064303984668) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272279) (lf 1035951066443415610) (lf 15101272279) (lf 15101272279)) (node (lf 893021) (lf 1130496975696117792) (lf 893021) (lf 893021))) (node (node (lf 972878684649324680) (lf 1008911876090232843) (lf 8781623070961850581072) (lf 972878684649324680)) (node (lf 483375) (lf 131948912148520) (lf 483375) (lf 483375)) (node (lf 8265145767599913156766) (lf 8855392028460266979400) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211553) (lf 1130534362313244752) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3309935) (lf 107761535320076) (lf 1335443)) (node (lf 2617548835) (lf 1035947767908483083) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140427) (lf 1008900881645305900) (lf 51132727140427) (lf 51132727140427)) (node (lf 8120770601) (lf 9150666042126304673878) (lf 8120770601) (lf 8120770601))) (node (node (lf 81605370723245044590002182) (lf 109960223064104) (lf 7453250302382673575962) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 7379517370382741323804) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 9150611981338590085174) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464107209818288) (lf 1130514566540247052) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10537312403) (lf 100064887128118) (lf 8191327237512327004198) (lf 10537312403)) (node (lf 12013838485) (lf 864791188308672552) (lf 12013838485) (lf 12013838485)) (node (lf 52233044189259) (lf 8412616123096857378880) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018081) (lf 1130525563267301412) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043492070650799079562) (lf 954873081225707592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1080983764853276712) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 9150611991234194735176) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522861) (lf 87970057289736) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 7453178241490100633620) (lf 13221568645)) (node (lf 11611185315) (lf 1080987063388209163) (lf 11611185315) (lf 11611185315)) (node (lf 7449731147) (lf 1035927976698921014) (lf 7449731147) (lf 7449731147)) (node (lf 7315742821) (lf 9150666047623862812768) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187857) (lf 9329000488) (lf 7969903251635556663322) (lf 1187857)) (node (lf 1062944631225090188) (lf 8855301932278463594524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 972894631594852500) (lf 1080969471201902650) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056403) (lf 1130525562193559572) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546408279781031942) (lf 117657073008698) (lf 1071957878195994672) (lf 84023517546408279781031942)) (node (lf 1107986675685277846) (lf 119852807700520) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224362949183415074970) (lf 9150539929242110165056) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 1130517867088445482) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 119856096297036) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 1117024657037197352) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746396616225063072) (lf 1080983764853276748) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3522881) (lf 828759097586614280) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061023700435124228) (lf 774704907143184412) (lf 6493974572352735019030) (lf 9740061023700435124228)) (node (lf 127005875364007) (lf 1080990363735162982) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750363153) (lf 7896107283534492270646) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211023) (lf 138000521404464) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456905) (lf 954857688331354156) (lf 8781587015776552484896) (lf 11879456905)) (node (lf 11745452199) (lf 8265096193911231774748) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 7114162234) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 1130493676758532122) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376969) (lf 136347495383051) (lf 999917876880851032) (lf 12416376969)) (node (lf 3959840811) (lf 109956263641128) (lf 3959840811) (lf 3959840811)) (node (lf 15101305045) (lf 8855473088855513284672) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 1130514570298343492) (lf 3277077) (lf 3277077))) (node (node (lf 253979) (lf 981901276059746388) (lf 253979) (lf 253979)) (node (lf 4899512329) (lf 94565114003500) (lf 4899512329) (lf 4899512329)) (node (lf 125909249589412) (lf 8265105231896812109908) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293521) (lf 130851011411976) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 828755799320117260) (lf 1106053)) (node (lf 12953329823) (lf 1035945571099918422) (lf 12953329823) (lf 12953329823)) (node (lf 58829979607107) (lf 981879282807177260) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121016393) (lf 8855419057754612645974) (lf 8121016393) (lf 8121016393))) (node (node (lf 81000833945388945089052676) (lf 1116978478555529244) (lf 8191291199919214952470) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 85769020833820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 8855401025763917086774) (lf 6107603027) (lf 6107603027)) (node (lf 7584194641) (lf 1130484879725854732) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161240211) (lf 954863185621057590) (lf 8191147093527231856678) (lf 14161240211)) (node (lf 1080961229026328720) (lf 819749693805658152) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709622493385) (lf 1080989262411497530) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105595) (lf 16845635616) (lf 2105595) (lf 2105595))) (node (node (lf 50029725442067) (lf 1026926277485690944) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732417493144888000542) (lf 1026937269984591912) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1004422578034032798) (lf 8486466154184659615816) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227943) (lf 6124949611188743929864) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3359091) (lf 122055186694156) (lf 1089541)) (node (lf 6644129827) (lf 1080983764853276683) (lf 6644129827) (lf 6644129827)) (node (lf 44535388872717) (lf 9150620983040286703660) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030211084331) (lf 8486529214475047567450) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1433745) (lf 116557292929064) (lf 8781415875692177211418) (lf 1433745)) (node (lf 90673421238059478307651620) (lf 8486322014807327686684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632900) (lf 1080963973644107830) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 1130525561656688652) (lf 958547) (lf 958547))) (node (node (lf 14295474325) (lf 1116992772475125814) (lf 8781442906086034505770) (lf 14295474325)) (node (lf 101167016476820) (lf 963870381587218472) (lf 101167016476820) (lf 101167016476820)) (node (lf 50033349713947) (lf 954868679756578880) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 138001058676774) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 1008916276754251848) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 123152416636968) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490593) (lf 1080973869248757832) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309873) (lf 828752500516749320) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 91269397528596) (lf 11074183301)) (node (lf 15369347237) (lf 1117015862219309152) (lf 15369347237) (lf 15369347237)) (node (lf 16040730831) (lf 7379562420672666271798) (lf 16040730831) (lf 16040730831)) (node (lf 7584194637) (lf 1080989262411546724) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 136347495235595) (lf 8781623041275036631066) (lf 5435957261)) (node (lf 3288719399) (lf 8043681221830785957916) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 963880277192015930) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 1130493676490096662) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 123151745236999) (lf 7969930285327948841008) (lf 14429905047)) (node (lf 12953526455) (lf 131948912001064) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 9150548936441364922432) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 16845766704) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 125353654517836) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404162) (lf 819749695282135084) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15504023779) (lf 1080987063388209228) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 8781442887394336833544) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13490004101) (lf 864776894657298439) (lf 7969714098252183502870) (lf 13490004101)) (node (lf 1035927981531652230) (lf 131950724382826) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 101553901350691461298454544) (lf 900819988146356278) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449960527) (lf 1130484879457419272) (lf 7449960527) (lf 7449960527))) (node (node (lf 14027202705) (lf 1026915282369413164) (lf 91270471270436) (lf 14027202705)) (node (lf 1450033) (lf 9150539909450900865052) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1117009263874179130) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 101165405478938) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458901) (lf 900825487919087680) (lf 118760409858116) (lf 12416458901)) (node (lf 4362575931) (lf 1008916274136809512) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 9150666030031676768320) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 16846028880) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 1008922874092453972) (lf 10805829787) (lf 10805829787)) (node (lf 5973286921) (lf 864785691555921964) (lf 5973286921) (lf 5973286921)) (node (lf 7449927719) (lf 9150548947436481200212) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 5682272791614206427148) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 84671790792716) (lf 155653)) (node (lf 14966579351) (lf 116555346771979) (lf 14966579351) (lf 14966579351)) (node (lf 118761216090308) (lf 8855301941074556616748) (lf 118761216090308) (lf 118761216090308)) (node (lf 130857387704486) (lf 8486511196778003169364) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 221195) (lf 954848891969896476) (lf 8781442895090918227990) (lf 221195)) (node (lf 26940786663433) (lf 1117024658312331376) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085524113) (lf 1008906378532192310) (lf 123709085524113) (lf 123709085524113)) (node (lf 131957436235950) (lf 1130494775062216712) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3422740499) (lf 1116987273641295883) (lf 7969786163542802956324) (lf 3422740499)) (node (lf 91880723694654925561987088) (lf 8855419025868775440412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769417) (lf 1008926169741606970) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 936833392740794394) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458889) (lf 963875882433953856) (lf 118761215164496) (lf 12416458889)) (node (lf 4094009373) (lf 1117002666804314152) (lf 4094009373) (lf 4094009373)) (node (lf 123710025195735) (lf 1117002666804346952) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 1130517869235929162) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138823) (lf 3359083) (lf 7969786150348663422988) (lf 1138823)) (node (lf 15100813469) (lf 1080981567642140758) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439491) (lf 1080958476085723180) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584129065) (lf 9150593984532266614870) (lf 7584129065) (lf 7584129065))) (node (node (lf 774698310208405636) (lf 100059182333963) (lf 7969714100451206758426) (lf 774698310208405636)) (node (lf 95669055742090) (lf 8043555121041219354652) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698586323) (lf 8855419040162426601526) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363505) (lf 1130493675819008012) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243008891726479364) (lf 981884783653765174) (lf 107763280150566) (lf 1243008891726479364)) (node (lf 3959873587) (lf 954857684640038952) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 131948912394298) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 1130494776941264932) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 105562445267008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288670369) (lf 1026938369496236072) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 8412724213885960978504) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 7674512142180183867400) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 8781587004781436207116) (lf 1409392645)) (node (lf 11476983971) (lf 1026943869403299936) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939107644646129676) (lf 900819985864540214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164705535475786) (lf 1117012562409242714) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1302663) (lf 123154362794024) (lf 972878684917268506) (lf 1302663)) (node (lf 97318390292621) (lf 1008892084880883740) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330785941) (lf 954868679756480570) (lf 121510330785941) (lf 121510330785941)) (node (lf 679987) (lf 1130494775867523092) (lf 679987) (lf 679987))) (node (node (lf 14295474325) (lf 109960223064122) (lf 118758665027626) (lf 14295474325)) (node (lf 101717107957927) (lf 100062672109608) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287405265141786) (lf 105560230428736) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293443) (lf 1130525563401519142) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 1080973871060746312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55530505183301) (lf 1080989262411497512) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 1026937269984591948) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 91268592222216) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3506559) (lf 972878684514615316) (lf 188423)) (node (lf 56628540153895) (lf 1080989262411497483) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 9150666050922397696102) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 94567328596012) (lf 8781442900588476366880) (lf 5436088337)) (node (lf 7449468971) (lf 954848888547278876) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568621101266) (lf 1080973869248479290) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2023543) (lf 16845553686) (lf 2023543) (lf 2023543))) (node (node (lf 10805764245) (lf 126453166161978) (lf 936856486981271620) (lf 10805764245)) (node (lf 16711622839) (lf 963875879145439272) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 8855419045659984740416) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 1130534360165761072) (lf 3244303) (lf 3244303))) (node (node (lf 990879889489035404) (lf 131950724382796) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026937276696404100) (lf 9150404810258172526636) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876069) (lf 126450951569484) (lf 1876069) (lf 1876069)) (node (lf 3440973) (lf 107761266884616) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 6272613637970259607564) (lf 155659)) (node (lf 53328528777233) (lf 1080980468130512980) (lf 53328528777233) (lf 53328528777233)) (node (lf 972891882211803272) (lf 8265042159511796252716) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584145509) (lf 8486529211176512684116) (lf 7584145509) (lf 7584145509))) (node (node (lf 1269899) (lf 1008892087766876188) (lf 972878684648833046) (lf 1269899)) (node (lf 3288670245) (lf 900805692213231644) (lf 3288670245) (lf 3288670245)) (node (lf 1008921229322158224) (lf 1080963973643862070) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 131407076245678) (lf 16845438984) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 100064886734902) (lf 114360215797796) (lf 10403094675)) (node (lf 132503030849709) (lf 9150593952646429409308) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384981) (lf 1080983764853276730) (lf 14564384981) (lf 14564384981)) (node (lf 136905708208312) (lf 1130534358689366042) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 828750302433935496) (lf 981890277923356683) (lf 130856782774366) (lf 828750302433935496)) (node (lf 532535) (lf 125351037075496) (lf 532535) (lf 532535)) (node (lf 123710025162911) (lf 8412670170690432434248) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490077) (lf 999913474338046032) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3506539) (lf 936849886958714892) (lf 1204363)) (node (lf 123708011454609) (lf 1008926172627337306) (lf 123708011454609) (lf 123708011454609)) (node (lf 119860392116362) (lf 8043744281021662281772) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121098313) (lf 8855473100950141190230) (lf 8121098313) (lf 8121098313))) (node (node (lf 139271) (lf 9328607272) (lf 828755800259641370) (lf 139271)) (node (lf 26941055131685) (lf 9150359765465805717532) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 9150593966940080570422) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011731837136) (lf 1130500272888872972) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537312403) (lf 1026920779927552054) (lf 118758396592166) (lf 10537312403)) (node (lf 12282388643) (lf 1080958476085461032) (lf 12282388643) (lf 12282388643)) (node (lf 16711885001) (lf 7822320312737077985344) (lf 16711885001) (lf 16711885001)) (node (lf 909407) (lf 16845668388) (lf 909407) (lf 909407))) (node (node (lf 120407194837147) (lf 1116998268757737483) (lf 120407194837147) (lf 120407194837147)) (node (lf 140750441873568) (lf 1008926169741606952) (lf 140750441873568) (lf 140750441873568)) (node (lf 12986944727638820388896) (lf 9150593976835685220424) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440941) (lf 84671522357256) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 6272586620770541846548) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 1035951068926492768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 981884780365168694) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164155175485482) (lf 9150612004428334268512) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695903) (lf 125353654517800) (lf 114359544709146) (lf 1695903)) (node (lf 130303739076749) (lf 1116978477548388380) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 1026926274868150330) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023635) (lf 936830094205911060) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044682629126) (lf 9328754746) (lf 12349472816) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 109955995090984) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 8412670166292385923136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 138001058709546) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 116557561364556) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853827) (lf 1117019159478976552) (lf 117111478853827) (lf 117111478853827)) (node (lf 9445746397716005191840) (lf 1117009263874179148) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408193) (lf 6494019600652427411464) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 123154362793995) (lf 122055723565076) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 126450951569419) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62127843418185) (lf 8855301946572114755638) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929895) (lf 137999447662624) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 94567060308012) (lf 1071957877122252832) (lf 11879456909)) (node (lf 11879702699) (lf 1035913683047907356) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621101206) (lf 123151745384506) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 974951) (lf 1130525562327777302) (lf 974951) (lf 974951))) (node (node (lf 10805764233) (lf 131948912001035) (lf 15973417070) (lf 10805764233)) (node (lf 16711688377) (lf 105560230330408) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 8855464081656258527296) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 138003608961118) (lf 3178773) (lf 3178773))) (node (node (lf 270367) (lf 963886877550231636) (lf 270367) (lf 270367)) (node (lf 44535120437257) (lf 981879282807029804) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497435301) (lf 136347495776332) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178833) (lf 114358336749576) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 828753600296828940) (lf 548883)) (node (lf 87046201075363972919820304) (lf 981902375571374166) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50032947060803) (lf 9150485875051465343020) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121098343) (lf 1117009263874359380) (lf 8121098343) (lf 8121098343))) (node (node (lf 42334217707533) (lf 85771235967004) (lf 118757322850326) (lf 42334217707533)) (node (lf 58827026571307) (lf 1008892084880736284) (lf 58827026571307) (lf 58827026571307)) (node (lf 1080987069898621072) (lf 8855392018564662329398) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7584211025) (lf 999873891919446024) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013723795) (lf 900819990092513334) (lf 93469628776486) (lf 12013723795)) (node (lf 132504104607889) (lf 9150620974244193681436) (lf 132504104607889) (lf 132504104607889)) (node (lf 136903762043081) (lf 1080987063388209210) (lf 136903762043081) (lf 136903762043081)) (node (lf 892989) (lf 792721503199559712) (lf 892989) (lf 892989))) (node (node (lf 972878685320429704) (lf 1008911878976176192) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 483359) (lf 136347495530536) (lf 483359) (lf 483359)) (node (lf 1008928926708973726) (lf 9150539933640156676168) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244321) (lf 1130534362850115672) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3408241) (lf 7969876222341210996748) (lf 1597587)) (node (lf 2885984291) (lf 1035947770391609434) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 1026915280154820652) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196226605658701896) (lf 8412724223781565628506) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 1187979) (lf 109960491499560) (lf 7674611231267590848538) (lf 1187979)) (node (lf 59926403964941) (lf 819740899189112860) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043744303020015894674) (lf 1035927976967716918) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731607728) (lf 936825696159399948) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117108525670547) (lf 1080963975456096310) (lf 828759099868315690) (lf 117108525670547)) (node (lf 12416491669) (lf 900819985864507432) (lf 12416491669) (lf 12416491669)) (node (lf 51133398212635) (lf 8486403099391829803072) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018049) (lf 1130534359360454692) (lf 17249018049) (lf 17249018049))) (node (node (lf 981871590655615114) (lf 954873077803057163) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13624713411) (lf 1117012562409111592) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 1035937872572366920) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 7969714090555602108424) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 7969687075554907602964) (lf 10000375941)) (node (lf 125905692565667) (lf 1080987065200279648) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449862223) (lf 100062672142390) (lf 7449862223) (lf 7449862223)) (node (lf 7315742797) (lf 1035953265735155812) (lf 7315742797) (lf 7315742797))) (node (node (lf 1140957193) (lf 131950455947304) (lf 7969930273233320935450) (lf 1140957193)) (node (lf 1062946280693858444) (lf 9150449837458353291292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 990909030104334484) (lf 1116998268757737530) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056371) (lf 1130534358286712852) (lf 2056371) (lf 2056371))) (node (node (lf 12282159251) (lf 119855827861562) (lf 114361021104176) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 123151745237032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 8043744292016778559552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 1130525563669954602) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 123154362794060) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 819749694074175532) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 1117012562409111628) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 96766150443016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 828750302432985110) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 1117019159478976523) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553310987325458780586000) (lf 8265042165009354391606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584210991) (lf 2056309) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940553) (lf 963864887586111532) (lf 8191327234213792120864) (lf 14026940553)) (node (lf 16040452267) (lf 8412670146501176623132) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 136347495530554) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130775) (lf 1130494776270176282) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563860617) (lf 136348770959418) (lf 1071975470918910040) (lf 14563860617)) (node (lf 3959840795) (lf 954873077803057192) (lf 3959840795) (lf 3959840795)) (node (lf 15101304989) (lf 9150620994035402981440) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 1130522266879852612) (lf 3162391) (lf 3162391))) (node (node (lf 253975) (lf 981901273039798283) (lf 253975) (lf 253975)) (node (lf 5973352521) (lf 1080958476085575724) (lf 5973352521) (lf 5973352521)) (node (lf 1062975421309026468) (lf 8412679184486756958292) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342673) (lf 7969930263337716285448) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 93467883945996) (lf 1138821)) (node (lf 15100813471) (lf 1035945568885194763) (lf 15100813471) (lf 15100813471)) (node (lf 99739700883462732043010058) (lf 1008900880974053420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121016361) (lf 9150566962934502342742) (lf 8121016361) (lf 8121016361))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142603) (lf 8781623039076013375510) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 1080949679992406044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933395) (lf 9150548930943806783542) (lf 5704933395) (lf 5704933395)) (node (lf 7583965233) (lf 1130485979237498892) (lf 7583965233) (lf 7583965233))) (node (node (lf 7748434236364146507923) (lf 954863185889493046) (lf 12349390886) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 94561892663336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930389) (lf 1117018059967332410) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056429) (lf 1130514567882424352) (lf 2056429) (lf 2056429))) (node (node (lf 50031738724379) (lf 1035933476472012864) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 1035944469373550632) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 963880278534307912) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 6493884492663606050824) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3252619) (lf 130851279847436) (lf 872488965)) (node (lf 11208532131) (lf 1080983766665396314) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114947140) (lf 1080958476085968940) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930564976683) (lf 8855464095949909688410) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695889) (lf 116557561364520) (lf 828759098794573850) (lf 1695889)) (node (lf 90673421238059478307651596) (lf 9150404801462079504412) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632852) (lf 1116992771199942710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 1130534357749841932) (lf 958515) (lf 958515))) (node (node (lf 1220741) (lf 105557411708935) (lf 909828291207708714) (lf 1220741)) (node (lf 11946721428) (lf 981884780365135912) (lf 11946721428) (lf 11946721428)) (node (lf 12765570287955625001034) (lf 981890277923455040) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1157561459784024256) (lf 16845684774) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143888236565) (lf 1026930672914726923) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 1080987063388209192) (lf 15235375299) (lf 15235375299)) (node (lf 123709890961617) (lf 1117002666804592712) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 90169080578056) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 6494019607249497178132) (lf 13221666949)) (node (lf 125905692565637) (lf 1035953265466703883) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 864791189114060854) (lf 14966972619) (lf 14966972619)) (node (lf 7584194605) (lf 1117018059967381604) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731785) (lf 136348770959400) (lf 91270202834976) (lf 2214731785)) (node (lf 401455) (lf 8265042150715703230492) (lf 401455) (lf 401455)) (node (lf 12618104422856315822162) (lf 981894675969933370) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1126035161941164210) (lf 1130494776001740822) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 118208171532435) (lf 123154631229498) (lf 8191327243009885143088) (lf 118208171532435)) (node (lf 1515703) (lf 136347495383080) (lf 1515703) (lf 1515703)) (node (lf 6241869901) (lf 8265123235300205346880) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 1130514568956166192) (lf 3260685) (lf 3260685))) (node (node (lf 720662262378037388) (lf 126450682920971) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 954873085387358340) (lf 8043600165833586163756) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369789635) (lf 1117015860944044108) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 12349145096) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490069641) (lf 864776894657298443) (lf 8781370837496880168982) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 136347495776267) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573321) (lf 8855337975369133785142) (lf 123709085573321) (lf 123709085573321)) (node (lf 110620845065368920025317422) (lf 1130485978969063432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 8781397866791225835556) (lf 1204243)) (node (lf 35737416605737) (lf 8043744272225569259548) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882121) (lf 981902372551442490) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 138001058578458) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942549) (lf 105558217064459) (lf 7969930296323065118788) (lf 14563942549)) (node (lf 4094124077) (lf 1026930672914726952) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034775) (lf 954873077803089992) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 16846094424) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 1026937272333533268) (lf 10805829783) (lf 10805829783)) (node (lf 119311039013061) (lf 8043645201829859950636) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143526567) (lf 8265123246295321624660) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 828744804203675660) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 7969687071156861091852) (lf 286725)) (node (lf 999887088878043286) (lf 116557561544788) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 114362699776136) (lf 9150449846254446313516) (lf 114362699776136) (lf 114362699776136)) (node (lf 135255434215590) (lf 1008922871877861460) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 352267) (lf 954848892238331932) (lf 12349259798) (lf 352267)) (node (lf 3288670247) (lf 774704900767809564) (lf 3288670247) (lf 3288670247)) (node (lf 132505178546321) (lf 1026920777310109750) (lf 132505178546321) (lf 132505178546321)) (node (lf 1080995317645164718) (lf 1130496974085505032) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3422773267) (lf 1116987274916986924) (lf 8781442902787499622436) (lf 3422773267)) (node (lf 91882494582086001678942224) (lf 9150566931048665137180) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509781) (lf 1026940568519524410) (lf 123709622509781) (lf 123709622509781)) (node (lf 140754200477912) (lf 1130517866014703642) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14563942537) (lf 963875879145439243) (lf 130855843250256) (lf 14563942537)) (node (lf 4362559543) (lf 116553870311464) (lf 4362559543) (lf 4362559543)) (node (lf 123710025195727) (lf 7896161336625625464904) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 1130522267282505802) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3391851) (lf 8781442889593360089100) (lf 1204359)) (node (lf 123708011454621) (lf 1117010364392734806) (lf 123708011454621) (lf 123708011454621)) (node (lf 981897982089117834) (lf 1116987273641558060) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121000009) (lf 8486529212276024311894) (lf 8121000009) (lf 8121000009))) (node (node (lf 774704907479523466) (lf 100064886702120) (lf 8781370839695903424538) (lf 774704907479523466)) (node (lf 94569476931722) (lf 8412490002516081475612) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 9150566945342316298294) (lf 14295916739) (lf 14295916739)) (node (lf 132507191877809) (lf 1130494775330652172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981046450943836164) (lf 1008906381149601846) (lf 7969876236634862157862) (lf 10182981046450943836164)) (node (lf 1499315) (lf 981879282806915112) (lf 1499315) (lf 1499315)) (node (lf 136904298930377) (lf 136347495776314) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754267504860) (lf 1130496975964553252) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85232590957989897477251082) (lf 1080969471201902603) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197695665) (lf 1035945568885194792) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 8486511190180933402696) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260715) (lf 82472499068936) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 5903633724897170210836) (lf 2483134469)) (node (lf 12013854883) (lf 1026943869671735392) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114897932) (lf 100060658876470) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355938164705535475754) (lf 9150666044325327929434) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1433735) (lf 123151745089547) (lf 999900282681540634) (lf 1433735)) (node (lf 95119232770189) (lf 1026906483658801180) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 963875879145439290) (lf 117112149942421) (lf 117112149942421)) (node (lf 13651122103079349665842) (lf 1130500273425743892) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14295408773) (lf 109955995090955) (lf 130853293113386) (lf 14295408773)) (node (lf 101717107859607) (lf 1080963973643681832) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 1080969471202000960) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 1130534359494672422) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 1117002667811340360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042054213) (lf 1117018059967332392) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 1035944469373550668) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244351) (lf 7674593206973476683784) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 100064886702087) (lf 107762072190996) (lf 319495)) (node (lf 88858040197222780681601030) (lf 1080989264223535204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750412361) (lf 8412580088802280210486) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177901) (lf 1117024657037197418) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 12349341728) (lf 5436219409)) (node (lf 385063) (lf 981870486714155036) (lf 385063) (lf 385063)) (node (lf 999917878962176150) (lf 1117002666804314170) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 991351) (lf 1130514567211335702) (lf 991351) (lf 991351))) (node (node (lf 10134659209) (lf 7114014727) (lf 13960151120) (lf 10134659209)) (node (lf 1581241) (lf 981890277923356712) (lf 1581241) (lf 1581241)) (node (lf 6241820749) (lf 9150566950839874437184) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 2056376) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 136348502523980) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 864785690750566444) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1080990361923141708) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 7674728314962298044424) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 87970325725196) (lf 286731)) (node (lf 53330676293661) (lf 1117009264881107028) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 8486403088396713525292) (lf 1663051) (lf 1663051)) (node (lf 8121016421) (lf 8855464092651374805076) (lf 8121016421) (lf 8121016421))) (node (node (lf 1400971) (lf 1026906486276390940) (lf 1071957876451164182) (lf 1400971)) (node (lf 2751766537) (lf 85767007567900) (lf 2751766537) (lf 2751766537)) (node (lf 1080978823360086160) (lf 1116992771199696950) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1974385) (lf 1130514566271811592) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 864791193073483830) (lf 118758262374436) (lf 12013707411)) (node (lf 132504104607919) (lf 8855464061865049227292) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709622509769) (lf 1117012562409111610) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754200232120) (lf 1130493677161185312) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 972865490509791368) (lf 981890281211904064) (lf 7969930299621600002122) (lf 972865490509791368)) (node (lf 3959873583) (lf 126450682921000) (lf 3959873583) (lf 3959873583)) (node (lf 122610245099727) (lf 8486457146985404858440) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522845) (lf 1130525566220091472) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3539307) (lf 972878683977744396) (lf 1335435)) (node (lf 8265006124671624773776) (lf 1026940568519524363) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 981897982089117834) (lf 8855419034664868462636) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121098281) (lf 9150621006130030886998) (lf 8121098281) (lf 8121098281))) (node (node (lf 385041) (lf 105562176487464) (lf 7231889373497756303386) (lf 385041)) (node (lf 33538393350187) (lf 819740897981153308) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134419) (lf 1026920777712959542) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837104) (lf 101164465954828) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220755) (lf 1035927976698888203) (lf 122056931524646) (lf 1220755)) (node (lf 12282388627) (lf 1116987273641295912) (lf 12282388627) (lf 12282388627)) (node (lf 9150593986187843240136) (lf 7896107289032050409536) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 210014640652382) (lf 1130514568150859812) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120407060603027) (lf 1116998270033264704) (lf 120407060603027) (lf 120407060603027)) (node (lf 140750441808032) (lf 1026940568519524392) (lf 140750441808032) (lf 140750441808032)) (node (lf 123710025212113) (lf 8486529204579442917448) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 7453178234893030866952) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 828747003763834900) (lf 10000343173)) (node (lf 1351717) (lf 123154631311456) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 1008906378532044854) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 8855473106447699329120) (lf 1941613) (lf 1941613))) (node (node (lf 1695919) (lf 126450682626059) (lf 122056126218266) (lf 1695919)) (node (lf 1062946280693907620) (lf 8043645193033766928412) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990910679573217476) (lf 1035933474257109050) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023603) (lf 1130517865612050452) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238822162438) (lf 116553870163979) (lf 936849889374634032) (lf 10256777044238822162438)) (node (lf 828762948696850582) (lf 116553870164008) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675162) (lf 8486457142587358347328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 16845717546) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 117656804573260) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 131948912394280) (lf 125907571876035) (lf 125907571876035)) (node (lf 9445746397716005126304) (lf 1008926169741606988) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473729) (lf 828755799051681800) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 85770966990876) (lf 5903651740395191353366) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 126453166194790) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192781) (lf 9150449851752004452406) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211051) (lf 137999716098084) (lf 7584211051) (lf 7584211051))) (node (node (lf 14026940557) (lf 94567328743468) (lf 114359947362336) (lf 14026940557)) (node (lf 11879702695) (lf 1080949679992700956) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951382) (lf 125351037075514) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974935) (lf 1130534358420930582) (lf 974935) (lf 974935))) (node (node (lf 12416458903) (lf 131950724382778) (lf 972888582535184458) (lf 12416458903)) (node (lf 4094124075) (lf 1080969471201902632) (lf 4094124075) (lf 4094124075)) (node (lf 14832853205) (lf 9150611986836148224064) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 138004682702958) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 963886877818667092) (lf 6375612447) (lf 6375612447)) (node (lf 5973286981) (lf 1008900880973905964) (lf 5973286981) (lf 5973286981)) (node (lf 129757741859012) (lf 1117024657037197388) (lf 129757741859012) (lf 129757741859012)) (node (lf 3244369) (lf 118756383326216) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3440993) (lf 91268860657676) (lf 548899)) (node (lf 10625756967207516225552) (lf 1008923973335646294) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979623499) (lf 954857684640301100) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584145481) (lf 9150666041026793046100) (lf 7584145481) (lf 7584145481))) (node (node (lf 42334217805837) (lf 1080949679992307723) (lf 122055857782806) (lf 42334217805837)) (node (lf 32438613270563) (lf 1026906483658653724) (lf 32438613270563) (lf 32438613270563)) (node (lf 1728595) (lf 9150539923744552026166) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 1130525561388253192) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161207443) (lf 900819990360948790) (lf 828759099599880230) (lf 14161207443)) (node (lf 864788446912544912) (lf 1116978477548781596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564384969) (lf 1117015860944044090) (lf 14564384969) (lf 14564384969)) (node (lf 761917) (lf 1130500274231050272) (lf 761917) (lf 761917))) (node (node (lf 972878685320413320) (lf 1026926277217255488) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 450607) (lf 963886874261880872) (lf 450607) (lf 450607)) (node (lf 1008928926708908190) (lf 8265105225299742343240) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 1071978764957499486) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3457393) (lf 111060070252556) (lf 1597603)) (node (lf 2886000675) (lf 119853881704459) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 1035922479409578028) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196221107966115880) (lf 8855446081551400173658) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1187975) (lf 9060319272) (lf 7969759136447480545306) (lf 1187975)) (node (lf 26941055082509) (lf 8043600157037493141532) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8855473083357955145782) (lf 1744981) (lf 1744981)) (node (lf 1153054011597390000) (lf 1130517865075179532) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14295408787) (lf 1116992772206690358) (lf 7453277332776530870314) (lf 14295408787)) (node (lf 12349489316) (lf 100060658843688) (lf 12349489316) (lf 12349489316)) (node (lf 52232909905995) (lf 8855337980866691924032) (lf 52232909905995) (lf 52232909905995)) (node (lf 17248952545) (lf 1130496976098770982) (lf 17248952545) (lf 17248952545))) (node (node (lf 981870491076804746) (lf 963880280480464968) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161584323) (lf 1026943867054456872) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 8855473093253559795784) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244337) (lf 6125057697579801018376) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 8781343814799604269076) (lf 11074117765)) (node (lf 15369281699) (lf 1117015861950873696) (lf 15369281699) (lf 15369281699)) (node (lf 14027448523) (lf 1080963973643714614) (lf 14027448523) (lf 14027448523)) (node (lf 7315742765) (lf 8855473108646722584676) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731789) (lf 131950724382760) (lf 8191291202118238208026) (lf 2214731789)) (node (lf 1433647) (lf 900805692481929244) (lf 1433647) (lf 1433647)) (node (lf 990910679573102740) (lf 109956263641146) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1859795) (lf 1130488178931875862) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 119852807700491) (lf 118759067680816) (lf 14429642899)) (node (lf 1107986675685179542) (lf 125351036928040) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 8265105220901695832128) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 1130534359763107882) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 123154631229516) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 7084369473998944649260) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 1026943867054456908) (lf 7181475939) (lf 7181475939)) (node (lf 3260741) (lf 7674638242969750470664) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605864921497911300) (lf 85765799510027) (lf 7231844335302459260950) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 1117019160754192486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553901283135817486237712) (lf 8412616117599299239990) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449960551) (lf 138003608412254) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879587985) (lf 981879286095626284) (lf 6494001601647080685604) (lf 11879587985)) (node (lf 16040452263) (lf 8486457122796149047324) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 1008922871206674490) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 1130496975293464602) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139159) (lf 900825487650652224) (lf 1071978769453793374) (lf 14564139159)) (node (lf 3959775259) (lf 963880277192015912) (lf 3959775259) (lf 3959775259)) (node (lf 14832803997) (lf 1080969471202246720) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 16845979722) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 981901276328181844) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852041) (lf 1116987273641410604) (lf 48933703852041) (lf 48933703852041)) (node (lf 129757741613220) (lf 963886875604074580) (lf 129757741613220) (lf 129757741613220)) (node (lf 3375445) (lf 8191291192222633558024) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 7453250294686092181516) (lf 1204357)) (node (lf 123708011454623) (lf 1035945571368353878) (lf 123708011454623) (lf 123708011454623)) (node (lf 99740291179273090748661770) (lf 1026915279751970860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912811049) (lf 8412724221582542372950) (lf 6912811049) (lf 6912811049))) (node (node (lf 95118293082253) (lf 1116978478823964700) (lf 6272613645666841002010) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 1116978477548240924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 8265123229802647207990) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 1130488178260787212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1220629) (lf 963870384875814966) (lf 909828290939273254) (lf 1220629)) (node (lf 1080969475564880016) (lf 864785690750451752) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101272277) (lf 126450951569466) (lf 15101272277) (lf 15101272277)) (node (lf 2056413) (lf 1130517866417356832) (lf 2056413) (lf 2056413))) (node (node (lf 50031738740763) (lf 1035933474257109003) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575905) (lf 1080980466318344232) (lf 4362575905) (lf 4362575905)) (node (lf 53332690018385) (lf 8855401035659521736776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 7231754255613330292744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 7969903243938975268876) (lf 1409359877)) (node (lf 11476967587) (lf 1117012562409111559) (lf 11476967587) (lf 11476967587)) (node (lf 100344237589254090412032012) (lf 1116987273641803820) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 61030076801099) (lf 9150612001129799385178) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302667) (lf 117656804573224) (lf 7674638252865355120666) (lf 1302667)) (node (lf 90673421238057828838834188) (lf 864776894657544220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726246480931749908) (lf 9150666024534118629430) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 1130485979774369812) (lf 974947) (lf 974947))) (node (node (lf 14295408773) (lf 105562176487482) (lf 972878685991010346) (lf 14295408773)) (node (lf 12349374612) (lf 1008906378532012072) (lf 12349374612) (lf 12349374612)) (node (lf 12765570287955625000986) (lf 1008911876090331200) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195139) (lf 1130514568285077542) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 1035937874518523976) (lf 18143888236557) (lf 18143888236557)) (node (lf 1017928978064244931) (lf 1117015860944044072) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123709890961569) (lf 9150666034429723279432) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391803) (lf 8781388844198808289288) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 7969759133148945661972) (lf 13221798021)) (node (lf 15369281669) (lf 1035953267949748324) (lf 15369281669) (lf 15369281669)) (node (lf 16040714443) (lf 7822284278442500816950) (lf 16040714443) (lf 16040714443)) (node (lf 7315693645) (lf 9150666049822886068324) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473609) (lf 819749699509993516) (lf 6494019613846566944800) (lf 3288473609)) (node (lf 7449485359) (lf 8486403079600620503068) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 1008916274136809530) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991349) (lf 1130496975025029142) (lf 991349) (lf 991349))) (node (node (lf 118209782145171) (lf 125351036928007) (lf 8781623053369664536624) (lf 118209782145171)) (node (lf 16711622839) (lf 900825483422728232) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 8412697187890150195264) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 1130517867491098672) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 126453166161996) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026930679425286276) (lf 8264961094718503436332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369789603) (lf 125351439925324) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 936849886690279432) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900799099506311300) (lf 864776899690758172) (lf 6494019608349008805910) (lf 900799099506311300)) (node (lf 26940786663461) (lf 136348770959466) (lf 26940786663461) (lf 26940786663461)) (node (lf 132505178595529) (lf 9150485880549023481910) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 1130488177992351752) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675923) (lf 1035922481624170540) (lf 6494019616045590200356) (lf 1543675923)) (node (lf 62125695672361) (lf 8265123215508996046876) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287332425) (lf 1008923970718318650) (lf 53332287332425) (lf 53332287332425)) (node (lf 1117028512710705334) (lf 1130511268944838682) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12416360585) (lf 105562445021248) (lf 114362765934666) (lf 12416360585)) (node (lf 4094124061) (lf 1035937872303685672) (lf 4094124061) (lf 4094124061)) (node (lf 6510338139) (lf 1008916274136842312) (lf 6510338139) (lf 6510338139)) (node (lf 3326231) (lf 14899126366) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 1026937269984591883) (lf 14966595743) (lf 14966595743)) (node (lf 114912455598217) (lf 8265006130714777223212) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941351) (lf 8855419056655101018196) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359063) (lf 7674521151578461880332) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 8191048000041778364428) (lf 548869)) (node (lf 1318945) (lf 1080980466318344199) (lf 1318945) (lf 1318945)) (node (lf 118760746287240) (lf 900814488574951468) (lf 118760746287240) (lf 118760746287240)) (node (lf 135255904018598) (lf 8855446078252865290324) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 614411) (lf 963856091493089308) (lf 909828289865531414) (lf 614411)) (node (lf 2751782921) (lf 819740897712603164) (lf 2751782921) (lf 2751782921)) (node (lf 132506252353681) (lf 1035927976699068470) (lf 132506252353681) (lf 132506252353681)) (node (lf 131957436039342) (lf 1130500272620437512) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5570256915) (lf 100064618299446) (lf 12349374500) (lf 5570256915)) (node (lf 91882494649641645491191824) (lf 8412724189696705167388) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311441764553) (lf 1035947767908483130) (lf 119311441764553) (lf 119311441764553)) (node (lf 140754200477880) (lf 999883787524096026) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14564139169) (lf 963875882702389312) (lf 122060286967896) (lf 14564139169)) (node (lf 4362559535) (lf 119852807847976) (lf 4362559535) (lf 4362559535)) (node (lf 123710025195679) (lf 8043735289215570313288) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375389) (lf 1130525565817438282) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3441003) (lf 882806691430170636) (lf 1335431)) (node (lf 12953329809) (lf 1117010363385823243) (lf 12953329809) (lf 12953329809)) (node (lf 113263322349706) (lf 954857686116761644) (lf 113263322349706) (lf 113263322349706)) (node (lf 8120999977) (lf 8855464093750886432854) (lf 8120999977) (lf 8120999977))) (node (node (lf 774704907278172292) (lf 3892641799) (lf 91269800181786) (lf 774704907278172292)) (node (lf 95668988559498) (lf 8486276978811053899804) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 8412724203990356328502) (lf 14295916691) (lf 14295916691)) (node (lf 132507057660081) (lf 1130496974353940492) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1243039678052057092) (lf 1008906378532012043) (lf 111061815083046) (lf 1243039678052057092)) (node (lf 1466531) (lf 1035922479140667432) (lf 1466531) (lf 1466531)) (node (lf 15101272265) (lf 1117024657037197370) (lf 15101272265) (lf 15101272265)) (node (lf 974959) (lf 1130500274499485732) (lf 974959) (lf 974959))) (node (node (lf 85232590957989897410068490) (lf 1080969473014235200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115221553312) (lf 1080981565829988392) (lf 106115221553312) (lf 106115221553312)) (node (lf 12986944728738600517664) (lf 1008916274808094792) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309867) (lf 7674521149379438624776) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 7674521155976508391444) (lf 2483200005)) (node (lf 15235080355) (lf 1035951068658057312) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 954863182198292534) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535279146) (lf 8486529217773582450784) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1695879) (lf 123154631229480) (lf 1071957876719599642) (lf 1695879)) (node (lf 130303739125901) (lf 85769020981276) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510599237829) (lf 981890277923356730) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056439) (lf 16845537300) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 109960491499578) (lf 7969903260431649685546) (lf 1237015)) (node (lf 135802102669479) (lf 1116992771199516712) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 1116998268757835840) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 1130500274902138922) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663780156267462668) (lf 1117002668079775816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 126450951569448) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191888) (lf 116555346772044) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277119) (lf 8191102041038283653128) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 9328607239) (lf 114359142055956) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 1117018059967332363) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434569) (lf 8486367065097252634678) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676909) (lf 137997837049864) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 864785695783780396) (lf 936849888300892192) (lf 9731940489)) (node (lf 7449468967) (lf 1008892084881031196) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571222) (lf 116553870311482) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 1130517865746268182) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376981) (lf 7114014731) (lf 14497022040) (lf 12416376981)) (node (lf 16711688377) (lf 1026926274868150312) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 9150593972437638709312) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 138002266783818) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 136347495530507) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852101) (lf 900814488306401324) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076771388835266596) (lf 1117019159478976588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490125) (lf 7969876220142187741192) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 7969732107153134878732) (lf 548875)) (node (lf 10625612834976808796176) (lf 1117009263874179083) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 50033081294923) (lf 900814490588217388) (lf 50033081294923) (lf 50033081294923)) (node (lf 6913040457) (lf 9150611997831264501844) (lf 6913040457) (lf 6913040457))) (node (node (lf 1663115) (lf 1035913683047514123) (lf 8781532967083465801750) (lf 1663115)) (node (lf 3288670217) (lf 954848888546983964) (lf 3288670217) (lf 3288670217)) (node (lf 1080987069898670224) (lf 8265096208204882935862) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211053) (lf 1130517864806744072) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161191059) (lf 864791188308672523) (lf 7969903257133114802212) (lf 14161191059)) (node (lf 132504104607917) (lf 9150611967044938924060) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930391) (lf 1026943867054456890) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056411) (lf 1130494776672829472) (lf 2056411) (lf 2056411))) (node (node (lf 972878685320429716) (lf 1008911878707740736) (lf 8781650089261079969866) (lf 972878685320429716)) (node (lf 483383) (lf 7114162216) (lf 483383) (lf 483383)) (node (lf 1008928926708973774) (lf 954873079279550536) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178785) (lf 1071971068376105040) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1071957875780075532) (lf 1597579)) (node (lf 1335331) (lf 1026940571136852058) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 9150566939844758159404) (lf 44535388921925) (lf 44535388921925)) (node (lf 7583899689) (lf 1117010363385987158) (lf 7583899689) (lf 7583899689))) (node (node (lf 647215) (lf 105562444922920) (lf 93468823470106) (lf 647215)) (node (lf 26941055131661) (lf 7084369465202851627036) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 8855464076158700388406) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 16845471756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295408787) (lf 1035927979182309430) (lf 130853024677926) (lf 14295408787)) (node (lf 12416606373) (lf 100059450884136) (lf 12416606373) (lf 12416606373)) (node (lf 1794139) (lf 8265042170506912530496) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 1130517866685792292) (lf 17249018097) (lf 17249018097))) (node (node (lf 711654513434574986) (lf 109956263641099) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027619828400288) (lf 1035947767908483112) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025212065) (lf 8855464086054305038408) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506477) (lf 828750301493461000) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 84672327663636) (lf 11074084997)) (node (lf 55528357437477) (lf 1080987064931844192) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989323) (lf 1026920777309962294) (lf 6375989323) (lf 6375989323)) (node (lf 7584194667) (lf 1117015860944126048) (lf 7584194667) (lf 7584194667))) (node (node (lf 7600842271574581133446) (lf 126453166161960) (lf 7674755346455666966554) (lf 7600842271574581133446)) (node (lf 1062946280693907596) (lf 864776897476165660) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573217428) (lf 105560230330426) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056419) (lf 1130522263658627092) (lf 2056419) (lf 2056419))) (node (node (lf 10256777044239291965446) (lf 116557561364538) (lf 972878686393663536) (lf 10256777044239291965446)) (node (lf 1107986675685277862) (lf 117653516009512) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029609626) (lf 8855392024062220468288) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 1130514568553513002) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 119852807847947) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377182403) (lf 136347495776296) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397715736690848) (lf 1026940568519524428) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3506497) (lf 93467615510536) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926016521) (lf 85771235426332) (lf 7674539171474529533974) (lf 40134926016521)) (node (lf 127005875298467) (lf 1080990361923141643) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192777) (lf 7822320307239519846454) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 138000118751274) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715081) (lf 954857688062918700) (lf 118757993938976) (lf 10805715081)) (node (lf 16040468655) (lf 1116978477548535836) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 126450682921018) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 1130491477735243802) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942551) (lf 136348502523962) (lf 972891881070067792) (lf 14563942551)) (node (lf 4094124059) (lf 1116998268757737512) (lf 4094124059) (lf 4094124059)) (node (lf 14832853149) (lf 1035933474525855808) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 16845930564) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 981901273039798279) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 1026915279751823404) (lf 48933166948361) (lf 48933166948361)) (node (lf 129757741858980) (lf 8043744303011894837332) (lf 129757741858980) (lf 129757741858980)) (node (lf 3260753) (lf 122054918258696) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 6494019602851450667020) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 1008923973604081750) (lf 10805829789) (lf 10805829789)) (node (lf 58829979639883) (lf 963864884029259820) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584145449) (lf 981902373625217110) (lf 7584145449) (lf 7584145449))) (node (node (lf 80999653353768227677749252) (lf 1080949681804935196) (lf 130851950936086) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 1035913683047612444) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 8265105215404137693238) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 1130534357481406472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 100064886882358) (lf 96768163708966) (lf 12013756563)) (node (lf 1080969475564880044) (lf 9150666010240467468316) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711885015) (lf 1035953265466703930) (lf 16711885015) (lf 16711885015)) (node (lf 1711431637323710524) (lf 138001058627616) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1269787) (lf 1026926274868150283) (lf 1269787) (lf 1269787)) (node (lf 450591) (lf 1008922871206674472) (lf 450591) (lf 450591)) (node (lf 1008928926440472734) (lf 8412679177889687191624) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162407) (lf 1130534363252768862) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 114358605185036) (lf 7158066364012550996100)) (node (lf 3422904355) (lf 119856096428122) (lf 3422904355) (lf 3422904355)) (node (lf 59928820162629) (lf 8855473077860397006892) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030211084363) (lf 9150593986731289870426) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1302673) (lf 9328754728) (lf 8191120065332397817882) (lf 1302673)) (node (lf 90671650296583557193433100) (lf 8412535038512355262492) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933972254741) (lf 9150620988537844842550) (lf 48933972254741) (lf 48933972254741)) (node (lf 958563) (lf 1130522263121756172) (lf 958563) (lf 958563))) (node (node (lf 1286293) (lf 1116992771199516683) (lf 7969786166841337839658) (lf 1286293)) (node (lf 12349489300) (lf 954863182198259752) (lf 12349489300) (lf 12349489300)) (node (lf 52232909840411) (lf 9150485886046581620800) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952513) (lf 1130500274633703462) (lf 17248952513) (lf 17248952513))) (node (node (lf 981871590588432522) (lf 981894679258415176) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 1035951066443415592) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 9150620998433449492552) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 6493992579054663139336) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 87970862596116) (lf 13221601413)) (node (lf 11611185285) (lf 1117015860944044043) (lf 11611185285) (lf 11611185285)) (node (lf 14966989007) (lf 1116992771199549494) (lf 14966989007) (lf 14966989007)) (node (lf 7584194661) (lf 9150621013826612281444) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 136348502523944) (lf 8781587012478017601562) (lf 3288473613)) (node (lf 3288719403) (lf 7822320292945868685340) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 954873077803057210) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 1130491477466808342) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 119856096297018) (lf 130853695766576) (lf 12282224791)) (node (lf 1107986125593821334) (lf 126450682773544) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321755) (lf 8855401031261475225664) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 138001058758704) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 125351037075467) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182341) (lf 7379517379178834346028) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 123152416637004) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 8191147077034557440008) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205152083120300038) (lf 85771235573788) (lf 87970996813846) (lf 9740205152083120300038)) (node (lf 1035927981061849222) (lf 131948912394251) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901350691461298487312) (lf 8486403093894271664182) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 61030076833871) (lf 1130480481410842632) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14027071633) (lf 1008900883859898412) (lf 828753601907441700) (lf 14027071633)) (node (lf 1071953480082866342) (lf 8855392004271011168284) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53332287348809) (lf 1080980466318344250) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 1130500273828397082) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805747849) (lf 900825483422728203) (lf 114362363281476) (lf 10805747849)) (node (lf 11584825526706189451290) (lf 981894675969933352) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008927827197329564) (lf 1116998268758081600) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227927) (lf 13959602256) (lf 3227927) (lf 3227927))) (node (node (lf 778271) (lf 1008922873824018516) (lf 778271) (lf 778271)) (node (lf 5436416009) (lf 7379562415175108132908) (lf 5436416009) (lf 5436416009)) (node (lf 1892455) (lf 8855401042256591503444) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 81373255860236) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 7969759128750899150860) (lf 1335429)) (node (lf 10805813393) (lf 117654858416139) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385855918090) (lf 1035922479140929580) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121098341) (lf 1008923971389489238) (lf 8121098341) (lf 8121098341))) (node (node (lf 6346382602072256233604) (lf 94567060045864) (lf 828750302701420570) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 774704901707366428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151171) (lf 8412697182392592056374) (lf 5839151171) (lf 5839151171)) (node (lf 132507192107217) (lf 720652914045222924) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190509587) (lf 963870385144250422) (lf 972878685722574886) (lf 46731190509587)) (node (lf 1080969475564863632) (lf 900814488306286632) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136903762026697) (lf 1080990361923141690) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105581) (lf 1130525562998865952) (lf 2105581) (lf 2105581))) (node (node (lf 50031738707987) (lf 1035933476740448320) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362477601) (lf 1117009263874179112) (lf 4362477601) (lf 4362477601)) (node (lf 53332690018337) (lf 9150548940839411433544) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 76974940848136) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 7969930265536739541004) (lf 2483101701)) (node (lf 12013838499) (lf 1117012562409111563) (lf 12013838499) (lf 12013838499)) (node (lf 100344827885064449117683724) (lf 9150666019036560490540) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 61030076604459) (lf 8855473103149164445786) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 117657073008680) (lf 909828290133966874) (lf 1433739)) (node (lf 90673421238059478307602444) (lf 85767007715356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400518164) (lf 900825483422728250) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 1130488178797658132) (lf 974931) (lf 974931))) (node (node (lf 1745045) (lf 105557411708939) (lf 1071957877793341482) (lf 1745045)) (node (lf 1499191) (lf 1026920777309929512) (lf 1499191) (lf 1499191)) (node (lf 12765570287955624935450) (lf 1026926274868248640) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260675) (lf 1130517866820010022) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 1035937872303685643) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1035953265466703912) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 981901273039798348) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473723) (lf 6494001586253917896712) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3441023) (lf 12349243412) (lf 1105927)) (node (lf 1026915284114751620) (lf 125351439925259) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 7896071254737473241142) (lf 16040845519) (lf 16040845519)) (node (lf 7315693613) (lf 1080990361923174502) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 94561892663303) (lf 96767761055776) (lf 5435957257)) (node (lf 3154468903) (lf 8855337961075482624028) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 1026930672914726970) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 958565) (lf 1130500273559961622) (lf 958565) (lf 958565))) (node (node (lf 118209782210711) (lf 125353654517818) (lf 8781650074967428808752) (lf 118209782210711)) (node (lf 12953526455) (lf 105558217064488) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 8486484164185122619456) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 1130522265537675312) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489084556) (lf 7114162187) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670170696942895236) (lf 8412535047308448284716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 1080989262411497548) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 972878683709308936) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1138699) (lf 900805696441352220) (lf 828759098526138390) (lf 1138699)) (node (lf 22542605918217) (lf 1117024658043895920) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353743) (lf 954863182198439990) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058031) (lf 1130491476527284232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812111379) (lf 94567328989228) (lf 828755800930730020) (lf 1812111379)) (node (lf 62126769446957) (lf 8412697168098940895260) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 1080981565829988410) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 16845586458) (lf 2039929) (lf 2039929))) (node (node (lf 14563844233) (lf 954868679756480523) (lf 118760812511306) (lf 14563844233)) (node (lf 4362575917) (lf 109958276907048) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1035937872303718472) (lf 6510338135) (lf 6510338135)) (node (lf 3195163) (lf 16846143582) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 1035944471588290644) (lf 10671579287) (lf 10671579287)) (node (lf 119310502109321) (lf 8412580083304722071596) (lf 119310502109321) (lf 119310502109321)) (node (lf 135255904018658) (lf 9150566961834990714964) (lf 135255904018658) (lf 135255904018658)) (node (lf 3408215) (lf 6272586616372495335436) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p33814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c5e1bf82fb07414c561ad8336a6274b9c984835b246a1b4c36383508f7b213c3de531180c2036c0f4820f029249d43c9530f8e3a1c3c38c858f0b3211ec2e8530d8f4e1d76408875ca61703ac1648314a6134b9c1ad8efaa533022407582c925314c1e126833aa60b090c17882a68e871e9c00b88110e854c0e1768272a5f71c5c41f884f10994b9e97d838f25cd4c0636386d125ff13b40b784e2a5f74b5496d870f12624bec110821903663bfa97ec01d0096078c0da52fba5aa4b6c38c92d6a49b493410952f9905e1d9297bc71902ee05f41d552f582ce4bce0b183aaa5e31a9434352e792d24b5496d83650e1e1c6477d92e707551d263a487faa5df0bb491552ed8926169a975c36506694ba642e8807909e201a973c1f9044206ca420c84310814b963b380b08fef213c3fb52e3826e0cda970c5110b954b5e1b283aaa5ab0e6c96b92d4a5bf1a5c69152dd97e20e2460052dba5ae333a96cc065246e09949438ef4a5af0e3c1c48c68a5ab0e2c62952d386121a3434052d18d1a1a0a967c08b054a0a8c01880c924494b360fc925aa46b07fc91a52cb81161c3c08581d10369075607481d48edb1db4424874ca5933bd431f8f008b27164c73e52c78e1e1c6438d91bb08be4b1635a8686a587116406752c188be1652916c2891e453afe05b80bd24593a669608ebf1d3206ec74e4ebf838206f475f52c19d823bbc0df8ea0a57f0ccc73c529d9e3607a477241e7a53a3b540f38ed6a57b079478881e703d23bd491a8edca577052408080fd1d7d4ac614d9251816249443d0479f908e1e7a751d2b11d463a9a95cc447256f4a8c94552b581ba035c73b52b384fa0a0c74052b1856a0abc79252af90761d3a918c065050648c2954c0e125523c3a956c63f1e794aae03180b124e20542954c0dd254f060c74152a581ca02c23ddc85b0f754a8e38792a1811e10a294fc0e101ba39fa94ec1e903de3bba751c2ab1d4548c601e8070a36721243ab4839a4620c12362c6c50e2e46cc41c48598e2e46cc42c529b81da4a6602a809ea51f4a3c949526fa4de1e6294bc1e7037a02c404c92958ebe211c3aa52938112012c04f52918cda3472947c71d02d605940ee528d8e3a012c02681e0986f19b461b528388aa4a0a945c4511ee94a260328f3aa50f08bc1535285846a099a941c0890e1e10a2940c031054d49fe92d8f14a46b022c91a527d82021d0293dcbcd052e2d6293cc07100060522935c0e5089a49aa3dcc7b9016149b6936844d1d1d49de0478455019d1d063a080b0a4eb20ec3bb52739aea19d46b84b6b96d619b45b652718eee49be41d87628e831d043b2526d85ba499c747926b81621a5c3dcc767060e1d163a287b8a4d3020c0428ef4a4cf039406e8e8e83ab02240ea922ca4cb211c3b9526380c600fc06d8071245f02c4917874a8f0720bc3c15261987619bc61a525f8736083a92ec79b0e831d043bc8148a487490c3cb525b839a492a92cc177066d495e424877ea4ab0b4c929c23d054d49464248760a49f083c926c0b1245e1e3a925c70f2493022c0d95247816e0c52922c14900e21dcc921c8470e954906424876ca47f060c74b523d909e209291dc79d01621d143b352358e1e48d291cc08b246948de11a8264a46b04440db5233860648c605887b3245f211c3af522d80a6027a915c23b04e520d61ae87068e8f1d1c41a522980a246f2913c71d0da20f4426652258e1e488e04581b6a4431424384521f848a091c36d47498e92211290ec15906a5486e0cd81c2a433087c0f15217840e0eba90ac325066d480e38b85a924062132909c6f506ba1c22908c6f50e660d84384520f8e5e1c12906c15909d1482e1208036902b169c3708497102a1fe425d5209847a015412f520786d20cda902c5a50fee480e4278812a403128428585750272133a8ffc365027e0cda380c6dd0e0147f6379851723f71ccc8fcc3670e111fe642187f8a3ef03dc1d7480590b620128fac0f5062947ce24385d08ffb216c3fe51f186260c3406751ef8a361cc438251ed8b4a124e42088431029122624480bb092547ae2f68723099947a637084f3092e12e28f3c01d00660f6a6e1cb851b96189c6e151e3a3c63fb28f2c7310e19478e1f98feaa3c31e5c42387b2a3bf20bc3bc51dd8182031c01b51db8e2e206c4218850848308fc12086daa3b31bcc2c751d78d561ad4177845f019d475608784b2a3a71ccc38651d18de21c2a23bc44908ed473e1da83b706621b6a8e6c5250e19472e22b8490a393032411651c780ce03c403e51c5908e1faa8e1c12d04a200da8e0c2ef0d1113ae27586cb09c917162e285bf0e4946fe2da85ad0e49164e74685371d29109604783b30849163e2c980cb0b1d46f603380f307fa01f28ddc1fd0b6e46e622b8594884b115421251b784ba095401b51b58ab61054329853b0e2e20148d9c85b109546c617982a2a35f194c20a8646a35b0ae48d5c7170f5a20dc42951a98ab610542a051a78aae14f2241c47b0906033a8d2c83d2347216c42c51a18d96467e39883630a521c22710c6d50d9618142ff82f504e537de6fb8e0709ea38826fbc4f909fe37da8cec6dd0dd21c028cdc3810706300a568cad106fe2aa28ccc4a5094e00da8cbd1970caa2f328cbc259165510ee32c85610875465617f865b0571464e235846f1bb5) (ReplayFast.packedGroup 6 0x32c06480bd26d64b643ce87971022211c3b387530f661cac78586870d1a4dcc77b80dd06114dce06580c90d0e00340f280610d4a3c1406f844b07ee02c40008074a6cf1c3c9b38c4aa6e30b6406580c90d161a1c2fb868d04ce47868f08308a6973cec0a386d30d8e0d041ab828726451d7604182e5019202f4030837503363d4c15382a3266a08bc1548eb904ca034c01d80970eba1e72991c389165d1e96041834105ca079405b80c900c207f49918779105e1e6c3d2925d050609fc78a934b062a053e11a814ea6df0aa414c536d90761ddc991536b9e1207f477753678afa086c6264c49871631229a9c38b26a54d8e387927998c23b0e1c78cc6871b018413f803f00e109a60f2838d04d2036c173c2e505cd09a61c68207028e0034102826901b6079406480611de60404991936326221ddc75281b9037620ec76187c51d7e49e479a82e126cb0dd41cc438d840e051c006820504d2036c0f280c900c20d04779808302023ce49b18ea5071a06e40dd8ec31d7e0aa493c8f3505c20dd49b292991e46060401f82331e820a643d187a1107621243a787770f2201cc0a584f704294d967618f390e360ccc16652798552018499a82c51e6e3c8c16d8289007e0c0c03892af0f690e369b18ea5001a3bcc13480db03ca032405e8061041e49e43ca838d06ea20bc79a87b7054e0a8c99a823d05523cdc791828906054d8e0068ef3010609a406d81e5019202f403081bd041e49e43ca8375105e3cd43ad82a3055200ec04b52798202020c0d0925f8e1e1e043bf883b10921ddc3c8814b0422135c2cd858e84d30e2c1cd8f3b01b600340f2936324be3bdc1348ef126523bd416f82e7850e4912134c0db001a079406580c900c209fc118924524f20b9c4088f0b0f3a09a292fc1e526c6497c7ac536381b60a0c16c9244a4bf01840f293230ef220bc3cd8773108e1d2c06d80cb0192497c143924500e20b9c002803f250e09a613493558bee1a2a943cf5526523cca92fc06103ca4c8c3bc882f0f4a020c05b80c9046a0b7c18a814f85524c82006c00d019602f4387932d26c619dc9ae814e8cef02147a6414f829e0a4e9968f4c829f0a4c943934503ca01840a780030ced053e1499287268a079405e80610e1e053c0da80fb0cef05243bc882f0eca4d92149c1f900da036c94f80d324be3c520a7c1f900da0a4c33b829305c206e49b19287268a07e40f2806101621d7c3b19355108e20ec9b3878f0eee0abc0a7936b1e290a4e0dc936303ca0184149925f26ca4d56943934503f20794030875f0ec6211c41d878f0eee05240a780fd26aa4dae2bf8210a6d30d6c1a853559d424b2c760525f832e4c4c0fc80cb0192036c06f8f1d1d424a0c9aa8f1a852706e49968197262607e40f280610e3a1c6404880d303c64d9c1548293056202c43af88470f1e06cc92f833307554d9e06981e500c2025c3ab88490ec24d9617080b0a6c708047bf528784024a1c7bf53618c7e3e1a943d28700194d7e01d803d1d4a4b2c761400d801a3cea943c0cb017a1c3c943935d889e4d6e2148f74a6b30ba47aa53558c7e4bc4790534fa65a1a347a68f591e320b8406e9349873e0c229a1d32d24563c92943d287265a0cfc0fc81e50196032406180bd00c21c3c1398031006a06d421681b91e363d3c06d808505c202c43af88470f1e0e2c107522b8192030c9155287867e03240619287268648ac7955343a68a07e40f28087265a3c647a682e124c54a1e06480c304e608ec793c28d1e5509862d08478801b4d140fc806d001a098433bc0db253e3c52130c00d269248d436986c704c20d5c0cb931303f208040f280cb01920184943828304fe3d8478a8f270cee20bc3bc8795269e4d4c9a15287a69207941729244a4bb032405e923704ca4a1c788524580c249e4408879d04ca00440029244801b4d2410081e5019202f4030828705ca4974006927910221e7491b8265250e3d4a93cc0610ea61dec93c525d850e0b949a481f903ca032403080db01a63a8496593351d823c4407e925d246d003614382e52692079406580c900c24d5441787650f360994135800d0bee02c4345845388a63e029aad34926aa4d3c9ac526fa4de09aa9acc6c704c207e406580c90d9e1cac79093578c0a1a2a9aac287269248d436986c704c20d5c3878b3aa6a71c3c9a8c38918954d3e3ca877903ca02f4030870f0292053c07d857b036a06e4108534d8e563d529a5cf1126523c329a1c1e5017a01843878149041e03ec9a1534986824d129a3c38f127d4d1691a8ee2a68706e40da5341889e02c299fc3411dbd497e0f280b701921c6c1688f0d24be0c5233bc2df046a02143b2879b016209b42fb86770d163e0299ed2d5199d494e40887a69e4f3c9c7a3808d24a54cee177868aa66f4cdc7855329847a4ca299cc42d1e594cde1ba8f54a66b022416182a2a52b4a54058533390921d8405851c5816211e48e2875ea6630bbc35541238eda048a95dc70f2576052404580fb0369079e0f2924b03cd4cbe1ba8f46a65b0234982532b81d60c52994c08d05820a92993c37503414c9606d80d31e2a3c3494c8ea0a64704040a4532186ea0a6298fc557093a15ec29e531d80d64bba98dc08505314be697c80b0a63319f436786c70bfd06ce045871d0e1e0bb418a80b701d606cc912810b03c5)) (q (ReplayFast.packedGroup 6 0xe429b8f748ebb1a3418441518052033a057c0ed05a502b622c86cf0d8e023498282f326ad00e6047845d0851003606480cb001a00e406e80d301be02b477b8e9d1e0a4a0c9789358815b00e406f80dd0196032438780ad03fa4a8c0579325264e05447c38f9706ea1d720a8c72b015e1c3c9a580c9019600e406e80df264a02b40fd8eed1f22054467d84d90afe3e4c2e18d0282a307940068151265a49a405780ad03f64c9c06480cb0072037406f932526b61e0441d87771dda040403084d702954d2e1ba93278192032c0a8803901ba037c99280ad03fa4cb40cf53258d0e3d643528f78815f00e406980df01964a8c05681fd01ba03240578f81264e02b40fe87978a6e3dfa3a7c5c3091502be34380af1ef11d0e9938f8885cf3d4c7538f510a6e4a0c7a740af8d4a3aac7b092830f2d02b601c80db01a63a8406f8f1d25063c6c0a8932d1e2202bc790863f0e1e02b41ba8d09082633c2056c03901b6034c75080df1e3a4a0c78d8151265a3c440578f210c7e037478a80ad001a49a4061871d0da61b1c17383751e3e080c76b81010e864c94786936f03b91d0e030803f04661d0c14f40af8072036c06580c926961a1a01cc00d1dfe00e40068151265a49a40f28061015e1d3c0fd81fd256e4e0c058876110921dfc793535ba6fe3bb2793cee326fe3d323a7d35b1e4e1d3c057870f26fa4d741ba8d090cf23e029c2c41119d14dfe0808375034d1d3e0a8935b256e4cb47a68f2706ea1d3a9adc151256e4d6c0a88039270602bc006932d24d2079403080b10ec221243d0877f24d207949bf81a506ea067a9bfc19f1d7f0dd475f53618e564d829bbc1a700220a629adc15100724e0c006932d24d2079403093770fe61f2495b87698ed202c2993c72b1f0d497e77585371dc902be06580af03fa02f43878f7f0a6e4d6a057d37f015e3c9e101800d02a24cb493481e500c23c647718f270202497a95bc2e105253c9e7718f4d02024c9a057c19b26ba02bc3a780cb256e3e02207c417081e33c23a7c1b9007200340a8932d24d2032c06480610d0e1a9478c8f4d1ef20fdc0de8ebf1d5e1e8c94c883b1e4e1d3a9aed37f04064e1275fc1b91e3206ec0de8ec71d5e4a6475f935d1e554e160dc8039001a0544996926903ca3c647718f4d037a0b8475792991e4e498c795474f8e9e01da9bfc15100724e0c996937ea707032c064938108a63dfa9c0c6870d4a3dfc2258f78a6ff3d34170800d24d2079403080b10ebe211c3f5937726f74dcc7bf53778072032c06486870d1a1a947bf8f1926ee3de20cfc19f1ea94dbe977833306a14d76119936ea6b30544996800d25934c4c9648f0aa68718fc2105339816e02f4050531186e60dbc362530985c24d626b0c33f04e52dae2d091c4807300e47ac47c587061b12009c2e106ea004c00a81a708320a7a144c72b1ec100e601c81fb03fa0a240068151265a49a416d81e500c202c43b088490efe032c77f8f7f1e9a3b8c1ba8101034e14dc1ccd2a31ee90a2606580bd0e1e4d747bf403980723c620cfc72b1ea500e61cf803902a2032c06486870e32081c1d6819f16d64cb416d800d0e360a247858f5526f20b3411d8151265a003499b8f0b03ca0324061806104e63db419f834507323bb49b687c4851300340a8932d24d2079406580c9018602f4030870f0ce248cc1448d6104e64d0c96d8035047618fc99c4d61801a0544996926903ca018433880b10eca20bc3e3875f108e1e3c387833f073219b49848d610336083a5b5c2fd05fe2d2417e82ff01960324343800d02a24cb45b59336833f1c6410381510196032401c8687075a4cb4006870f26f60e7c6b18cd11aea0a5c7aa8ef50e56067c0cd838f1ea6080c9888edca6f7054499680cb019200e434382db0e32081c1d6800d03ca01841cf92690f7233446ba8679266d4a2e9458f808f6b1d7c0584039851e4dec9be82af055200e49be82d70d1a1d3c41d87b5269100e605b80bd00c201c401c80a31d5d4df61498150a6f705449968f4d001a3bfc16b87190e36054435a932d26f60b3c941868d040e003493481e500c21c3c1d6839f06ea1ee46638ccf082e3dd29bdc2070e320eb41cf828f16394de61cf837517c94dde2d0937587ee11e29b3c0c924b94d2e06e80df1e2a1a9478e4151819603240a8925d8d161b3c3638604a4770dd468151e1850e09a23d2c2e905ca3d120a8cf8102a21e763958f7e8f2f14dc7ad42e78e1e0b9a3aec63f1a110b9e78d83750c7e14dc6844269a476099a0a8c15104063b8a0a8c1e50192018436986c7028e09a479d934b05ca0d041ab82870f2e478417380d302a207f43d2925d1d421e6499a883b1e221f149b241518682051c00682050eba04041a082e50196032405e806126ce0dd40a8826b04ca17dc117868b054e4d320a8c1e50e1e1e74408877b02a215fc2c09363043a3272173c1e506820b9a3aec00d040a3dac7b083a326c61d7462051e184d23cec9a58341028e1b4c3638357050e1e5c172806105f203748f093750f4a4ddc7cb47a586820a1c3cb871903fa0eb43d2537781060b949bb8f5306ea2cba9bbc1e50196032405e870f054e0a8c01a82a9085a48cc2288f86a6eb01841728341050e03748f093738e563e0296cc2a90545478606580c90d161a1c2fb868d23c209aa3cbc2e5001a) (ReplayFast.packedGroup 6 0x1849cc82db01621d84424877f250a00e4340937d06ea069c0088e691e754df69cc92850d0e0bcc1fb8074a50b053c01c808300c2030406681f11e760b9414180b10ebe1d8c423883b0f661e6494285f70d061a3441c830905524d4c151833f246e3d32942cf3b00c24a149be5399829e3d62720c6971c810a261448f62881f1c6438d840e80eb020c03080b10ec620ec3cc876110921dfc3af88470f661d2c01c8f3505064e6403a85f70006001434081a704ca1a341c28308a5a319b46854e418e1e390433a8e3e8f8b17dc968414f85f2053c17687c5088e0e649928f6ea66f4a8c7c14399888e11241cc47c58f8a053c17682f9271e4c9499b523b8e1e48ea9c7d38f0f3a4ade2178f80a4770dd44ab872b019e03e47c851e188be11647c647c583e21f140a7808300c24adc058875f108e1ecc3f591e124764cde99680390e1e3e049518f4d06ea3424955c63f1ee948ee9558f7ea3c3020c030814f256e02c43af88470fd648ec3e2814f05da4cb40358039001a1c3c8f08f4d0b420dd478c8957273548ee3e2814f05da4cb40358039032e0034387923b01ea033c4ab872b266d48ee2bc872b24754e561ba85a11e214d0e21989d096d715e41c88b6a99f71c3c681857f19f51f160a7932d0f8a118c01c870f0e321c6c7c08f4d06ea342433686ab1a151f160a7932d0072020c030870f08be11740f88e731e9a3dfc7ba837505c23424058863b0c821ca43b088490efe1e843ec81a5034e004c20d85690022041c08287c505310e46231871d0e32081c2d085cd07214bc61708f1087231c3c1c88d02a4df49bc0584f7b85de4bc20a7c14f088e4d5c7b7c70f088e4a84945414f9e763dbc0a7938f03e2020c030800d26ae1e94058875f108e1e3c3a5870f0b2a166c7bc91bb1e3208441c681b9037a3cac94c8eae9edf4e749bd814f085f11647bc414f829e111c22693571f01053e7b7814f26ae1e94387800d0b32135c9ab808303e20184058876110921f643d0877f0ebe211c3f5874b0b2a166c79d8f811cda3b8c2708f7b07ea11cc21792a11ee910be01c8083272a10cc9a18eaf266a3d320a7cf6f08be1e9479d808303e20184058876110921f643d0875f108e1d5422d80cd018200e411c8f75029e107c20d863f000e10ba7b7cf6f273b4d5c9bd539b81ea033a9ccc06101621d7c423874b00ea001413453978622033a7b7c03900c24dec0f88447019a0304041845d1eea3cec17280b10ebe1d8442388490eaa1dfc3d087d9029e106c0038013085f3d3499a82a31d5e0aa404d414f85ca02ec0608083085e10cc7b78eaf266a015c7a6814f01454e560f8808300c2001c00980751e9a09fc9948f2aa50f3cd499a8ea4a477118c38c871d0b9a00e43878f971e424a1c2d0923aa7271e3c10a5271816249c40a552918e1e347e047842c807f1a34337803e99e32f2433a8bcc99df00fc3378d22807f4a4468f403b886633c433a8cee807300e4387803b01b6037c01f53918c7e314a9c7c4571ef14e2e03582ed019d4dd63878f1523763d72962c70f19aa46ec78893351d41335675a93351ea108de3bf87a10fb208da01dc0390e1e10a401d440f85ea4b1201dcf75007633541ba840ea69f0e7c6674cd580760b840f8808300c202c43b088490efe1e843ec8cd5046e3dd266ac03b05c2020c0f8806101621d7c42387eb0f6600e411c8f81255633547ba52ab8e1e00342ca859b05ea1a1c8f08f59258e0a3c9a751e185da0be499286870d1a4dd266ac70f0072003411c85950b3600ec170808303e20184058876110921e843af88470fd60dd436387191e7608d414f84151f0239a4340868d08ee3de42d884810e0a33bc66a861919e539a60308e689cdb07c404192aa9cd317dc8f0423988be3e0211bc37505c207c404185390a66004c31f841d053e25a414e8661002208cc11c823705521c9c0d081b9070602543628e691cda01540534825904a213c9c1c85d0e5900ee01c870f007610a6047845b085100ee01c938325160a4c9c582e903e23d3401d803903e2020c79d82e900c202c4046875f108e1ecc3a58f5905064e3c15482a5047a0e34795538f85d21c3c1818305073e1a5c01fcf1923763de201dc08d0106018405882eb26524cd415182a7055208bc7ba876110921cf43af88470eaa020c0308f2b1d5e00fc01d538d88ae16629c5c03927063e02943c75f108e1d2c7aa808d260a3d141c69286a7070a4c9b99387015a4e0a9c4c283248b0d0492240ad9eea3d3422480ad1ef14e1e16d82e51e6d4e0e9b9845f03e2020c03080b10ec620ec3cc8f4d26fa0bcc9aa537f8e321c6c1798687015e1ad29bec0611e763d347ac808d05e60a9c141822f04cd4dce22f93578d9e1b1c1779356a55704041a092aa807300e47bf533585d64cd20ccc63d0d8900ee01d80970826066400b403980724dca9b7c45508510546047870f08aa03e40a8842ca6bb178c12f403b8076026a9adc35702da0d3a9acc72b1f114d2e22e92a2807300e47bf532781ba034c75542ad855a1b127c9c7eb08e922a600684590d0e1a940578f5b1f260a3c99388a9019d4c9e7ad871b264d02be04682a7004e02ba993c0891d620b3c15788e29f273d6c7a787190e3603dc0768f1b075a3bde75882cf0f030abc9bc40af8e36023415182a7019e08f405740398e1e))) (q (q (ReplayFast.packedGroup 6 0x7cc1a087d90ef220bc3cd8287246d067e175879d033d08e6387808b001a06dc07d923500264c4c030808708a218fc79a8edd068205243bc882f0eca02c406d80d31e22496c753419f802600e4387808b001a06dc07d923500c23d547cb87d9010a114c3bc882f0eca067c05841b38a2213a20cfc0db01a606ca0a8c71d0e1e0a2206fc013259101be009806f019a0304989800d0e1e4adc77f81b700620a9c7a6863f1eea05447bc406f818202bc006870f00de08e439e81b702164cb498480130072037c2238061033e0214058875f108e1d2c3ce80df00c23b4c01e83f700e508e6009806f007202bc3d288a880df03340608013262608e422d92ab00dd22a606f8447019a030400680610e1e1cf491a81b7006203ec1538f4d1e763b8c04283410e811f660308eed06063d1239ec0131dfd10660f98eed1dca0c4631f8edc86070d040a441b39e42496c75d40af829e0bbc009800d0e3a1c3c1818419060602bc009873d26ae0bbc3438013001a01ac9c591f11dfe03d418881b28e7b1c3c0458089011e3a749a18f008607004c22f8039088e031c060814f03ee0bbc00680610e1e01bc77f808505c248d40db80b11dc603ec3b1883b0eee052418183411e7511ee17082e51e69106678282898116492c0db802502160a2406740af829e07dc0578013001a1c7438784191dfe022c92581b72716042c1444419829e07dc057935683ef004c00680db01a6037c78e8eb524b63c12057c01308be00e422380c7018202bc170808500c202c43b1883b0eee07dc181c013001a01843878eff246a06dc771803101f6052419f930283ef02bc04282e10026117c01c844700c202c43b088490e7a1174060808500264c4c00680610e1e3bfc79d8f75036e08d420c80fb0216005c01e8ec6815f0bbc057932d03ed0a2607580f503c507de0098ef5011601ba0a7c4591ef502be9ab82ef018201be009800d0e1e3bfc7a69281036d00e60f981f71dd648d478440138026037c06e80db015e0a2400680390026037406980df015e053c3ec82ed02a20c0c068870f06ea34244ab938b08ae4d8400680390026037406980df015e053c06887d90e1e255c9c5845701b63c847cb8b5108ae004c01c870f00de336c980847b19f51f66387803906060dd405786cf0d8e18246838b51015e1c3c01c8d090cea3d1400980db1e421b4c36382631eda312c3aec16d06ad0c0e00980dd01be02bc06d830305134dd414443038026034c06d80df258a02bc9bd414f8e1e3d747c88cd506ea1cac6848f8d0c7e3e0c22d9336815f004c06f80dd01a200e4006870f029e11647bd80af264e02241ba8953019e0bd479b828716a1053e00980df01a603740688039001a1c3c7ae8eb519aa0bbc1ba808912a6033c22f91e116a2004c06f80db1e3a00e438e870f0e3201bc66d930119f6149c2e3401380260c0a03ac39f198d004e0a7807500261d7417a934b00721c3c1ba88a9270a34223aed3991e760a0c0a7837500721c3c5a8401380263de2218d35326c5053e0a78302885f0e7c9b143998e1e1c647aa8f97011a4c148dd8f45075a3c84141839f16c90c0e7b78074829f01d40a7800d1e9a041e223937e815f3d747a382f3015d01d69cc8013029e00e4041806103e20b6c058876110921dfc3d0830300ea4e3c16d81f101061c3c1ba8d0912ae069c0d28399002203fc0dc829905520abc15592a32556041a20dc08f26dd041e7698ebb1e66016408343998e1e342438c871b0d624b447c84075852601d2181c1f1010601849cc807505b602c43b088490f421dfc14982f500d6004c0a7803901060034387837512ae069c0d2801101fe06e414c82a9055e0aac1818459019e03b475743039d9a3ad4797840f00b202ec04f407583e24e64041806100ea1e94058875f0ec2211c424874b0efe0c0c01c8013271e1c3c1ba8d0925460e649568f44873307c4041803906ea069c0018061050601c2181cf3b03e2020c03080750f4a02c43af88470f664e6401c82831e9a0ab47c0870f0cea19bc684838906110ab604680b10ebe211c3d9926f04d20cfc1179353054a0aa4181410781da027a03ac1f100ea0b84083808300c202c43b088490f421dfc009842f273200e4387837512ae069c0d2801103720a6415482af05560e6403080b10ec620ec3cc875f108e1ecc14192371cd20e2c9694107802607c4041806100ea0b84058876310761e643af88470f6610bc9cc80391e7e0a0c11a92371cd20cfc34093530eb901d6083801303e210bc9cc814f0072020c03086d30d8e0b6c058875f108e1ecc9be8f3500ea0a0c1f282ad0d1a0c249a4935326b63c42156c013085e0ab21cccea525363c8a156c68701721232083d39900263cfc7a882e5011a0bcc15382a303e208bc154810680270e64009410586ea0d046254013a73204149968463029e1c6438d80130d6200e43878f811e9a1a5c1ba8d0a820b4e6401c801308c6053c38c871b0d620412083c08300c202c43b1883b0f3200e4141923304ca0cfc9a941058d9e1b1c7c086091c81004e231814f0072020c030870f27324a14996840f05b6117c22e81f11ce63dd47bf8f4d01620dd43b08d09109218ec32087290efe1e843ec8013034e106c0088107020a10c41568298a50b07c4231814f0e321c6c35a9284a6fb00349bf52858106) (ReplayFast.packedGroup 6 0x3b5c77387291d351dc67a88f111e6a3a9c76e8433037a0d0455947439d723c7c7c68729837a10cc55f46c58e321c742e6800d0e1e164c74a8e8f1cfe14d62d08d028a631c3c298437182fa07720fbcf750076032c9ab86c70d9e182438e86d306e20d5c29a81fd1f0207dc99a81df0d8a3cec2fc870f18a232840cd8ab883ef07dc362c7291e7514d636986c706e20d5c01d80cb26ae08143628151043210c21b8c6c70076032c9ab86d30e3207ec101895302e20d3c1d5814d086107de7a6806f86ea4e4201dceff03e2020c1b887a500de023417582a7004e1b4c36381f706ae14d46298f75266a023499482eb05460aa41538027010607c43b886c70d9e1824945928905223e043a1803b250e3cfc791843301b2011479c929703063c3a01dc3411dce3a6c1c7803a8e874cd43ce870f0e8632823cecf791d5e10cc33a8c888e8732cc20a8c868a6b0dc43a1806f011a0bac153802726524cd415182a906e2020c0f8877101e21b1c06784610da207dc27686d306ae007c362815100fa120c1c785348d8b1b1c36786091e761c3c3628ca10bf23e02362c5370a7214cc7cb8e750bf232cc628863d0c6e0dbe1b9836f0e4e1b123b8d28b25120034746877118a6254a0fbc37125164a24037808d05d60a9c01382a305524cd499481f718a61e740b88f6498a703e422b80ce83ef0dc4037808d05d60a9c0fb8953801a3a5c454c72b1d290dc677f808306e2053c037808d05d60a8c15482a7266a4ca4148928926e602b43ce81f71eea4dcc36386d306ae023417582a30d9e3dfc29b8431061e181434147d999d20e3c640479d801a1dc474641f78062009c36986c70da205c41a781f702c11dc60068e831d1e3a0473b82e5008a10cc06c8399a52a026a037c06f06e207c4964437183e24dcc01c41518a6e497c1a08f4280df3dd47a6837125921b4c363806f06ae11ec934937b02a2115c1cc41518e1e1b1c36881508e7b2ab41c58abc87330dd438783990e7a14c62988c4a8e7b1ca47a2863f25aa3ce41d18cce87330dd438783991a12312c31f87291e890e661ba928b251214c43948f451e7e0e64787472986823b8a298cc53082a3112216c37306de14e429987270c7a18dc3624371885a3bfa1b6c72906da0dc4298442d80de3d3436986c706ae11ec93486d10d8e4dcc2769357029e0dd4216873d0f2e3dd239ec431045214d2216c6d10d8e13b4944871d0e32173429a842d1ee914d63878c4b19f63d0c1a08eea885b111c29b925f1e863c7c8f081010682038c3a041058da61b1c1ab800d0e1e3a0c73d8593020901be7a6806f085a4b22144cf970e3a1c64144442d9eea0dd436386cf0c123e0431f8d1d0bf23cea144c5cd05123e4220cc63f19dd0e660719333046d0c0e29b938f05131c3c1ba872b1a061684790406f80de05ac06fc00d1d1501be0a7847b01be3c1477780e300de4d5a06fc0df26ad09ae0b88f6a81bf053c7a6847b08be01bc11c80df1e3e038c8f042399f06038c78d40df86ea037c38c871d0b9a1b1c368853719f607de0b984e281bf003473f80e31d1d01be9348f4d00de037a0cfcf67029b14dc7b540df9dfe111c94480b10ec221243d0877f08be02ec177831505520dd414c8011046a069c79e85371e8501be0a787190e3a117c2e6800d075601bc00680df02e23a5206fc00d0d8e1b441ba817502e2138c2c98cfa80df05c473e4013905e1dc2006c06f26961c3c0478013001a3e0477f81b7006610b422d879c80df004c989814d03ee4cb406f923508323dd40a681f7265a037c387808b001a06dc085806f033e004c98981b3261201840438239251602c211cc01326264cb411c863f1e9908e63af88470e960184769803d051e01c20fbc73d246a07dc0f98ee283ef01bc0a687a50e7a067c91a823903ee3d6211cc14d0f4a01bc39e92350da61b1c1ab8013262608e4148826b1eb2113c228841708920e647c8426ba59e0aa4043870f011600340db80fb249606e40cf923500c202c43af8763108e20ec3aa874b0eee1f64144826b26be025c7528071058a48b2135c08700c202c43b1883b0f321d7c42387b30eaa0aa4009931305060c14919866b26a609a41358415000a08c41a0809b1db20b1474d428980c23b7c1818f3684731c3c045800d036e03ec91a82390511114e1cf820e86230c4477641b39eb63d1c31f8f62829b01bc009800d0e1e05340d9806b081e0bd477f808b249606dc067810b08a506ce0a6873d246a06cc29a479b89021ad229acf3b00de1cf491a819f270e14d40378f588a6b4e2477144538e3a114a298c5350a621b12229c0f701da078a0fbcf3d27123b920d9c013001a1c3c36386d103e607ac01c8ed70b3216542d984e8833f003406d80dd24fe4c9a0a8c599036616520a6c06f00260034030870f0182031c066844708b2117c0fb80390e7a48d40db803101f6042c15380af1eb23dd47718ec7010e02c43af8763108e20ec3a58777246205246b08f3a815f0b8416d8f4680df02bc006870f00de053499682ed02a24a8406f414d80de004c006870f029a023c2168eff006606da0a6c0af0f4a01bc0099313001a0184387873d011648d40db815101f60bac0cf859909ae0a24229863f1e7a3b9411a8341029a1de4417879b0bf209b2229d2351e9e3b740f98238851301847768f551e8a)) (q (ReplayFast.packedGroup 6 0x3a0c2c9926725660ab43e2883882a30114179808d054e08f411782a3055200ec9c381f10106054479e8f5b1e5a3c6c032827d073e03849199371020d054601d804505e60544133c0cb24b9054638d808d05e60a8c153823d05a608bc01382a9270e07c4041800d020e054422f80cf01ce33a474341518e320eb49c381f101061c74387878119d2039c06784590b9a4a240a88f3f1e1e09a47a14151810607c49c38ab90ec620ec3cc8719075a1b4c363826706ae10c429b81511e6209f41324267810607c49c38ab90ec620ec3cc875f108e1ecc13385f70d061a34677853702e23352677cf1f1e62038413e934884cf099c13e81711e5133a60068e831cfe4a7c9598065073e48ca3c0c00d0e3a1c3c38c8e871e2a3d840738537019e11642e68f5d0b42356c1c48d02808b01140659366885f3c3c3c08ea484d709ac7a18537085d084e38c803b075a3cd41358728808b00ec00680451d1a084c66dc1831ecd084e7a78375001a3a340338f5b0e3a1c3c38c83ad1e360e7c05680e70096041422f85950b3214442e8807d0d9e1b1c2408cee820b1c3c663871d0e323e1c2c0857d198a4b8466440ad9e9e3d6c38d8ef6808b00ec02280ad0426041466d870f237614dc659c1831ed52fc638c81830751041638791bb00760034082859302da335249dc00d1d0e33a47b042138e1e46ec7a9853719aa00340c18e84815b011422c803b270e07c4041870f0e320eb40568f351e6e3c3c1ba839f01c224ec6678cc7082e14dc0588f430ebe1654423859b272502b638c803b075a011422c870f00ca09ac2cc80ad06ea32cc1098f19073e2fc2556c39f199e2ab46634cb380763d62644c2cd014502b638784590b2a166c2cc8719075a4e1c7a38f11073e038410980ad17e3333c556c4151981084e36986c7086205641ab40ad83e2020c0cd82130f2a20bc3b280ad0161035e26b806503e2020c38e871b059e077c6408375046a2ab43d38c891d420abc06b8bf10532105c9284c8999120dd43d3871d03be0e7c0709379199e2af415784171d3239b40b28e9a9913003473f87811ced2ab61ba84d70e1e3c5475580d5037a2b1c5608abd082e0e2c7368aad02b23b7a640c1f101061c3c7a38ea71e2206f406b839f17d3084c5678acd0f2a105c97c42e78eca02c2135c0650e3200ec1d6938703e2020c03a81e505ce0dd45f4842f0a6e3c7c1cf80e1199e105c0588765105e1f1c9b2826b02a110be38c83ad0da61b1c2174be98da61b1c7b087678a6e10be66a876708610b9e0488719075a118c36986c71e8e3c44173842f19aa1d9e0b8835683cb1c7438d82cf03be07941ba87670f4e14dc78f87811d711e9e3878cc717d60e7c1578ea08ecf1c3c78a8eab1ec206f429b8ac083cb1c3c7a38ea71e223d4c0de839f0a6e2b3203ac00d0e1e3a147438e7f0b260dd403a4045807601140f2876703063ce23b3c1e51e6a0dd401d8f370e3a1c3c38c83ad1e1e0e7c663853719123d0a0f2c03b008a4e1c0f880830e1e01940f28c8108be16545f48f4d06ea08d468482a919660a640c187a710221d9c7b48d0b88924a92684c0ef04464a4a677c6050d0132ce0c18f5697d3117c387859909ae4e1c38d82cf1e9a0dd46598f5d1d6a0abc5f88beb082a2fa2659ceaf08920dd406c84331cda2fa4157816b1dbd3206032938703e232046598375046a33a47c6844901de020c7b080e501621d84424877f0f420a64154929303aa06e476880ff034132ce6748f5299031c3c38d82cf19020dd46778cb31eba3e34157853717d533be75c8ce98a6e336e0c18cd58da61b1c38c834f075210c2659c70f08662fa467482af0a6e3d82640c70f0da61b1c7538f531ea214dc2198ce9071e060c1a78c8083cb00ec02293870e3a1c3c38c83ad03ca0694644c45f0e8716542cc85110ba10696073806503e2020c3948375046a2ae43b088490efe1e8414c82a925261d0c0dc81a50342040492f4ab995663d7478e8f8d01c24d02559c449016203940718f148e87039c94747298e321c742e6870f1e8e3c447a98f5104d30e7c29b85a11ab5079638c803b075a1c7438786d30d8e077c0f2845f03ef16542cc85d109c20d5c39441e58e360b3c38e870f0e3217340f283750e8614dc5608ce91a06331c5f58095041a3a820f2c7190e3a17347a38ea71e223d4c7a88433073e168469e4045a70e07c4041800d1d063a3c7428e8700ca03942248375046a02c43b08765109220bc3bf87a10f8e0a6415482af055639dc740808900aa01140ea80e91cf2027c07f81b9034101161ba81f1001a1c7438787191cfe1b141cf845f0b2a16649b285d10682138473d403b807602f406481e503ee3c04779808700ca0b9413492c91e164ca499a82a3054e11447788e9d0552007c0228ab307320354395936a9567003473e843508663bf48de8f0484d33bcc17280651e02021c0f280cb019202f40a7868b1e0a17dc2248ab326524cd41538ef11d3a08bc140826895673c040a78f0508920324065868b0bee021c779800d1cfa079455c80d901c63a745598eee95733bd411a82e500ca003473e80b10ec63bec41d879902e209b41a08ed484d303641344ab3842e012c99c47a58c7e4cf23cec6ab06390a2629b872b05111dc69918b308e531c740ef877106ea14c43ce83411e7e3c3c3948ea48f3b) (q (ReplayFast.packedGroup 6 0x1e8c9b68eea84c30984135cf6b0e563db2134c44f08a23e5a133d32d261207c493482611f2e3d4c31f837512ca494414e426188c60bb4035853708620d141028261247611fc1814261a65a4d3211bc7190e361aaa109c2ed00d61b3c363871904260eaa11ac2ed00d61b3c363821386be17fc13c414d83e200ec176932d24d2053c0a680f1045e08dc1308213062a0aa411a8f6904ce038c78b426781621d8442487a10efe3dac29b82691e9908d69968261045e07c411a80b10ec221243bf826684d30dd49bb42679efe07c4996853708620d147934213a65a053c1308237045e1c641d582350425098617092f11ea63d4429b8390846f0bb42239380846b1c6438e85cd265a1b1c36882371f1a08d47a84237a65a1b1c36880e31e223c7c11ac3750a6e33ec0c484e2845f1c6438e85cd1e9a3dfc7bc8f1906ea16844ac42138e320eac0d9814f03e24cb4934870f0d9e1c6c058876110921e84109868d0bde08bc7c68f511e5e14dc1ba82331a0a2d441278298845f1b3c38d85ef01621d8442487a10ebe211c3f587190e3a053c2e6932d0e1e08bc7bf8537046a2d449ca8baa846b1c3c29b823506ea08cc14c824f1a0908d63878f110b4209843148e32845f1c3c7928f311e1a0dd429b853484271c641d581b301e20bb4996871d0e361a1c18c80c105a2012c97b81dd014106ce035835f25dd05360068e8506ea1b1201dc03b1dfd041e04691b081af0dc4949404580ce011203ac59500df163c10184e8808b013c03e403b801a01bc0a6803b1ec900fe668838f18d500ee037800d254e020c0f8803b270e0114037870f020e46ec38c871b0d6201d4228803f01ae06cc0c1870f2376003436986c71d1e1a5c0b683571cf60d041c48c5481af035c7ab41a5871214c201fc03b008a01bc083803f00ea1b4c3638f59034a0d3c7a581f786ea1e920d2c70f23761c6438d86b1034a01d603a8f6c807f1c6438791bb270e07c4041839b075201d4228803f01ae06ce0c1808d001a3a0c9338e8f00ca02c434b926d0ebe0aa442382a50f6608f49598308807f1c641d480750e361c3c8dd86b1007e1c3c8dd81a5830600347428e8f06ea18fc96f403f8e321c6c38791bb0d621b3c36381b3265e348c304803e820f01bc083800d0299041e083806f007600340d28cb31d29069636986c70a6e33543ae84308333003445441078e3200ec1d4806f008a060c4a940d7801a060c7434075801a48fa037c04500764e1c0f880830da61b1c38c83ad00ea02f4064806f1e7a3d6c7c48f1b00ca0e7c07093591f0e080c1ab8ee525b60d0462083750cf219b47a792d90f7101be03a80c9017a1c6401d83ad008a1b4c36380d70af2080c1ab806f0546041c16281a51e1e39ac78a8f211dae3c341a0827d264606620d2c2a90da61b1c1ab8431270e07c404181a5073e038496d841703ee08bc76d8063042508be96d8065042719b43dc41f79e8a3ccc032827d2465069636986c706ae10c429c8f371ce23d8c99f8199073a4b548da83891889066621885330a72084c96d406f8da61b1c1ab8719075a4e1c0cc81a51e1e3c447908ed7068201ba0d2c4310a6614e40f88083073e038496d84170622018c0588765105e1f1c0d2863f0c7a18dc7378f35068239b462086ed262106960f88f451eaa0d049b2419983664cbc99e41518e1e331c66785370c7e3e5a03ac71900760eb4022938703e2020c38780751e7a3d6c7c48f1b00ca0e7c070815126b23e1c0fb81a50b2a06643ca882f0eca4ae405841a5888e06920fbcf5b1e360384041871d0e1e3ac40ef8107037a033456785950cf2166c92641519eb63c6c1cf800d1d1a019c7c48719075a1c6c17b8f4f015a0dd404480e7199e0414067866d08ae1ac466840758e3200ec1d6804500ea3d6406b815103ee3c62109c63d0c6e0dbc62041f7a70e3cec070839f03e2020c38780651f021144058875f108e1e3c0d281990b290696032808d019a115c15182a9058a49ac919827d1e5d06662cd821482a34e1c38e870f03be041c06685950b363c640f88083073e03840cc8ea5037a21e40a8419983e2020c0328151037a3aba0a8c70f17d1035e01d804512a61c641d680d71efd041e046871b24aa0a8a06bc6d30d8e1d9a03ac71900760eb4022938703e2020c36786c70e360bdc7ac8075020e019c06b808901ce033c22384570d624a24304815106ea3de4685876110921dfc3d08199002208d40d382371e890666073804b01120a6415480a282a33d547888f51073e1a5c93940d78076011438c83ad1eb21c7438d82cf03be054421780750e3200ec1d693870e1e066422b85950b32166c06b41998076011438c83ad1eb21c740ef815106ea1c6c16787a700ea1c3c36986c703ee08d4032938703e2020c223819910921d845598f7883330dd404187a1046e0a641578eba82a31c6c16793870e1e3d547378f351e223a9c032839f037a32045668aa1157a2b3c2ab85390caa0dec1b987270331041e0068e971d0a39fc31f8375269d01d601d80450e320eb4109807504d6079403a9387034a0a247a14045801a05440228107029b336c7464045808a0bcc13341078e3600ec022808d05e60a8c153823d05a605440748027270e07c40418107019e116422f9289127608bc0c1814d19a908be179808d054e08f415182a9001a) (ReplayFast.packedGroup 6 0x4bbc38e86d1099e01ac03e86cf0e36100c2f783e0815700cc1f04039807600e491a86d30d8e0d5c0fc924b0396065c97392350da602ac19b414d829a10c206bc00d1d1102ae1d18183086200347418e8d1cf60d040a6406f80de10c203acf4b0c7e3db201cc03b246a1b4c363835701be065c973808b0e3a1c3c01c933505d601d201cc03b246a1b4c363835700721c6406b83ab0155041602681048157065c973923501563d9a082c08b0e3a1c3c97e40d7832e4b9c91a83651eea02ae2188311082a035c1a08f350c7e3d1201cc2ef007648d436986c706ae037c0cb92e701161c743878039266a01d61538031036a078c97b817d08623d9c037c4151dc2041406b4039829e0bbc01d92350da61b1c1ab80df01e2019c056819725ce1b3c38c871b0da211ec037808500ea092c05583ab062a10c416892cb0096063c03e83ff034e0ef401c935723ba111c07d8ee3020a05243bc882f0eca02c411c814d882a035a082c3411e71035e0d28c5a8157037c369817d067501d601d92350da61b1c1ab80df01e20bbc0a7847b00de02140cb92e70e32013c8e383e500ea0eac18e831526161a341548f67046e10c40568417082a3b840f980b101561d7c001884707321fac23a8eb480eb037c02791c707ca053c17780f1032e4b9c91a808b0e3a1c3c368817d03120d94267831d062a10c4985868d0552078c0da8259006603ec1f080751e7a3b947c18ec91f0a3ac47b88341096e10e463f4075815a105c20a8074815b018c0328eda80eb08dc38e81e303ce01d4055c0b10ebe1d8c423883b0fd61ddc23a814906823cfa03ac71d03c6079c7738e9b1dae3af40718043073101be91a8f4f1e6a3c4495e8edd1ea2021c03283410892038c058876310761ddc3cc814900ca03ec008922504da032c9aa403b9dfe01d4055806f00761b4c36380df015a060c0b5835101ae04147b640d785ea1b4c363835108624b1c0cf40ad80de037c5f880ab80de00ec36986c701ae01d4055816b03060d447b680ad020b07dc7b340ad807601bc06b932d015602b438d810505a2012c07a808904420282082c0f505da0c640828314815700343878e97033246ec07a82ed0e321c6c055879c815b060c0564105874603d4176806b0da61b1c0b5835104324c0c13c802d26324e2a06bc03b00de037c082804b0306035a082c18301ea0bb4996806b0da61b1c38d80ad05a20c6406b801f00364c0c13a8351263207ec06740d78d9e1c6c05685ef029e03d4035871d0da61b1c368816b00fa0d440c281772606133c201803507c102b603586d30d8e4bbc0b58350815700341d18e8880eb00ec037800d265a3a140c18f4a80df1c6403783ad00764cb4006871b01563a347ad8f1b1e9e02b41cf8375199e041403a8f890cda1ab46684075809601ac17a845f081e01d434340ab807601bc38c83ad0156035c0a6829306ea05cc0d9808901560dd40b980f3265a1b3c363871b0da246f41de85ff0bda322403586d30da208ec0a88277006e470c0f2c153023506ce99681e508ae4cb438d82cf06ea01ac36786c7237a01d42ff85ed02a2106438d82cf1ec63c84751937882a308ec12f414d807601bc38c83ad01564cb406b815106ea05cc0a681b30e3a1c3c38c80b701761d0a0d9d32d0e320eb40a8814d00d61c7438786c70da201f40d385d10b1e13a40b8815903ee3db20d3c70f0a4e14542c741518e321c6c358870f1e8e3d547378f111ea20e7c34b8d751ac610b4668414d8e520a241ba8f611e3e0e7c0a840d7807601bc38c83ad01564cb403582f501ae1164343814d1e9a0dd403a81738e1e0134025928d1d322b045638415157d01d6079870f0d8e1b4403e8401090201d20a6c2f508b203cc38c83ad265a01ac0f28089019e08140ab87970861035e01d82f500de1c641d680ab265a49a4035840f018202ec065845f03ca1e04025932d045e07c403580d707ca01f206bc2131efe3de478c853701ca1a6c5b540aba65a00343878e851d0e39fc1ba8aac80df035c055803b05da01ac38786cf0d8e1b4406f80f1029a05cc2ff8275003e00b403e8c5308021204037417381e20bb438c831d046a0eaa0a6c7190e361aac07882ed0e3a1c3c36387190da20c741d5817103121744274858e81af3dd401d82ed0156117c343814f265a49a406f80f101ae0c54149837502e6053478c82ed05f2038c992414d86ea0b84154821303e202c43b088490efe1e8414e93210022001411981a7082a0e640d9814d1e3106ce79782c91d6905ce22f806310ce3b8c101938a829b0dd4170821303e21a340a680b10ebe1d8442388490fd61dfc3d0829d264200440d381a1082a083423b40d7829e00ec109932d24d20bb4055845f0d0e037c36787190e360e6c1d5830f036617bc149837502e6053406b8237846e3c7406c8ea0846f038c06a8eb481af03c438e80d6842711247bc414d829a3c620b9c8a712ba237c1278f2a829b0b8407881f100d602c43af87610eca211c424882f0f1e1e843e39365067e4c0c016938b1d7e083a055c03b265a02ac7c38f4f06ea4d640068e8d1f0e3c6c38e870f0d8e1c64368814f0b9a3e0c2d08d030b0233f4271817309d902ae0f8803b05da4cb4934814d2612254c0788213062a0c74154823704d209ac13380ab04c23e5c7a9863f06ea07dc14e833f068a))))) (q (q (q (ReplayFast.packedGroup 6 0x5a165c2cb0e4918260a592650ed5179e2178f928b27195c150455380aa028a2a8d1db04c9153e07480a28a9b03b405143b7876e0ed436d454b80aa0b2c05145398e5e1c3229ac2a3081e16921aac0f709150d361a686cd06a914ce0f492628a6304ec8e144bf810a4c820a7c1e9029d01c6030807080e70184039407780c201da132c6df0bcd068604181a080cb0194132409b8102026a14dc0850535068e04181a2812f020404b441d810e10720a5c063029505260318148883f021c20f40998102026221dc46d087512f637084be89771b8425e44b98dc212ea14fc085053d1086043842088f71b8425c429d810a0a7223bd19b15a111d61bf919488e7210c40044539086206a150c84f0541111e42787e0887320ec40f443190761dba217c8470f6910b642387d688571f4c3e844278fa61f0a20cc7d30f61105e3e9878c881f206440b439d903220321ccc81910050e4640c87fa86e720643f3437190321e2a1b7c83710510db641b87e4862320dc40e430990b6208a181c7c90fe50bde4088830855b204441042a7905e1e52152c8570e2d0a8e42a87168543213438b429990961c5a149c8530e2d0a264288716802f1cfc00b427b80d64c0a13cc6f32441029e04480a681470224051427380d609ca13bc08f084d09d6047842a84db01ac13d426b80d609da134c06b04e9099e035827884c302341534239811a0a8211bc08d054508d604682a484671c3c2a6422f8e1e153a109c70f0aa10816387854a82c301a40b040a18112028204fc089013d029604480a480fb019c03e41b1811606c20d7c08b035d06d604581b483ef1c3c2a941e7881a00e20e5c04f238d06de0068e908367003474641a7801a3a120d2c00d1ced067e39d8724824700f406e81232461066641b87ac82e70374918414d8a260416379870481a307f42cc40b18b2a165c2548550815f03dc24640ada23a0d0484340758afe30aa037c165066d00ee3e487dc807302b47b3803b246a02b405781f9032e1b4c363835125ce00e4996870f011606dc012803104e60bd403a40398076065c36986c7246a02b41a892e70e3200e41d4806e815f00ec01c80ad032e1b4c363923506a24b9c38c83a900de02c499680ae816300ec01c80ad01ae041403381970da61b1c91a835125ce1c641d4808b0e3a1c3c38d8431082e01bc99680b1244a06d406480b7040209cc11d82cd0146078c0bf814d03323c5a058c0670d9e1b1c018827304ee0bd42ff40ad807200ec00680ad03063a3404381f92496072c0dc925b246a00343878e871cf64ad473b8e7905b6018c0f9804301a2025c3ab88490ec2342c0588e8f089e46ec74a40d1801a0aa415792cf1d0902b6056806b0e3200e41d6803b246a003438e86c70da203447468f5b1e363b940be80e1073e06247c2817304023e1c2e584e709b2167c6aa41739f0a48d47728ec901fa00347468063020a3c6c94e871d249606e40f1820f01ce1e4c03e883b0eee052c26b84d9261e3e1a068c039015a4cb40578719075a00ec068817d031205340b980c90402069478c81998d8e48d436884e70e321c742e581f3033e03841cf8198834b113c7bf419980c6021c045870f033206d40dc924e833f3d7c7b084d90b3e35541c48cfc8333018c043806b006203ec139833f02921de44178765016203847ac4173807600e438c83ad265a02bc068808b0e3a492c0f180e7033205cc78c419980d6111c06782f5251505ce01d924b037200e499680af029a07cc031808702e603841cf924e82e700e47ac414da68a00ea068c087246a0034743929f1cf639fc03181f3073e034473c80fd029a080474a844f01621d7c3b1884710761e3c3bb82150292052c19f857b0861053600692351cf6018c043870f249606e410787930f2a20ec41787770eca052c05884d7088e113c2cc8e9481a300347428e871cce1c3c38d92cb021639dc1679225055e4b745fd820117ca18ec320836d1d2902b601d9235015a1b4c36383570e3200e41d6800d0e3a1b440688e8d1e7a3d6c94e8f1b1dca04140be834101c20e7c764814f03121dcc2678f85108e31743c784b7042a3dc42d191bd1f05034601d92350da61b1c1ab871900720eb42189387032e4b9c0568087082e05cc0c4819903e6053405b80d1034e02c20a6c03b007248d436986c706ae1c641d68431032e4b9c20b817302fa06240828067082a1c74367871b00fa0f940cf8605029a032406582010d16172c356848e829b05cc0c48431032e4b9c20b9235015a4e1c043819903e6069c058814d06824aa479b419fa46a02b49c38087033207cc0d2875f0ec6211c41d87eb0eee069c10081b30372067c07e8ec51d9a3b3c768859d08e6038476041b383e648d4056808b0e1e06d495d80fb0682052c7a084d91e85069e91a80ad01161c3c92581b7037203ec0cf41a5810e2acc0588f5d01c23c720cfc1f30ebe1d8c423883b0f1e1ddc0a483411e6e3c3c9548452833348d476b8edf03d603841cf80b10ebe211c3c78215041e3ba42cf81b91dd6080492541738862065c9738417010e4e1c91a80ad001a3a0c743929f1cf639fc1a081f3073e02c45988763256620ec3bb92bf029f03f40a440399eca00e4176806b0d9e1b1c1ad827902e6053c2ff4173807600e4035835b260600c491280df003e02dc0c4817d006a) (ReplayFast.packedGroup 6 0x212c50087d1010e020c3eb8799146221e421b8a730e62020432689db0782110c3f187df0ff20c248f487a31436160c3b985c70b96115405748678e621c923ebc43714e61cc44258a010fa20414518870f10160dbc3eb8ad114dd1f5e21b8a730e621f5a082c80b06de10dc5398105077e0f1452d87bd10cd2b46405836f159f021c042892d888e29aa082c55910121fe421b810514e51f4621b8a730e4215543e88a490f9220244ed87f9078204168f4810514351f462aa8721086e29cc0438081125a1f4444789db08d20f0421e87e30fd21fe420b91e90f62286c4ce8ac78de647e2496c555010e0204405836d13b611a41e0843c90cf17b436487049097020c043808110aa28c442585550ae2276c52484691062202c1b689650881212e42a8a31099e12843e98a1b100e16044098867109629242ab85a508d2276a425c6cb086e212c53948678d9610dc53984f71492212e39891a10e1224b41b5884a90ab15b425184ce886f10dc4338a5a90a719443d048478f66276a3f0c3c708851f4e0418087092a128c2508a311436150e2c08542886f10dc4ed44478c9e214a21bc7d3107e48f43de84371492111c2b488468f7b021c042864d0cc6215453744478fa620fc403843714921f2422388410f7a1b74043808112ca0a2422183bf0fc21c9439c899d06f2258255cc25906751f8604180870da21c3c2698a310f32280221bc7d3107e48f440384470f7a1f845008ab913b625941df855f12b2021c04084410bda174c21b4abf86ca0cf255cc9db0f7a1f4c41f8447100e1f84500855f010e0204417c96508851f86041808701021ee44178831146215b426983bf07a226fc4ed846908791f4e3f089bf0dca1f4c52485030e01191e32a82990612191a556c1590df613b24a9c6fb06a11f8637287e112a5256604380850c9a198c4ed8a6f14d61ecc421885292a71f4c52487bd0dca1c0427f84f91402286c1e888cd894213423e9c7bd13b623344ac8aad156628042b289530fa6223a559c3d109a91f4e11187d2955b1b943f04953919a25644ed86dd0fa608a44a9899d06e20e0415189658ca629aa3e9c95d0fa629ba4aec735090217424acc8cd13b61c8c39085550ae61f24447880b101e0e741b7841710c620642778953010e02144ac8a6f0cb221524acc6e509021aac2e786690af21cb24a9c0830102081c11481c507022672466c6e5137e2334380493b85260dbc32448df8daa17bc2f6805d076a0f6a466c7bd09de140427d8a01143615c4454c4a1099d216e19283388f530c243d447bd8f7a216c453ca0110f315944ed48678c4e233242dc7bd0286215e447856913b51ef608e80830102215c38987bd038e229a40fc6fb02b20d423dec7870f76215c3898083010a1ef45188087100a207c2a0485790ae04dc414c829111d215e3de8a31023a1b74041808701020a64151880506e21e640e3885690a30e0c45347bd8dba021c04088510f7a219c53786630f46199452d882b06de276c47d837310b60a4a3dec8510f7a29242b5870f023a21e43928739133a0e04453c137111d21e636e82a306e2020c04081c7108f223c423896090cf214436e8087010a219c14c830910a9219e30f8a5b0cce1f9447d485b88860e0c1e38857911e050c500485594d6214e336864690a319343de8a490ad61c3c4268a6f109f1cd4392484d8cb2276a425c38b1339211e1c7892d0712267440dc359102f1ce411283aa8f7b047440b813f140213fc0438081103620fc3de84470fee12e436188470e26212622089da908f020c042881c903704fc40d8a0090870c243ef4823904628c424a84a90972286c3fb857f1077204c2d2449389261c0241cc3d123d5205e40b813f140120de09c888e906315f429f482f8106021c24a84a30a8228c2414c37d12c1208e04180870f32126440488218ff212e240bc11d09fe1b9440b87f7247a12e425e86c113b610de0438085086e1924535481f8d8620761bb8960903713fc40cc6e50e01205e41f870090231cdc392480d908212e435f8700900711b4400c65908811fee2ee85db006d1ec62b187b08fe70c2414c47e786164e5a3ccc5590f311f961bd89608fc313bc38047dd82860cea3ebc7250f4719343d147d38c5a23323e4c083010e15542b585710f911f4604180870aea15bc3e4ca310f3228023e3c30f0d691f1628f920e8f8708f411c47b3810e02043d947a1810e02143d047b98ac2276a3dac2bd049e23323d9c46d08811ec60418081070208340e247ad840e0eaa3d3c8410e011e9622b8487019d1e8e04380850cc6296c53587a18baa19223cec7390e491e6624c85408f2f021c228842e8f2b015c050478f8382025a3c6c57303c51e2e17786a508b21a123c0c1ff022206ba3bfc5270b9f173c39085c88ef3045c0d74777a3a647941164773895215ac2c182048edf058427081948ed7097c19383368ecf06bc924811904091d962e087248ec702240f047618aea1c92362c3b707b50e36066848e846303ac362406584620e3492180648ebf0c9419a475d86321d5e39b83aa8e870bbc18a473f80960282354c6a90d4e1c9239dc315019a122a394c0f50916123435385c48d8b015436247278032028238bc05301411b1616480a28d2f01741ed4679876e0f7a320c565054918f692081248c77168c1084017a3be)) (q (ReplayFast.packedGroup 6 0xc7c05c83168e2b15fc3d687148f9308a41d547158e2a13c440a47c1892e13c425c47bd8a5247923dac40f10c51e8e29485730b951aee39983670e1910fe37a84378e5e1c1a0a6c4a90465041608581ae815f10dc53986bb087e02bc39887b5020a2922057c6bb0f821ef453787b50f460dc4040814d111e020c0e28207073a02bc0828a490f9225723e0c7a306e202040a6888f01060714103839d0f6a02bc0828a490f9225743e047b5873210dc53987d11492148c28b87b514011ef635d839d06e60dc43d1814d111e020c0438081038a081c3de810514921f242e88463109104161b881048f7b1e8c35d83730f7a1f4621b852914e51f064268a6e820b1e8c0a6888f086e29cc0418081038e047408287b98d9a481a3daca1b0afe125c3da46bb8d7625944ed46bb8f4610fc15187c10d751e8e0a688568d7710fc04180850d76207221fc829029b1f440a6882b087e1e8c537443f829a20ac567414d8fa219340a68a490ae61ee421f8a310106021c0408373073a1e6450087d3099a276c1df855b08851f460a68a490ae610dc53987310f72212a0a6c7b9087e28c421b8a730106021c04285571062202440587f906da0dbc3e88a0109321f943f08a5b029a1cbc4968a6e829b10dc53980af029a1c1450d86c909e217b41df847a8fc310fc5188557010e020c418880b06da1f44500808113b619743f047e58c9a1e8c4238a6e8fa3021c041843f1462155c418880b06da1ee42ba81430fa11f8e26686d50bd91f4605780870102135455983bf14b6276c32e84428f6b13bc3da47b9887e28c421b8a730f7214a452447b989de10dc5398083010e155c2be8831101211cc29185171402286c24c87b58dda136a21fc137087d1c4e25184cc887f10dc539843f0e2629242af8a010a462152389c43f086e29cc3da88a6887f15bc387843714e610fc537872f0e4a193433286630f4623ec52d836f0fca1b7c149443f8ade1c3c389843f0e491c4e32687130f721ef64238a488f731c4c326843714e6021c040808514d6111c1b787b514021b8414989db0fca110c47d83c70cce296a3dac51b10a91c4e04380850fbe0c24496443f886e29cc399899d0712258221ec45501da123a082c43714e61ec48fd899c815f10dc5398087010a04143978a6f015e204c91e892c815f10dc53981050e62292421e8a010abe02bc08e89bf09fa1cbc537846f104616942bc857f14361bcc271443d937e10dc53981050e6229243978a6f08de1c8421e84cd094612843e98a311436201c2ab857d09ee20ea082c0af023a26fc0418087010210fc52481050aaa1f4450085750ada276c4478a3108d220c4405880f06da105c2208713038d041621e843714e6041450084cd0d961c12082c43f14921ed447d843d137e041427e8a310e1e1c94333866513b6122452d8a6f078611ac8bd47b58fd210fc524843d0f7a280426687b50da2296c39287b912b11ef63f4843f149202bc08e89bf0dc20414635855f14621f8c149870f078a0dbc39287bd14b51fa642880ae887f10dc539843f11f61fa41c1837f111e26741128367075510fe4df8cb3087a10fc52d86670e4a322436884cd140110fe4df8cb3010e020441787250c9a19944ed8a6f14d60f0c21f47e9937e32cc21e843714e6333c52d86df0cbe1ed45008879078a335456887e88f6b13343e9880b03321ed266ac43706d229ca667c43714e61c144df8cb3087a1b2c3638c6b0e4a13343de8a0106de1b8443c8292996715c43e88a00905f10dc4178a7299131f4421b8a730e6204145188c818e1e1c92082c083010e04143cc4c6b8caa29aa41bc72f0e491fa68f487090de6286a3f1c6e10abe13f43ebcad109791ed632f8081010a1ed221ec0af13b61f5c21e8569106d1e8633186b4887f11ac3d08843087d10f64ed87d712ca0efc043808108861f7c184843d079e296c3d08a6a887b0efc040808713b602bc3eb896508861fa420b84cb00b60f7421e843714e61f8c425c725105f1b1c38247e3886e29cc3988733149226743d888368faf276c057805b077e04744df8087010228041ed8565076620bc04180870fc61f7c3fc880523d212f43cc8a1b09fa28c43b98a48887b021c040864d0f7a0f8e4218442815f26fc4258a01015e29242af843d0fae25641ecc3d900420f8a3ebc43d137e212c50080af149213f43e8843714e602043eb8bf11d6e1c943978a6f08de122481f47d7937e212c50080af149213f43e8843714e6021c7c2872513b61cbc2348489231910f64df884b140210f41e089da887b26fc4258a01015e292421e84fd0fa210dc5398081010a3dcc8199141058e1c943978a6f08de12248bd443d937e212c50080af1492157c47d87d714b60f1432f80870102276c5358469087a210c3d047d7937e212c50080af149223ec27e855f0fa21b844ac87d7191231ac64085ec991310dc5398087010a174c367872514d61ccc39786550c922674537882d083211d2640c05d137e212c50080af149213f4043808113b60f6c23483b3207a15348c64c6b810e0204807910f0bea2fc602b8be987660f6a3ebc43714e6021c042824d0fae1ccc535899d06fe191c397866d14dd1f5e38286c90bdd02be4df884b14021f4421b8a730106021c39887d70f3228c438780af0e492dae36b85f295a30e4415140af937e) (ReplayFast.packedGroup 6 0x46744524e8b8caa2342744c37b0dba2114151919d19653a1e1c788dc9d0b14542734e8391da194c47f4e818ad215744e84e7f81120234733c6671ccd39f628c84cc9cf718b44554e798112023418787be9cef1c8c1674e758112022c739c57502860782677c089011633ba738d19d09de13e427f861b12a2253c4b184a11cdf1bdc2744e6d8caa25a266dc5710a0a22a24f0c38f1255224e2aa837b0dba24c444986e90ada15ac66d89e11cd71984734c7a7051135d6044808d202e06fc82d4d55818202f4047808b14e6165c1174d0b811e00e2449cd55112533be2b9822503bd20362af86dd09fe0a8c14483911019333e32a89e0958f12e424c892289c3023c045856d09c1276e11081da933b08840ef44e18946084a0e1c99d159e070c4ce802b017a05844ed84e10a2e0c824edc733064113864ce80bd005605840e184e08f7f199416746c38caa0a5c1bb864506de1efa270cac706430e3c49c41c389c226744ed81c31a060df42aa86c31a160c84667838f19dd333e05e802b02c2023c045819b199d33be36e88dd19660a942138377052e39aa361cacf133918e61b7864489c3070c4ce84e11aea2b3a31bc385122d138604481c30e460234167899d13b6340c1be85550dba030405f808f01161a1c73484e119de39ac7368637216218e4151839d0e5614fa31bc6370c7e0a8c152839d084e0ddc361872b0a7939b60458e6d20aa059c8634e6d8116022480481c1214a05b48634e6b871e24c2270c08d011e030405f8687017a00ac0b08089011612a43b981f71cd6214427090d1200a42d486c90d30c7e10cc4f04e69817a00ac0b0899d13b6070c681808f0116066c7348d0b199f33bc7358ccf095213840fb4e6b811e1dcc2b6838f191139a60e180bf0e46023404482cf01660c72733c25905a1390614b87f38fe619126bac7230112023418782ce9ac30a4c3a3869c9aab066c51b432186ca0c82691c6d70675347668e8a790cb623fa68ec64f0caa2402685c72125e93426313861f11a9070e4ed899d0386340e1c78872838726740e1816902ea34240b78d029a1300ac05e816114e633bc4ce41c3933a070c05e802b02c229cc677c38f1245333e044808d06ea407c0df905c838726740e18acf871e333a0e1c0bd005605840e188a913b6267456787390452172c2bc838f0dba21cc48d837d0aba066c24c8cef0a7a14041ce8915054625744998659122d2b3e05e802b02c2070c45489db133a02240458d0902da2b3c1c78c8912c12b3e445888509fe2b3a684c0bd005605840e188a913b626741c788731912066c677c089011633bc8294d03833633f6044808b213e40040e0904c99f7072c1d74cefa14607048024cb38caa24c20e1ccb3011e00e40b181670e4a0eac326813f017a00ac0b08a7319de058c08e86dd13b626741c78873123624441be855d033612641518371073a070c29e820d0af2172c4944cef99f6248a659ccb319dd33ee1c5898c99df26741c789290e72333e1c48910996700ac05e811d02c229cc4ed899d027e0e3c439891b1246158c0cd849909fe12e43fa880518d715f429e4a73811e022c537c4a90425276e4ce802b017a0584044808b13b629cc5378ccf18d61c846594a0184422802674c9f509fe28aa66dca0509fe2932635cc6b19ab08841d54ccf8112022c3918cb383be058c0f04c6b811e00e4900808d01161c94568856f199e0e14635897d131a32cc4d14ccf811e0234045891b1252245c491893109fe32ce20a914706ea4342644c91b09fe24a2635c98109fe264a568c089011615cc11181de959f023404590c306ea44f2539c089011605b40b381da94df00ac05e89db02c22674044808b14de08840b1816d03c21c845358939070a26b2537c0890116280609b81da933b267443b8137005602f44ce887713b60584900894f0112022c0ed816d0446256c044808b03c21c842b7894b12ae280419b4a6b8de61c22500c08f0d9a1c244b9896909fe10548b649db8112022c0b4816f03b52676500899d14b6276c0b783aa86430c8419b49db940226744ed8a5b818202fc05e808f01161c6439087370e7225b4058868712b608bc4ab89690afa19b48ba4a49817e02cc18c482190420a22518cad108f5276e05e802b02c228044ce8a1b12e6022404588ab075608a40b1895b13b6258250dc6f30a2e1ccc3844a0192160d941c5894093b7140c27f8947129e23341e8862712bd26fe2be8956933b25044b2c38b1215258683190c3037e40b24acc2f1048609a213dc92d047609ec37c8325066e058c1a8492d85da21e247dc0570145229e5cc8b8507862dca447c08505ae4b9243cc23b04d1215e2cb80b7091d16ce2d9859690a303e4247444f810e113c217459f8b3e168c7fa484d81ea07f406747c385821f0a425c6250c3e36d2424c6130c3218346d7479780d213aa132c5d504c90b8e36e829fa33a0dfc97d419da5d214f200ac2af012e4c3498d400988a218fc17180d9086602643aa879f085a107420f8009002a1e5c0ce829e908f103c151483b8b6e122a417c56f03c11db61f784b700e61db40924117822e488a414c06324e1208e02e8036903b177c40ac6f90db51fa605d80b90d0d1f960ff811102c11f8617683188fa70e74431880b06de19b432186bd0e591f46282850d07b50c7e07580a2862f))) (q (q (ReplayFast.packedGroup 6 0x461c2cb86f71d41181e3038edb05ca06041fc83e5018e02d424591828c0f0b941f280c7016a3b7a301c6070d92180a76fc48b20cd3b761fc91669db70b941f28ed69db30f9474e4ed79d3a4592172c06705ca3b561fb8fda9da73b4c85081bf20193b4e0e081bb20053b4637b878488e31b9439642e587ee11a474b82e50a062792172c0671fde3b442328471018e030c7f68181030e3e847d882e509ae165a172c06700d23e940f480fd00d63f0c17288289da3019c06380c3010e020c7f48fab1d9f15242ca4ecd8052006433183dc9d93031c01482769d8f00a400c83da9d8b15b43924ec19d723f6a75fc8c30c3a291a75ec6630bd93aee18783ae9233246445c4eb987d645821b0c6f506c2276a75bc6670e493ad624b847a9d171bd41ae8e8a9d630c041d04eaf80d6019c1fa8fc29d573aac27884fd13693aae4dc84f314293a8606380c300d2165c75085949d4b01a425084e8923327fc13189189d471a1c3034e9786d23a5c8b480c7018601a42cb85950de63a8625484e89d3b031c05a848a9d3744b474cc5f923153a5e1b480c3018e145c2cb91689d2b01ac034834c9d2315d41ed4e8f80d60a1c8944e8d8cce09645b5cb6b06693a2e0358069064a0d4a744c6670be91e1603587838bb218123adc56f03c5151e31f8968897f02ec05c868a85af0ecc68f41a18a8e488a00ad21f04e5000e1ba82af05ae0684001801100290b5e3c2878324a61d6c25f8005012d005616b80148d670eec36d46af8d5e1c7c3594e8781ce01f273dc45d077609da405c36f101539ce37d86da9ce312941ee4e6b8ae617323e9c35b24291afe327857d0fa61b0435f8825904a190a3e9c57d0c9e1f4c6444cfd870633f2681c5d90bd92fa62f785ed00ba2fa267ec661012a3356149836d0889333e37d84e299670ca409a833a9913155c2be853a958f19ac2eb864293870f341ea80368157007405549318cbe0dfc12782fb057d231e28e88548643005c73c83650642231c4ed89c3126229ae53a861711b5270e46a8a710c362a0a463c321002e39e41b288c711aa29c430d861d150629ac4e148c78642231c498c62d0c26233a463c321017e0d940608ac711b6233c39986f30c2a22fc34588b30cde473449888c6958f0d94317861714ea2704535c52b23a50c8620980171cf229ac3788ac7064218b41c788a4958f0e3c4994a6b802e39e41b289db14d62a0c46a86271cfe2992535c01714d6187c3168e7f119529ae1b289db002e236c52dc6231cfe29a250dc6f113b71ccc3834413802e39e44b688ab1cfe104a4b0c7330a461c22209c62312bd02b6044808b13b5005e00b841312e602b4485ce7b12d902b61b28017082625cc36e890b14b6238c7368d0b038602fc047802d04e622ac50d895b1ce2258441f82a1070621dc313895f0cc602b44a589690e4a10542b789569437005c48580bf005a09cc1b288e3038602246778877129602547fd8341202525862af8557129e13844ab4413802e0d94399891f08261c1a498c0c1017a135c2bf859722e9104e06080bf0de61bc408f91d912a2258c20989690d1619d48ba491f86ca1ccc3e4491b8e6e0ea248bc5ef0dae0cd246ec2b5203121962f685f50ba6093432287a9057116ce1b2873319a916463788706802f0e3c00b44138afe16045154295805a09ca0a7c46d0a69047e06080bd011e022c365859703ed005e00b8365011e022c49c88dd06f632cc08f8929029e248c270891b0dc2157c151839123fa247c14a87c10af204740fb86d9066d0a56659837b0abe1b8415183910112022c27884970566081c25c811d03b621cc0dd8cfc829f0224045814f10e639cc14a42b3908e169a14ac8dd06f6286c494891f0af6246c24c86e1122e46d4498414f8336286c49485570a5e2374659837b018202f40458591123e4c7c2bd839d1e0e0a8a08fc01712720d9408f8cef10e6066c56388dc8243143c535411f8e660d9406080bd011e022c491856b0ee608bc10986cb0e1216cc1d5401786ca070c047808b1d0e0acc4b0838f10e624a4644891b0ace005c491856b0ee608bc109891f0af2125437384f51d120e6426d40179236159c659886506f61b74044807f011a022c0cd82a50532105c4028799122e02542098fff1ff2071c0e282950242047c00b814e99131384491819b158f02240458e8d2001280611483ae939715a44e549e18e720d943e4499d8aca39a248ac6630e490ace743808901160acc48a89e10aea26724f0c2b31a0524564b08915110a157c27f86e906f61b74735888092c302240458a00922b166c1bd86dd0112022c65988731cea322448d855f05460e4411081df03b615bc08e8ac685673a1c1bd86dd06ca070c2b182b3071e32cc48d82a50532138420b88051246066c98f891f122a0224045850b1d1a401248ac56309de245c04a81c7038a0474103818e9127198466742b38ac63a1c1bd86dd06ca342c27f82b311261ba4380883f0542197c4f0489389fe158c36e8089011632cc49582a1101a20fc08e870112c21b9c312891f0a2a2452159c08d09fe158c0dc837b0dba02240458e8b1d1e467441f82a10c9a195468e87370e4a224c85582b320013a3e1bd86dd196624c41528297083218b430d8933125e198c2ec85ef049a0af4746c095122d3a2e2b184ff06f61b7474582a1107e) (ReplayFast.packedGroup 6 0x68e2d082e4813f038c03380691f4a07a407e814b0ef61d148ef806b1f8602d402f8019013e06cc7e781a3058611bc2338fd310d60b6417341b381c6019c0348fa503d203f40a592750f2601ac7e180c3004a021416f882908ca08440d781bb1f55068e05a8019013e0aa403580671f86068c1618fbb1fa609f416c80e10609068e05a8019058a027a092c067008e061c7f640498df60d5a023c06707ca00a400c8047096a12dc1ed8fe2808f019c03484ef023a030c01281b307ce3e7c0238fab036207340c6404780ce04740d983e71f3e02d400c80a100ce01a47d280fd03de052c3ba924124ae0f9c7cf84ef023a031c0dc8125034601240238fe31f760b5c7f485371fde063405a854b00ce037c06380c303ae1c942dc859487cf019c0348fa501fa0f9c7d581ef0c1217221f3c0c3004a488a0d9c4ef00d221544f584eb0af2160c74b89f70a06283204cc00d00ce01a47d283e509ae02647f581b31fda13641f38fef0b6a3f8a2e4c043037e04922dac11d018e030c7528ec6836706cc28e80990b69170e0dc81c101423e7a2dac3e5005200641ed85b4813306cc2cd806700d23e9406f800d023a0f9406380290032170c7d881e90b9216ec2e0851d0a52181c1ed8ef11fc63e7c02481c101aa08443c8827723663fa421a80988c0f181c318862b11a5181e53f862f11ad17262e1806700d206322e1c06700d23e942db85c31fde13647f641b387ca031c05a848b00ce3f6c0348fa503663fb40c38fb107ca00a400c8feb0b92168430387030a4616d41ef87851d7d181e0338feb1fb601a47d281b31fda061c7d885c90b42295431888c28b93019c26b80c70186165c7f741b389b213dc27d8e9714a90036033800d036617240c08fa08b9306cc77645b580ce14ce7f183e91fd5112e2e080c7016a3bc424641b387e206cc0069161030241920f3c18703c506ce0f381b320ce019c1fb8fa0836706cc0c0800c87d701a436a86c909d9079e00683e51db216ec03380df03cd06ce1f28029003206cc1ed41e79d9a1d920d9c00d0992417a032c6d90d9a13b2006c3e5018e02d401480190366019400681e707d60f6c2b8848a87d7019c141cfdb07de45820f3d167001b06cc2aa800d0af21e5c141856b0ae2079c1b4835b07d6112c2c089f0889700342bc879703661554141856b0ae20f94014801907b6079c834836906b60fac199806b00ce125c25c8391108a0fd44f288d707823f9c892827f22110fd6373870087d727ac5098a25123a273424c919d07821d2423d41e786d2079c4f5850114490a0e76c8065836600342bc879707d63ae4141817900ca3abc1fa918321de168477143f587ca01a475583ef07ea45dc84884cb09b227aa141c1790b9d06ce00681b30b6a0fac75c828300ce15e43cb80691fd63fb47d2859d09b2172450a428387d615e43cb80691d5e0a0c1fa909122a6136430342839d5e15e4034918322aa424c225828305b20ccc77485c902f243bc2d0886b0a6517260bc85c88b6b16d40358edd07f244aa76ec5b500d23b74775c3f921253b760d985b51dba3b961fc91549dbb0b642da828301ba00340fa92448c0f0a0c45e45b580ce3f6c76c800d0b6a181a76dc3ed1fc516d62bc85b50e6a05e42e541b380ce06cc7d081b307f241a275cc60720d20fd4833460780ce3e820d9c06703663b747ed43eb9dda459c1fa91648367019c0d983a59dce478a0d9c00d07d60e940d980c5016a1aa418e459f87e20fe48bc43eb8af20f940bc85cb1d3a3b9c032c5790f2e01a40338fb11fda167c7d284d91429003677286071d723b6c03283e5001a0fac1f783f522ee3bac8b243eb87ca459c8c183eb1dd645e2006cee50c0e3ae476d8ef500ca00341f285ad1df60fc477b91789df70fe476d4ef78e4a3b3606380b51d9a12322dac3e5018e02d424641e789f613cc50640658e721cd403281e70b6a3bd61fc918683cf079c8a983f522a901960358ef500ca44b42da8eae9deb459c8b483f50b6a4592032c06507f20ccc886406585b20a0c77a80dd0682019277ac069212642541fa85b521213b6e75c80671db6478a775ceeb02f21742776c0671fb53b6e3038eb91db63bb41f280c7016a019c2468ef307da3f8c76691be9de7019c7f64ef180321534777c6650e493bb606380c300d21b44363870f09d21662775c0290032132c1ed4edb80ce3fba0f3c0c5016a0c720d9c0c700ce00a494881e703653ae675c8ed71dc93ae63038ee51d720fac76d85b11dd53ae63038ee507ca3bac2d881810a3a3b1c75c91629dd706048b44edb8302459276bc06703023f6a303c6071dca3b5c77684631d2e295403389f70a023b6c7758eae9db7019c0c08ed49daf181c74b8a551dca0f9477689f70a023b6c0c08ed69db73a5c52a8edb0c32291a776c13f1dc93bae7f691671dc70ccc7718ee89d5f01ac8958eaf22513ba688683f522153b9e1fb83f923053b960338fa11dca0fdc8334ee58c0e019c7d0906b018e030c1fc90690b623a5c52a86190c4a291c5218ed10b2d3b8e13f88c29d4b21542cc460787ca031c05a80670b360b943038ea509163e8a752c59b1d493b862ec85ee9dbf1b5436484e89d4b181c76c82e51d2e01ac03480671f8a3e9c76f8ff30a0613f427b8a0d144a3a9437d834112693b7e03382e503023f7276dc0c70186)) (q (ReplayFast.packedGroup 6 0x4a82796c72d1e5a16927a0c65d078e28c279fc6750dd61cb279ec49914613cee2ac85650abe373279cc4810efd3cde295870c9e6b15fc3964f338aca0a4a798d3310d693cbe99d86b494631b845184f2d88c619a43554f2b80aa029a359c2290b950ee61dc86b29e4f0a4c1b78f269e533b8430186af0b924c7270ec4f509fe387278fc6511e3d1ac606680bb0d613c9e2eb86750c853c9607c83149e4712043554f21812a0af26eec4530d0530ce619865f0cba3082619cc330cc2377278fc6550ca63072358c3150d613c768d582bc95e30254151837308852b8e78e8f1f15c615845784f1f8ac615a46e04f1d8aca157c2b38ae69e3701540504f1995f215a46e5444188c6110278bc4550b8d12f632986511bc106c60d884bc8d63115422e86b09e2b115413b4f1181220b4a787c6f70bfd3c362bf82b29e17100c02884089e13410c34d90249e0f18c430c8bbe8f6b1ed42d24f05801a27124bac00d12e90b6e37382da9e030bac1304d1f806200cc13080cd1a3d3bde06480cb1ded3bfe25580369dfb056439f4efb88ba0bcc77b46c18d821adc35c864910161502360c299127620143604249849208f42f74ef784c200d468f4ef5895a00da778c61b17393bb627f85011b513bae36a86c909c53ba627a8e689dcf176476c4ee5841a0722771c39109753b76375866f0e593b6637885fe9d9f14ac2014def8afa15fc6f74d8589f2140c6c24ecd895a1b6a763c15509d93afe39a85cc9d77009c06282608c97175c33a864a99ff0e2467f4eb98712346a757c14709b93aae27e84f11b353a9612d85f29d1f08340b94e8786be0d3273ec6570549396627e84ff1b6121fe006887e936300344d84ac78dbe2b1a6fac4f71be933f627e84ff09e2367a563c6510baa24ea53fc6e51cd127c6179868685b713e4734400385b6000a4f5c56919f91dbe101876e8d870dec361485788ae215a1d1c0f507451a0e328868288cb0df423246bf8cda1afa3d1c2230f45212e306884a8f1f010c3c74543893a150a418c55710611ece32c87b28f371cd43cd49e58ae239f2212c2010849273639b8eba823f1bcc08f42658ca209924b0c36b12c126ee3278ac68fc303c43f047c18abe1f0248ec731239922660418efe90d71c3c0da80332492032c68f8038834308040d041218e620482424c1370fa5211e0258e868f2f0b1c3cb80a31077007c0108239019a09da360c6c10a811e5e05c80bb04721e4e01a82768f2311b42d2477b8a32171a3bac2251cd51d9611d82728e9f149428d89bb078e26ca3a6d1ab05751d2e28384cc8e7f1454275472985da099a1d1c3a304591c9e11d826a8e071b641a94683878e0992340c6810d06196432b8ddc8d071a0472c865d1bd11a0632786530ca2377a31ec571099d182607c80f50b9d16e631085b88c0f188430a862b1cad172637c85d90bfd170e2e186130c5a2df22e1cb830c2e36da2e0c5b91b6218b45bd45b98c5e18ac5e243c5878e0f145b845b58c16188430f8db68b6336c44248dac834304640d0454b81ce1cfa26cc4a30465119e100810488cb157490d444f8db60edc225c5e1006d109622d8ece87cf1cbc173c3690e0d0b9639a8eee85bf00f406e807085b31a04066868284fb0bb4134421185b6039434d91c483eb07b44fb84f913d507b627f84f51429075e0e680a08367156424c847a83631fdc40985aa83471cb48d2870082e7211c2d5409f8fee11ea04cc3a10b56103c3e7405f80d20642023c5c10b761c92006c00d008e017c04c83e5018e02d41fb874f22c90036006806900be019c08e819080bf0264023809f03623b940d881a30132003402381b3023a0f9477381ed07f2037406380b500d6017c895917f05b205cc3a5883b03ae461a0f6c0290032109442a83da83af07d422741b380d23baa0d8c1870131068e04c8047030e167a0a5c2ff06fe0e82091c3f107ee45da04fc06701be0f9406381870e523b9a04cc047001a027c872809921be048c03380df07ca031c05a83f907ee43bc876814b0915048e01e900d01a6048c0d18759012e0aa406280b50365068e80680d300d6436c01e92af050e01c2091c0c3004a06e40d14099801a027c02380c3004a048c0dc8099034706bc7694099801a011c04f8099024701a483b80fd00d6048c86d409f834606c404f8047001a01a484880fd01b600f41f2802900320fc4747917700e20f6c3a684b50c7906ce1b283148363027c00680c3004a06e40dd81a3035e432a0d1c3f7008d049603480670315027e04f81e900d207b484a800d00ce047476c85b10319027e1f280c7016a122c0068125013e019c06f811d07ca01a40c6814b8b76112a04fc047001a036c01e8793255e01c408e806900ce1e3404f818d0a5218c444c41258b36011c06d8211013f030c0dc8025001a011c04c8ed3036215ac0e0811d07ca027c76683f12061027e034806701be1c942e0818c813306e405a8726808f019c06f800d07ca01a47ed8fa501fa02640238fed024a3ec40f4814b24ea1e4c04f81a31fd616ec0eb80d50365075e2dd859b00ce01a47d281e901be08440e081b388963e7a0d1c59b00ce01a47d281e901fa052c93a8793016a006407185c30421027e03380691f4a00347ed8099024a3ec40f480fd029649d43c983e51d3a3fac07181a3042206e40e0809f1f3d) (q (ReplayFast.packedGroup 6 0x47ec357867f04e6181291ac6b51e624caa919c131066d310e1c48c42a26303ac25f86ae9edb0e3c65d4e999eda34cc74c91308ee337c43b8523189464682910cd51071233e204ec057013a0c7c910522d8df63b32910c09d23f61abc02b84bf014548762f786d70bb6177419d921b826200da907c327065200da53fc6dd14fd3f5e1958fd6a3f7015c2a651f38b1e128c0d5511988b2122a7ebc32d006d3f1e22b848a813b096404e4ebb9d7644641478fc69d770a141438fd69be30e2c1c78b489bdf003445849c585ea09a2230cf6d1a5d06ae2c7856f042606ac2cb845f08ae1aba0d1c6e50345027602b8089013a2fc41d98f79018e47ea10bc561042d0bce669838f18d9085e23485aa835337bc6f8409d80ae0bcc04e80890cc63aec166830b23e615d41e78139240200e435485ef0daa177442781a9001a27120d4c0370352483c23041a9806e033c10b81a903b9483e2c781ad04253aee75d8057011247cc902c3cf23f704e48fc51a78712469a8fcccb306760c9c01b51f380ae198c8f6c3db23d7176c2f74e9198d219d463342f38cc60bcc16686a30bde1b3c2ed8e910e490bce33182f3049209828f4c1a90256085c0ed51e38df612b419686daa3371cb41c7919aa3b3476439649c5916226f430d89c4826715d48cc80370266133a427c573109d462e6ca918b1acd47865b4861916b9477e0f181e1042e488a024c5950b1e080c02451db84b20b4a8e6d1cd19f147661c58389189a15f462551cd99e60f0467251c78df648728e2c13706792ab6556852c98930e246244d2b9a5632528e1c4ff188d33f667e8d371aa213f46b34cfd99fa140427f8d2ea377088c2e7518ba376462a874d14f073e43a26fdc369067937c66f885811bf5330e661838f18b946f61c5838918ad46ee6b2857d1acd469e8d38d0ca36b0e244a151b398be067463048678ae6219a086c10d021e1b6a8c3c6f10c0944568c39115050e3f428d8cb83173e13cc5d451a9a446076a8d3c19d1a0146962e18b811b6a186c6de51a18ade08128cdcf6d19914656461861b148d463e456861b1335462e6a38d651aa206cc69b5187850a0a3c7e0499d8dba13d44ce517584b217ca2a9c7350ae6088c8f981370676154c0f151698932156429e421183e608428b1c60f1cc5450631286270c3e2e0289ec62716d944b624c84971aa544ae293895ca24b088c2e8453d8a7a0a623d4c7a905754476378910f8e621494382419d8dda160424e819d0e59443605d8598a217442c2ac855b1b95442e6ff85651ba537e624c849d1bf1202e40591a88c8b175c3224df389f237ca16dc6dd05b5442639b91f1075d4396277919c9ef7156c7bd50db8dee1b6c225c5df089543667af8036a18700d412f50a58dee113a851c623176542863138b36a13f18343138bb69bbb1b7c6ee508786ba4742835c52b241d41a639788358dea20d2833c11d260d41963798513241d418e289870a9c3315f42bf8e1880eb15f403a4f6d8afa3db282fc66d05fe457a82ec5d50c8930de33a8c368c730a4c2ea86389e3f202c3214ddd9bba0a22619cf1f1865416e5fd824f16c9415608e84ef0971414e17a8014a09b02ec2cb5043826e0cea81fc0cb091540f625591b6a067032c2475031823a0cea6b0c2ff06fe3582796c81310ba3cb2812c2ff05fa2d92806c36525c5401625586da9ff70d7490a453d900a14f27fcc14104ba0cea615cd5306fe30aa0d9c3c108d213f490281b29e5b1bb42bf8f2c9dbb14ac35d4b258afe3b7231ac30116490ab615686349fc711b434e4fdb86c61c2a7e2c3d50be13eee2b28dd89f6308ec3024fa785424e0a7d1c45b04ed3e862ec8f0e9f3f0bd41394f978bb217c2774c6e71dd13e4e219869c9f23198c7704f3b8cc617d26cacf3b1b29371e8f68700984f371c3308653184d371e6e3865518293e3624c91a68a9f07742a781e09baf05640244dc1893246a26dfc01f006a0f6a6cacd950ac2155c6df4d959b82156c6fd48158bb22052635c49918d530c661886530caa306a618cdd70cc230c26c2cd850c32186c5b94d859b1a18c45cd4d2b995613f463e44e582c6139267ecd490a0634aa27dc4fb19fa36147c644fb89f636547c844fb9be2382427d8d889b2b13d42808d949f2336ac2798e229f1b37e427b8d929f13116c7bc4f878bae19ac3224f858dba39a21f5c0c30b2a0faa7c1c57d0cea10548c7476381161d8a7c0c21f03c6039c0c64f7f819a02ec18c423985d608e27bdc299100a46a20a7c561029d3de61d982768d7f105435f4c219842194c32a864f18453dd6031927c9ee73dcc329865518493dce61e86611bd53dc62bf84f90f6a11c27b7c5750272148426a4f6d8afe354a7b5c52b23a13da61508de98f960e8261dc3bb0bd930866108de90cc230ea7b3c3b304e9308632c865b18413d9617686ac9ec73d8c2ad85571bb53d8e71b85611ba53d86652838b1ac93d7e37c85e10db52c2e7af8e370aba2c2a7afc5570ac62c127aecf5d1a7a156c6ad4f5d8aae158469d4f5b87e60fb48bb4f59a5da1c027aac62716693d4e08e81c69ea315b425184cd10aa0ecc02d83dc9e9b198c6814f4b9e962bbc2b08b0a9e9715a42b18dda9bab14842674b07960e15842b18ae8952715a45494b079baa15a45834f478cbe0a827a2c4991e87125c70d46b18d62) (ReplayFast.packedGroup 6 0x134c2f984a7236d079e1e784a509a506ae4ba800d0716212448941118cc219546a1407580ea43cc04e80570cc604440d58f4c835b1bdc76641aba3ce237c15a870f03560c9417941ab902a0bca088c1ab00ea3c1404e90f300ae198c2f685f511be1b5c36485db0bba097413a8111035a084c0f0c08b006d04460f38be71ee6462c15a837f0262078408884e90dc506ae02b90f300ea2f9c782809d0cc63dcc46e91e70556237c41d85e9056a1c3c8d082130af208046ed8e910e7606ac6fc91bc8e772ab439d81cb0716165c1d28df918f93a466bb8d511ae6334c79f86e106f621626edc52d1bf20bca41dd1eb23990aae8f3808f076609dc1ed91b7155a016c41d833d03c6061c1554be797ea0e2460248dd91ba38242b08dca91bb157c2b28dda85d744cc46e90fe80eb015c04e82eb1d22095412e90f3203e403c03a86d906520cc43b181e11d32078a03ac1370cc6237c02b809d03ce0bac748825d04aa43cc80f900f0ec607840f18337032e081c0c18e99006613248f381111b2a3d342f68edf03562124372872717ce1cac75d80749d3307e49118e990af206ac0d1858d0cd20d54357500f8cc6403a80fc975001a46d2807cbe90bb609d2748c6631d2217ba74cd223236e12bc8d0427584ea09dc0d691dc9cd3023c81e4bfd826e486215ac13723bd079e09b81e725c50ac63878bfc85570aac89b90230562440a155ce6905560ad480f4e69a01e0abc8804c6987160e245e94bfd9fae39ca22bca6f045e115c2cb43eb8abe158469c42eb813a43cc02b8663155a452401c87250d520bac3518f2885d71d0c8ad8e691a5e237c01c91b305d62ab440c86e5107e20f440391a307d600cc2ed92232342165c6fc8bfd07160e2488c4bfd97fa0e3c6344e69826e07821f5d1cd04ba09548db83db099217b42ca83ea9a5f02cc05f831487d7095449681cb04ba46dc1f581310a5a07841d28197109234bc1c48e6923b134be74c8d2ea39b17bc2fa86d71ff20f6a8a4c663229146ce05a80c5062906b609881ad03c1452613b85db17d14466597861b18a10bae17582369ce712a473950a5816208ba556c0cd223113065568cce813b13042b987210cc6429404e80f70d6942962b984c121e61c84331873b1e6247d2260d1490ae615d438e87210cc6429427d91b30cc6176437b88df013a1b6c05c84c0a14b198c8a491cd04ba15cc2ba856f0e3a1c8402b88df013a46cc05980b5017202dc7a685d90982479c85292230a5a076c1999166a39b45242b987210cc63b848d9503f816e40fa8d9c09d097e1ab28d4c4bf0139469e02e85eca337361427f850122eb369430d8b78a29315bc879805722b645249718137065246a28a4d0f322b645242b785750ae61cec39080570cc60ccc0ed922323ce3d343a186aaa2b70324923514980ae43cc8ad8315016e45228adc0570192452609b856f03b6045c19d473b81f21cea3a1c4bf0e8544c633185eea23302ec18a423d847a08d2879c22121e5443614b91aca1e71cdc96b503d876600da7c6c36523892fc65cb82631c05076618782d280af015c39b81d90cc615d40a187250da63fe419d82590146153407586b483b3015c0ec822104b2015439b80a301d60eb20ecc05717e2076455f4bf18cc61cdc39286cf0be62fc401c4f63806a00c4387922301963d7694880389e8737e4916903c9d8f02dc88646e3a21648841c486e3239a28c20bac34f02ea0d5a5fecccd0c3232fa02bcec700aa2ff402b8f4d0a9a44c40514ec780ae198c2f98e918dae410a1f5c6c90daa3b1c1f54e6987161cac6258c471f1a3132634cc6918b6318c5ea8e9118b20a5c23491489bf30c947394c0b852e0af2604d0f3073e456a5fecbfd0dae096482143eba3ba0fac01b44c98ade13225fec66300ae45d25dcc15503191dbe8b8872b22e5132625881ad09923e8c10946e39bf23d0a264c56f234208cc13b81ad23b911866fc8f431bfd08fe30d8c0c813b1ad488c86ac80eb20640d18845081e169c5db86751771015e331809d1dc2015c39a825923f648d202bc09d0cc63b8402b808900ea0aa411f8bfd08c113063668325002a1812230c05707b62fc411f8075055247ec04e86631dc2015c4238089005200cc1da83a51e5223ec33e80b701d203ac35a80390e42130427d85972342488c2a7833321d211848b844c18dee13a485284e3065e0cc4192876e847f01d415491fb013a17643318ee100ae022427792370aea0f3c26484c111f602d405b80bb01d61abc35a86690e323de42a78197047e00dc90781ad0db6205437186f717ce3d8c8d38d59033a35925f3c701107a468c8ec8f5d233646ca03ac09d0cc63b8402b808900ea48f45f38bfd879e23ec05a825502652fde8db920f24652f9e03a923d23f6211c1d28c0b17ee30246078c0718262f9c37084ff0abe194c37283791cd101d604e85d90cc63b8402b808909de48dc2ba83cf0992130491e91fb11f602d405b80bb01d61abc35a86690e323de42a7823f006e483c0d686db102a1b8c37b8075180a0e2c5f140758e0220f48d181a323b201d45fe423f806208fc91190a523e648c291ed23d013948fe37c8fd70db548f6331923b84b23b82179d1bd05e548de04e85d90cc63b8429686f7246e0b2407583150cfe0bb43005237813a14b437b85d90cc63b8412c82551092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28742bf8fee9383233c52e86290a5627028f6c6cd066947ae3328836a3bf194c2b482a09d4b199c1eb8ea4a3bb0b4407580a0a3b3193c7c251cd8706158c15051bd8b8e1c8c35551b99cf2005a72cd38b0c0103b607684550919089611285ca944b0e3c66c41f583ea28926d1cda31cb2362a426c84d0d5546d624286b4a34319fc3564bd997b21ca43564245848a0cd213ac37b04e9465602980a6a3170c9c19a5187862e44be333923aa253199c2f74bf797ee00da426c45f10990016894912f222e001480a514987c214641ee51378942449e37d920c9d8b1c3c76240e78afa11c2025c04b01cd440e02a854ca1ff3d741d98038899b016c26650638216043c1194ccd8aea134a3a5c4a10e95319e666838f18cd03de2e380f70b95415e3708567054133fe67f8d56a09f449c2fc91809fef3fdc82b81bd209d3e265df8f89178a2f443058bca977f418c87f8bc30c262efa87fc60d0c3e2f22831c61b0c4e18b472a4f899f12397430b8e569f1318443118e62868f18a472e4295852a033a03bc28f00ed099e1338269068e487a7a8c36503253cfe3138a9a9e6f3fbc29b8fe89e2f10c40944e0b8a3a172a640cf510425309622a8f78984702140418ffe983f199c2f64c1d8e62174231dc20323710bc6071863a8487090c17882729837391c70584ff1cad30660a88c17864a0d6402c833687770eec10982331f1217c25fcc66505992f6617a82668b0b161478b820496431cc479f48ed8de6418a475d20f17b200da289c8eb11da2c8460b8c190a263094313862d0c6230746118c071f223d3412a825d079a270c9078bd9825a0cda289cc19182e144c5ec8a1b17f13066289836517b22fe61c58bf8982f2c8460f861b0c3a185c6128c0718460da460ac72f1e6d144e87f8c2506ba1bd488c8c230ebe2c842898617183d144e37c8b210a26305c8818c23223230943138631183a301c7a68663077e0f4460a82af0aaa157c2ac8c1b18321cd4640511986ba10da881c6f9064a23ac476862d0c4618bc6128c1d180e0d7412a87070e3e1c646818815242a043c4e145138df22c8487f8c2506ba1c2c38385130e5e301c3178c22a1ff2c8430d862d183e43fc6115101864a107a87fc35b0df20c9447588ed0c4e18c460e8c071e9a3e441e691b702a60d427acc13f0a4213421ddc6d50466084c1dd8fa29da31c3c2b788369d1704dc7c04e6984320e9a527c4ad09d11f6e29391ba8f3f0d6490a475586fa0a8231cc3590ebd11461878737075910b602e8e68883f0d6c40f441d902621742d286930e590b7636f8638855f13d45278818853b01b488a41f98cb22e3a04dc64f0ca62e42004ce5b0cba37aa003c1f9035d001631f82dd08a210cc00482af000e001420e829b24a61f6a004c433055e18fc16e80e508a2002404d87550f3e10b414e819b083d3a1e04682f1019d1db601e876c89b315b426c498383da26a474b86f30afe260a483c389120d375600689b494ab01ac0348e86948f157c2b188828f2315843c84a4383364c7a09cc5750272375250ac52110a9284e33481a293ef07b42bf857d142526e6006857f1369263e1e88ebc924b157c27f8f589187148488041ed918607b452a8e8b1372263c1c58924937307b452a800d1dba26e20f6c1ed2329274e3328737061e1ab20f6ca47001a26e431390ff148627dc76885d91d7a07b450a83bf13a620642b28a4f907e1fdc75a4a47949e291c3118a42948f291c88c910314a944662ec806b230d440e3168a4e948f293c30b8a46a2030f4438950ff8c5a189c5278a4320bb198c81ec3d11a05283626b81f5141a13c452a4f3f8de63cfa3d1c65120b91dd639c87748f1f1cc43d140d581aa1e3a3d9c5610f6505362b5814c8aa7199c2a947138ada1c4a80fc6f5233d219632a88648e83018c3a0500f8e721f22802c04f24153d1e36f8f469fdb14542044f3f8a1e1c12797c05b07b53b360b08329066d3aee07b92c2909b0bbc42646b38a3a1aca74cc20d0ac6169a748cf2f0d55376e6ed8e650cb237aa6edc64f0ca637b26a1c0c901961a1a695c59f1fd933f60ae835297ef3f5c9164a7382b2333c36c8952909f1b2c366811a81cf039c051483b8bb60f3c2f6481da3da17d23c2c5591e791cee37d84e88dc71b5c3648350877b15bc1de41e1893212ea03ac6f90c09015e02b807504b20782358c56105b5154e2ee82530bdd14d633f8260877b29cc264803684934a8401c41e18cc60b4412481e0861712ac1de42b98df640120f0c2d105a60c2c13041338afe14d204ec25d17ed01d604e866300ea13bc0998f4d1dc201740f082550286133c3b186cb0f0a46620f0c13300ea13bc0f082b909f5078633185d9109e2fa401c41df83c6077c09881e085731bdc3318ee104aa3d3402e85d907b6237c2718f0f0c0a13a433e867f04061654139870f05570c9440e413380ea13bc04e86630556050c45484cf0da2213c0998f05001a26e427c89b4856b26c400684ff13710aae03a84ef21e6198c15582b519fa21241c58d2a855701d4277866305560ad642786d30aa50aae8cd807484eb0a5c15c41ab8c3634ca0a6c583029901d633180750e6a43cc427870f0d6200e203ac07521e606ac099c663013a050c3b1827503ce015c09981e284eb134c36a827482670f5c902825517ee061c099427583ce) (ReplayFast.packedGroup 6 0xa5c4734a53928224e45298297134524e60028e791271294e00288f90c4e228249dc2971275292e0478089011a022c04a901d1ffe10540cd8968948b0e041c1837d1282232c4714a3b9d0222242ad8880939728ec2b389ca9477221450ec5651101277628c895c93b3001451d862d1181271e4f1862d116d27061e8874a937f15c428c8ab2935b26b44ea855713a126b62ad8561145523f600288a10c4e186c47c8f9111f9266600289d90c4e22da4b2c5190c79224e4498e829273266431388ae91ab00144cc861f134d233e002895f0c3e25b2465c0051cf239fc459c8b3119618b453248b39a12001229dc4150ca63c7c29d48a586d223b2170c2e10e810a7629586f106d21c2a14ac70f0ad61c9213ac6cd0dae17fa06fc089011a1efa011c38912c9001600280df04ea008c14a86f5017e02cc044808d22320d7418e88b30e0d0a5614a80230dea09d406080bf0166006c0168315064a44641ae8335053a097c13486870b911a1602386b4852b09d4342402386d2008c05e80c1016602fc14a8275114a0a1c88d48a5915e22941c288aa8d0b22bc261c389115509d61b0832084db0a1c147828d21e9037e4b9811f11b6037c73c8a5b1505037e01680bf098609a400288db050e29f408f826d01be33bc52c828d051e006c04689050caa0a5c1bd863906b21e7c0a88f4902861724508855f04e9130e00288db050e29f408f826d011a130c73c8905052e0d6488844c391b626fc54186f90c461e0c534426d818202fc05e802301660a541b2911a823f26b4136811e86670a5c4b9426d9092037e4b9889d11b629f4002828d051e0a1c05f808d005a037c134827304da172426183330e721a1448282970c720d6452291328d0b030405f8e790d0d0cce73f80bf016602340458315120a0a5c87e913321520ccc6ba44c3913a29f405f80bd0166023452c84c3135a08b41068e7f062a241414b90dc8987158c1be8a7d098609d43278655150639e448244c381161b8450884e106b229040cd8ef884eb19a453e827515060a4c3a38fe313d109d673c910d120909b605f802d04e6236c53e8005051e01b453486df0c52188c32889c715063fbc52c826d11aa26b2136c56306fa069e1068f6881bf227488d80890116405485390f9037e0ccc82c4005818202fc046802d01be09b40d38269000a41a453e8a7512e639fc48282970d16130a002c1a704ea09b44df86f5233e294c1b080c1017e1a1401680bf04d20304059848f000a233c538899f14962774180846d1fa900160028ff090cb255c14b8a36800b0234261808f209e022404585f9000a429a261d1450bf2444a13ac1a704da09d483480df016602fc17c826d034e09d449c81a714ea037c53e86630182023439b8e7912e624141bd82971f9e3a4433a922910c909d605f80b3063a0d844df41a784da037c05f80b30b92297450e80df04da172452e82f91f4a02fc059808d0cc63d347c886a3077e09344e0831506c20d641928a7d120a25cc19b8655052e09d408e81a70f561c9440a87f90aaa130c24a84bb142129767d28a5d1cfe02348348a7d11b625cc48282971f960bec4d683591f99297606080bf0d0d291613d83aa943b39fc18c49399cfe0c52136c26d1272270673f80de937f29ac5414939817e02cc190831492233b4c7fb426d81be24e44e080df122224e41368a1d128124be2b18e8e84db037c48889bf125e02fc060868b005a09b2497c38b125d26fe06080bf1dce26fc3318686943b02340458fcf06ea3eaa4dfc5d90de218143b28ee09223291448883891222342c06080bf017a023c044808d011625a450e871f0e421cc439782cf0162256c343896d11c608bc4df905e922324e44a08939071e244250ec0b300362872522c9391383047c4d649398112023400b8667059d047e49c838512e5037e06f8f83023e2702495c973237224aa08fc0b30036047c3978a1d80fa14ac386c3690e19047e68580c1017e02f401180b3003601f414a852b023e2874522836920c9291650e80b3003601f48878a5d1489047e06080bd011e022c08f910f0e0a1c84852411f811e022c365811f229315ac1095065811e1b2c04581f70de24794522c2d914893e0e06f906514a71bd4059801b00fa14ac7ed4a45a29229144ec860b13c529160478a4514a629e47c18a3a948b182c5228a610d7e28ba8a4ca71149629b451986bf13b9419606f8a6911b6184453a8fa58df21f4c1ad832502ca0d42751c25f0c712c861c4899894bb030405f8ea2943b030405e8595164216624e0ca691272236c3118a8323720e2c4d6492b871226b246ac01b0c7239e40a848b38e3e0b3a001c1bd00050d064808a79052e25b206fc34101be022c7d5808d1f9e0dd44b940df81163eac0468fcf011e3fa406f80c1017e02f4378836914b90d064e09149143a235449586110c1e02fc05e802b005a09a44598fc320ca0d8c0b088a506823e92495ca1d017e00b446582691f86098c1ae892a91ab47cc308860b11a947ce532861711954526534861111b53fbe017801b090210248a484049e6f12a40fb4a1d81163eac0468fcf011e3fa406f80c1017e02f450e8a5d8e0e1c84398872f0d0e02c41178ff11e6e18fc51b4a1d818202fc01686f50d1609b61368ff10bf23f0a4e0c0c1017a29d44e083690e1647943798a4b0b2e)) (q (ReplayFast.packedGroup 6 0x13fc417cc63071e33223b1cfd712a518de07e874085c30214170454789fe2ed2297cb7309fe2de2261ce2d0c4e2e9204cc3810ac60262232c381125d0a06232828705023ee2232d0f7051a3f021aac5bf06a911062208f9b050a3e62220c287051e4042208c2010a8a49221c3c281050e3ef21a0c38904db0e2c62641738abe158c547414d82e609b40a6817304da3eda18dc38b188505ce145828d05023efa0a6c2851f6904061c48b4a815b0e24628409380a201f2016c3e92305008e2b385691b89001618d810112c60e1c056802d06820aa4080894106fe02cc05f8315000a198c049852f1e9a39b4455863102e6251c53f879b07a205340114101816602fc1a0838705520c5400280ad005a0c6c33180930a5e0dec1c489a3133e22bc32a8f4d0c620efc0b98979082204043cd83d1093228c40a6c35b02990e1e0168a5d005a0e1c73f88e2870f00b41c384650ca639fc2894387805a0d04220838708cb39fc47f444186f239fc4734387812602b4002863102e61b7414c880506820c6c01683870336110424c838912fa21f420a8ad11912264a1c3c38708830e24208c99f12f241744c043879b820e244be4341815a024c00286dd1cf2005c52d8849027e23541a088ff10e2238c4788513033612643298f7a868302b473c802d002e212452d813f1396235418d8093000a1b741c386550682258c43b8f4d12960efc20a8af0870f02b473c802d002e212452d813f1396235408e831b0126001436e8a0514da12647a6889305460efc7714341852e02b473c801710920d7c049808f011a022c89d90ab082a066c440431b800a186c056831b1cf20d0445088d1012622dc20a86530bae05cc36e893b11550d06450837b11550c6e002861b005a22bc18d837f14b90c6e002861b11a2024c45b84150ca605cc36e8f2685d70834232414d89de030405e859514e627b2080cacf128100b60a680050202189c01688ae856715cc111912a82e714bc1598e751475053608080050c4e130a080c95f164200b600d802d119502b600288b3012639fc0808891112e04dc42480ad117d040604980051cfe34740a6855b0dba05cc14c8309020218b405f80b311560c64002862d05d60a5c45042eb81261054047808d235e1a5489a4173800a18b473f88d5026e02b44578379121505364e380048203001453c862d11a1024e04984e113b2024c27088c10126138400286270c62186c51789b720ba28ca049c089011a024c0808e7f0cca24e41688999049a0acc4fc814d148a0de44ab88770ade05ca159c555139605ce09b8762829b001436e828908a60e244a789690d06257a080c0b3017e0404002889302e6235418a814c853f066415d41738dba04dc4248ad1105e248c4d688f519d20a7c4c6414d8202224c0028173029a0bac159838910ed0bae1c488e2829b022c4c6898112fa05344ce89868567024c0b989cb1126001436e808f01160a8414982a310ba06641b68371056615ac11782130af21b6418d809505d611c41c486690a8e110435742eb8112023480b839f05d50c6e1c4894a85d70af483381c88567274404a82b285bb0d6c42d42b392ae272c00286dd05260664044808d10ca0e1415e8923049a0aca0b9c101017a02cc044808d045a05cc3908d5513a223d444488651456263404a820d201505ce44980931396001436e8289108205cc4448887110a1c3c8ce886f10e505ce18d824d01260404044808d11fa05cc4c98a4d12b60a5c1c2892905670d6c1754173812604044e58893000a0c6c12688fd011202340b9820d12fa294c04a9017051622ba0b9c17308c61e8435a86af0e4619a41598a3710ca0b74517431b8126272c0808893000a1b741508813063623fc478851311ce21c447b84ff1bba08342d588f908c61e8218dc0931396040444980050dba0a4c0cc8341070e0c6c0b984630f421ad439182b313ea27445178ddd146d0ace36e808f011608bc537857913da0aca0b9c6dd0542204c047808b0b5205cc2bc89ed1e6e33a21c3c0931126272c00286dd051221044448887233a21cc002888711190d064ea8a4d12b6222c04a8c0a863708344be8a531e41040604983650e6e0ea4190884911aa272c31c824d14b60474449800505f20c6c1a0810111e2440450b88f2868321244a79101142e254218dc849140a440450b8a208203001436e910c8127001405f80b3119e39fc45d831b0682070c45f862d11a222ac45788a1011e022403f808d01160bfc31b8297226a42a483e9017082207bc0808093070e0e143a048bf934e25b41c28932868302cc05f8e7f06360224046835b109222fc4f188970682240404a9018917f0d6c002808d0c5a22bc4688a5d05fe22ac14b91329177233c73f8c21000a0c8452d8849023a440445f88d5142e282c31688ba942f1b7424b84f51042159c50e48d5948a21dc1bd8870917f0014511862d117d233e00d802d119e232e19088cb1d45233e467838911a92676373899c93f319743298a60905f0224045882e93db27b427a84ff142d27b64f684f913f1221e2708885011613d427f8887029a222a532c49709ea12e2485c90b0009297673f88a0912324041a08a4b13c5223627088850e1e21be4378325000a189c30d888d1122198c73f88151a0612541df88931461296e3cf832094a725045298e7f1346) (ReplayFast.packedGroup 6 0x1c9c17a8275066e060c876421597a22cb417f8b6e841f10c400283ff245208ec0338207041e28ec2f583d11386046403d81ff031e16d4139872713a20d9417a8e6f0d5e454c610886f073e461434a8cff1af235146688d4f06f62672107c7d3040e10c41ff92290476019c98e82730e4e388406482d505ea063c73786af22a646141cf81eb01c20aa434a83070f6e0a9c10782150372492442a83651aae353c27891828ea30e7c29d8695230914ee6b5913d1af1139e31382f2886308ec170c171242a0cdc139872705ea09d216fc1f305c107fe1ad818e82db24b40b288e2824315ac39884a902421bcc2c1816d09cd07f62e881fd0b8d07ee26291d483e3156c2eb866b0a7507062b08a92837f37dc7288e3109e23852094c1f303e207ac83640ff8fae2bb42b18dd881fb223403e40d58ad2159456b40d38256076a04bcf190ace15945774071a3221a548ac4043819202dc0fd875d22b500f60ed875b03fd001e83082a907ca010c7ee803d000e04a409381b901fa03fc84487812181001e15483e500863f7401e843100261d643a8807121ce035481580d3012e06e40df80072181035615483e500863f74164914d051e0b7a038c0130ea210c43ac82a907ca010c7ee803d01b60354038902b05920a3c8a64043908e29bc81590e701aa07040218f170eb1043e36d8337021e208a07cc0f9092129d6391871f2249119e04280812035096e333825b0aa6270a0d0c1a108ce10442674a738402116c9128033252106ce2be81b294e311642484a6f81de0112535cadd0c362a2a12dc25b0bd905b60b685ca84b71fec12d85f48ec702fc3b1473d8e7a0e245354a6d9f6605c483c4a6b871e2aba3ebc5610ad22c2227ed05710261b841e0846909fa1f5c2d581c119a9298653090e10d2a43c2530c69b0d26438a52ec6cd09d1294e1fd8ede840b08141094a4d9a5a0e2466c413d825e04f401b4a458dee24ea06ec6ed1e6901de06e80768b0b15ac2c244c9806213221e9c52107a51ace39c86b2844b1ce4112494f8e6e253a499c3631265240637b8900858b0b149044a3b809e054251bc30f17f128ce285913693e311744f84a2f80d63a1a515c35f1cd1076633281d89447020461141ff83fe48e2510c067200928763708ee88093117c0244a178cba3772505c65b1ac1132600e84c88367157c0d94a058e1e39ca401c561100527e62ac8c6a86570cac7af49f58c4a3c1a0ebc0e903ad278e02c920a93b3018c0f992e48e071b2c381498188fa198c33e8f2892f33b048b248cb8e6625e2284c13f119509e64c083768133083404c41678a12059c13c47618cca1d824eac7370626198c8da49d18de23b9c3c18ee113970bd43b243d3827a0f4c268487d8bb21e0c2ff82f510f9271e37088208a7b15740cd853c8cf70efc68142258ae6089217bc2f70cf526de1c182888d6715c435949ad88be3a424d3c565055d234639b88d0831b1744914818c9347267c336866f05fe35ba4cfcc3724c126664cc8e630cea39924ccc66d0cde39824c9c35b11d604ec90a498d870602542b491ab057d261e33091cc909b213435a4981810a4ac2272c4e50b9525f61ae875e92f30d9c4b6c3350d9a1c22405c4151016190a454c04b0315059e25088a902ce13a24b4c3251e85065609b81948c8b19d4322489391261802351c4f907e91a8635186a10e49258e4b18aa106f22a7a4b1c37f06f62af2453c38306fa2fd23ebc6e10fad08160d781b5040208121e2c3c51716229c1e283c116f50f161e288a692bf03a405249578cda1e8a4a9c10f1dfd254619282ab21b1253e3328ec492971fec60f494784b247e24a0d20f1eba1b6a49dc51509d124e66248c5e8c0f374c3308c2e8b6316c430389390c4a186472a49398c0e39742f1860722c50e1e1c38fc9051a43ea499c52b0dea1c2a3e3c7370cca1f1a497d20f067524a669185f0924717647e2490b982e18e219cc32506b604ec19c48fd82b2144447c826f11fe23f425584e891ff0d6c3af48fd86b623fc47e49018bbe17fa47fc059009e064247ec037025a1f4a47cc3251bad23de192863906b20ea41d5827b069d23d61c08379158123ce2b38ad891e31c7c1d448e79c3238d2471c6f906a1235636586d906a1234618783a8919f1994246488b80d6222a465c50b115123061948131157122fe1c1866115e122ee1c18661012a15a478e48b78c9e3e1a459c3d109a21b5475e48af8cce17ca455c6251a1d11ee23d838b071e1b348068cc89143189c5d0447b8df21bc4364847b1156329c45083d11d7a32a43168b3c91571be4455447b8df21bdc64b86c9191e13d440c883f0fee11ec64148ab8c4e2cf2450cc7300ae18ac654447b892e13d436e856508f60efc1e38ca70bda19343338ee917ba0dec626414584ae051419d48978dc245a2449c6d70d920d3a448c72103c5212e2a680211e2916d6176931d0f3e0c522d8c5b1109616d46de488d817209ca445c23b1045222614b8b4a910f0cbc41147298c721ca2442c6f904de1802039c0db00e5220639186b489670e2466f411580d60d2436d83b7022a46642594823876e208a43ec45f0d0d21de05c80bb0d1121ce072869b08f121c64388c65071e332a438c38b0712313a056cc67071602b2437cc6917aa0e3c5f2486585e6216e42d838906820e2c8e1485b9986))) (q (q (ReplayFast.packedGroup 6 0x9f44e2895905c20c1c2a580e502da454487580e1205e44fc00190c682db452c4cc83a705aa1a540f4821109ea43a2072c2591f1102ae089823b0156037c393817d00da051c371813712b209f4027824281bf044c17080ab0476013c0338137031205440f9866501be02f4064876501ca100c352853502d9037e027818902a207cc3328113015604dc03d82e101be100c23e8a2f271605b62a582ce81bf044c027818902a205f40f98331017e037c0b6876483e701b40a382a9022605f41708177060e4c741d381f28313044c055817d05c205dc6818f4d04b21c7c3f083af03123d3418381f285c305fc08942d59346267c67882fb1aad0ae627a8e2a82e31bec2748edf0da21b640b8411382260b52153c2fb060230fa107c6df0dc2383a0dfc6650f3506260368147055105268cc84d28227044c11d80ab030601b40a3804f00ce06241ad836506d24c74139922b017e03340a4819f037e083c7a684810b2e0bcc15388710c4e10c2153cc4910ca0d042bf8c08841f044c1ad836906ca07ce0f982f3041e18b4218420f87120e2c3168b2e83e700fc1c4838b18a906fe05581130312100a0b8c2b917ed044e11d82a680db08ec027806700da05940b881f3066e044c1928273038623ac06482f512020582036c23b041e01b413e8727138a24cc170817702fa42341d381bf03d241fa0dfc1bf20e50b8603682d58fa61c9a108ce111de238520f4c6951ae207a46bc406d85aa01b40c1817704ea0cda036c067009e08ec05582a904e602fc0a4819f263a0b54108820f039e01b40be830720ee4234178908080db08ec05582a900ce084498e81cf009e09cc05f8149033e0b54107806d031e0da4170908105e2426c8479049096e0e7c6a78d510c5a2d82178c39f0d2a0bcc6ab8d4f09ea424a170c18f14da41c4822907b20ea1a5425b82df9926353c1c28cf685ab0bd42fe81ff0ec9084611d817f03120a9a107c23b041e10040bf818904220a9e19b87d31f3e09d2108c23b04fa2714357420f815608ec0278067041e084476f8ebd02a20a9c8808726854f052478786a501bd084611d82a705524c7413982f504210aa637c81fe842302ac1538f4d041e013c0a8823b08fa120403380df01ca09cc064859704210a9e055823b009e09f4393895906b6212437182438a963af43df81508423425c3959094841f02ac2014209827a13420ffc32526d107ce39381d782ca1f4a0dfc39f20fd0636387818c833f46647ac418d8db604e62588138829329142558ef4827312bc01b40d989fe2e72055c00507fe48a41f2804f0476019c17080ab04fa1c9c4ac8269138a1abc19f8933019a0b547c490ff1ef217a41e683d11386478c7eb80fb0272060c0bb83510f6e213c22481d702921a4c34d8f092272420c06c82de8293112407d8149033e422c0f9818d0e820364811414981f61abc0df859b03fe05240f990848293052484241ff88921df4181887308f2036481041398476019c00280ab0e4e24cc91489c504fa1abc7c489c305c204b409c41e98c362db209cc3ff03fd04ae27a84ff174102ae055811b8df20b843e9833126d1039637c823b0bfe177c4c940ab800a013c11d806704e60bd4055842d08963b6407240ab825608ec13982f505c202aa072c23b04e60bd413a812b0272090c027815105c20ffc0338e211cde4c7407281e905c204b4107811a83d34c7411d804f039e090c0a8922904e60bd435780cd019201ec00283ff00ce00dc1e58209026e1c5c0d78e770eb608142cb81e884134c7411d81cf245209cc17a86af019a03241ff820f0eb6165c0fb81e983d229843a8915283d314ec0df8c09231a434c29b88e681cb013c0e782a924521abc1ff80671c4239bc16a80cd019217dc00280ab006e0f2c07241cf86ca0e9a09cc18324b1039622483e50eba0bdc0df859b0eb606bc0dc80e521be038c23c87ef054e0bc40f4908081cb112407288730fe21d1418284e710e102ae13a80c900ce38841ff812d023602ac09c8855249104ae17083ff0476019c710827305ea0b5406680c9263a090c2fb800507ca013c2f489c31ef217fc3eb84490256462434982f7030605dc42781d7033e453c0c6908a833f02140439146831b07cc03180e50bce40b4219916c82573de422485e90bfe3b9c1e885eb079a178c91486af21fe0ffc73785f7077e0f940c682090256067c2cd81cf22ae1a6c10841cf8b36152c34981cf042321cc3f684390c6613d4649838f19ed073e2cd81cf042241c20e7c1832295067e357875d037d04ae09584c9109e16648dd81bf14c2073c110819e84131abc7378209099216648dd81bf08221a6c349859d22bd104623d8e2284131abc3ae81bf174e38c464c838b0b6a08a439c877f0eb610442e8418d9ef2112477383d1079a178c91486af07fe39bc2fb83e5040e1d742d181bf0efe1d6c2cc810b099215140c687390eb2223407184790fda1fac21c863309ea282457b8a07041210ba224c44d08924602108c06321be119c108488d9aae0e2c64c42f7a1de4624849844d01c6018c0f4915522fe450c447863f05ed1f5e170812d0f6f083c427475d8d361a4c8ab42e184760594170475b8efe45242cc4759877e17a41e88f0f08620bcc2dac62d1aae35144d38d4e886337c45984307a3a224cc393420f841e48a411d87d304e6) (ReplayFast.packedGroup 6 0x14540f68a47117222f443684970dce00640138319014309643338916804f09f401482f9000e0c3c331889f116a245c1c18661012a093415f87a70f55006613e8365063a001c43686dd0052006401388c90c3e234c187889f04be0e0c32f8abf023a2082032c007116100a60038def04fa0d94003802911ae01940f68463063a017c0b988b909fe01a428a88bd0dce124c2bf85a480d301a403384070322064c1df811d040e06c2032c411001900a6033800d0052149c204402980ce0034204827d06ca003428a8007117a003403283bf09de07b4003827d063a14840b988b9068e1fdc4098029116a01ac469857f0f2101ae39b87a0805300a400c83e080cb00340338404804b1b6452e400d9bde001e0128f05001a001c012827d045226c42098304801b001c012827d00d2019c0f6800d09ae283429686a3136220fc2af84970fee12e408e8365032100360128dd5000e009413e800d00d607b415a827d06ca467441f87f70dd226c42af800d10d201a403284b9092a126c05085791b8e24940d1844d01c60e541cb882921090286006806909da1bdc30d89bc80cb26c408e8125040e24942bc8065066d001e012827d001a001c035ca551225001e13e838f000d009613e8a55018609f41b280a10a2a0c1c0128721082207b40638597075605ec19b86cd0dae01ac2bf81f480d701ac30d8605143107d613e836500d6019c89082871fc1028613e836500be104421981f5073e0284183c935071e25ba050c41104fa0d9402f843303ea0e7c034873f03da13fc13e8365063a220c05a806b00323a8436686f725d6246405089c920260254183443384fa0d940358067223e0a1c7ef40258826017c012442f82861f7436c8ccc883f050c3ee86d9099d061e39b8914804b09f41b28025050e01ac88d4025804a09f4033836508663eba012c42f082210d420f80c70186019c012817b030e0cdc0d786d90b2e08cc4fb8fe0886b10442178ef303eb28340fa4433840e09f4034806708660d940c54433840e3b5c13e806900ce3d42217c069085e1cfa218c5631b8d01960348064873f09f4035806906be1c0c1cf442f8822031c06185950952107c0128ec9040910b61be853c883f09f41b2831c88231044209c36504f9104629383c2863b09f4034806704420c72200c529078709f403480670452064a1a3ca0d1d6909f61a3835b04f90e7e03485150e75017e290813f00bd0d1e74a827d84fa0e2c483431d826e062a183c9ff11de183412c89fa860b049408e800d00d2019c0c9813709de144443f89b50ace0fd43a48a6485e3159c157427d85e209f406280b500d6019c456831d22290bc64568305133601ac178827d00ce44548d9912f0c4e2652182c5f7231e0bc2181c5710ef50bde2b885c685e325d44d4872f04fa24744c1870685c304fc463427d86b624341c7893c84eb15c44ee421786f60df4555421184ea085c8ff83290db2084409f8abf06ca09f4269805d006e079c3b5427d84ea067c29084ef027e47fc00386cd12c21b5c1b292150e4615542ba84c70bda095c619827d14fe0b5616a82e11cae18a46db42e18c3a18446d842d597062f143078bca84fb0dec1be8aab150a186c5534275827e0d9455f91ff0d9a25840cf852104b2234407242578dae1b3436986d90c0a414c13a4217827e296a0cfc13f06ca485402f8321033d017e033805e833f04fc55f91ff0db2134402e836506521b344b08211033e00dc1e7821701c9090e02e876a842f0174468825e800f0d9480791ff0db204fc00384d30e461b5c2f691ff0db2001c7ac86cd12c2085c0a486250c622d52003c365027e485420991ff0d9a258455f83290da61b64108805d0486096413e83cb000e085e68d8b5b0c523392003c365027e2afc108921523fe1b6436986cd0652104c02e824304fa0f2c12c800702932d2c3138cde800f05241b2813f157e084490a91ff0db21b4c366832908260174121827d0796096425a850304ae1ba43808845081e18946768469042e001c10389cd0911095e3128c4e848704fc55f805d02920d9490a841323fe1b3419486d30db2084412b824304fb00dc006827c848704fc55f805d077e47fc366896107960f3c676824317de337c68d8469158a1b744f5427d806e288403489430a42064212bc13f157e084402e935c848704fc1b292150aea48042a7822103c61f9445441498422052409f8abf06ca47fc36c832903da4854209805d006e0f3c687819f19ba1b344b086251a2905261b291ff0db204fc0f6921508261b344b08d15033e33740a48e8d115505261b281ed027e2afc8ff86d9242a104c0cf8cdd048605241948723006e4d7441d8d0e8487097412b805d00aa33ac6878bed199a0f0c5618095204d067e1e988eb0796067a108c32723fd07ce1e8851f0e0a1c7c39087e283d315d426a41898d921b2c28f8838828f1aac35681471e4905b608684c513c5051e05c80cd09163cc2094c5dd047617ba08dc04d00f90456070875e82271a4c34d915c81fb0ce403e40e581ca45042e08daf0c622f0a072c0e51b7a0d1c5e840e58b7217043118b8281c308ec027800301fa01f405c811b10f1037e1a48159031a0452055d03722fa10d48bb406d81063dd2001c0ab0476037c0368147022605dc393817d025a09a40648137035e04a4198841f027e)) (q (ReplayFast.packedGroup 6 0x17fa181c735060512ae0f684488093019c25580488007000c20244ab86b60c9437c800503fe0d3c0ab827109561304070816505b913061ad80d702a60c9400284050812222c0b482dc895711f424280ce88e3157c2bf86dd05321ff424b84da822b04541a486271be638021a4cb9509f22e5a0b7c1a908e1045670e84f509fe2282024c325009204fc98a4049809204541ad86ff0a5a12ac8b34115809204541a4816f0af219a4033867d0ae21cd40d184ef03d206842fe8599085207f401c869f237d0d2608a8579009212ac509816f8df2180c0b785fe822b0c9437c811506b6086e19b816906a105be13780050bbe135208ac067064a1be400280f702de19f433f80cf06b6055c10d8353022a064a0b7c0670c0609c41ad816f069112de5448627158912ae29883dd0c4e365c27a8d8a87bb2dd427a8b7286931cd400280f7237a11fc067821b031e046c0c9416f800a05bc0ab848708fe033a024ca330091057e3128b5480eb0e044b14049809201d42bc8a1302bd01d61a486ff000a01d413784c10956135203ac6ff00ea13020afc901000a23e413784d4828f1cd439185bb0d55012600284ef069214bc0a384a1064a0f740af80490ada215450284cd026a112a1eec4a10df2138a0a3c3490a5e13bc0338901000a0c940a383dd026a112c442803687bb12841ee84d0828f12840a284cd0e461c840a343498df2001425b415f8bf639bc0af8349140a4b02266c4cd099d14be37f85311b46189c29740f78e6a1824243888101ed14c631886250a022e62216c7230e421ab203ac6d500e90bc629884d282df1cd43558723237a05bc75f407b8cfa180a033d1010dfe3e2403d861f05e2189c37f80e5174e10b439c86270c3e00141af85270452206c368858715362d645c88bb106fa19742b4849d00ce2e7427a8f4080cf2d6440d8a9b06fa1b7403386b2885b1bfc03d861f0a76189c5d380e505e21b740028849153610b45ce8751027e2ec45ac85810a8910b624b861f0c4e212454d856709ea0e047a08b90836b042c0da42f18dfe0394216807b0c4e187c36e8bbb174e0bc45ce8521027e2d6442a85450af62ec22a2c52110aa2e445d8865d0a890bc6178807a8bcb0e245ac42f189f21b9c2b186270c3e1b7438082f1107e17943aa8b58885b01ec313861f10922a6a03dc6ff1f121bfc34d807b085907d60ae817080f703940ac8005148a1b5477e80750b16162413880cf03ea01ec7f647038cc22632216c42d0d360d7c807442d885a1c0a3a2c11d0fa510b65df862d17461d1431688490d361bfc36e80e50d261ce4002835f0452149c5c586590da2161c5d6849d0b0210b45aa45878ad617442e5858703e91b4613886d1074d1d6637c834e8ea31c3c29384a3118e1c4c1958749879604f2368c6f905de224a351c26f00e91a6e424869a883b15fc36e841c8d1f04e4241441d883a1a3c150469b8d361a0434986a31a320df42b186d10f3e047453f880d09de067c70646a38d26158c31686a316aa0df416d910117451a660a981908d1f1a643478f708e8b18b439dcb6707122d52381cd190da30e246b542b5864a1f4c1ad82b506691a8e316864f17811a6e724862d17691a4e586862d152918ce706862d17310496255849a818f031c3198ad681ab049406a465f95ba0e0c60645e788da27aa282c1490bcd13962bc84a10ae2336c28284e48c7b1c3c2b5879c8c67031c2b18d888bfb128c64041498bfa0e3c0a445fd98ea189c59945e798fa0e3c67245e38e72280206ac0d51af517061b288168b73093408e8abe816b02d456b85670aba361a18dc31b18b20c6c1c78cbe8b6b0e145ae45a386b6153a2cec61b1b59153e09f92148a8b127421645378a6e15a42b18d7c8a6f2b6c2b08ad48a6b094401b432f81724722116c51d045907a62ba8143083e07a431e805d1ce1090e6d284f91b3108ae197824281bf08ac06740a581d60292003c00701bd05b6003816c82e3001c0b8418d800e063209cc0070271082600382088423001c1084531800e278a087c007021d04f6003813c84b7001c12d44e7800e1d8a26ac0071325131e003884c898b001c4a344b7800e23f225ac007125d12c6003894a895f001c4a9444b800e112a24dc00721b5124e00389408907001c4a84479800e49da23ac0071045113e00388868893001c91f4439800e1fea21ac0071d7510ce00388ea877b001c1de4413800e4872158c0070561077e00381de813b001c04e4411800e25a2200c007241d0f8600391f88787001c7eb439f800e44221cbc007089d0e5600389c2868f001c3f3431d800e1e92183c00718a50c1600391f0857f001c8eb42b5800e14c213ec007236d033e00380ce83eb001c2414037800e00da0f6c007233106c637384f50f4d05ce1bd8f84824b159c2b28ad4818f159c2af8ada818b14a41118c1c81871ba47c240b58ab223ca034d21320aa3fea033c5790a790196126829708e9017e313860d16f900a61148d32804f001c0a0921a80331cd4791400784fa001c1b3800708020064295827d23fa001c74b89b903d9006600391d304f9003624b89c6800f001c46b827d06ca00340cf83c303da019c00388b909fe00640328e9d0749006613e819f06ca0c741e181ed148e019c204846300d10036014800704fa031405a84ef06ca0c74006841100be) (q (ReplayFast.packedGroup 6 0x1c1eb8005021e001c47f91010dca21241ad804904b212fc01a83d702ea0d342f687d30c9a1c7c0b1816907560c5c03a90e908e216ee3098b688a17142c5e6447197762e742388ba68a17184c5e341758dae1b240ba8406897f001c47f803507ae0124002810f000e12fc01a840507ad0bb613482ed059912fe0038035097e23fa269c4d30c5a186c708855f1c9912fe11d84be89a7134c3098bb70abe2e6a269cbbb0abe2e7225fc269071b02e41c643d787ae1bfc2e18b810c3636d21ebc6310c5618645e4434986f62c72155cdf70c5a04ae0958348800f012400382ab079a0d3e00286b311fd0aae02482ab0bb217c437c82ce85570d3c20280068007000c2f84007809244bc02480350dfe0014003871b0e3e23fc2f584bf07ae033405d8319008a095412e86b305561f4c0f684fb0a5a34ac1ad86f9055223dc0b190e9098b2d743168d3487af1be41eb44bf8092001c47f871b0c110f5e2e4878304e21a1a003c0491dc217642f686ff22022124003434f80920bc401a848f0fd21722178c4590b910ad642891f7091d043e1e686b281ab1fa453840358092001401a80d504b600cc15a40d58092198c01a82f1021e00643cd873509023cc406a84bf06290bc60248663069e00d211fc50d081103560248663006a242c3cf863904aa04b419c4035821e01243318005006a15c441d823f01aa154c09e84c481ab043c39a80490cc6035435586691e621ad40028035107615c43ae91f50b9a17442bc84ef034508fe00e83d705e21d2206ac10f0dfe012402b84630cc600d441d8571000a035411f83bf0bda1b542ee813d09a508fe36e82dd14d6124c4f5823f163d124e5b8861b1afd11066d9865518190bc641d80050bda1b5436786c905e1035623f86631076001437c8f4d1f22176402e860504de07b4249402381aa186401141e58542477c32a8512806b00d40248259006a012433180a78bea17bc40e86d700b62ae201ac04903ca176c75e83bf006a00843318be90dfe015c053810f0e6a142c21880330d36237c36e86970f421ab4231847f24520b7434580c913c206bc03a91490b76186c2208c0d1afe025456e4697809207942ed8ebd077e00d43318be9021e1cd437f80570a1610c434d88df0dba0d6c1a689e1155a3a44231878100ea0b748a485bb0c3630346bf89eb15b90b7636e86310c322c9c54b89eb1719079602481e50d2e3cbc2f482dc8d2f0124087850b03ca1a5c00286d11e751a6e06a86310c32008c54b46978cc61cd42ee84310d921b5c1ab450b800a3d347c8805d0a1600cc1da83b30072120a285c5d903c9054e52986ae821f01240a9810e8673001428541538cc600141ad833904ba09540a98ebd079a10ca19cc35b0bde0ce40a9450b872a10e42f6450387a23dba218c269138a3d92104c3d10a4208220a9c0050dc6054c21c434f9a060f347c880050d650b3e0708782813f206453f883f013e309a0d4c819034620fc04f81a884872a9c3308aea83cb198c75e86970bdd043e0f286ff0092015c1a7810f0a0644dc12186e50e02211420782cf086206aa167ca33059d140e37284ef0a161c0416788450356103c218c4310c3636946cc869b15b910c65458b750d362de2121c4310a06186c121450396ea13e45bc44318a060d0a167c6e50c6218641a1875b174a2a5c2bf8430821f0d6c08741579e360b3a087c049000a1d940a9810f0872097419c410fa42a012433185ef0dfe07941a787630eca09641928ebd1b7e055c0ac919b000a05940b181b7021e0d2c3b7911521d247823b7d19b155a165c3a1876e8ed72c7c54588bb16e106ae0d58b5c8ecb1bfc02481e5069e198c3b180570dc63af42f78dbf069a09a4070832f03251d8e2968325103d1d7631c879f026a09f23adc6310c320d0c2348b8c869f0794024875b069d082641d80050bda1b542ee82088eb70d7c39b92f30f3d0d3e1af863904aa0d3c1a64751842214b22ddcb7116fa2dfc2dd8b768e9300142fa85ef07ae10e2084c10906751cee13e85db08211b460a9827c80d748a40e5806a8d67095426a469b8afe3a621a7c9c5125a0d3a255c5dd0279099e1768266868718c430c8bb683cb1bfc02480570cc63d347c89101000f01742ec86f9000a001c41d8605078609bc255803703da04f443581e4800f01742ec86f9000a36fc1ed88df0a5a13ec3c180e1036e20548e7800706860642304c5d9000a10422fec37f07022a922fdc56515d5177e1e08661146116ee32984151e4d019e29088550e921c4a024c04900ce16762ce860d0c4e2d5c1c48b688b3b1cec30d8d690712345a297c4ff0a5e306a2b6c60d0c4e427c2a2c4ff173514c66b4861b16cd01d64b1807506fa0e0c5f2425f806a008412f452f8c362e6221ac22922550b6e21a8531073e2c1c16d44358c1a189c84f84350d622e321cfc39f1769019e29780668a632e8c30d8e248a5f0d7c39b88d10a5d136626c845b040914be1ac86390f3e130e1d58c1902c60d3221ac6ff0c1a130a1cfc61b1c8d017e4fa805f13ea16745bd434f8e6e23c43564049869e019c024835f000a14bc22c86a50cfe28ac21a839e8a5f019c02489d304271be4109415f82be2d2a1a7c6f90092019c3e38213864a0d6431c8c19069d0816251856d02170814085821289c7157c2b28b88899b02dc82644c18cfa) (ReplayFast.packedGroup 6 0xb7450b88bb052e313a16ec24d0b9909d60038f55190906ae003869681a3215424082750606259466d80d10d961b5426041658b86159c2dd41498dee1e0a063c00717be189c58c406b800a12841e98a4504ae055424d405b800e42846484029800e32b43138b42804701ac1eb806b0dfe15d403580230052016c30d816503560e145a5405b8052186c011869b00d6016c0a486dd05b900a6011806b018e016c280814902ca00a40d5838519c100a636e805b14d6124c60687350cc60e6c0148365075e245c17c824d1319031e011806b00b6052436e81650d36031c30d82dd0b6a2d2a16ecb1f0cc60d9448b824d11121daa063c06b004645d40b286e90d36124c535853700b6001c36e8c0d0cbe031c5be89870f9618ac277819f0356083498b40c7818e31dc220865f1b4a363437484ff1f09008e035805b00461bfc2ba405b800a017c12c855322523cec36b85db1572016c096803680471864318806b00462a5c2b48b8c8047008c30c863100d6001c16e8211164e2e345a08b690cc20b8a011c61900d60d0c01185fb15e90d0e1e0834289fb19843298c3487831864318806b0dba36145938a97171a0b7436883c10cc222fc3c28a31081a2ebc24b877317490d0e30c863100d636141a18b27152e2e34368866109f91b465938383152d1ace01984328d3701ac5bf861b1b651a663348e4085bb0fcc1f682dc8c571b7438081e5107d15d602b805e82af055c16644a78abe3e120b2c0071666186c63b406b82ca01ac003831a883f09540f641e78aea050c0f3841f099e129c13e4533840a2152280c501180e194c60745018caa19846c044c5898a2bb42ad8b02898b15a42ae8dd08247048c29941739daa45920b2c06b0c62001c3b8406b84220524897806b02ca05cc6c8862d16e505ce0b2863100d618ac5ce416580d614040b28007098a05cc1c58c7a82e718b400384c507162cca0b2c501000e05cc31681650b822ccc3748b7f163e2de45a584ff0abe0dec8ec41658a0205cc31685cd0dba093403581650ed51736003847682e7001c035850118f61ba460885cd0d32170460885cd1dda36a42af817319c51a660038c7b0dd22b7c23a83831f0a278477646258c4a0de41bf8bf28c4b300c1bd8cd08a0318ac318806b16562d641bd85010aca2e42280c06b000e18ac3188149168a1ba431285011f091a5e12b83348c4b19348cb8ee08c13088c53a91fb0f1917362e68db90caa30422e6c64f0cb6303a23ac5670aca2bb2035c00700d61dc4318831a875b3e4412a8f4d000a176437b8257098243fc36d84ad08e90d561c18381163906c6356931d0c0501ae003806b06aa06c4637838f19ad0d568978148855f0d9421941b1800e05243318f910e6e0954304806b1e9a0efc37f80570b9a1e0c36387250aaa06c41578a24836331e45eb8655036101ae0358631000e2cdc1c78b4c80d714042e6873702923e447a686ff0cc6001c03582550c12278439b852d036e1c9439b8603074a19f435283550759182698e91a104e517360a485d90dee13047c88f4d00ba001c12b90ff0d89144e1be837b150906c636e8c6f17ae31c45588567036226da285c565171511de12b92ea82bf1cdc23b83a88293001c0a486310c4a057c1c78b3e88ef0eac10c8304830305ec0c083aa85db2564176441d8c12186c708405580aa01640f1435386fe0de458d862d17e5044608885130ca6300204dc3530c5a186c6b840498092186c309809b179901260248e5f0ca637921eec56308390d7e2b0885901b902d6333879c8093193c32c8de2806b00d470385611b9100d62af8fba800f168c01a80b507ae001c02488ff06b62124293825922020f74326835f0a1618b430d8e1108ee38ac4ce8de48a170b642e8850b22e50f7605a804911fe097412a803507ae001419c803309a905960b2862b0c5a2c7c4448b7e82cb05943188db919c60a5c6084165a4f62caa05ac0490df20c94003803506b602d438f8723066e17243c1887d05ea1a1c17885cd02f6171a05ac04911fe097412a835b0df2001c05a852706720b3c0968698816b01242ec85ed077e1be447f8255064a001412e818d109244bc88081650c5618b405a8b73163e2a2c5bb83dd0cb60e0c79e4165809200d488085d90bda0efc37c88ff04aa0c94002825d031a21240b28631016a36441578d9c82cb01242ec85ed077e1be447f8255064a001412e818d109244bc01a8b2b15362ec45c08b9d0ace0e0c24c8165232e28c2285c50b0cda33c2304cb9b0c262e722e8c5d10c262e6c27a8ba48ba32e7427a8ba686bf1c7c1af87c88b0b14343b9858504ed12fe7cb84bf07f63b84391871f10fa17322e1cb850ad22a3a2ddc565151915165af8b61133a2d8a25fcee10e461c7c43e85ca82cb18ac2808b9c800f0d6c90a88ff000e03840b2834c821f199c8ed4007806a001c1eb8049021e13bc25c83d1080d12e625c80d90c2615145db40d981b22eea25cc62d0c36393427f8e10821f00d400383d700920014087847187a205d412a825d03da3d621a9c5bb16d905d600285f11252176c255410f800e00d426984bf11fe043c316861b1c9a38441ad86e50c3618b4024825907ae44540ba83171c561e7c24b857f023a12e43fa87fd1d5e0d320bac25d04aa0c9400286fb06a6057439d871b0671043e02488ff006a))))) (q (q (q (ReplayFast.packedGroup 6 0x189c7134165893a160429e41198052008c003822f06aa44bc61089e102f2046431681650a8a09cc59b8385169909ce50e8b39070a2d3a08cc007004600a4117835502f2278489786e50232308416f8f8482f3095c37b8fa102920bd4139823b066a0cec0bc84be85bf223427a82de86ab08bc1a1c9e101850b8e706862717390aae37f838b0a7508be0148023000e1b740028ae3045e44bc610831505c618b412b82ab0dee3e840a4866905ea09cc0188255025211dc7cb871b077e0e5c19a833b092a04740be8fed08c60a2415087f9106612ec34e8b2305fe2d82155c029045e0aac171862d225e308457182eb8dba0a24003884107ea467459c42e3804608bc89783150052308457180070dba001417186f71f42052412b82f504e600c412a812908ee3e5c38d83bf072e0cec24a84a9023a0a9414484170ff212ec67b8e0715ee353c1758dfc862b097449142e3800e00a40d48df7045e44bc6108ae31f0908be5718029000e0b74316861f176a2f043198b3f09fe08ba16ecae30052087437480d905b70b6c7c240d982de036427f86271c1905be0b78e4885b700a4340421f843e184c3168a96857338ac30d8ba6856732a427f8c9284eb3cfc58642658aae2b9a08cc4750231090e7d0814905ea0452117c6e923b107e632781f8843f2a6c30d8b108347001c0d18b44843b001c6578627168907f65d184f9176907060e08627177613e45d341e58c5a187c2a3863283bf00a45df41c19c9213e471341b18ba2186c15c8e1083531b9c3748c988347186c65a416f8c4e2eea08ccdc90ad22bda08ac4590d0d044628388cc81ef0f4479d4075800a01d2014c0290046001403a80290186037e1b288d080eb096c12c80c7025a0cea02dc3230d8500a6014807500460014063800700b6403405680070c361dc2063c6d7064e0ca404fc3951d7901d602d802921e61672014c02300b600a439a8481013e1e84331801900ea1d0a04fc0c300b600a401180758e6a120421a82290e461dfc4d68018805301d402d8023013e13bc06f8211018e00a408a821c80530844063813f186603dc27780230dba001414482db0716114c25088cd07a60efc1e58029049a0f82063c5310c1a189c5b440299866001c36e8029018e07f413a8265131a14c417d8b3e81bf0014331898f107612ac459409f80ea008c04f898f07a21b547ac409f813e016c07b86e514fe06a430d80df0c562e3c3308b2881bf2a343298a9880eb1bfc06f800710ca037c03a8ae300b6001c53f811107161dc430d84fd190d037e08c805b0046001406f866306ca05ba06fc56d0dfe14bc06f4119804604641b281a28353090c27e862b1bc5068e331800502df245c12e82550d660ce208ccae31866027c53f40e7820a0cda06fd09f073d027e0e0838f096e0e0c06f405b80b6008c0d1905d0185016e02d80230566039c7c880231e9a0f3402d809f000a3654264827c81d703ac6418565191d03ae2b0855f18fd039e0d180c2813f016c04f82b30045034e19a833d02821002013c0270675027e0d1800710b6001c02d81a3004600140f280c313023d347c883ad077e0f541e690ff04aa1b9401b84c90e0220f442291a3081e08bc003809f1f2200147a683cd04aa009c1ea8401006e0efc1d686630bb2034c07384850d5e19a41c581a9225a05ba073cf9104aa3d341e683d51302176400280cf11f619fc21686af03be118c10385ff0b5611ea069c09f05ba03ac10f80d3112204640d886db0cd211ec1c580e71d850b7698e831511f619fc0d88601112211ec10385a70afa15fc615422f800e1b9411741e58346016c0118005016e030c7a68f9107aa0f3447d825523d200da0e0c0c706f60b720d1d0f300b5034611092d6813f027c1bf837917a5027e620837b17a9016e02d8023013e417407b851901a1027e02d85550046027c4c08f4d15c61cd487f8914813f016c37f81650c4e027a07bcb070c4e03d60e08b890ac62a3204fc09f1b8615a4579409f8ace1594574405b83ca01d402d81e50686001c00283ad0dca3d341df802313024174331809f0cd219fc0d180cf0e6a1e6c07a82e309de03dc2c3859885c7001c117c6dd0e0229fc41f811105c6312204fc05b03ca0d0c00383ad004626047a683cd04ee3e441df905d0cc600640d885970e421d9c117885b013d0d0e00383ad0046198c7c8825520ba03248ad82730f36180c33481a3800e216c0038a7f03460444618857f18910b8e3fb82a11d6a309a0f2c05b00463e447a683d5079a0d94171409f8dba29fc04f8819184e126424b883f1c2e079457d42e384aa0014219421d86fe17f43138a84835704fc50a411587060e041aa862717fd016e02d80c281a304fc06840c3800e1dc4313887080b70d94108873707520874181800700b600140d5931d00f60c140218115018612dc289837b0c4e2a92061c05b03fa30cc06141fd800e2a1c3138ab680b7084402d838306fa037e58d862717dd016e619805b00461b7400282a1107e0b8c240821d0f361abc391867d0cfe4394240873712ba07f406f421d8e6e001c002836503564c7403d8305043a0eaa171c2e306070d9448d42e380b61ba4003836503564c74002807b060a010c7c2811589de045437b8edf0c09016e108805a85bb001c5978627189d016e01480c704ea0e0c02d80070dba) (ReplayFast.packedGroup 6 0x13ec0db88d103aa0ea4186827b0f860d3407391b9060a060406a805f0cc6245413e88df057e15dc21181f681ab01c41b2834d23721cdc1d4830d01ce1a9c3528479060e1aa42bb86fd03ee1b1436a88df01aa14120c0c73706ca0ea41a691b900f60c1208dc3650eae01c206acebd0236082406a83c5171e2a6459480951f39046e08d8287078a458208dc3f122450356314861d1ca502ee90a819080e306041b280710bc6072c078811b067901c60c0820501aa07042968365043a08140e58045004602e405d80f31cca1a1c038420586ca0812132c0cd01760c64478418193c206c40c080d509120e946dc8b7f0c5a36ea0c8cecd0321096e86183de82cb0df40b2422f86ca25e20c0c18113c214b210fd31d0751035601180d4843b0cf4026817700fa073e07881ce840b1ccc102820f94de33ea104cfe91fe218fc7e74205919605fc19e41fd9c52160471e41fb972610545d940d593c203520f3c5670ab22c1206ac365036213ec29681e701aa367c6d5866d0afe45cc8b881f99a86117c2cb40d583ce14b427d866d22e603548c9916e83cf14b427d8dbd1ca238c42bf9171099a472c8b781e588d237b20c0c73306ca06020efce5b1cca188c5e741dd99760e3c69241c18382366c6c784f11b4d07060e08eab09e6387a0e0cdf51c0906c6399836523a606064ed86cd03020cda0d4c4970e2a271a0d1c5610ab615a457e419f8aba156c5734089811a022416840e78ef2039a09ec259027905e6103877e82eb1584673416f84b239fc7468335079a0f54200409b84b20f4404d41678e1e15ac172414594a21ec444a414385a23c04169413d9cfe199c2f786d71ff2104a09ace7f1182096a090c26515c9026e659809b115e1b5c0a2405f80be0b5208cc50f0241044e73a81e680cf138403340c58ae60312082c3b503f503fe01984c881eb1b7410740d98de6059a061c569117d0286329880a813b159450b409b9cfe12c2032c09d01a5015610282770196041426c402380ca026c011803586ca0282014c285229d008e04d8065006a00a401180c303820152061c02300ca026c01a862d0382144c54483831635026e03280350052008c06c8667000a44bc12c809b0bea0e041ea80c3043d036601a80290c4a18b41a98349169101c6089807080d70e3408a406580521bfc7c4800700ca01ac06c804900ca01ac313803500521bfc29d837916b103663138035005209d41be8b5880d701940148035000e34641bc837d1ad6012458640658c5a187c01a8029000e01940248b6706f22d52032c62d0c3e1a4c1be8b5480ab0154564837b155101561be838317e500d600380350c2618b402a8b41000e0154032802301b200a401a862d00d607e408c819f166e2cd44ce8b3880cb036401180350c2618b403581f900aa001c36e8b37167a2d045a1855f225e04641498b1904ae07040cc8b2f1662019482140d980d603fc011406b80aa00d4316861f000e2cfa02ac05501ea1ba401a862d0c3e00a4340806b026a3e12035c0d900aa01ac07a80350c5a187c0fe406b8052008c00386ff0a121c740358f88826b2ed42b08b8a81b3015401a802901ea079406c40f580aa0d0a06cc055006a0364316861f0052142c31940d980aa1ba416d4055826a008c06c903d0e4627041e88f97006a18b40fc8055000a0c540a1825503da04f427780f50c5a0baa09ac0350c5a015409a84e3172e15845c24135800e036412b80350c5a07e402a86e90dba0a8441f822f026e0cec12a8701025605247cf8fa081b3008c06c80ff8412148409f87231565036601a862d005207e402a86e903bd01560118055000a0f444df89e502ea04d4252827c80ab00a401180070572070402a82aa8187154c4608395096101562b98223026e07743c680550a4e05e489780a30fca3a2a01ac029006a08740038029018600d401181a301b2140c1598ca9191615840d440d9818603fc1174035806a06c406180290d0205bc37480d9240209cc35882de81b305bc06c84a705c5012612b900c806b06c437480c30052008c003800500920b7418f803504ae06a48218df7065305244e58fa0863f030c01481de85bb14840f341df89a612e47c241c1826e0d948068221157e0c9c194825d06721c7c1d541b18dd2030c01480230dba06c40ef82dd0356131434082a1107e001c38081c10a121c7403541df83be06c606180ff045e1b740248029043e030c1aa8563054220fc37484b90e01030e0618029043a030c0148023000e068c0bc81b0833f090c37b887d0fb5030e4f080c30052067c00389e1004605e415542b993c2046401482ab8716026a0cfc1b1033e00a4155419f8046149c0cf831e8363001c37280230a4e001402481b1026e088c2b981e703ba1e3402a87e51f020ae489780a2857300a415c841d133a0e5a0d8c0290dba012407f81190362087c20e87010ace4bea18fc0290dfe0d9440b81191f11050e0a1842f199a097420f42c994ee214c53141a9809244bc7c28029000e1b7435e86e9035232e45f08c550d323e820a0c2c9063d01561ea8055028224a2112c77507f608921cbcb910c3637921aacbbb0c36393207fc02900460f440ba825504ba00140f689e501fe001c09e8507035213bc0248f84827b0f4426888390bb604f2024c029009244bc61042df9722189c6ef4273974e)) (q (ReplayFast.packedGroup 6 0x24e39a82f70b9e0f9404980d501df29bc0bb81830679024e1f287350b8e1c8c2e783fb074a03bc049818316d50fee1f285cf14de0e9206ac3e507b203521fcc57f0f6a03721f8c039019a4a82092c02f04ae049208dc13f07e2046a1fbc36923c90fd61b4854e831f145c0c743e78de6145c385418d8de20f9a082c3250df21764834835d062e1d7c7ab870704aa097440a871f031a17b40828ffa87e700f452643f18db2481a1f6cc2d05f62ec216bcd3707123392143c2870cc61cd4355845d1cf63af418182d6850f198c1f44285850e0a3c1428fc2850f3f4c143911687d33c546128c3a83b319741e38683049a1f1c4e98a3703b2118c334829101221e8c421844487bf3c4c4af8ea887bb125c375857f09e2037442f847309b50f5e3708f32878b093c5a343c184461e32080c03d02022d720a0c14114f9045690a805904aa09a42084003822a000a1d9c3b31b050ed65b7838916b50ebe8d883ae87672b841298c12875f2e0c5c98b9f17522cb424b85de84a70bec38141ed84a607b44f2419f87aa0f340cf8394875b116c2ca43058a3e4842134c5db0df60f0c1828036833f05740cf84e704d1094e33385dd04a617ca0f6c6d51d4a07b20cfc6fb033d09be8ad8aad0b3107d60a4826f08063c2c0fa8394873f175c3f943978af220921aac8d118310cb6979834c83cb2a741be8b5a83471eb4786419f865a33f2091c6df0cae1bbc337857f1f4d04860918e5103ca36f2038c1a30242067c03843538e1e1a3a033c70f00cd0d2606480cb0d150d0e2b28d488683066c4fc4333871e2d6218cc2f90631014e029814286570f1c25d406789460cac033431f849e0af2090c1a3024107ce1928256833f155c0cf4189831207ca115c6ed07b9053e32c814e8093212402441ef895216120f4c3310455044e08981e880db07bc036431986ca178a0dfc30f037d0c160ae835080a7014c18240558a66215438983b300a90c4e37185ee831f05640c742d38cce0b4a183c56908850c160ca871701720982013c6d70bb6177401343038e6a0a52153c0b7206508561538214849710e4125818c848f091c21c80bf04d10b9654e8b93012a2cb2153c2a71af20a9c172413b825a04ec01b42eba1463912004c4bd00110b9617e8c0485c7098c68342df8cb2195c69f42dd85ba2c142ad8aee85bb15a42ae8dd2821f0c3c332803d04b2275408787950be90b6e01182f285ab09ac393918a85a332541688c9a813f095404f42d189e232aa095c12b177a2ea42788b9e813f10e404f42b985fa1c0a0d6c403080e11540d642b3962a158c727422f845e2b4c1be8cd285573d1425d428385f23c4213dcb130ad2379a13ac6df0aa109ce6148dcb012a2be2117c38106f22b2a04cc46d0131089e2368464843b159467a41cf868220ba073c0e7180a039c0e741178ade045a10bc569012a1d32085d0631f46042a104c209071e0e2c6604209988a0e2462d420592221cf20d6c0f3091d023604681ad1cb9079e49c838f189233120e7c381155500b67ad802d22f106b632b865d1bd906568ee82cc82f7079c6ff855d15f1055e66183890716311a0a0c3331209048e8c982048237148c26787210e11039e1c1837f15a5023632c86571bc101c62b18dcc80cb27b45088a5909e228a201ec365007a0194027807d14de073a032c21d007b00f4424808c807b02341b28817011a0d9401e88d100ca09648e2406580e247f41088489024500f6046822106ca0e9c00b808d06ca039c0328021026e47140c581410079039e073808d06ca0822073c0e721e60232073c08d201a055c073833104561b341b289db0235055e7c6808d93c20d9406b808c81f3085c4538aca81cf3dfc07c408d811a4404038408d80e247f40738365011a05ec8d2408d86ca055c04680e700e206542ec847700b20cc412a8259149204920cac2110a0a0f640738489045d0236073848906ca023419e82270e4e44540ca81ac844f0d94046815784ae0cda046c0e7011a0d940ab8727222a12240b981ac82f712240b9415786ca01c419a86d90d9a039448b871f044e0eba046c0e709120d94038812d02761a5c1988273011a02cc00b815704b21c7c28283af02f60e92139c6f708963ec4092422782f6058c2744195832a4592073c07123fa1cdc03880e70df623da073c2730e6e0d941d5821101ce01c413a858d044d09d613a83370db21b3497f427582c605ec275427386060d94187801702bd089e2bb8915024714141ec812281cf0c0c189836500e240fc113848b1f8e1154108857701ce3cda12dcab904b21b5c89442278d52122210cc05d04b5035606a83f907da0fcc7f2420f9a56167c76d41ad97062df43098b80824b06b40928036832b0654234846f172106565dd846b171101c6038813706ca0654038833d0396082611083a6832b01c42d9819500e217043a8419580e20d94110819481ab03541f483f11fe508166de8d8308da36aa038c21100e107567b38038838324b41d441b78506459a0c8d11b030317e48b5411b8246141206ad17b07ee3f9a05dc36723da276a038c07106ca02ec10e83650e6e083a05dc07101760d9419a86390dae44c436683e704ae017a05dc07101aa0d9439b83370d9a0f9c96b8219045214b405d40d586ca01c439b8059025a0cc408d8219044e08a40bd81630eee) (q (ReplayFast.packedGroup 6 0xd22071c0c301c609bc33187350d5a1ad422f85ad0269038e39a808f25ad036e763938d057d030e33187350852001406185891d2210a43318039237d030e2c4858b0cc61cd42ec86f701860c7433f80db0d59030e37b8f4d0bb23e442c586630e6a0afc35a80f1007208fc0618cdb107605b2061c05d0bb20f6c46f8dbf1bf20492049c5ad0e6a3adc8ad408f8cc61cd404785bd0e4a0a1c01c408f8cc61cd404985b70b5e131c35a86ab011e00e435040938186024a067c6c905cd030e33183030e6a11fc2df8134818309fc88340bf878a32c205ec03d0ae21464913879c8163009c12a8019072a101a006c6ed0afe125c27886e11e1a003409982a31f4e07ac0718399089a0ba431b84dc8143098c88d408b8dea3f6a03cc6f50e160c9437a821a80eb0b5488d405b80b6381c03a8e090c5a2e5a03acb9700b6381c03a8d490c2e0b5c701405b80f2016c7008b9700ea352416b86111c05016e03a8d490e6e198c03c8361191e0b5c5f88bd900b501e60118e0880eb0e2467a405b86ce446a015c0270032035c0028114804f006400a8f3b22623e4433183d5004e00ac02d828106260574123405b8056009c00a91310bba3e4479d801900b605344e2834502a5016e01388a5004600547c8818322621b3c36a801904ce016c05f80c114fa1a2c33a838680b700547c891310daa1b3c133802b1e760f5436486d7087205741ab402b804e005489885dd0d921b5c36a8f3b07aa198c7c8801904d6053403a89d50e6e0c3c00b802b0872032c23e82bf021213b2015c0750032009c00a91310bba3e44135814d0dae0c3c00b8239061a1cdc4ea8f3b0cc60f541e6802b0d92008c452805b1d22033c529863b02b6092a03ac019004e005489885dd1f2209ac0a682811e760f541e6802b0dae410c28a80751a5e456c21c813b07462ee202dc92b22623cec1ea84390d921b540aa8e84804f14544528023002a006479d83d5079a00ac0138b2d2262236c21c85dd08121214529847d1dd6056c31d8347077a1e54169402b89021f442044027804622945c9801501ee2e7c2b286e122622f3c7c881830ba600ac46d8383004e2a72015c6751726194c3f9829716b5005601188a51bb600ac0458bcf17a22e4c59680150306016c2fa872313822e7c03c81fb13760dbc5ad837b07ad01e601188a501162e4c02d85f50e4627045cf85650dc21c7c2f885db179e2f4400a81830cd600ac59681ef177a11b4505807916dd016e452802301162f3c5e88015030619ac2eb802b165a2e4c00283bf07aa0f441e68b9f0dc2028402d8a9d17a2030c20687730bce2ef202dc4a900462f3c07f856f08720eec1588197168e016c5ad40a1972615941df8bcf17a219ac2eb8b2d176602c40fd849903e2028404882e5137615e40cb8827105a20ac3fc842b06e612ec21d811d177a076c112820702962dba00ac8a50046022c5e78b9317a2001400c86f71f423e5c4918ee10bb2052417a83cd0e3600542548bb304861afc11f8bbc8117022c00c82431fd9005622480148117022c45280608117006405e82d9011502f60158019062e3dfc8e08729070d022e045828f05163ef2045cfd9051a4412015c8a5004600642a98e892252199c1df83d507a217640c182ed0056022c09e81948163376c5e78bd1172607ec33583e30c85022e0488ddb05220b0c0a68bcf17a22e4c5cf88b70aca20ac1b98443088a10340fd846d0ee62ef2015c6670aa6050a00cc005003200ac04583d5079a05f425a408b803200ac0be892880f317c436b92ea8057229401180790292060c88d802b05b2060203cc01900f2145404583fd016207d434b40b1803201e40458245033e09aa045c5f11f2e1774134826a8057006479d913107aa0ffc36b8edf000a042421c401981c2052400c802b017e0304345402b82d600ac027809e803305ac015804f013e05ac28a86630032022c35592291d7a1b5476f91270385022e28a80c1017a023c04587190e4202c42758efd038505ae07088a5035a05ac1e6802b04f905ae452816b01c206b647c8321023f008c08f416b8a2a00ac02784390bda1c7c39182af04fa0c2c0d6841b0b0613ac0b585ca855f145420141278046060a018c36505dd00ae019802b0062013c157812707fe12b4452912705b5049e093804f05df00cc01580310865049e28a812684ef385430b8b9e824f03840a488a502fa05545278edf0d9a3af455c82d906ca0c5c01182151332455a06dc0b905de3962030c0231331004e3ea8013024d010603083ef01b648bc0204073804209da020c04100e504a60948f9e843b1b7c32b829882eb1cbc2c840eb85ee0874571884902ea03aa17bc02311ba16cc57142d786ce286a0bac38502e908761f583431a7905d60ba821d19d505d62af817485071bc4382427b84b244a2124c20d070210ac20b83a105063b92113c659044d060e6908183071235ca053c259014d04d61248724821f00f409a810e830734840c1838f196d060e4248639030609647c4818303930d6446841838c7209343cf811d17960d6413d8de71a422c4c1be8c39232a025475682b91cc61cdc04a8661054a1c0c20b82f9242e072206ac36b1ed5024e39a809301aa060c9098229807a0c6a0c1c02301aa024c01e82d681ab102401185cf02ee03bc0c19215066e08a4366906b05e5) (ReplayFast.packedGroup 6 0x2144018843088d01de1bd897080db295c036890300ee00f44f3808d15020224533816f014f0d644b8838f126d0226043808110060db42b186df01110236036890300ee158c0438081129e043c5078a6701ea0f1c183836d01130a4c1be897080ef279c3298a7a80db01b433089e680db0e0c2b18083010202141088a0f0dc20a9420b8419038e16e415e406b83fe05a490a4063864a18e41ac8c19238d00de2508f590a1200dc1e584a107a61c8c265808907c100de0318005079612841e9806b048200dc0aa893a80d74804283806b02aa04bc42781a10e7d01ae00283cb09420f4c29a40638e1e1c740ea874a80a313c48b8404186f6029a01dc2d7230d00461be85630afe1bb426b859b0d1a03fc028865908da01ac03b86710ce602340a781650eaa0a64151838f240613c41c983890ffe1eec1b8837304161ecc0318041091200440cb81bd00da137c4018495093e103421081f700761da44f78989147a0c1449040118afe158c028865908da166c26b86ed06fa01ac03b86710ce602340a7838f24060e4c14c87bb05460dcc10587b30d1a0dc403187550ffe13c42778165037200444018445038e10341df83b1023a18dc26f9095084212543c0803b09a207dc4f78768802315fc2b180510cb211b42cd84d70dda0df403580770ce219cc046814f071e480c1c982990f760a8c1b9820b0f661a341b880630372025400890950f024332020c37d0372010404a81bd21aa1e0484c801193b21d04929801102060a6c1bb4041888a4104020854b1fe9018e0dc84d710ae1334031859708b603540de8445077e0104055854b1fd5035606a90910f02432a06ac741219603ec0d7406386fa080410180d520de018c31b8741038e0044081809504f103560dc81bb037a01b482387171ff9023626b859b011a0144346885708da3dda046c57f1ef901de07f868d0ac615fc37684d70b3603747d383f910c2218c36f84f70e8e103c34e85a9011a3e547c5838d08b21a2424785f701e63a4c03b828f055a1d4a046c1b910ae13347c7845f0b2e080478181bb037a3b2c38b8eb280d71a343368fa700d6215c0fc8f8e80d73e540358f8a80cf1b7c0b2405180ce0e24028406780ce02340a98121071e0354643852b24210486046806712660822046c37d0ac604841c4808c8243053416b8066811b34fc69482df0dbe11bc27b813280a3019c2b1808d029a0484694846f09ee01441fc412185ae0532046c06702a6023476e83891a810236033808d02420e2406a897a811b06241c7838918fe0d8469c406786fa03fc4f38067011a054c0c1812102b6372a090c37d0ac615fc37684f10242204c42e85a50e5a1a441c7800c82431fdc82b8eb50c9a19ea046c37d01fe0e2401e8d4680cf0df407f89e70ac615fc346859b1bc2023436f812302920e3c0b28183102632346e9800d1b96019c6c181210295056e1be85631186056c0cd819d0cda03fc6f5415b8fb2001c6e9415386fa158c3378b25024621744038a4301fe0f740a98dd31bc2230c6e541538cde158c1be8123164a21741ee880714863b740a983891a71054e0c481ab1b9d05360a68389007a34a20a6c615071200f46a0414b89ee16920a4c6df0b2501e61ae8078828f353c3118b608287050c1998b448287008c5e883610bca2db209ac2cf1dc104961b1818e82370f440f641158aca0caa085c5e10d4504262ac81e0820b00cc08540ff89f208aa04fc25d013d03de1b4896c81e3093412440e3896600f469840db879a340a053c65b0545024e04980a719920b5c688836716a60d8462680c385aa0282053c0a704d902fe2a9805380a6096a053c0a7000e3452053c0a706ba02fc7b58d0f06ba1bd421b8d130c16344205fcb53014e0d7437a84371a260c041cd895b02de229408286171a21029e06180bf01b6029c688906900ad036e6898cdd0c5e2d4a065c3692389030e68a8cdd0c622d4a05fcd0f19ba18a45a940a799ba18745a9409380463452047c3690235015e33189d080a319a4773404f871235e2021c01b091900be05f8be2803f175413a401b8cc60c0c00d851d0a5214440658663003e1b242f6802f0046442c23083bf09de015c05380e71ee6030a017c0cb0079007e00d851d0196198c02885ed23ce010c00f83db005e17bc6df8be90072113a021c66300a2006c28e80cb17d217bc46f8511009e023c01c86db0662062c33185ed23ce1cd405383250d0a010c0b040518196006c367803d0a3a198c2ec8735014e1a143928743028d006e331801b00a1007e8d385ee8037008400d801f04ba04ec69185ee80a30fdc011866300a217b41df87350126023c2e58571019615cc2e78463014e036c6c98ae11b06304c37089ea81b7032c01e82f30cc61cd4049808f0b9615c406580510bda1c742b9881d014e00f407383db005e479c46f85550822120c1d7861d0305014604780cb009e1cd404985cb0ae2198c40e86c90bba1c142ec85e9041e173c1f484310046060c5c18da11b76360c20a904f0f160a12027c0cb0126023c3318735009e17bc79d86cf0dae1b2402886c50ae2382a027c0cb0cc61cd40e5804f0d6a121c03e40cb8126023c79c40c394624882049c0c3000a198c39a80db01c6198c39a80cb01e2024c8978e90812710a401c808f01c6114404940f181c6198c39a86ad225e)))) (q (q (ReplayFast.packedGroup 6 0x12a005c0130702012c0108081010a002c0a182fb056e1ebc1b8901f0289002e834804a800301cc000806d0205000602587310026002c0418087010a003c415839d0146000403f855d0f32150c03b83810d822b1c32989d680ef012c398806d12fe01dc4c2407f801601b40438085131628b41c08ac70ad2273a000c00b0026012c398800f10560e740518373105a105c1b7806d003601fc4c58a390002273a03fc01b0016004c0258731001e20ac1ce80a3061201b403f8083010e15743cc85430a821ae405085710a36046c06c828307e603b430a80ae814325fc50483810c9e0a62007c04b0e62002c0418087010a003c05184470c960284057801b050628e428d87991411028e0418087146a15743cc85430a7e280c2728a1e8143020c043808510a6192c51680af0f321bc48f789fc801f012c0438085073a003c05084470c960b240c680ae8143002c03689a1146a297c1c0855d0dbe0a8c32e89de801f01b40698087010a192c00740778ae20362039c01300da01cc1be8381127d01ce2b1800b009601b40418087010201cc4c58831101e105c0e3811d1ff602aa039c06d00161ec407d878680d31b7c73e400b80da034c0058013009601b4076806900ee24fc1c7906900e501de2b1838900ee194c4a4406980d20e240b3899080d3059c049400fa25e02ba005c087010a002c223882d10560dbc20b8373001e004c0008068802700840368875071221ea007c0b500da25ea005c06d01a50006327800f001600040418087010202141c08569060e0f5c4008ac7038e11ac00983c8811313c47964077810e02141c087b10f12105c1b780a280d301b4010887b0ad2194c02580a1010e020404284470cda0224415899106e61cc42b581191002110c75b898508c611ac3a789970dda171c2ea8396809725c4036838913550086010804b109224da025c077004301b401080a706ba029c0258083010e02048148069217d029e05380aa8097012c055804b014f0e24053408d87122382025c08d0096109437a889900fe020c0408ffb02620d74192897d20020ee413e82c4811b012c2128083010a023405480ab824224fa046c04b084a0e240468083010a02a61b190aa8147192435b82a480d307447fd404b80d2012c0e880a31ff601ca025c04b0146031403940a387164d1a039c90f07122422025c06900960204083807320721cac81d4073809607440544069809601a411b8235019a1e4a034c083010a42dc034808501061cac85c40698106021485b804b08ba288c0418085109642cc08185a1213a03a403980a28097012c0408087206a012c23380691df602ac05e804b01060204803872b201102f60258083010202f41009002817b01a402583ad01790316040808506c64062034c70f0ade47ac09180ff018a035406e404b82261994768804b11321cbc3b080eb020603ec3fa8069139e262c4aa89f306f21b8414c8653146901a6397812f127e25fc1c7849900d2243a097c389071625244a6890903661bd483589448227044c02581030ade04bc0768123026611b405a41338106021c04290cf21660b0c4f890bd0d2a435a097c43d054e115a091c93f109204861c7890e8227021c040810301f61f7c0768803018903ee07d898b0712255207dc8050106021c418404b80961cbc07d8103932203fe1c4809281f7031406a80ed934a03761c4896a81ab0224069c96707122682062c97b016b0e244a4404b83a2074c02582cb1bf500860418087010a1cc42b980210096219c05a82cb058e031485881d11bf5031602587310ae647ac06984290836171c29280c481a7012c43382c7010602143c78549215d031607680c4816b119c05a80bd810e020481a40b58106020480180ab0a921e3a055cef71a3e488a025c8991ec61c3c33b83f104c100863988087010202140108899259e3a9c7a792cd250629cc735402180da008402540a9847a08d4193833a809714a4433864d022602ac05480b50096083a05ac137078102a605a83d8804304dc43385250c1204dc43385730042088c0f140218a4a06e4054800b010602140258021039a02f43cb904b216a42b43b68fa8804314942b98c1d00fe1534881802106d2034a05ec0a90016020c04390d11f5a41443b690c8816b1cc42f5836923da1c1a055c081010a25dc4748101136626bc1bf82fb053e0f5a053c93f011b0e2c484406d80da247c04640a190d62262046c06d010e021453d80a1011a299c00d8a810156283c053882b088d02ae036808d14ce028405e408d814229ec046889b10a620b421380b50156240a05ac853105a106432880d511b10286391871b0c9a29ec046889b00da021c040808511b2028453380b50036240c5408383088e0bf43d440a191b2193453d808d1136214c416841901aa240c33280a081ab02040428383063d02ae4b8808d113601b439c8083010202141be8377064624dc31e83590ebe1e7c0da83a925320b047ff40a780da1ce40418087073a1e6414a8a3e8143188c540408d80da029c40b4077871e25c2036c1b112e2021c041806d00ee06c451f8211141e1e6440487f9071e24dc3cf9101023a1f04513407794ae0d9c16b836105aa231405780a1124d01b60d88a5713ce1584036889b0ade1c3c043808514f6022454081871022299c3328ac700ee240a044c0870102) (ReplayFast.packedGroup 6 0x2cec5ed8c61193a0bec7a3820d1bd1012e0388c9e804f020400a802700963572013c02700be009c040838b0c223282013c027010301bc499806c808f01bc00a8a9115fe2b341c58ab520d2188c581403980de01b400a8039175a2bfc6e78047193e01c403a8e3880e30b5c1c58d5c808f2eb41b090691aba38ec18080470bee421c04084ef0131011e8348e3b175a185c71c4039808e00e403881430c2238fa038c6230c162eba02fc6111abd00e6037806d00720da448e403980de01b401c80310aed00e633288370072106c7b38ece808f01bc03686f1223a011c3e286650aee20dc01c93192541011e037806d223a01c416b805d00be2b945c38d3b1ba23734106804680bf01bc036911d0dbe020c0428a9102862eac11384ef0116017a042c06f0106188c037806d071624cc651408385ae2d943118d6280df0054011805d1c7a1b7c0378d65010a2c2c6e9865d05260c4404182111bfe0bac0ec8e428107008c6e980151c7a1b7c5d98b05185e093c04188ba810b008c0378d650632008c0378d65002a38f40368085037e0baa042c023002a38f45d98c2f049e1b7c58287031ba5020e68682971c8501be01183891a1901b6021802300da005471e8629176501b61b4804300da01bc310814302ea021a03fc629008501be021862900db005401e8d5d000e012e1c58c9e803301fc0424015802a199c12c80be802b008c02e801900da01bc5208c2f160a2ecc722804b0cb60bf40bd8dff0dc20a2430b87f903060c546e98703049a00547cb83bf079a0aac200903080df01b400c8edd010624cc037408380da020c5b28617053a357a041c06d07120e2c4998c4a80db00f4003801900da01be651838b1ac501b601e804300da18bc5b2406d800e010c317805e80d70e2c9a8405f87162cea013cb3b07162d9200cc023001a0064003803d1ec10066011800d1766006c5858b05185e01740258dff0dc2181c00c87371aca0bec041401980460034582804b1bfe1b8400d8e37185e374c4c380950aee2c2c33180891a1a386c1c480270032359479581a51021017647a805f06fa2d44663805d1a1a0d8403682d705c6312a02ec05f06fa2d4402e86271a09017e47a805d15222b3457f805f0c4e2c1202fca9106c201b416b8ab504c62c0202ec8f500ba008c12c805f06fa2b3405d8b0480bf331c05d8d0c80bb0174551837d17d501761bd8383158101661c785a318d9015e1278252808f3ac421580688087001c114402d85220e7a009c55304b2096c2f785db027500360d8906900260034397866300ae2f643a18369032202b2009c72f0cc61ab441a805700360da460a91a8801b1cbc067827a800b00140068d4a800b330c00980051a9900360068146802700346a7861716c100360098d51001a353430d8b60802700346a68b6120d201d462e400d831a008c6a84005800e0d6c001400180020032001c005002609c42ec8ebd00061722009c6f90f0500161e6800507aa0f0c37c85d902161d7c16780d70bd60ce40868336800f0c941ad8335005a022c12688490026040401e85a3000e34dc6c986e10766004c424800715c2168c6c9803d1a6e0e04126825901c636ec04e8d82805b00b41ad806a805b00b41ad8325066e1be437a86fb06b6004c080803d02fe04fc88a852d00860c5c12c85b080871be437a8042805b004c37d86f90dea21241ad803d01c20d2c43c80b9019200b429691a50087006c02f402d827e08b40c5401386b600b402e8013036e25e43af87d3008604fc05c80cd092241a4880852c808705a41a682a910f100b63e9805d002606dc4bc901f01ae1d7c02c8047005a006c332869f02a2180c02f402da03e1d7c02c812d00ba004c0db8169005a25e404d80e505e2010a016c01301ae02cc04d88d50905004e02e8013242a05fc016405d91fe01bc1ad80a1064a01740eb80d70fa604fc33c86f50df2017a037c0a106b60c9403780a102b20d6c19280d701460d3c1e783b70dea0cdc0b4809b09f6459a051c3250df20edc1a740438086122a050c35b069a07fc37c86f50df61b1c4248325007a0cd42d1887901c202e4066817301420cbc2e288cf0bd60862050c35b032614b404dc0070306185430e805f0036050a009c0f30025023e05b92e3022e2ff2046c405030a100a018c08f027e1ee200ec01d0061021e314860f175d02161f68d62810738dc0d38d64810338e488e8e3280ff409431a8bfa80ef1bc4835407584c601ce1b4807480db0d9c16b80748097026c281847109c2241444e8a4113d2050452540418dc21902010c74d07ae191c3a38f928027011407e400f8caa1912005c64f05410006011806d001602ac009806d0002002c47283830096020c040901f06c626442b18021038a071c103811d024a261449f8011001d0086005806d00960fd44bf86e106e2004c80f89910ac60d8c00088e5127e0104007c43f1349002e000808d001e002c1c588a2801f004c1c080830102021417d800f00420aec38881c506e21f3c98b400f801e093400580130096083403b8073070a024a039c04b001e09340394077924e01ce398852901ed00860cc87cd262d003e00982fb0702020404282b70f5e0dc43d8800b00960da41c587bd124d002e000804b004201b404186f500161a3417f831706ba0c9485d878106a1002e005824d12fa)) (q (ReplayFast.packedGroup 6 0x14204803c8017002c01080bd06fa027a010c8490219007e1b28004801f2784002400b817e004401b800b008e02741268005020a3e24005c0370dc2002405f8565000a003c00f80af0016085c8d680bd049a3e3200fc00504b218e4086400f85f2002401b86e1017e1594149836f000a00f400f800f013e0e3c02580868017002c008400f815e003c008401f80220024333912f04b2049c030802d0599003e093800f00170a5c04f4005800a002c027809e8033188c023400b8032002c06140198232002e07280110222025c00486e10cda007c01080f30116002c419838b013600e4040830100321a7430b846300a2049a01cc0090dc20444079809700161f2c336883301a61bb41af8fa7012615e407d830100323ac402e869c8043033c00fc01100120014088809701e6010420b838f071202e4042806f003e0a4414b837501fa1d140e380910c46399c023401f87ae0dbc33686e112ae22dc0238127225e02ac07480208027019c2b2807680030e3c0004005800a004c02380f500a602640678111012e03cc041801f078e028a00fc00905460e4415280990cca0e2c04d8745021200e404980f1003d014e02980e4802719940094053821e00440028053008e0154126809d022203ca02ac8ff05b5014e33280528073041c39a810b1ddd006e3088126800b002407d8111012e039c00d804701ea001401c80c301560f1c127801e8073044401c8389010500e6004811101ce025c00d80f501f6011c08b82a508320e2404a8930800b0324059800500ae015200dc11101ce03ec004801b007202cc00280550202016c17d811b041a0f7c052915b1d5a0e8c74f4039822203ec004811f0036039c07180b9000e0334000835b005600e208fc01b01ce1b8408b811b812e0a843e58389262e020c106809281c70cfc16d40098012038a08cc3890145014e2a98259027a014a004c009023604640514013823e004a08dc10f0233194c008411787120282089c617225e049a00fc01f0021044642482da821f0e24061410d810e0e3c04f409581420254051401584660052085c56b0029041e3878014820b18e423b403b801a00ea07bc55f035100062af800081c313c41fc40218aca008204bc0f7012e0b8407040bb819e0e2c04d404388d2010a053c06d071e0202028c51502b23c2c08581708023029c00883890175008e0118050808f008c023405980460162081c02305a104060118272809f008c027402f804600ba07fc02304ed03f60118be681f7008c1da40f98046079207bc02305b903ce011822e81cf008c07340ed804603e2074c0230429025e011809681cb008c91040e380463dca070c0231e9503760118a5881b3008c51440d78046284206ac0231935034e0118d00819f008c66940cd8046359a064c0231b9503160118c8c8187008c6a340bf804637b205ec023162d02ee0118d768173008c63640b580462ef2059c023185102be0118c3e8157008c60240a9804632aa053c0231a49028e0118cf28143008c5fa409f8046349a04dc02318ad02660118cf88117008c4b9408980462f8a043c023197902160118ad28107008c565408180462d6a03bc023172501d60118ba880e3008c596406f80462dba036c023168d01a60118aba80cf008c5cf405580462be201bc0231c2900460118d250022384c0378f6c8023008c02a80111c9e00240348b15007a3494036801514fa00dc08d8e2f00ce011a037c02300aa004472780091a4a01b400a8069162a066c1be803d14fa1b8444b81650af238bc286863912161e7c12884af199d0046011806900de34942cd801080df008c6928055071e072465d40098046376c011810f001101b602a80df00463494034870f00aa004439c856b1d6e077a008c0231cca00f402a8011071e096431c8cba80d3008c4248365201a2f3c65d81f300a1015601181dd00d201541094069804601540238bcf0c22060a02ac023003a0d945e7803d14fa01540c180510c2e32ec732809f0c7101560118365007a000c0ee401180462c541be82b3008e01a420b86df1c9e0044717806d1c2600dc2838c3d1bd6015404a85e7002a0efc0cd8f53022101b601182b3162a0df4023821d100a393c0088e2f0682005425485150046449c7b6406b84aa1354019c033013e097a02fc6390f3e1cdc261405d88c605e2025c3590005011e68d804b2202011a025ceb91ada0174658879f06b2012c0fe80151a36212458781b5033643144f0858e8097017c025805d1961012e75c8d6d0f3e0d6431c806d00961ce40e0832c80973ae46b6879f0c720d64714804b00d62c3a036ceb91ada242c31c83590f3e0c940258b0f14d201b42b58759047604e4082835280db3ae46b6863906b21e7c714806b9a36392c0088e5d0e6e0d54196405f80ba4404658405d871e346a028c33f0186060a025cd1b1092011e1c78cb08073008c6ac402783ce073c056857b1d3500663178042802b009c00a801924f1009e01e8027114a009c01c911d002a149435d8d5f0e62484c5b2807518c100e600a80270b1e00e46a98d5b0afe00c41b4852b00a2001201ccedd004d005600a884900d5009e01180151a1a0e3c4248ca48033212400ac06d00de3b74037803100ba00e4023808100de01b4013911d002a012c075805f0dbe0e2c5fd905b00ee00643818d3a80bf) (q (ReplayFast.packedGroup 5 0x446a005c0010de2164438f8134800f0014003816f0015001e0008005001a1dc418b886f000e3f42005c001000a003400481cf09123f740218208800b1dc4438807f000200147b580ac80131ef4000400785fa0bec01f4003800600044238007019604dc0778045011e076a003c001108e001c01e800900161b343858185067a011405b87790409002e9038000801300041f387bd007a001c026812d02fe01f438685390e16474405b84cd0e421b2c43b82d5035e009c00a400590e218443b8400386d2000600283890002000c2d180ba800b000c0008059019d000e1088001802e001401e83590032000c093800f00260044076800b0d1a002430b80ff005601d400089e10169006600280170c720c941ac80130016011c60c860b0eb2049a00bc0130022002c00b80f500320224034806d005e0ae40624019871e003a00bc019024e0014009800b0d1a00f400b825706ca00744f0833504aa09f41ca80db0e3e09941d582b5011900660058617001e0e3c0364011800a0d947c68221026e03444488231074d003e002800f01261ce406880050016004c05080810146026437080830572185c1268105024d003e00580110cda02643708019002600242cd800f10660a84076800b00360204311801f008d003e00980a10016020417e8009001e1a7200fc081000a0d944248f8d01360ca4011401b8b36002c00c80110cda0264069800f01c1006604b80050b8203aa009c019014e006403b80670016004c00d8005001218e43cf8259023a011c8808075092e182c08a812707220a8c02480f88033002c00f912f0031007e093801f008e182c005401f806a001200dc00b0dc203d40898066801f024c23680a28017001400587370012007c0078021004a0cf408e801b00ce02d409580f700e9006e002803d01be18e400b8335018e011c12b801a804b002c00f800f000a00f406f8025002e00cc016825504ba10ca016c00b003e003c01b802101d6001439b80df001203d40168071016a01d40d1837b010100b6005801f001e0094010802d01aa00e4054402d800a1cdc012821f01be005c01640398016001400f800f006e03d439b80eb01be00240d180d101d900de00280df004a005c39b821f0042040c095802d804601ec0af4025800a037c02f8005007a037c010879f023a01ac00287370012035c06e806501ee0362010c005007a007428a8021016200ac8dc4021800a00f428a8021157e4bac01281630ead008600280df00c6005c01e8515003a097c01086d90da61b340f48a2108160014016803c8043001406f8063002e00f4010802d88fa057a010c005007a0cdc28a875702ee) (ReplayFast.packedGroup 2 0x8369000206c4000807900021dc40028003000e1bc42c8803b0bb21c7c88a81290bfd001e0008003000e0014006877100120c5c12c80c100e500263b8800305aa4452001c0010062055c002800d0ee200240e7800302de23b4005852b062e079c16a84f10052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33814 : (runProg 6 (evenMask 217) (s33814,get4 s33814 0) p33814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h31 h35 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33814 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z6922 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4571,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1862,(R Z5243 u117 117),Z1862,Z1862⟩,⟨(R Z2661 u116 116),Z5768,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4080 u102 102),(R (R Z7241 u35 35) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z974 52),Z4723,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2073,(R Z5456 u102 102),Z2073,Z2073⟩,⟨(R (R Z2872 u117 117) u127 127),Z5976,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4244,Z7508,(R u1 Z398 1)⟩,⟨Z1200,Z5031,Z1200,Z1200⟩,⟨Z2256,(R Z5557 u93 93),Z2256,Z2256⟩,⟨(R (R Z3094 u28 28) u64 64),Z6272,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4432,(R (R Z7822 u35 35) u99 99),(R u76 Z588 76)⟩,⟨(R u62 Z1516 62),(R Z5135 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2413 63),(R (R Z5659 u102 102) u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3445,(R (R Z6652 u35 35) u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3799,(R (R Z6985 u35 35) u99 99),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R Z4608 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1897,(R (R Z5264 u102 102) u117 117),Z1897,Z1897⟩,⟨(R u52 Z2678 52),Z5799,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4124 u84 84),(R (R Z7300 u35 35) u99 99),(R Z295 u102 102)⟩,⟨(R Z1072 u117 117),Z4924,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2112 121),Z5483,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2908,Z6044,Z2908,Z2908⟩⟩,⟨⟨Z458,Z4337,(R Z7594 u28 28),Z458⟩,⟨Z1235,(R (R Z5062 u84 84) u102 102),Z1235,Z1235⟩,⟨(R u76 Z2283 76),(R Z5579 u93 93),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3202 126),Z6348,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z620,(R Z4455 u117 117),Z620,Z620⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5158 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2463,Z5685,Z2463,Z2463⟩,⟨Z3519,(R (R Z6741 u35 35) u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7028,(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z4644,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1948,(R Z5418 u93 93),Z1948,Z1948⟩,⟨Z2738,(R Z5832 u117 117),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z326 71),(R Z4160 u84 84),(R Z7357 u28 28),(R u71 Z326 71)⟩,⟨Z1103,(R Z4971 u93 93),Z1103,Z1103⟩,⟨Z2164,(R (R Z5510 u93 93) u102 102),Z2164,Z2164⟩,⟨(R u57 Z2945 57),Z6112,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4372 u93 93),Z7663,(R u90 Z483 90)⟩,⟨(R u31 Z1358 31),(R Z5097 u84 84),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2320 u61 61),(R Z5603 u102 102),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3324,Z6436,Z3324,Z3324⟩⟩,⟨⟨Z663,Z4496,Z663,Z663⟩,⟨Z1723,(R (R Z5179 u84 84) u117 117),Z1723,Z1723⟩,⟨Z2497,(R Z5710 u102 102),Z2497,Z2497⟩,⟨Z3595,(R Z6808 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R Z7132 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z4680 u117 117),Z917,Z917⟩,⟨(R Z2024 u99 99),Z5435,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u62 Z2792 62),(R Z5864 u117 117),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4199 u93 93),Z7439,(R u7 Z342 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5000,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2222,(R Z5527 u93 93),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6196 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z545,(R Z4403 u93 93),(R (R (R Z7741 u28 28) u35 35) u99 99),Z545⟩,⟨Z1427,(R Z5117 u84 84),Z1427,Z1427⟩,⟨(R u62 Z2362 62),(R Z5628 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3384,Z6524,Z3384,Z3384⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4540 u102 102) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1763 u102 102),Z5219,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2548 121),(R Z5741 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,(R Z6845 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,Z6931,(R u1 Z11 1)⟩,⟨Z761,Z4579,Z761,Z761⟩,⟨(R (R Z1869 u99 99) u116 116),Z5248,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R Z2665 u99 99),Z5772,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4092,(R Z7252 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R (R Z4907 u84 84) u93 93),Z982,Z982⟩,⟨(R Z2077 u102 102),(R (R Z5460 u102 102) u117 117),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z2876 u127 127),(R Z5992 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4315 u93 93),Z7542,(R u65 Z415 65)⟩,⟨Z1207,Z5039,Z1207,Z1207⟩,⟨Z2271,(R (R Z5562 u93 93) u117 117),Z2271,Z2271⟩,⟨(R Z3120 u122 122),Z6284,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z592 76),Z4437,(R (R Z7829 u35 35) u99 99),(R u76 Z592 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5141 u84 84) u102 102),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2432,Z5665,Z2432,Z2432⟩,⟨Z3455,Z6672,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R Z6995 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z803 76),Z4616,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5275,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u52 Z2682 52),Z5805,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4134 u84 84) u93 93),Z7332,(R u7 Z302 7)⟩,⟨Z1076,Z4934,Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z5491,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2924,Z6057,Z2924,Z2924⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4344,(R (R Z7613 u35 35) u99 99),(R (R Z466 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5069 u84 84) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2287 76),(R Z5587 u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z6364 u28 28),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z626,Z4462,Z626,Z626⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5163 u84 84),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2478 u64 64),Z5690,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3527,Z6767,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7052,(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z4655,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),(R Z5422 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2744 u61 61),Z5840,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4166 u84 84),Z7371,(R u71 Z330 71)⟩,⟨Z1114,(R Z4976 u93 93),Z1114,Z1114⟩,⟨Z2177,(R Z5514 u93 93),Z2177,Z2177⟩,⟨(R u121 Z2955 121),Z6148,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4379 u93 93) u102 102),Z7681,(R Z514 u12 12)⟩,⟨Z1381,(R (R Z5102 u84 84) u93 93),Z1381,Z1381⟩,⟨Z2336,Z5610,Z2336,Z2336⟩,⟨Z3337,(R Z6453 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z678,(R Z4514 u102 102),Z678,Z678⟩,⟨Z1736,(R Z5184 u84 84),Z1736,Z1736⟩,⟨Z2502,(R Z5714 u102 102),Z2502,Z2502⟩,⟨Z3613,Z6817,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R (R Z7154 u35 35) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,Z4688,Z941,Z941⟩,⟨Z2041,(R Z5439 u117 117),Z2041,Z2041⟩,⟨Z2825,Z5878,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),Z4207,(R Z7449 u28 28),(R u71 Z362 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5006 u102 102),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2239 u99 99),(R (R Z5534 u93 93) u102 102),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u57 Z3022 57),Z6220,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4408 u93 93) u117 117),(R (R (R Z7751 u28 28) u35 35) u99 99),(R u76 Z576 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5122 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2368 62),Z5638,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3390,(R Z6552 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R Z4548 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1830 52),(R (R Z5224 u93 93) u102 102),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2596,(R (R Z5747 u102 102) u117 117),Z2596,Z2596⟩,⟨Z3679,(R (R Z6863 u35 35) u99 99),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z6960,(R u1 Z15 1)⟩,⟨(R Z780 u12 12),Z4584,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1874,Z5255,Z1874,Z1874⟩,⟨(R u52 Z2670 52),Z5780,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z247,Z4104,(R (R Z7273 u35 35) u99 99),Z247⟩,⟨Z1023,(R Z4913 u84 84),Z1023,Z1023⟩,⟨Z2081,Z5467,Z2081,Z2081⟩,⟨Z2881,Z6016,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z424 65),Z4320,(R Z7568 u28 28),(R u65 Z424 65)⟩,⟨Z1224,Z5048,Z1224,Z1224⟩,⟨(R u76 Z2275 76),(R Z5567 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3191 62),Z6304,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z596 76),Z4443,Z7845,(R u76 Z596 76)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5145 u84 84) u102 102),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2449,Z5669,Z2449,Z2449⟩,⟨Z3470,Z6688,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R (R Z7009 u35 35) u99 99),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4631,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1926,(R Z5294 u117 117),Z1926,Z1926⟩,⟨(R u52 Z2686 52),Z5814,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4142 u84 84),Z7337,(R u7 Z317 7)⟩,⟨Z1082,Z4954,Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5497,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2928,Z6080,Z2928,Z2928⟩⟩,⟨⟨(R u90 Z472 90),(R Z4356 u117 117),Z7627,(R u90 Z472 90)⟩,⟨(R u90 Z1322 90),(R Z5089 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2297,Z5592,Z2297,Z2297⟩,⟨(R u126 Z3302 126),Z6392,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z647,Z4474,Z647,Z647⟩,⟨(R u1 Z1666 1),(R Z5169 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z5696,Z2485,Z2485⟩,⟨Z3534,(R (R Z6786 u35 35) u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,Z7062,(R u65 Z65 65)⟩,⟨(R u90 Z895 90),Z4663,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1993 7),(R Z5426 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2777 62),Z5850,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z334,(R (R Z4176 u84 84) u117 117),Z7384,Z334⟩,⟨(R Z1127 u94 94),Z4988,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2186 u122 122),(R Z5518 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2959 121),Z6160,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z519,(R Z4388 u93 93),(R Z7696 u28 28),Z519⟩,⟨(R Z1390 u95 95),(R (R Z5107 u84 84) u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2346,Z5615,Z2346,Z2346⟩,⟨Z3355,Z6476,Z3355,Z3355⟩⟩,⟨⟨Z683,(R Z4524 u102 102),Z683,Z683⟩,⟨Z1752,(R Z5190 u84 84),Z1752,Z1752⟩,⟨Z2506,(R Z5729 u102 102),Z2506,Z2506⟩,⟨Z3619,(R Z6829 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4056,Z7191,(R Z162 u12 12)⟩,⟨Z961,Z4700,Z961,Z961⟩,⟨Z2048,Z5445,Z2048,Z2048⟩,⟨(R u63 Z2833 63),Z5910,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4216,Z7482,(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z5014,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,(R (R (R Z5538 u93 93) u102 102) u117 117),Z2243,Z2243⟩,⟨(R u121 Z3046 121),Z6240,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4415 u93 93),(R Z7763 u28 28),(R u76 Z580 76)⟩,⟨(R u31 Z1458 31),(R (R Z5127 u84 84) u102 102),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u126 Z2386 126),Z5644,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3417,Z6608,Z3417,Z3417⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4558,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u52 Z1834 52),(R (R Z5231 u93 93) u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5754,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3694,(R (R Z6868 u35 35) u99 99),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z6972 u28 28),(R u65 Z19 65)⟩,⟨(R u76 Z790 76),Z4602,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1888,(R Z5260 u102 102),Z1888,Z1888⟩,⟨(R u52 Z2674 52),Z5793,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z269,Z4114,Z7284,Z269⟩,⟨Z1044,(R (R Z4917 u84 84) u117 117),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z5478,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u52 Z2890 52),Z6032,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4330,Z7585,(R u65 Z431 65)⟩,⟨(R Z1231 u84 84),(R Z5058 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2279,(R Z5574 u93 93),Z2279,Z2279⟩,⟨(R u126 Z3195 126),(R (R Z6324 u35 35) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z606,Z4448,Z606,Z606⟩,⟨(R u31 Z1574 31),(R Z5151 u84 84),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2453 u127 127),Z5675,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3501,Z6718,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3833,(R (R Z7019 u35 35) u99 99),Z35⟩,⟨(R u1 Z830 1),Z4639,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1937,Z5305,Z1937,Z1937⟩,⟨Z2723,Z5823,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z321 71),(R Z4150 u84 84),Z7342,(R u71 Z321 71)⟩,⟨Z1098,Z4961,Z1098,Z1098⟩,⟨Z2157,(R Z5503 u117 117),Z2157,Z2157⟩,⟨(R u57 Z2936 57),Z6092,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4364,Z7642,(R u76 Z479 76)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5093 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2313,(R Z5598 u102 102),Z2313,Z2313⟩,⟨(R u126 Z3306 126),(R Z6412 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,Z4486,Z652,Z652⟩,⟨(R u65 Z1703 65),(R (R Z5174 u84 84) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2490,(R Z5702 u117 117),Z2490,Z2490⟩,⟨Z3550,(R Z6796 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R (R Z7100 u35 35) u99 99),(R u65 Z69 65)⟩,⟨(R u90 Z908 90),Z4668,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u71 Z2013 71),Z5431,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2786 62),(R Z5857 u117 117),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4183 u84 84),Z7394,(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z4994,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,(R Z5523 u93 93),Z2196,Z2196⟩,⟨(R u121 Z2963 121),Z6180,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4393 u93 93),Z7723,(R u76 Z529 76)⟩,⟨(R u90 Z1421 90),(R (R Z5112 u84 84) u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2354 62),Z5623,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R (R Z6508 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z696,(R Z4532 u102 102),Z696,Z696⟩,⟨(R Z1759 u102 102),(R Z5211 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2535 121),(R Z5735 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z6838,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4069,Z7198,(R u76 Z182 76)⟩,⟨(R Z968 u84 84),(R Z4712 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2055,(R Z5450 u117 117),Z2055,Z2055⟩,⟨(R u63 Z2839 63),Z5960,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4232,(R (R Z7494 u35 35) u99 99),(R u71 Z370 71)⟩,⟨Z1182,Z5019,Z1182,Z1182⟩,⟨Z2248,(R Z5549 u93 93),Z2248,Z2248⟩,⟨(R u121 Z3059 121),(R Z6253 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4424,(R (R Z7799 u35 35) u99 99),(R u76 Z584 76)⟩,⟨(R u62 Z1504 62),(R Z5131 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,Z5650,Z2401,Z2401⟩,⟨Z3427,(R (R Z6636 u35 35) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),Z4564,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 Z1838 52),(R Z5236 u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2620 52),Z5759,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3710,Z6901,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R (R Z6925 u35 35) u99 99),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z4575 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1865 u99 99) u116 116),Z5244,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R Z2662 u99 99) u116 116),Z5769,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4082,Z7247,(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z4724,Z976,Z976⟩,⟨Z2074,(R Z5457 u102 102),Z2074,Z2074⟩,⟨(R (R Z2873 u117 117) u127 127),Z5980,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),Z4247,Z7518,(R u1 Z401 1)⟩,⟨Z1203,Z5033,Z1203,Z1203⟩,⟨Z2259,(R Z5559 u93 93),Z2259,Z2259⟩,⟨Z3107,Z6273,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z589 76),Z4434,(R (R Z7823 u35 35) u99 99),(R u76 Z589 76)⟩,⟨(R u62 Z1520 62),(R Z5136 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2428,(R Z5661 u102 102),Z2428,Z2428⟩,⟨Z3446,Z6656,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3801,Z6988,(R u65 Z24 65)⟩,⟨(R u76 Z797 76),Z4612,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1908,(R Z5265 u102 102),Z1908,Z1908⟩,⟨(R u52 Z2679 52),Z5800,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4131 u84 84),Z7303,(R Z296 u102 102)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4929,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z5485,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2913,Z6048,Z2913,Z2913⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4340,(R (R Z7605 u35 35) u99 99),(R (R Z461 u12 12) u26 26)⟩,⟨(R u57 Z1248 57),(R Z5063 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2284 76),(R (R Z5581 u93 93) u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3207 126),Z6352,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,(R Z4456 u117 117),Z621,Z621⟩,⟨Z1649,(R Z5159 u84 84),Z1649,Z1649⟩,⟨Z2472,Z5687,Z2472,Z2472⟩,⟨Z3521,Z6743,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7030,(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z4650,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1949,(R Z5419 u93 93),Z1949,Z1949⟩,⟨(R Z2740 u61 61),(R Z5833 u117 117),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4162 u84 84),(R Z7358 u28 28),(R u71 Z327 71)⟩,⟨Z1105,(R Z4972 u93 93),Z1105,Z1105⟩,⟨Z2169,(R Z5511 u93 93),Z2169,Z2169⟩,⟨(R u57 Z2947 57),Z6120,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4374 u93 93),(R (R Z7669 u35 35) u99 99),(R u90 Z485 90)⟩,⟨Z1369,(R (R Z5098 u84 84) u117 117),Z1369,Z1369⟩,⟨(R Z2321 u61 61),(R (R Z5604 u102 102) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3325,Z6440,Z3325,Z3325⟩⟩,⟨⟨Z675,Z4504,Z675,Z675⟩,⟨Z1724,(R Z5180 u84 84),Z1724,Z1724⟩,⟨Z2498,(R Z5711 u102 102),Z2498,Z2498⟩,⟨Z3596,(R (R Z6811 u35 35) u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R Z7133 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z4683,Z926,Z926⟩,⟨Z2030,Z5436,Z2030,Z2030⟩,⟨(R u126 Z2809 126),Z5866,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4200 u93 93),Z7443,(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z5002 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2236 u99 99),(R Z5529 u93 93),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3018,(R (R Z6208 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z573 76),(R Z4404 u93 93),(R Z7743 u28 28),(R u76 Z573 76)⟩,⟨(R u76 Z1430 76),(R Z5118 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2364 62),Z5629,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,Z6532,Z3385,Z3385⟩⟩,⟨⟨(R Z704 u94 94),(R Z4544 u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1764 u102 102),Z5220,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2560,(R (R Z5743 u102 102) u117 117),Z2560,Z2560⟩,⟨Z3674,(R (R Z6856 u35 35) u99 99),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,Z6934,(R u1 Z12 1)⟩,⟨Z773,Z4580,Z773,Z773⟩,⟨(R Z1870 u116 116),Z5251,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2667 52),Z5774,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4096,(R Z7253 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z983 52),(R Z4909 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z2078 u102 102),(R Z5461 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6004 u35 35) u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4316 u93 93),(R (R Z7547 u35 35) u99 99),(R u65 Z418 65)⟩,⟨Z1212,Z5040,Z1212,Z1212⟩,⟨(R u76 Z2272 76),(R Z5563 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6292,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z593 76),Z4439,(R (R Z7831 u35 35) u99 99),(R u76 Z593 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5142 u84 84) u102 102),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2434,Z5666,Z2434,Z2434⟩,⟨Z3456,Z6677,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R Z6996 u28 28),(R u65 Z28 65)⟩,⟨Z804,Z4624,Z804,Z804⟩,⟨(R (R Z1922 u102 102) u117 117),Z5277,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u52 Z2683 52),Z5808,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4136 u84 84) u93 93),(R Z7333 u28 28),(R u7 Z303 7)⟩,⟨Z1077,Z4935,Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z5492,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2925 u116 116),Z6060,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u76 Z467 76),Z4348,(R (R Z7614 u35 35) u99 99),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),(R Z5070 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2288 76),Z5588,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z6376 u35 35) u99 99),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z629,Z4463,Z629,Z629⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5165 u84 84),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R Z2480 u64 64),Z5691,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3530,(R (R Z6772 u35 35) u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,Z7056,(R u65 Z62 65)⟩,⟨Z859,Z4656,Z859,Z859⟩,⟨(R u7 Z1986 7),(R Z5423 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2745 u61 61),Z5841,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4168 u84 84),(R (R Z7378 u35 35) u99 99),(R u71 Z331 71)⟩,⟨Z1121,(R Z4977 u93 93),Z1121,Z1121⟩,⟨Z2180,(R Z5515 u93 93),Z2180,Z2180⟩,⟨(R u121 Z2956 121),Z6149,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4380 u93 93) u102 102),(R (R (R Z7690 u28 28) u35 35) u99 99),(R Z515 u12 12)⟩,⟨Z1387,(R (R Z5103 u84 84) u93 93),Z1387,Z1387⟩,⟨Z2342,Z5611,Z2342,Z2342⟩,⟨Z3351,(R Z6456 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z679,(R Z4516 u102 102),Z679,Z679⟩,⟨Z1740,(R Z5185 u84 84),Z1740,Z1740⟩,⟨Z2503,(R Z5715 u102 102),Z2503,Z2503⟩,⟨Z3615,Z6818,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R (R Z7155 u35 35) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z4695 u117 117),Z942,Z942⟩,⟨Z2042,Z5440,Z2042,Z2042⟩,⟨Z2826,Z5894,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),(R Z4210 u102 102),(R Z7452 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5007 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2240 u99 99),(R (R Z5535 u93 93) u102 102),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6224,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4411 u93 93),(R (R (R Z7753 u28 28) u35 35) u99 99),(R u76 Z577 76)⟩,⟨(R u76 Z1439 76),(R (R Z5123 u84 84) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2377 126),Z5640,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,(R Z6560 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4554,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1831,(R Z5227 u93 93),Z1831,Z1831⟩,⟨Z2605,(R (R Z5748 u102 102) u117 117),Z2605,Z2605⟩,⟨Z3689,(R (R Z6864 u35 35) u99 99),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R Z6961 u28 28),(R u1 Z16 1)⟩,⟨Z782,Z4590,Z782,Z782⟩,⟨Z1876,Z5256,Z1876,Z1876⟩,⟨(R u52 Z2671 52),(R Z5784 u117 117),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z263,(R Z4108 u117 117),(R (R Z7274 u35 35) u99 99),Z263⟩,⟨Z1027,(R Z4914 u84 84),Z1027,Z1027⟩,⟨(R Z2082 u102 102),Z5470,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u52 Z2884 52),Z6017,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z427 65),Z4322,(R (R Z7571 u35 35) u99 99),(R u65 Z427 65)⟩,⟨Z1228,Z5049,Z1228,Z1228⟩,⟨Z2276,(R Z5569 u93 93),Z2276,Z2276⟩,⟨(R u62 Z3192 62),Z6305,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z597 76),Z4444,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R (R Z5146 u84 84) u102 102),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2450 u127 127),Z5670,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3471,Z6700,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z7012,(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4632,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R Z5299 u117 117),Z1928,Z1928⟩,⟨(R u52 Z2687 52),Z5817,(R u52 Z2687 52),(R u52 Z2687 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4144 u84 84),Z7338,(R u71 Z318 71)⟩,⟨Z1086,(R Z4955 u102 102),Z1086,Z1086⟩,⟨Z2131,(R Z5499 u117 117),Z2131,Z2131⟩,⟨(R Z2929 u116 116),Z6081,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z473,Z4360,(R Z7633 u28 28),Z473⟩,⟨(R u90 Z1328 90),(R Z5090 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2304,Z5593,Z2304,Z2304⟩,⟨(R u126 Z3303 126),Z6400,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4475,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5170 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,(R Z5698 u117 117),Z2487,Z2487⟩,⟨Z3545,Z6789,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,Z7064,(R u65 Z66 65)⟩,⟨Z897,Z4664,Z897,Z897⟩,⟨(R u7 Z1997 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2780 62),(R Z5853 u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4178 u84 84),Z7388,(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),Z4989,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2187 u122 122),(R Z5519 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2960 121),Z6168,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4390 u93 93),(R (R Z7713 u35 35) u99 99),(R u76 Z522 76)⟩,⟨Z1391,(R (R Z5108 u84 84) u93 93),Z1391,Z1391⟩,⟨Z2347,Z5617,Z2347,Z2347⟩,⟨Z3357,Z6484,Z3357,Z3357⟩⟩,⟨⟨Z687,(R Z4526 u102 102),Z687,Z687⟩,⟨Z1753,(R Z5208 u93 93),Z1753,Z1753⟩,⟨Z2507,(R Z5730 u102 102),Z2507,Z2507⟩,⟨Z3620,(R (R Z6832 u35 35) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4064,(R Z7192 u28 28),(R Z163 u12 12)⟩,⟨(R Z964 u84 84),Z4703,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2052,Z5447,Z2052,Z2052⟩,⟨(R u63 Z2834 63),(R (R Z5926 u35 35) u99 99),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4220,Z7483,(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z5015,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,(R (R Z5540 u93 93) u102 102),Z2244,Z2244⟩,⟨(R u121 Z3047 121),Z6244,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4416 u93 93),(R Z7765 u28 28),(R u76 Z581 76)⟩,⟨(R u31 Z1459 31),(R Z5128 u84 84),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u126 Z2390 126),Z5645,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3422,Z6616,Z3422,Z3422⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4559,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u52 Z1835 52),(R Z5232 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2611 u122 122),Z5755,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3696,Z6874,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R (R Z6975 u35 35) u99 99),(R u65 Z20 65)⟩,⟨(R u76 Z791 76),Z4603,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1893,(R Z5261 u102 102),Z1893,Z1893⟩,⟨(R u52 Z2675 52),Z5794,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z270,Z4115,Z7289,Z270⟩,⟨Z1046,(R Z4918 u84 84),Z1046,Z1046⟩,⟨(R u57 Z2093 57),Z5479,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u52 Z2897 52),Z6036,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z436,Z4332,(R (R (R Z7590 u28 28) u35 35) u99 99),Z436⟩,⟨Z1232,(R (R Z5059 u84 84) u93 93),Z1232,Z1232⟩,⟨Z2280,(R Z5575 u93 93),Z2280,Z2280⟩,⟨(R u126 Z3197 126),Z6328,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z609,Z4450,Z609,Z609⟩,⟨Z1606,(R Z5152 u84 84),Z1606,Z1606⟩,⟨Z2454,(R Z5676 u117 117),Z2454,Z2454⟩,⟨Z3503,Z6720,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R Z7021 u35 35) u99 99),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z4640,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1945,(R Z5307 u117 117),Z1945,Z1945⟩,⟨Z2729,Z5825,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z322 71),(R Z4152 u84 84),(R Z7343 u28 28),(R u71 Z322 71)⟩,⟨Z1100,Z4964,Z1100,Z1100⟩,⟨Z2159,(R Z5504 u117 117),Z2159,Z2159⟩,⟨(R u57 Z2937 57),Z6100,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4369 u93 93),(R Z7646 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5094 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2316 u61 61),(R Z5600 u102 102),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3315 u127 127),(R (R Z6424 u35 35) u99 99),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z653,Z4491,Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z5175 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2491,(R Z5703 u117 117),Z2491,Z2491⟩,⟨Z3589,(R (R Z6799 u35 35) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7107,(R u65 Z70 65)⟩,⟨Z909,Z4675,Z909,Z909⟩,⟨(R u71 Z2018 71),(R Z5432 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2787 62),(R Z5858 u117 117),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4184 u84 84),(R (R Z7416 u35 35) u99 99),(R u7 Z339 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z4995,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2210 u35 35),(R Z5524 u93 93),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6184,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z532,(R Z4396 u93 93),Z7727,Z532⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5113 u84 84) u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2356 62),Z5625,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,Z6512,Z3376,Z3376⟩⟩,⟨⟨(R Z699 u94 94),(R Z4535 u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1760 u102 102),Z5214,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2541 121),(R Z5736 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R (R (R Z6841 u28 28) u35 35) u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4071,Z7201,(R u76 Z185 76)⟩,⟨Z969,(R Z4715 u117 117),Z969,Z969⟩,⟨Z2061,Z5451,Z2061,Z2061⟩,⟨Z2848,Z5964,Z2848,Z2848⟩⟩,⟨⟨Z387,Z4235,Z7500,Z387⟩,⟨Z1193,Z5021,Z1193,Z1193⟩,⟨Z2250,(R Z5551 u93 93),Z2250,Z2250⟩,⟨(R u121 Z3060 121),(R Z6256 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4427 u102 102),Z7808,(R u76 Z585 76)⟩,⟨(R u62 Z1509 62),(R Z5132 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2402,(R Z5653 u102 102),Z2402,Z2402⟩,⟨Z3428,(R (R Z6640 u35 35) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),Z4566,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1855,Z5239,Z1855,Z1855⟩,⟨Z2652,Z5761,Z2652,Z2652⟩,⟨Z3713,(R Z6907 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z6928,(R u1 Z6 1)⟩,⟨(R Z754 u95 95),(R Z4576 u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5245,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5770 u117 117),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4084,(R (R (R Z7250 u28 28) u35 35) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z977 52),(R Z4904 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2075,(R Z5458 u102 102),Z2075,Z2075⟩,⟨(R Z2874 u117 117),Z5984,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4248,Z7521,(R u1 Z404 1)⟩,⟨Z1205,Z5034,Z1205,Z1205⟩,⟨Z2269,(R Z5560 u93 93),Z2269,Z2269⟩,⟨(R (R Z3118 u116 116) u122 122),Z6276,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z590 76),Z4435,(R (R Z7826 u35 35) u99 99),(R u76 Z590 76)⟩,⟨(R u31 Z1554 31),(R (R Z5138 u84 84) u102 102),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2429,Z5663,Z2429,Z2429⟩,⟨Z3447,Z6660,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,Z6991,(R u65 Z25 65)⟩,⟨Z800,Z4614,Z800,Z800⟩,⟨(R Z1919 u102 102),(R Z5266 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u52 Z2680 52),Z5802,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4132 u84 84),Z7306,(R Z297 u102 102)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4931,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z5486,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2914,Z6052,Z2914,Z2914⟩⟩,⟨⟨(R Z462 u12 12),Z4342,Z7608,(R Z462 u12 12)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5065 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2285,(R (R Z5582 u93 93) u117 117),Z2285,Z2285⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6356,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z623,Z4459,Z623,Z623⟩,⟨Z1650,(R Z5160 u84 84),Z1650,Z1650⟩,⟨(R Z2475 u64 64),Z5688,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3522,(R (R Z6757 u35 35) u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,Z7038,(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z4652,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1950,(R (R Z5420 u93 93) u102 102),Z1950,Z1950⟩,⟨(R Z2741 u61 61),Z5835,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4163 u84 84),(R Z7359 u28 28),(R u71 Z328 71)⟩,⟨Z1108,(R Z4973 u93 93),Z1108,Z1108⟩,⟨Z2171,(R Z5512 u93 93),Z2171,Z2171⟩,⟨(R (R u57 Z2948 57) u61 61),Z6128,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4375 u93 93),(R (R Z7672 u35 35) u99 99),(R u90 Z486 90)⟩,⟨Z1375,(R Z5099 u84 84),Z1375,Z1375⟩,⟨Z2325,(R Z5605 u102 102),Z2325,Z2325⟩,⟨Z3326,Z6448,Z3326,Z3326⟩⟩,⟨⟨Z676,Z4506,Z676,Z676⟩,⟨Z1726,(R Z5181 u84 84),Z1726,Z1726⟩,⟨Z2500,(R Z5712 u102 102),Z2500,Z2500⟩,⟨Z3609,Z6813,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3914,(R (R Z7145 u35 35) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z4684,Z938,Z938⟩,⟨Z2035,Z5437,Z2035,Z2035⟩,⟨(R u126 Z2813 126),(R Z5869 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4203,(R (R (R Z7446 u28 28) u35 35) u99 99),(R u7 Z344 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5004 u102 102),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2237 u99 99),(R Z5530 u93 93),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6212,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4405 u93 93) u117 117),(R (R (R Z7749 u28 28) u35 35) u99 99),(R u76 Z574 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5119 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2365 62),Z5630,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,(R (R (R Z6544 u28 28) u35 35) u99 99),Z3386,Z3386⟩⟩,⟨⟨Z705,(R Z4546 u102 102),Z705,Z705⟩,⟨Z1818,(R Z5222 u93 93),Z1818,Z1818⟩,⟨(R u52 Z2572 52),(R Z5744 u102 102),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3675,Z6858,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R (R Z6939 u35 35) u99 99),(R u1 Z13 1)⟩,⟨Z774,Z4582,Z774,Z774⟩,⟨Z1871,Z5253,Z1871,Z1871⟩,⟨(R u52 Z2668 52),Z5776,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4100,(R Z7256 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z986 52),(R (R Z4910 u84 84) u102 102),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z2079 u102 102),(R Z5462 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2878,Z6008,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4318,(R (R Z7548 u35 35) u99 99),(R u65 Z421 65)⟩,⟨Z1217,Z5044,Z1217,Z1217⟩,⟨Z2273,(R Z5564 u93 93),Z2273,Z2273⟩,⟨(R (R Z3123 u116 116) u122 122),Z6296,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z594 76),Z4440,Z7833,(R u76 Z594 76)⟩,⟨(R u31 Z1564 31),(R (R Z5143 u84 84) u102 102),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2438,Z5667,Z2438,Z2438⟩,⟨Z3458,Z6680,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R Z6997 u28 28),(R u65 Z29 65)⟩,⟨Z808,Z4627,Z808,Z808⟩,⟨(R Z1923 u117 117),Z5289,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u52 Z2684 52),Z5809,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4138 u84 84),Z7335,(R u7 Z305 7)⟩,⟨Z1078,(R Z4952 u93 93),Z1078,Z1078⟩,⟨(R u121 Z2125 121),(R Z5495 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2926 u116 116),(R Z6061 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4351,(R (R Z7615 u35 35) u99 99),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 Z1277 121),(R Z5071 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2289,Z5589,Z2289,Z2289⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6380,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,Z4464,Z632,Z632⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5166 u84 84),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2482,Z5693,Z2482,Z2482⟩,⟨Z3531,Z6773,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R Z7058 u28 28),(R u65 Z63 65)⟩,⟨Z864,(R Z4660 u117 117),Z864,Z864⟩,⟨(R u7 Z1987 7),(R Z5424 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2772,Z5844,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z332 71),(R Z4171 u84 84),(R (R Z7380 u35 35) u99 99),(R u71 Z332 71)⟩,⟨(R Z1124 u94 94),Z4983,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2183 u122 122),(R Z5516 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2957 121),Z6152,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4383 u93 93),(R Z7692 u28 28),(R Z517 u12 12)⟩,⟨(R Z1388 u95 95),(R (R Z5105 u84 84) u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2344,Z5612,Z2344,Z2344⟩,⟨Z3352,(R (R Z6468 u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z680,(R Z4518 u102 102),Z680,Z680⟩,⟨Z1741,(R (R Z5187 u84 84) u117 117),Z1741,Z1741⟩,⟨Z2504,(R Z5725 u102 102),Z2504,Z2504⟩,⟨Z3617,(R Z6819 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,(R Z4050 u84 84),Z7173,Z141⟩,⟨Z943,(R Z4696 u117 117),Z943,Z943⟩,⟨Z2044,Z5441,Z2044,Z2044⟩,⟨(R u63 Z2827 63),Z5898,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4212 u102 102),(R (R Z7469 u35 35) u99 99),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z5009 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2241 u99 99),(R (R Z5536 u93 93) u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6232,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4412 u93 93),(R Z7755 u28 28),(R u76 Z578 76)⟩,⟨(R u31 Z1449 31),(R Z5124 u84 84),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u126 Z2380 126),Z5641,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z6568 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),Z4556,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1832 52),(R Z5228 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5750 u102 102),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3691,(R (R Z6865 u35 35) u99 99),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R (R Z6964 u35 35) u99 99),(R u1 Z17 1)⟩,⟨(R Z783 u12 12),Z4594,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1879,(R Z5258 u102 102),Z1879,Z1879⟩,⟨(R u52 Z2672 52),Z5786,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z267,Z4111,(R (R Z7275 u35 35) u99 99),Z267⟩,⟨Z1028,(R Z4915 u84 84),Z1028,Z1028⟩,⟨Z2083,Z5471,Z2083,Z2083⟩,⟨(R u52 Z2885 52),Z6020,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4324,(R Z7578 u28 28),(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),(R Z5052 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2277 76),(R Z5570 u93 93),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 Z3193 62),Z6308,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z598 76),Z4446,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5148 u84 84),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2451 u127 127),Z5673,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,Z6705,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R (R Z7016 u35 35) u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4635 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R Z5303 u117 117),Z1931,Z1931⟩,⟨(R u52 Z2690 52),Z5820,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4146 u84 84) u102 102),Z7339,(R u71 Z319 71)⟩,⟨Z1088,Z4958,Z1088,Z1088⟩,⟨Z2136,Z5500,Z2136,Z2136⟩,⟨(R Z2930 u116 116),Z6084,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u90 Z476 90),Z4362,Z7637,(R u90 Z476 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5091 u84 84) u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2306,Z5595,Z2306,Z2306⟩,⟨(R u126 Z3304 126),Z6404,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4478,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1694 65),(R Z5172 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,Z5699,Z2488,Z2488⟩,⟨Z3547,Z6793,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,Z7067,(R u65 Z67 65)⟩,⟨(R u90 Z899 90),Z4666,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2007 71),(R Z5428 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2781 62),Z5854,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4180 u84 84),Z7389,(R u7 Z336 7)⟩,⟨Z1129,(R Z4991 u102 102),Z1129,Z1129⟩,⟨(R Z2188 u122 122),(R (R Z5521 u93 93) u102 102),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2961 121),Z6172,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4391 u93 93),(R (R Z7714 u35 35) u99 99),(R u76 Z523 76)⟩,⟨(R Z1392 u95 95),(R (R Z5109 u84 84) u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2348,Z5618,Z2348,Z2348⟩,⟨Z3372,Z6492,Z3372,Z3372⟩⟩,⟨⟨Z689,(R Z4528 u102 102),Z689,Z689⟩,⟨Z1754,Z5209,Z1754,Z1754⟩,⟨(R u57 Z2512 57),(R Z5732 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3637,Z6834,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z164,(R Z4067 u93 93),Z7194,Z164⟩,⟨(R Z966 u84 84),Z4704,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2053,Z5448,Z2053,Z2053⟩,⟨(R u63 Z2836 63),Z5942,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4224,Z7490,(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5016,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,(R Z5544 u93 93),Z2245,Z2245⟩,⟨(R u121 Z3048 121),Z6248,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4422,(R Z7767 u28 28),(R u76 Z582 76)⟩,⟨(R u31 Z1461 31),(R Z5129 u84 84),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u126 Z2393 126),(R Z5647 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,(R (R Z6632 u35 35) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z4560,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1836,(R Z5233 u93 93),Z1836,Z1836⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5757 u117 117),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3707,Z6875,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z6976,(R u65 Z21 65)⟩,⟨Z794,Z4604,Z794,Z794⟩,⟨Z1894,(R Z5262 u102 102),Z1894,Z1894⟩,⟨(R u52 Z2676 52),Z5796,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z287,Z4116,Z7295,Z287⟩,⟨Z1047,(R Z4919 u84 84),Z1047,Z1047⟩,⟨(R u57 Z2095 57),Z5481,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2902 u64 64),Z6040,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z440,Z4334,(R Z7591 u28 28),Z440⟩,⟨(R Z1233 u84 84),(R Z5060 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2281 76),(R (R Z5577 u93 93) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3198 126),Z6332,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z615,Z4451,Z615,Z615⟩,⟨(R u31 Z1609 31),(R Z5154 u84 84),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨Z2459,Z5677,Z2459,Z2459⟩,⟨Z3505,Z6723,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z7023,(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z4641,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1946,(R Z5308 u117 117),Z1946,Z1946⟩,⟨Z2731,Z5826,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z324 71),(R Z4154 u84 84),Z7348,(R u71 Z324 71)⟩,⟨Z1101,(R Z4966 u93 93),Z1101,Z1101⟩,⟨Z2161,Z5506,Z2161,Z2161⟩,⟨(R u57 Z2939 57),Z6104,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4370 u93 93),(R Z7648 u28 28),(R u76 Z481 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5095 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2318 u61 61),(R Z5601 u102 102),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3319,Z6428,Z3319,Z3319⟩⟩,⟨⟨Z654,Z4494,Z654,Z654⟩,⟨(R Z1706 u99 99),(R Z5176 u84 84),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2493,Z5705,Z2493,Z2493⟩,⟨Z3591,Z6805,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,Z7114,(R u65 Z71 65)⟩,⟨(R u90 Z910 90),Z4676,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2019 71),Z5433,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2789 62),Z5860,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4196,Z7423,(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z4997,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,(R Z5525 u93 93),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6188,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z535,(R Z4397 u93 93),Z7729,Z535⟩,⟨(R u90 Z1424 90),(R Z5115 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2358 62),Z5626,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,Z6516,Z3378,Z3378⟩⟩,⟨⟨(R Z701 u94 94),(R Z4536 u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1761 u102 102),Z5215,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2542 121),(R (R Z5739 u102 102) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R Z6843 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4072,Z7227,(R Z190 u84 84)⟩,⟨Z971,(R Z4716 u117 117),Z971,Z971⟩,⟨Z2062,Z5452,Z2062,Z2062⟩,⟨Z2857,Z5968,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z389 1),Z4236,Z7501,(R u1 Z389 1)⟩,⟨Z1195,Z5029,Z1195,Z1195⟩,⟨Z2253,(R Z5552 u93 93),Z2253,Z2253⟩,⟨(R Z3069 u127 127),Z6264,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4428 u102 102),(R (R Z7818 u35 35) u99 99),(R u76 Z586 76)⟩,⟨(R u62 Z1510 62),(R Z5133 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2404 63),(R Z5656 u102 102),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3430,(R (R Z6641 u35 35) u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),Z4567,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1857,Z5240,Z1857,Z1857⟩,⟨Z2657,Z5765,Z2657,Z2657⟩,⟨Z3716,Z6912,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z6929,(R u1 Z7 1)⟩,⟨Z758,Z4577,Z758,Z758⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5247 u102 102),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R (R Z2664 u99 99) u116 116),Z5771,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4088,(R Z7251 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z980 52),(R Z4906 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2076,(R Z5459 u102 102),Z2076,Z2076⟩,⟨(R (R Z2875 u117 117) u127 127),Z5988,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4314 u93 93),(R (R (R Z7524 u28 28) u35 35) u99 99),(R u1 Z405 1)⟩,⟨Z1206,Z5036,Z1206,Z1206⟩,⟨Z2270,(R Z5561 u93 93),Z2270,Z2270⟩,⟨(R (R Z3119 u116 116) u122 122),Z6281,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z591 76),Z4436,(R (R Z7827 u35 35) u99 99),(R u76 Z591 76)⟩,⟨(R u31 Z1555 31),(R (R Z5140 u84 84) u102 102),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2431,Z5664,Z2431,Z2431⟩,⟨Z3451,Z6664,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R Z6993 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),Z4615,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5273 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u52 Z2681 52),Z5804,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4133 u84 84) u93 93),(R (R Z7325 u35 35) u99 99),(R Z298 u102 102)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4932,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z5488,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2920,Z6056,Z2920,Z2920⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4343,(R (R Z7612 u35 35) u99 99),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5068 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2286 76),(R Z5584 u93 93),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6360,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z625,Z4460,Z625,Z625⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5162 u84 84),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2477 u64 64),(R Z5689 u117 117),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3524,Z6759,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7048,(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z4654,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,(R Z5421 u93 93),Z1977,Z1977⟩,⟨(R Z2743 u61 61),Z5838,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4164 u84 84),(R Z7361 u28 28),(R u71 Z329 71)⟩,⟨Z1112,(R (R Z4975 u93 93) u117 117),Z1112,Z1112⟩,⟨Z2173,(R Z5513 u93 93),Z2173,Z2173⟩,⟨(R u121 Z2954 121),(R (R Z6144 u35 35) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,(R Z4376 u93 93),Z7674,Z493⟩,⟨Z1376,(R Z5100 u84 84),Z1376,Z1376⟩,⟨Z2334,(R Z5606 u102 102),Z2334,Z2334⟩,⟨Z3335,Z6452,Z3335,Z3335⟩⟩,⟨⟨Z677,Z4508,Z677,Z677⟩,⟨Z1729,(R (R Z5183 u84 84) u117 117),Z1729,Z1729⟩,⟨Z2501,(R (R Z5713 u102 102) u117 117),Z2501,Z2501⟩,⟨Z3610,Z6815,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3918 u93 93),(R (R Z7153 u35 35) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z4687,Z940,Z940⟩,⟨Z2036,Z5438,Z2036,Z2036⟩,⟨(R u126 Z2816 126),Z5874,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4204,(R Z7448 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5005 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2238,(R (R Z5532 u93 93) u102 102),Z2238,Z2238⟩,⟨(R u57 Z3021 57),Z6216,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4407 u93 93) u117 117),(R (R (R Z7750 u28 28) u35 35) u99 99),(R u76 Z575 76)⟩,⟨(R u90 Z1433 90),(R Z5121 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2367 62),Z5636,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3388,(R Z6548 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R Z4547 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1829,(R Z5223 u93 93),Z1829,Z1829⟩,⟨Z2585,(R Z5745 u102 102),Z2585,Z2585⟩,⟨Z3677,Z6859,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,Z6955,(R u1 Z14 1)⟩,⟨(R Z779 u12 12),Z4583,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1873,(R Z5254 u117 117),Z1873,Z1873⟩,⟨(R u52 Z2669 52),Z5777,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4103,Z7271,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z989 52),(R Z4911 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R Z2080 u102 102),Z5466,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u52 Z2879 52),Z6012,(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4319,Z7553,(R u65 Z422 65)⟩,⟨Z1223,Z5045,Z1223,Z1223⟩,⟨Z2274,(R Z5566 u93 93),Z2274,Z2274⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6300,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4442,Z7841,(R u76 Z595 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2448 u127 127),(R Z5668 u117 117),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3469,Z6685,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R Z7000 u28 28),(R u65 Z30 65)⟩,⟨Z811,Z4628,Z811,Z811⟩,⟨Z1925,Z5290,Z1925,Z1925⟩,⟨(R u52 Z2685 52),(R Z5812 u117 117),(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4140 u84 84),(R (R Z7336 u35 35) u99 99),(R u7 Z316 7)⟩,⟨Z1079,Z4953,Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z5496,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2927 u116 116),(R (R Z6076 u35 35) u99 99),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u76 Z470 76),Z4352,(R (R Z7617 u35 35) u99 99),(R u76 Z470 76)⟩,⟨(R u90 Z1316 90),(R (R Z5088 u84 84) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2295,Z5591,Z2295,Z2295⟩,⟨(R u126 Z3301 126),Z6384,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4471 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1658 u94 94),(R Z5167 u84 84),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2484,Z5695,Z2484,Z2484⟩,⟨Z3533,(R Z6783 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R (R Z7061 u35 35) u99 99),(R u65 Z64 65)⟩,⟨Z877,Z4662,Z877,Z877⟩,⟨(R u7 Z1992 7),(R Z5425 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2774 62),(R Z5848 u117 117),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4172 u84 84),Z7383,(R u71 Z333 71)⟩,⟨(R Z1126 u94 94),(R Z4987 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2185 u122 122),(R (R Z5517 u93 93) u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2958 121),Z6156,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4384 u93 93),(R Z7693 u28 28),(R Z518 u12 12)⟩,⟨(R Z1389 u95 95),(R (R Z5106 u84 84) u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2345,Z5614,Z2345,Z2345⟩,⟨Z3353,Z6472,Z3353,Z3353⟩⟩,⟨⟨Z682,(R Z4523 u102 102),Z682,Z682⟩,⟨Z1746,(R (R Z5188 u84 84) u117 117),Z1746,Z1746⟩,⟨Z2505,(R Z5726 u102 102),Z2505,Z2505⟩,⟨Z3618,(R (R Z6822 u35 35) u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z160,(R Z4052 u84 84),Z7183,Z160⟩,⟨Z958,Z4699,Z958,Z958⟩,⟨Z2047,Z5444,Z2047,Z2047⟩,⟨(R u63 Z2830 63),Z5906,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4214,(R (R Z7470 u35 35) u99 99),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5010 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R (R Z5537 u93 93) u102 102),Z2242,Z2242⟩,⟨(R u57 Z3032 57),Z6236,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4414 u93 93),(R Z7759 u28 28),(R u76 Z579 76)⟩,⟨(R u31 Z1450 31),(R Z5125 u84 84),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u126 Z2384 126),(R Z5643 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3415,(R (R Z6604 u35 35) u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),Z4557,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,(R Z5229 u93 93),Z1833,Z1833⟩,⟨(R (R Z2608 u116 116) u122 122),Z5753,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3692,(R (R Z6866 u35 35) u99 99),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z6971,(R u1 Z18 1)⟩,⟨(R u76 Z785 76),Z4596,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1885,(R Z5259 u102 102),Z1885,Z1885⟩,⟨(R u52 Z2673 52),(R Z5792 u117 117),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z268,Z4112,(R (R Z7277 u35 35) u99 99),Z268⟩,⟨Z1032,(R Z4916 u84 84),Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z5474,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,Z6028,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R Z4328 u102 102),(R (R Z7581 u35 35) u99 99),(R u65 Z430 65)⟩,⟨(R Z1230 u84 84),Z5054,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2278 76),(R Z5572 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6312 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,Z4447,Z599,Z599⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z5150 u84 84),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R Z2452 u127 127),Z5674,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3498,Z6708,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R (R Z7017 u35 35) u99 99),(R u65 Z34 65)⟩,⟨(R u1 Z828 1),(R Z4636 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1936,Z5304,Z1936,Z1936⟩,⟨Z2722,Z5821,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4148 u84 84) u102 102),Z7340,(R u71 Z320 71)⟩,⟨Z1097,Z4960,Z1097,Z1097⟩,⟨Z2151,Z5501,Z2151,Z2151⟩,⟨(R u57 Z2935 57),Z6088,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4363,Z7639,(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5092 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2310,Z5596,Z2310,Z2310⟩,⟨(R u126 Z3305 126),Z6408,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4484,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5173 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,Z5700,Z2489,Z2489⟩,⟨Z3548,Z6795,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R (R Z7075 u35 35) u99 99),(R u65 Z68 65)⟩,⟨(R u90 Z907 90),Z4667,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u71 Z2012 71),(R Z5429 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2783 62),Z5855,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4182 u84 84),Z7391,(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z4992,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,(R Z5522 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2962 121),Z6176,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4392 u93 93),(R (R Z7717 u35 35) u99 99),(R u76 Z525 76)⟩,⟨(R Z1393 u95 95),(R (R Z5110 u84 84) u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 Z2351 62),Z5622,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z6496 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z693,(R Z4531 u102 102),Z693,Z693⟩,⟨Z1758,Z5210,Z1758,Z1758⟩,⟨(R u57 Z2518 57),(R (R Z5734 u102 102) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z6836,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4068 u93 93),(R (R Z7195 u35 35) u99 99),(R Z166 u12 12)⟩,⟨(R Z967 u84 84),(R Z4711 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2054,Z5449,Z2054,Z2054⟩,⟨Z2837,Z5956,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z369 71),Z4228,(R Z7491 u28 28),(R u71 Z369 71)⟩,⟨(R Z1177 u95 95),Z5018,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2247,(R Z5548 u93 93),Z2247,Z2247⟩,⟨(R u121 Z3058 121),Z6252,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z583 76),Z4423,(R (R Z7798 u35 35) u99 99),(R u76 Z583 76)⟩,⟨(R Z1472 u61 61),(R Z5130 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2396 u102 102),(R Z5648 u117 117),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3425,(R (R Z6633 u35 35) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4562,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u52 Z1837 52),Z5235,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2613,Z5758,Z2613,Z2613⟩,⟨Z3708,(R (R Z6894 u35 35) u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,Z6978,(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R Z4607 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1895,(R Z5263 u102 102),Z1895,Z1895⟩,⟨(R u52 Z2677 52),(R Z5798 u117 117),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z294,(R Z4122 u84 84),(R Z7297 u28 28),Z294⟩,⟨Z1049,(R Z4923 u93 93),Z1049,Z1049⟩,⟨(R u57 Z2097 57),Z5482,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2907,Z6041,Z2907,Z2907⟩⟩,⟨⟨Z447,Z4336,(R Z7593 u28 28),Z447⟩,⟨(R Z1234 u84 84),(R Z5061 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2282,(R Z5578 u93 93),Z2282,Z2282⟩,⟨(R u126 Z3201 126),Z6340,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z618,Z4452,Z618,Z618⟩,⟨(R u31 Z1614 31),(R Z5155 u84 84),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2461,Z5678,Z2461,Z2461⟩,⟨Z3517,(R (R Z6724 u35 35) u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,Z7027,(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z4643,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1947,Z5310,Z1947,Z1947⟩,⟨Z2735,Z5829,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R Z4156 u84 84),(R Z7356 u28 28),(R u71 Z325 71)⟩,⟨Z1102,(R (R Z4968 u93 93) u102 102),Z1102,Z1102⟩,⟨Z2162,(R Z5509 u93 93),Z2162,Z2162⟩,⟨(R u57 Z2940 57),Z6108,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4371 u93 93),(R Z7651 u28 28),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1341,(R Z5096 u84 84),Z1341,Z1341⟩,⟨(R Z2319 u61 61),(R Z5602 u102 102),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3323,Z6432,Z3323,Z3323⟩⟩,⟨⟨Z657,Z4495,Z657,Z657⟩,⟨Z1712,(R Z5178 u84 84),Z1712,Z1712⟩,⟨Z2495,(R Z5709 u102 102),Z2495,Z2495⟩,⟨Z3594,Z6807,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R (R (R Z7130 u28 28) u35 35) u99 99),Z88⟩,⟨(R Z913 u84 84),(R Z4679 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),Z5434,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2790 62),(R Z5863 u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4197 u93 93),(R (R Z7437 u35 35) u99 99),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z4999,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2215 u35 35),(R Z5526 u93 93),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6192,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z538,(R Z4400 u93 93),Z7731,Z538⟩,⟨(R u76 Z1426 76),(R (R Z5116 u84 84) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2360 62),Z5627,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,Z6520,Z3382,Z3382⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4539 u102 102) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1762,Z5216,Z1762,Z1762⟩,⟨(R u121 Z2547 121),(R Z5740 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,(R Z6844 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z194,Z4074,(R Z7238 u28 28),Z194⟩,⟨Z973,Z4722,Z973,Z973⟩,⟨Z2064,(R Z5454 u102 102),Z2064,Z2064⟩,⟨Z2858,Z5972,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z392 1),(R Z4240 u117 117),(R Z7502 u28 28),(R u1 Z392 1)⟩,⟨Z1197,Z5030,Z1197,Z1197⟩,⟨Z2254,(R Z5556 u93 93),Z2254,Z2254⟩,⟨Z3071,(R (R Z6268 u35 35) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z587 76),Z4431,(R (R Z7819 u35 35) u99 99),(R u76 Z587 76)⟩,⟨(R u62 Z1515 62),(R (R Z5134 u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2407 63),(R Z5658 u102 102),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3443,(R (R Z6644 u35 35) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4570,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1859,Z5241,Z1859,Z1859⟩,⟨(R (R Z2660 u99 99) u116 116),Z5766,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3718,Z6920,Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33814 ok33814)
