import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s29344 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116557561364508) (lf 155653) (lf 155653)) (node (lf 1450149) (lf 1035947767908483100) (lf 1450149) (lf 1450149)) (node (lf 1062970472097415308) (lf 981890277923536960) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762097385646) (lf 7969669054559328321544) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1155085) (lf 1035951068658057312) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491191824) (lf 9150593961442522431532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 1080983764853276758) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056429) (lf 122055186694156) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283283) (lf 8633941001194523066392) (lf 117110136283283) (lf 117110136283283)) (node (lf 532533) (lf 8265123228703135580212) (lf 532533) (lf 532533)) (node (lf 123710025195727) (lf 1130494775062216712) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 7453367401470543560740) (lf 3326235) (lf 3326235))) (node (node (lf 15100747921) (lf 1116991671687872540) (lf 15100747921) (lf 15100747921)) (node (lf 1630279) (lf 8855473083357955145782) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1130500274902138922) (lf 1892581) (lf 1892581)) (node (lf 3424613) (lf 882809985938522174) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 1035922481624170540) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 1080992560946429980) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714439) (lf 9372026958916594040896) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 7453277314084833198088) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 1026904284635299864) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 8486322028001467220020) (lf 3691421747) (lf 3691421747)) (node (lf 5973401625) (lf 1144046255204073558) (lf 5973401625) (lf 5973401625)) (node (lf 1148555360443678910) (lf 108861583835156) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 84023517546408279848181766) (lf 981868287690981400) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140200686117047) (lf 9372026952319524274228) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305049) (lf 1130507969470382092) (lf 15101305049) (lf 15101305049)) (node (lf 3211569) (lf 8191327237512327004198) (lf 3211569) (lf 3211569))) (node (node (lf 15235063971) (lf 116553870163996) (lf 15235063971) (lf 15235063971)) (node (lf 5436399625) (lf 112155958018106) (lf 5436399625) (lf 5436399625)) (node (lf 131407546245323) (lf 1130534360165761072) (lf 131407546245323) (lf 131407546245323)) (node (lf 3375473) (lf 8191327255104513048646) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630814725) (lf 1008906381149601846) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 819749694074175532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839151171) (lf 9150666036628746534988) (lf 5839151171) (lf 5839151171)) (node (lf 2040053) (lf 8191210127429340741640) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 7822230218754297856024) (lf 9731940489) (lf 9731940489)) (node (lf 1098977826827436180) (lf 7527136372163099492404) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866671256) (lf 9372063002007264231514) (lf 123159866671256) (lf 123159866671256)) (node (lf 3383707) (lf 108861718052886) (lf 3383707) (lf 3383707))) (node (node (lf 84122774184073) (lf 8855464059666025971736) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 8412580088802280210486) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 1130514567211335702) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227975) (lf 118759067680816) (lf 3227975) (lf 3227975))) (node (node (lf 15369281699) (lf 1053947873035026460) (lf 15369281699) (lf 15369281699)) (node (lf 113813212455107) (lf 1026940568519524410) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676941) (lf 138001460625470) (lf 15906676941) (lf 15906676941)) (lf 3473785))) (node (node (node (lf 581639) (lf 1053947875249963072) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 1080958476085575724) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785941) (lf 8634085149367948017748) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130791) (lf 7453160222693544607756) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 8855256894083166552088) (lf 10403111059) (lf 10403111059)) (node (lf 855784546461073558) (lf 9150503893848021368884) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305051) (lf 9371999957110039068772) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 10335420442) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 1053936877918584860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6778691653) (lf 9371900852629469298742) (lf 6778691653) (lf 6778691653)) (node (lf 65428391780391) (lf 16845668388) (lf 65428391780391) (lf 65428391780391)) (node (lf 3424597) (lf 111063962566726) (lf 3424597) (lf 3424597))) (node (node (lf 10846928735012479320070) (lf 1026937269984591900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 1080992560946430010) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090831) (lf 138004682096720) (lf 132507192090831) (lf 132507192090831)) (lf 810731505138958360)))) (node (node (node (node (lf 286739) (lf 123154362794012) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1053965465221333020) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1053947873035206720) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713616) (lf 90169080578056) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 81000834017446539126980612) (lf 1144037459715145824) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 8634112148975479734316) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511405016791359471638) (lf 1053965465221333078) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1941725) (lf 7453367388276404027404) (lf 1941725) (lf 1941725))) (node (node (lf 117110136283269) (lf 8265060162915189489688) (lf 117110136283269) (lf 117110136283269)) (node (lf 434205) (lf 9371927873127721943092) (lf 434205) (lf 434205)) (node (lf 123160269373646) (lf 16845438984) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162407) (lf 96768163708966) (lf 3162407) (lf 3162407))) (node (node (lf 15033630864) (lf 918834384642424860) (lf 15033630864) (lf 15033630864)) (node (lf 56630687948871) (lf 9372026953419035902006) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081637) (lf 1130512369530224682) (lf 16712081637) (lf 16712081637)) (node (lf 3408231) (lf 972881979022901310) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 98965375107124) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1144046255204073500) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 9371900864724097204300) (lf 6510223437) (lf 6510223437)) (node (lf 2007219) (lf 107761266884616) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 1116976278524887064) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 864790088797077556) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 8855446081551400173658) (lf 8120901717) (lf 8120901717)) (node (lf 3187075) (lf 122055723565076) (lf 3187075) (lf 3187075))) (node (node (lf 83573018345606) (lf 1080947480969527320) (lf 83573018345606) (lf 83573018345606)) (node (lf 139650863194294) (lf 100061329965110) (lf 139650863194294) (lf 139650863194294)) (node (lf 7181475939) (lf 1130525561656688652) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 108863060230186) (lf 3391797) (lf 3391797))) (node (node (lf 12013887651) (lf 125351036928028) (lf 12013887651) (lf 12013887651)) (node (lf 5973254153) (lf 1008922871206674490) (lf 5973254153) (lf 5973254153)) (node (lf 9224444023324234498250) (lf 16845946950) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3482023) (lf 1071975465952673872) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 112159246352442) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 8412535047308448284716) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 1026937269984608340) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 8191237149027105013768) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 8412526029114077249560) (lf 11879456905) (lf 11879456905)) (node (lf 30239992635415) (lf 8486367063997741006900) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 9150612004428334268512) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 122055857782806) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507017) (lf 9150666008041444212760) (lf 119307280507017) (lf 119307280507017)) (node (lf 13624729795) (lf 9150449851752004452406) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 1130534358420930582) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 972874282441506864) (lf 3490121) (lf 3490121))) (node (node (lf 12148121765) (lf 954875276826345500) (lf 12148121765) (lf 12148121765)) (node (lf 129206375243971) (lf 1144034160575987770) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 138001863278660) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 1630343) (lf 1117009264881107028) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 8855301941074556616748) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 8855464092651374805076) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 91268860657676) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 83568655548440) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 8412670159695316156468) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305037) (lf 9150639029324633423974) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 972862187813601306) (lf 3277077) (lf 3277077))) (node (node (lf 14631002250) (lf 819754091852234780) (lf 14631002250) (lf 14631002250)) (node (lf 125907840311491) (lf 1053942375477067830) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400238163494748198) (lf 1130525563267301412) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424599) (lf 130855172161606) (lf 3424599) (lf 3424599))) (node (node (lf 88859811120685952352403462) (lf 1117009263874179100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495237412451287052) (lf 1144046255204073530) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735727) (lf 76974940848136) (lf 140203907735727) (lf 140203907735727)) (lf 1035911486239457304)))) (node (node (node (node (lf 1106053) (lf 125351036682251) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 1035953265466703900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 9371927879724791709760) (lf 7449731147) (lf 7449731147)) (node (lf 16175194289) (lf 7969741112153366380552) (lf 16175194289) (lf 16175194289))) (node (node (lf 774698310208405636) (lf 1117024658312331376) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 9371999926323713490988) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 1080989262411497558) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640414) (lf 82473304375316) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954862087049461892) (lf 8043735262827291246616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 8486529193584326639668) (lf 69823350956091) (lf 69823350956091)) (node (lf 139652943790286) (lf 137997836746760) (lf 139652943790286) (lf 139652943790286)) (node (lf 3309863) (lf 111061815083046) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 1026920777309929500) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 105558888153146) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549855972) (lf 1130525563669954602) (lf 136355549855972) (lf 136355549855972)) (node (lf 3391851) (lf 7969885260326791331908) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 1116991672695062580) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 7822230229749414133804) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096337) (lf 1144026463994560588) (lf 7584096337) (lf 7584096337)) (node (lf 2023603) (lf 118756383326216) (lf 2023603) (lf 2023603))) (node (node (lf 927837190414745734) (lf 7822194189957278826520) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1482805) (lf 981883680853540916) (lf 1482805) (lf 1482805)) (node (lf 6510288921) (lf 8634112174264247173210) (lf 6510288921) (lf 6510288921)) (node (lf 3252619) (lf 7969885233938512265236) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 8634058094784834912280) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 1053942375476838454) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 137998642053140) (lf 7181459523) (lf 7181459523)) (node (lf 3211583) (lf 122057199960106) (lf 3211583) (lf 3211583))) (node (node (lf 55528357404707) (lf 136347495383068) (lf 55528357404707) (lf 55528357404707)) (node (lf 1477229061658411016) (lf 1144030862041055290) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 9224444022773874507946) (lf 2056272) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3473779))) (node (node (node (lf 11074183301) (lf 126450682773515) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 918828887084318764) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 1117009263874195540) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147447) (lf 909801896888844296) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 9150395792063801491480) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 9371810779537410097204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 9371981940512506298464) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260685) (lf 7969876227838769135638) (lf 3260685) (lf 3260685))) (node (node (lf 14563877001) (lf 94561892663324) (lf 14563877001) (lf 14563877001)) (node (lf 15235375299) (lf 9150503894947532996662) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 1130507970409906202) (lf 15906676933) (lf 15906676933)) (node (lf 3293515) (lf 12751339582) (lf 3293515) (lf 3293515))) (node (node (lf 15369412773) (lf 1026932871938015260) (lf 15369412773) (lf 15369412773)) (node (lf 129207314768067) (lf 1035953265466703930) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324327) (lf 138001997496390) (lf 69826438324327) (lf 69826438324327)) (lf 3408255))) (node (node (node (lf 106507) (lf 131950455947350) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 8265096202707324796972) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 9371981933915436531796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 25233924214) (lf 96766418878476) (lf 25233924214) (lf 25233924214))) (node (node (lf 46731190542357) (lf 1053925882802421784) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959775259) (lf 9150539922645040398388) (lf 3959775259) (lf 3959775259)) (node (lf 53332690034775) (lf 9372026982006338224234) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 7969759141945038684196) (lf 3277079) (lf 3277079))) (node (node (lf 1946329101) (lf 954862082686615580) (lf 1946329101) (lf 1946329101)) (node (lf 125907840311429) (lf 8412724203990356328502) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 16443031590) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 14496235600) (lf 3318163) (lf 3318163))) (node (node (lf 15503646887) (lf 125351037157404) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 8633995066380284166208) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485263) (lf 7969624018563054534664) (lf 140203773485263) (lf 140203773485263)) (lf 98959536390155)))) (node (node (node (node (lf 1597573) (lf 810742500255236140) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 1144039658134208540) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 8855464081656258527296) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 765686708812726280) (lf 974931) (lf 974931))) (node (node (lf 918828891447050372) (lf 83566776254488) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460881) (lf 7527091336166825705524) (lf 12953460881) (lf 12953460881)) (node (lf 6510288983) (lf 1144040757645852758) (lf 6510288983) (lf 6510288983)) (node (lf 140204310388927) (lf 91269397528596) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447000599) (lf 8634031073187070640152) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705567) (lf 8855473082258443518004) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457315920) (lf 1130485979237498892) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244331) (lf 130853024677926) (lf 3244331) (lf 3244331))) (node (node (lf 3422904355) (lf 1116992771199516700) (lf 3422904355) (lf 3422904355)) (node (lf 5436399685) (lf 1035933474257109050) (lf 5436399685) (lf 5436399685)) (node (lf 1630363545429098570) (lf 1130512369932877872) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3244399) (lf 8191327254005001420868) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483134469) (lf 954863182198259723) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 8633886968994110799916) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 8855464088253328293964) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 7305766411889671651336) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 9150359763266782461976) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 1053941275965210676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622493337) (lf 9150639022727563657306) (lf 123709622493337) (lf 123709622493337)) (node (lf 3350935) (lf 91269531746326) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 8855446045267516456984) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953567408) (lf 7527136373262611120182) (lf 12953567408) (lf 12953567408)) (node (lf 15369789603) (lf 16845553686) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 107763951239216) (lf 3440961) (lf 3440961))) (node (node (lf 10773348927599370608674) (lf 105558888153116) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 99739700883462732043010058) (lf 128649974693946) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 16846274670) (lf 15906726061) (lf 15906726061)) (lf 3375481))) (node (node (node (lf 1105927) (lf 981890277923356679) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 1008900880973905964) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 8855419056655101018196) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798679) (lf 1071931485487497224) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 7822239225953552613400) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8265060178308352278580) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 9372063005305799114848) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 104463939911706) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 94563771711516) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412128323) (lf 8486457137089800208438) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074083391570215076) (lf 1130525562596212762) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178833) (lf 13153992772) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565637) (lf 1117004865827602460) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058123378647646346) (lf 1053968763756265530) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110621361578709332567638062) (lf 1130525565817438282) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 100064618266635))) (node (node (node (lf 1155211) (lf 1053962166686400519) (lf 1155211) (lf 1155211)) (node (lf 62125695672337) (lf 1116987273641639980) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775720983) (lf 9372026969911710318676) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905708437720) (lf 108861046964236) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 83418980732527781374738436) (lf 864774697110732824) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532539) (lf 1026919677798563892) (lf 532539) (lf 532539)) (node (lf 53332690001951) (lf 1130484879457419272) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162395) (lf 11006509092) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 1026919677798285340) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 8634103147273783115830) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 1130514568285077542) (lf 15503777959) (lf 15503777959)) (node (lf 3490145) (lf 130856380121176) (lf 3490145) (lf 3490145))) (node (node (lf 11879637129) (lf 136347495612444) (lf 11879637129) (lf 11879637129)) (node (lf 990904631520952460) (lf 8412670166292385923136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372026984762366017742) (lf 5682272789415183171592) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 9328607260))))) (node (node (node (node (node (lf 286725) (lf 9060401180) (lf 286725) (lf 286725)) (node (lf 1351817) (lf 1117012562409111580) (lf 1351817) (lf 1351817)) (node (lf 1695823) (lf 1008911876090413120) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 84671522357256) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 42334217805837) (lf 1053965467167572064) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333678096) (lf 9371954890327439704108) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65426780905495) (lf 1117012562409111638) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056413) (lf 130851279847436) (lf 2056413) (lf 2056413))) (node (node (lf 99516071190661) (lf 9371810764144247308312) (lf 99516071190661) (lf 99516071190661)) (node (lf 532525) (lf 8412697181293080428596) (lf 532525) (lf 532525)) (node (lf 140202833862875) (lf 1130496974085505032) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178789) (lf 7969876235535350530084) (lf 3178789) (lf 3178789))) (node (node (lf 15101075609) (lf 1144013269854748700) (lf 15101075609) (lf 15101075609)) (node (lf 6912860231) (lf 9371981917422762115126) (lf 6912860231) (lf 6912860231)) (node (lf 16712081639) (lf 16845717546) (lf 16712081639) (lf 16712081639)) (node (lf 3457381) (lf 891817185193279550) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 1053936880133685292) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1117021358502264860) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 9372062987713613070400) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 7969786148149640167432) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 1035911484024258584) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 8633895980591412068404) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 1144050653250650198) (lf 66526426882073) (lf 66526426882073)) (node (lf 1148555360443547838) (lf 111060607123476) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 84023517546408279781031942) (lf 1008889885857857560) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117039) (lf 864791188308705334) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709958095064) (lf 1130512367516958732) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244337) (lf 96768432144426) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 5771837468) (lf 11476983971) (lf 11476983971)) (node (lf 5973270537) (lf 981896874993221690) (lf 5973270537) (lf 5973270537)) (node (lf 131407411962059) (lf 16845881406) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408241) (lf 8781623065464292442182) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9463472261) (lf 1035927978913873974) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 7084369473998944649260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839151123) (lf 9372062994310682837068) (lf 5839151123) (lf 5839151123)) (node (lf 2007269) (lf 7453367386077380771848) (lf 2007269) (lf 2007269))) (node (node (lf 1187981) (lf 810731501582188568) (lf 1187981) (lf 1187981)) (node (lf 134152566636692) (lf 7822284277342989189172) (lf 134152566636692) (lf 134152566636692)) (node (lf 136354006204568) (lf 8486529217773582450784) (lf 136354006204568) (lf 136354006204568)) (node (lf 3178761) (lf 111060741341206) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507029) (lf 8855473066865280729112) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 8486367065097252634678) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 137998776270870) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 130853695766576) (lf 3260743) (lf 3260743))) (node (node (lf 99517413499043) (lf 1080969471201902620) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410416455883) (lf 1035947767908483130) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 1130525565012131902) (lf 15906676909) (lf 15906676909)) (lf 3506553))) (node (node (node (lf 1122439) (lf 981896878281670732) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 1116987273641410604) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 8855446078252865290324) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 9371765728147973521432) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 954862082821095476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853205) (lf 9150666049822886068324) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 118757591285786) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897477251082) (lf 1080958476085461020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6778560517) (lf 981884780365398070) (lf 6778560517) (lf 6778560517)) (node (lf 61029808136231) (lf 1130507971080994852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 13288210502) (lf 3473749) (lf 3473749))) (node (node (lf 10847144907794593103878) (lf 1035944469373550620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 1117021358502264890) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090799) (lf 1130525566756962392) (lf 132507192090799) (lf 132507192090799)) (lf 954846693215076376)))) (node (node (node (node (lf 548883) (lf 123151744991243) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 1080987063388209180) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 1080969471202082880) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713584) (lf 6272640657369000624136) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 81000834017453136398098442) (lf 1053968763756265479) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12953460911) (lf 8855473077860397006892) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215052822) (lf 1080987063388209238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 137455329968348) (lf 882782498147827724) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 810731505810817156) (lf 8412634115505134338072) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 368669) (lf 8412724202890844700724) (lf 368669) (lf 368669)) (node (lf 139653010940122) (lf 1130507969201946632) (lf 139653010940122) (lf 139653010940122)) (node (lf 3211559) (lf 104464745218086) (lf 3211559) (lf 3211559))) (node (node (lf 15033958552) (lf 954863182198259740) (lf 15033958552) (lf 15033958552)) (node (lf 98531217821735768159698950) (lf 9372062982216054931510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974501) (lf 1130514568553513002) (lf 1974501) (lf 1974501)) (node (lf 3424615) (lf 999903577189777470) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 954862086377865268) (lf 1597603) (lf 1597603)) (node (lf 3020251173) (lf 810742494819418156) (lf 3020251173) (lf 3020251173)) (node (lf 7583965261) (lf 981896874993303628) (lf 7583965261) (lf 7583965261)) (node (lf 2056439) (lf 108860778528776) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 1143997876691763224) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 918833285130829876) (lf 12282388643) (lf 12282388643)) (node (lf 5973385241) (lf 9150593986731289870426) (lf 5973385241) (lf 5973385241)) (node (lf 3195139) (lf 130851816718356) (lf 3195139) (lf 3195139))) (node (node (lf 819738705199775878) (lf 1116976278525362200) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 139650863194286) (lf 981884780365168694) (lf 139650863194286) (lf 139650863194286)) (node (lf 6778806339) (lf 1130534357749841932) (lf 6778806339) (lf 6778806339)) (node (lf 3359031) (lf 111062083518506) (lf 3359031) (lf 3359031))) (node (node (lf 15235113123) (lf 126450682773532) (lf 15235113123) (lf 15235113123)) (node (lf 5973352457) (lf 1035944469373550650) (lf 5973352457) (lf 5973352457)) (node (lf 9224444023324234498218) (lf 16443326538) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506545))) (node (node (node (lf 10000375941) (lf 112159514787898) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 8486322023603420708908) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1035944469373567060) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 7453376393276635529224) (lf 8523817079) (lf 8523817079))) (node (node (lf 1450129) (lf 8486313005409049673752) (lf 1450129) (lf 1450129)) (node (lf 34638307581975) (lf 8633941016587685855284) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 9371972933313251541088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 130851950936086) (lf 3178765) (lf 3178765))) (node (node (lf 10268876937) (lf 9372062965723380514840) (lf 10268876937) (lf 10268876937)) (node (lf 14161600707) (lf 918834385313693750) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 1130494776270176282) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 8191327243009885143088) (lf 3195211) (lf 3195211))) (node (node (lf 11611185285) (lf 112155958018076) (lf 11611185285) (lf 11611185285)) (node (lf 129207314784459) (lf 1026943867054456890) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 1130525565414785092) (lf 62129856929895) (lf 62129856929895)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 119855827861590) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 9150449846254446313516) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 9150611997831264501844) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050661371723958) (lf 93467883945996) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 7748434236364146507923) (lf 981868287690752024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 8486457135990288580660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 9150666050922397696102) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 1071941381092147226) (lf 3162391) (lf 3162391))) (node (node (lf 119857170497674) (lf 98959939239964) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377182403) (lf 1080963973643943990) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012120989734) (lf 1130534359360454692) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490135) (lf 13556645962) (lf 3490135) (lf 3490135))) (node (node (lf 12282290339) (lf 1144030862041055260) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920055308) (lf 1144050653250650170) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773485287) (lf 7231754255613330292744) (lf 140203773485287) (lf 140203773485287)) (lf 1080947482513244184)))) (node (node (node (node (lf 1138821) (lf 126450682527755) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 1053967664244621340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 8412724209487914467392) (lf 6375989319) (lf 6375989319)) (node (lf 16175177905) (lf 8781397851398063046664) (lf 16175177905) (lf 16175177905))) (node (node (lf 918813498284261508) (lf 774702701744455704) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686381) (lf 9150666019036560490540) (lf 16174686381) (lf 16174686381)) (node (lf 5973401685) (lf 1117018059967332438) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884563640382) (lf 7969669061156398088212) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087250813060) (lf 8265096191712208519192) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823350956087) (lf 8855464075059188760628) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1130522262853320712) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 11140726822) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 1035927976698888220) (lf 2617548835) (lf 2617548835)) (node (lf 126457193447558) (lf 981890277923356730) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925227) (lf 1130534359763107882) (lf 1925227) (lf 1925227)) (node (lf 3441003) (lf 8191246189211708604484) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 100064886734902) (lf 2483101701) (lf 2483101701)) (node (lf 3288702989) (lf 810742496698466348) (lf 3288702989) (lf 3288702989)) (node (lf 6510223377) (lf 8265123241897275113548) (lf 6510223377) (lf 6510223377)) (node (lf 2056419) (lf 122054918258696) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 774702704563159064) (lf 1187857) (lf 1187857)) (node (lf 3557187621) (lf 1008905279020417076) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769369) (lf 8855473103149164445786) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260675) (lf 972858889278717972) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 9150566928849641881624) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592305) (lf 1080963973643714614) (lf 4362592305) (lf 4362592305)) (node (lf 15504023779) (lf 1130488178931875862) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 130853293113386) (lf 3277119) (lf 3277119))) (node (node (lf 55528894341157) (lf 139646432919580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 119852807929914) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 16443441240) (lf 16175177963) (lf 16175177963)) (lf 3506547))) (node (node (node (lf 13221666949) (lf 128652189450298) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 954857684640153644) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1144030862041071700) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 7969903241739952013320) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 9371756720948718764056) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 7822338320538517733428) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 9371999954911015813216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 7969885235038023893014) (lf 3293453) (lf 3293453))) (node (node (lf 972861642219094152) (lf 864785690750451740) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8338874188302428700867) (lf 954863182332723254) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 1130512368456482842) (lf 15906676901) (lf 15906676901)) (node (lf 3342667) (lf 118760007204926) (lf 3342667) (lf 3342667))) (node (node (lf 15369281669) (lf 1035940071326973980) (lf 15369281669) (lf 15369281669)) (node (lf 8043708269824413548682) (lf 1080989262411497530) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833871) (lf 1130525565549002822) (lf 61030076833871) (lf 61030076833871)) (lf 3441023))) (node (node (node (lf 221195) (lf 131950724382806) (lf 221195) (lf 221195)) (node (lf 8781505959783715651750) (lf 9150539918246993887276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 8855491114249139077204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 792710505600253964) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46732801155093) (lf 1080947480969297944) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115755) (lf 9371900851529957670964) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701915) (lf 9372063010803357253738) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 96768029491236) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 98961818288156) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 8855446061760190873654) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 16845684774) (lf 16040911047) (lf 16040911047)) (node (lf 3375457) (lf 14898937936) (lf 3375457) (lf 3375457))) (node (node (lf 8486322024707295297670) (lf 126450683002908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 9150503900445091135552) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485231) (lf 81372987424776) (lf 140203773485231) (lf 140203773485231)) (lf 98965375057948)))) (node (node (node (node (lf 1204359) (lf 94561892663303) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 1053968763756265500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 9371972915721065496640) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 7969759126551875895304) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 864774695634042904) (lf 647185) (lf 647185)) (node (lf 16174817457) (lf 7822239241346715402292) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769431) (lf 1080992560946430038) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310257855) (lf 6494019607249497178132) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84022336846697872777953286) (lf 8855392002071987912728) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 9150620987438333214772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556769360) (lf 1130488178260787212) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260715) (lf 7231979452087373643814) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 1144014369366392860) (lf 11208532131) (lf 11208532131)) (node (lf 5973270597) (lf 1053947873035026490) (lf 5973270597) (lf 5973270597)) (node (lf 1630363545429098538) (lf 1130514568956166192) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3285391) (lf 8781623064364780814404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 100064618528822) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 8855247897879028072492) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 9150611993433217990732) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7453340364479616499720) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 6715425574329711493144) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 1080962874132086836) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762026649) (lf 9371999951612480929882) (lf 136903762026649) (lf 136903762026649)) (node (lf 3482023) (lf 93468555034646) (lf 3482023) (lf 3482023))) (node (node (lf 1261056275853262868) (lf 9150593950447406153752) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1597507) (lf 7822284278442500816950) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 1130507970141470742) (lf 15772475619) (lf 15772475619)) (node (lf 3457347) (lf 108863462883376) (lf 3457347) (lf 3457347))) (node (node (lf 10773348923200854310916) (lf 1008911876090232860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 131948912230458) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 1130511271360757822) (lf 16175177957) (lf 16175177957)) (lf 3408249))) (node (node (node (lf 73735) (lf 981890281211904064) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 1026915279751823404) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 9371927890719907987540) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798647) (lf 8191327221019652587528) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 8412535036313332006936) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 8412634130898297126964) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 8855473108646722584676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 107762474844186) (lf 3244303) (lf 3244303))) (node (node (lf 32437673615379) (lf 1008900880973791260) (lf 32437673615379) (lf 32437673615379)) (node (lf 55531042021443) (lf 8634031089679745056822) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1130534358689366042) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 118760409858116) (lf 3342673) (lf 3342673))) (node (node (lf 8412526040113556504708) (lf 116554004594716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634058124478159274122) (lf 1080990361923141690) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332299202606) (lf 1130534361910591562) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 112159246352395))) (node (node (node (lf 1269899) (lf 1144034161180262490) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 1144008871808516140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 1008926169741606998) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 111060070252556) (lf 2089211) (lf 2089211))) (node (node (lf 83418980840614172431630340) (lf 8043645190834743672856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 483381) (lf 1035926877187522612) (lf 483381) (lf 483381)) (node (lf 69825364451415) (lf 1130485978969063432) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 118758262374436) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 1035926877187244060) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 8855464076158700388406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143297191) (lf 137999850012710) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 130856782774366) (lf 3514795) (lf 3514795))) (node (node (lf 1450151) (lf 139646433148956) (lf 1450151) (lf 1450151)) (node (lf 1062962225558880396) (lf 8486457142587358347328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9372026984762366017710) (lf 82472499068936) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 105557411463175))))) (node (node (node (node (node (lf 548869) (lf 9328836636) (lf 548869) (lf 548869)) (node (lf 1450121) (lf 1026943867054456860) (lf 1450121) (lf 1450121)) (node (lf 5436465227) (lf 1026926274868330560) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 7453178234893030866952) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 1080987064931844192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161333661712) (lf 9150611975841031946284) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038939215151174) (lf 1026943867054456918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007277) (lf 7231979437793722482700) (lf 2007277) (lf 2007277))) (node (node (lf 117108257235077) (lf 7822338305145354944536) (lf 117108257235077) (lf 117108257235077)) (node (lf 532509) (lf 8486484157588052852788) (lf 532509) (lf 532509)) (node (lf 140202833862863) (lf 1130500272620437512) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195173) (lf 7453376408669798318116) (lf 3195173) (lf 3195173))) (node (node (lf 15101075601) (lf 100059450884124) (lf 15101075601) (lf 15101075601)) (node (lf 6912925767) (lf 8855491097756464660534) (lf 6912925767) (lf 6912925767)) (node (lf 1974503) (lf 1130507971483648042) (lf 1974503) (lf 1974503)) (node (lf 3506533) (lf 7969885257028256448574) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 1144008872681259052) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 1144042956669141020) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770998051014) (lf 8855392030659290234956) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007267) (lf 8781442887394336833544) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 1053925882802176024) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 8855256909476329340980) (lf 12282405043) (lf 12282405043)) (node (lf 6510288981) (lf 8412724223781565628506) (lf 6510288981) (lf 6510288981)) (node (lf 1148555359906676926) (lf 9932767252) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 100615582834835) (lf 1026904284635775000) (lf 100615582834835) (lf 100615582834835)) (node (lf 140200551833775) (lf 918834384642457654) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 1130514566540247052) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7969786166841337839658) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 119852807700508) (lf 12013854883) (lf 12013854883)) (node (lf 5973352517) (lf 1117004865827602490) (lf 5973352517) (lf 5973352517)) (node (lf 131407411962027) (lf 16443277380) (lf 131407411962027) (lf 131407411962027)) (node (lf 3441009) (lf 999910174259544138) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000343173) (lf 1053942377691824182) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 7822239236948668891180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586627) (lf 981901273039814740) (lf 6107586627) (lf 6107586627)) (node (lf 2007253) (lf 882780299124572168) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 8043591147639215128600) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 864790090273521716) (lf 1499191) (lf 1499191)) (node (lf 136354476007576) (lf 8634103170363527299168) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211529) (lf 10066984982) (lf 3211529) (lf 3211529))) (node (node (lf 10268893321) (lf 9150638986443679940632) (lf 10268893321) (lf 10268893321)) (node (lf 14161584323) (lf 8633941017687197483062) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 1130522263792844822) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408201) (lf 7969876242132420296752) (lf 3408201) (lf 3408201))) (node (node (lf 125905692565667) (lf 1116998268757737500) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509478091) (lf 1053962166686400570) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906480301) (lf 1130534361105285182) (lf 15906480301) (lf 15906480301)) (lf 3539321))) (node (node (node (lf 1237127) (lf 1008918475777507404) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 1144008871808286764) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 9150593983432754987092) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783975) (lf 7453223273088327909388) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 864774695634288664) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161174) (lf 8043735278220454035508) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853197) (lf 9372026978707803340900) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 122056126218266) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 1116987273641295900) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 1026920777310191670) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219142) (lf 1130512369127571492) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 118760544075846) (lf 3490133) (lf 3490133))) (node (node (lf 10847144912192639614982) (lf 1053958868151468060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 1144042956669141050) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735783) (lf 1130534362850115672) (lf 140203907735783) (lf 140203907735783)) (lf 83571944112152)))) (node (node (node (node (lf 548899) (lf 123154631229468) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 1117015860944044060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 8412697187890150195264) (lf 5302214727) (lf 5302214727)) (node (lf 202317723467824) (lf 91268592222216) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 112711552868493) (lf 1080992560946429959) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686383) (lf 9371981911925203976236) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038389123694614) (lf 1117015860944044118) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 7969876222341210996748) (lf 2089087) (lf 2089087))) (node (node (lf 954846693886673028) (lf 8855355973274968883224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 9150593965840568942644) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479630) (lf 1130512367248523272) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227943) (lf 107763280150566) (lf 3227943) (lf 3227943))) (node (node (lf 15033958544) (lf 100061329932316) (lf 15033958544) (lf 15033958544)) (node (lf 127007486173379) (lf 918839882200645690) (lf 127007486173379) (lf 127007486173379)) (node (lf 2040037) (lf 138000118448170) (lf 2040037) (lf 2040037)) (node (lf 3457383) (lf 8191327250706466537534) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7158066364012550996100) (lf 98965106901044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 7084360466799689891884) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1008918473160179788) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 111059801817096) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 6641602569237720039448) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 954862082686664756) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865689) (lf 8634103167064992415834) (lf 66526426865689) (lf 66526426865689)) (node (lf 3219847) (lf 7453340371076686266388) (lf 3219847) (lf 3219847))) (node (node (lf 100065759912070) (lf 1143997876692238360) (lf 100065759912070) (lf 100065759912070)) (node (lf 1144019871287656622) (lf 1026920777309962294) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7181492323) (lf 16442884116) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 11409162282) (lf 3408183) (lf 3408183))) (node (node (lf 8338730055520019054755) (lf 128649974464540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061658427460) (lf 1053958868151468090) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 9224444023324234301610) (lf 16845979722) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 119855827861562) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 8855256905078282829868) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1053958868151484500) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 7969885227341442498568) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 8633886957998994522136) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 8855301945472603127860) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 8855473106447699329120) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 7305766419586253045782) (lf 3195149) (lf 3195149))) (node (node (lf 14563877013) (lf 810742494416699420) (lf 14563877013) (lf 14563877013)) (node (lf 15235342531) (lf 8043699250522946633782) (lf 15235342531) (lf 15235342531)) (node (lf 195719848296484) (lf 1130496975293464602) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244363) (lf 108864402407486) (lf 3244363) (lf 3244363))) (node (node (lf 15369347237) (lf 981896874993221660) (lf 15369347237) (lf 15369347237)) (node (lf 129206509461699) (lf 1080987063388209210) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574827) (lf 1130534361507938372) (lf 69826572574827) (lf 69826572574827)) (lf 3359103))) (node (node (node (lf 10268844169) (lf 123154362794070) (lf 10268844169) (lf 10268844169)) (node (lf 12819226791) (lf 9150503889449974857772) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 9371972926716181774420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1026904284635545624) (lf 1220629) (lf 1220629)) (node (lf 4228341811) (lf 8634031088580233429044) (lf 4228341811) (lf 4228341811)) (node (lf 1008927827197329612) (lf 9372063008604333998182) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211543) (lf 91270471270436) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 864790088797028380) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 1144014369366655030) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911075) (lf 1130496976098770982) (lf 16040911075) (lf 16040911075)) (node (lf 3391835) (lf 118760812511306) (lf 3391835) (lf 3391835))) (node (node (lf 12282355879) (lf 119852807929884) (lf 12282355879) (lf 12282355879)) (node (lf 121509793849541) (lf 7822338327135587500096) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411994831) (lf 7453115184498247565320) (lf 131407411994831) (lf 131407411994831)) (lf 1116976279532273688)))) (node (node (node (node (lf 1204357) (lf 131950724382748) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 1080989262411497500) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 8486529200181396406336) (lf 7449731143) (lf 7449731143)) (node (lf 132507124990128) (lf 6494019600652427411464) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046280383705464964) (lf 810731499300290584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 9372026947921477763116) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 1144039658134208598) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563509310) (lf 6272631656766815633428) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 8412670144302153367576) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 9150611980239078457396) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 1130525561388253192) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162411) (lf 118758396592166) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 1053942375476805660) (lf 2885984291) (lf 2885984291)) (node (lf 126457663250566) (lf 1008911876090232890) (lf 126457663250566) (lf 126457663250566)) (node (lf 61030076604459) (lf 16845766704) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 972885277557784644) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 918834388870463542) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 8412526040109193527340) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298487312) (lf 9371927886321861476428) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056403) (lf 130851011411976) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 8264916047727113371672) (lf 1140957193) (lf 1140957193)) (node (lf 29140480991253) (lf 1026919677798334516) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901657) (lf 9371981937213971415130) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 84672461881366) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 9371927857734559154200) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223028272) (lf 1116992771199549494) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 1130494776001740822) (lf 15772459235) (lf 15772459235)) (node (lf 3309887) (lf 7231979454286396899370) (lf 3309887) (lf 3309887))) (node (node (lf 55528357404677) (lf 918839882200645660) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829979623499) (lf 125351037157434) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 16846094424) (lf 15906726117) (lf 15906726117)) (lf 3539315))) (node (node (node (lf 13221798021) (lf 136348502523962) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 94563771826220) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 8265123246295321624660) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800663) (lf 972852292208951304) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422773267) (lf 819738698957897752) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841255) (lf 918833285802065972) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 9150666047623862812768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 972859988790345750) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 918828887084204060) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8043735279319965663286) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1130514567479771162) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 108864805060676) (lf 3391821) (lf 3391821))) (node (node (lf 99517413499013) (lf 1053954470104891420) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634004080183119200394) (lf 1117018059967332410) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833839) (lf 1130534361642156102) (lf 61030076833839) (lf 61030076833839)) (lf 3473791))) (node (node (node (lf 352267) (lf 136348502523990) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1026915279752052780) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 9371999948313946046548) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25233924184) (lf 7969786150348663422988) (lf 25233924184) (lf 25233924184))) (node (node (lf 46732801187861) (lf 1143997876692008984) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 981883680853770292) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 9372063014101892137072) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424537) (lf 7969786163542802956324) (lf 3424537) (lf 3424537))) (node (node (lf 4228112411) (lf 981883680853491740) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839618) (lf 9150593966940080570422) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911015) (lf 1130507971215212582) (lf 16040911015) (lf 16040911015)) (node (lf 3408225) (lf 15972810832) (lf 3408225) (lf 3408225))) (node (node (lf 11879637157) (lf 128649974693916) (lf 11879637157) (lf 11879637157)) (node (lf 130305886822541) (lf 9371864829330008408128) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452495) (lf 7453151213295266594824) (lf 140203773452495) (lf 140203773452495)) (lf 3892543495)))) (node (node (node (node (lf 1335431) (lf 94567328596012) (lf 1335431) (lf 1335431)) (node (lf 1053937981860438154) (lf 1080990361923141660) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040714443) (lf 9371981922920320254016) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 8781415865796572561416) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 954846689523630104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8855301943827497320592) (lf 819754093999734836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348761) (lf 1117021358502264918) (lf 53332287348761) (lf 53332287348761)) (node (lf 140203773386943) (lf 96766955749396) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 9150539907251877609496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96114251527134608856825886) (lf 9371981916323250487348) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025212121) (lf 1130496974353940492) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309867) (lf 7969885243834116915238) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 105557411708956) (lf 11476967587) (lf 11476967587)) (node (lf 4765294601) (lf 1080969471201902650) (lf 4765294601) (lf 4765294601)) (node (lf 1630361895557480490) (lf 138000521101360) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3309935) (lf 972886377069412422) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483200005) (lf 100064886964278) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 9150395803058917769260) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 9371972922318135263308) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 855758701360300040) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 810731499703140376) (lf 5435957257) (lf 5435957257)) (node (lf 134152566751396) (lf 1116991671687921716) (lf 134152566751396) (lf 134152566751396)) (node (lf 136904298930329) (lf 9150666044325327929434) (lf 136904298930329) (lf 136904298930329)) (node (lf 3514795) (lf 96767089967126) (lf 3514795) (lf 3514795))) (node (node (lf 1261056275853246472) (lf 9371954879332323426328) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5033746499) (lf 864791189785149494) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 1130511268676403222) (lf 15772442819) (lf 15772442819)) (node (lf 3162439) (lf 111062486171696) (lf 3162439) (lf 3162439))) (node (node (lf 11611185315) (lf 1026926274868150300) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385855918090) (lf 139646433148986) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177933) (lf 1130512370872401982) (lf 16175177933) (lf 16175177933)) (lf 3424633))) (node (node (node (lf 188423) (lf 1008911878707740736) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 1035922479140782124) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 8412724220483030745172) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 8781623031379431981064) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 8486322012608304431128) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 8486421107193269551156) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224362949183415074970) (lf 9371981942711529554020) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 108861986488346) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 1026915279751708700) (lf 50031738740763) (lf 50031738740763)) (node (lf 5704884293) (lf 8855392018564662329398) (lf 5704884293) (lf 5704884293)) (node (lf 61029808365639) (lf 1130494776941264932) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375445) (lf 122058944790596) (lf 3375445) (lf 3375445))) (node (node (lf 1368103) (lf 981901273039798300) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1117019159478976570) (lf 1679437) (lf 1679437)) (node (lf 132507192090855) (lf 138003205521488) (lf 132507192090855) (lf 132507192090855)) (lf 9060401163))) (node (node (node (lf 1400971) (lf 1144034161448697946) (lf 1400971) (lf 1400971)) (node (lf 11216124835161333678124) (lf 8634058105779951190060) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232641470487) (lf 1026940568519524438) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056427) (lf 9395896332) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190675) (lf 8412580072309605793816) (lf 99516071190675) (lf 99516071190675)) (node (lf 483373) (lf 1080962874132316212) (lf 483373) (lf 483373)) (node (lf 105784551419033653416149022) (lf 1130488177992351752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 7231979450987862016036) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 1053941275965161500) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 9150611981338590085174) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 1130525563401519142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 7305793463174249873470) (lf 3375461) (lf 3375461))) (node (node (lf 1368201) (lf 1008926169741606940) (lf 1368201) (lf 1368201)) (node (lf 1062970472097464460) (lf 8855392024062220468288) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855513644349823500462) (lf 7305586267904576503816) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 105557411463179))))) (node (node (node (node (node (lf 286727) (lf 123151744991239) (lf 286727) (lf 286727)) (node (lf 96768164659336) (lf 1035951066443415580) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465223) (lf 1035933474257289280) (lf 5436465223) (lf 5436465223)) (node (lf 62129856716849) (lf 7969687068957837836296) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000833945388945089052676) (lf 1117015861950873696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 9371972904725949218860) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 1035951066443415638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007261) (lf 7453340366678639755276) (lf 2007261) (lf 2007261))) (node (node (lf 117110136316053) (lf 918817892639277080) (lf 117110136316053) (lf 117110136316053)) (node (lf 434221) (lf 9150566944242804670516) (lf 434221) (lf 434221)) (node (lf 140202699612367) (lf 16442785800) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227941) (lf 93469628776486) (lf 3227941) (lf 3227941))) (node (node (lf 12886147216) (lf 864791188308672540) (lf 12886147216) (lf 12886147216)) (node (lf 56630151012419) (lf 9150666024534118629430) (lf 56630151012419) (lf 56630151012419)) (node (lf 2040039) (lf 1130511270018580522) (lf 2040039) (lf 2040039)) (node (lf 3359079) (lf 8191246185913173721150) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 98959939239947) (lf 1335443) (lf 1335443)) (node (lf 3288703019) (lf 1117024657037197340) (lf 3288703019) (lf 3288703019)) (node (lf 6510223439) (lf 9150539935839179931724) (lf 6510223439) (lf 6510223439)) (node (lf 2007251) (lf 104462731952136) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 1080947480969052184) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 9371765743541136310324) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 8486511200076538052698) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 118757188632596) (lf 3162371) (lf 3162371))) (node (node (lf 819738705199775878) (lf 1053925882802651160) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105565935550638) (lf 954863182198292534) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913040483) (lf 137998105182220) (lf 6913040483) (lf 6913040483)) (node (lf 3326257) (lf 107763548586026) (lf 3326257) (lf 3326257))) (node (node (lf 15235080355) (lf 123151745237020) (lf 15235080355) (lf 15235080355)) (node (lf 5436383241) (lf 116554004594746) (lf 5436383241) (lf 5436383241)) (node (lf 131407411765419) (lf 16443293766) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457393) (lf 999917870841004112) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074084997) (lf 105562444922938) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 819749695953223724) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 1008922871206690900) (lf 14698586323) (lf 14698586323)) (node (lf 2007221) (lf 7969876220142187741192) (lf 2007221) (lf 2007221))) (node (node (lf 1187977) (lf 8264952076524132401176) (lf 1187977) (lf 1187977)) (node (lf 34638307680279) (lf 8412580087702768582708) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117015867454554264) (lf 8855464099248444571744) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227913) (lf 118757322850326) (lf 3227913) (lf 3227913))) (node (node (lf 14563877015) (lf 9371999915328597213208) (lf 14563877015) (lf 14563877015)) (node (lf 15235326147) (lf 8855301946572114755638) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 1130525562327777302) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457353) (lf 8191246178216592326704) (lf 3457353) (lf 3457353))) (node (node (lf 125906229436579) (lf 1144019866924613660) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410282221763) (lf 1080983764853276730) (lf 120410282221763) (lf 120410282221763)) (node (lf 8855504637150434525356) (lf 1130512371275055172) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3187075))) (node (node (node (lf 1368199) (lf 1008922873824018516) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 8412580083304722071596) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 9371954912317672259668) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783927) (lf 7969732107153134878732) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013756563) (lf 954846689523875864) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 8265096207105371308084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 8855491124144743727206) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 130852219371546) (lf 3227925) (lf 3227925))) (node (node (lf 10403070090) (lf 1144008871808172060) (lf 10403070090) (lf 10403070090)) (node (lf 117111747289283) (lf 1035927976699150390) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219110) (lf 137999715794980) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359063) (lf 122059079008326) (lf 3359063) (lf 3359063))) (node (node (lf 10847144912193109417990) (lf 1080980466318344220) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920104516) (lf 1117024657037197370) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203907735759) (lf 1130534363252768862) (lf 140203907735759) (lf 140203907735759)) (lf 1008889888475185176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036682247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1144037459110920220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 8486484164185122619456) (lf 6375989323) (lf 6375989323)) (node (lf 16175194349) (lf 7453232278088559411208) (lf 16175194349) (lf 16175194349))) (node (node (lf 112711552835717) (lf 1117024658043895920) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460909) (lf 8855491092258906521644) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 1144037459110920278) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 7453376395475658784780) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087250813074) (lf 954846689658306584) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738356244535) (lf 9371954894725486215220) (lf 35738356244535) (lf 35738356244535)) (node (lf 139653010940110) (lf 1130514566271811592) (lf 139653010940110) (lf 139653010940110)) (node (lf 3260711) (lf 108862791794726) (lf 3260711) (lf 3260711))) (node (node (lf 123158188458128) (lf 1008906378532012060) (lf 123158188458128) (lf 123158188458128)) (node (lf 113263053914246) (lf 954868679756480570) (lf 113263053914246) (lf 113263053914246)) (node (lf 2040049) (lf 1130522265135022122) (lf 2040049) (lf 2040049)) (node (lf 3359083) (lf 891820483728162884) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 1008905281637974068) (lf 872488965) (lf 872488965)) (node (lf 3288703013) (lf 7527082324569524437036) (lf 3288703013) (lf 3288703013)) (node (lf 62127843418129) (lf 1026932871938097228) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023635) (lf 9127460872) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 774702702684110872) (lf 1695919) (lf 1695919)) (node (lf 819754100241744018) (lf 98961818337332) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120967257) (lf 9371972930014716657754) (lf 8120967257) (lf 8120967257)) (node (lf 3227907) (lf 7969876226739257507860) (lf 3227907) (lf 3227907))) (node (node (lf 100065692762246) (lf 8265123213309972791320) (lf 100065692762246) (lf 100065692762246)) (node (lf 139650796011694) (lf 1035927976698921014) (lf 139650796011694) (lf 139650796011694)) (node (lf 6913024067) (lf 1103492969312894996) (lf 6913024067) (lf 6913024067)) (node (lf 3522871) (lf 118758665027626) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 131948912001052) (lf 1351717) (lf 1351717)) (node (lf 1477229060987322376) (lf 1080980466318344250) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 9224435015574619766954) (lf 2007120) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 119856096297018) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 864785690750566444) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1080980466318360660) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 8191246156226359771144) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 8855247886883911794712) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 9150449850652492824628) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 9150621011627589025888) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244301) (lf 7453340372176197894166) (lf 3244301) (lf 3244301))) (node (node (lf 119307280490633) (lf 819749693805658140) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161633475) (lf 8855355989767643299894) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 16845586458) (lf 15369789637) (lf 15369789637)) (node (lf 3260747) (lf 111063425695806) (lf 3260747) (lf 3260747))) (node (node (lf 12148056197) (lf 1008918473160097820) (lf 12148056197) (lf 12148056197)) (node (lf 129207314800843) (lf 1117015860944044090) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574823) (lf 1130514570432561222) (lf 69826572574823) (lf 69826572574823)) (lf 3383707))) (node (node (node (lf 684626317392527492) (lf 125353654517846) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452263) (lf 954857684774584364) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 8855473099850629562452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307161176) (lf 7969759128750899150860) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 29139004497941) (lf 1035911484024504344) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341787) (lf 8855392017465150701620) (lf 4228341787) (lf 4228341787)) (node (lf 1826911) (lf 9150666053121420951658) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 93469494558756) (lf 3227927) (lf 3227927))) (node (node (lf 1946378253) (lf 918833285130780700) (lf 1946378253) (lf 1946378253)) (node (lf 117111747289221) (lf 9371927874227233570870) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 1130500274633703462) (lf 15504007367) (lf 15504007367)) (node (lf 3277151) (lf 122059347443786) (lf 3277151) (lf 3277151))) (node (node (lf 15503581351) (lf 123151745466396) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871749) (lf 8412634137495366893632) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407411994799) (lf 630578719991365640) (lf 131407411994799) (lf 131407411994799)) (lf 94567328481308)))) (node (node (node (node (lf 1335429) (lf 136348502523932) (lf 1335429) (lf 1335429)) (node (lf 129204227498147) (lf 1117018059967332380) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 8634103152771341254720) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 93467615510536) (lf 974947) (lf 974947))) (node (node (lf 918828891648401546) (lf 819738698689249304) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132503030833297) (lf 819754092120686644) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106603545) (lf 1080990361923141718) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310388959) (lf 6493992585651732906004) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47830433718291) (lf 8486457120597125791768) (lf 47830433718291) (lf 47830433718291)) (node (lf 69823216705583) (lf 9371972909123995729972) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556818520) (lf 1130534357481406472) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195179) (lf 122056931524646) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 1080963973643681820) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1026926274868150330) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 1130507971886301232) (lf 58830516477995) (lf 58830516477995)) (node (lf 3162479) (lf 999906875724660804) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1409392645) (lf 954863182198259719) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 8486313016404165951532) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 9150593979034708475980) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7231979435594699227144) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 8412490000317058220056) (lf 3288473613) (lf 3288473613)) (node (lf 3557072917) (lf 1035926877187293236) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930389) (lf 8855491117547673960538) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 7453223278585886048278) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 8412724187497681911832) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575601) (lf 1144014369366425654) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 1130496975025029142) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 8191327239711350259754) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 954868679756480540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979607107) (lf 126450683002938) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726093) (lf 16846143582) (lf 15906726093) (lf 15906726093)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 918839886428602432) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 981879282807029804) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 8486484175180238897236) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800631) (lf 999873890375827464) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570256915) (lf 7084369463003828371480) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841239) (lf 8043699249423435006004) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675210) (lf 9372026976508780085344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 91269800181786) (lf 3162383) (lf 3162383))) (node (node (lf 32437673631771) (lf 954857684640038940) (lf 32437673631771) (lf 32437673631771)) (node (lf 6778560579) (lf 8412670160794827784246) (lf 6778560579) (lf 6778560579)) (node (lf 130307497435301) (lf 137999044706330) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490125) (lf 111063828348996) (lf 3490125) (lf 3490125))) (node (node (lf 125906229502117) (lf 1080976068271767580) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058124478226456714) (lf 1144039658134208570) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110620845065368920025317422) (lf 138002265931850) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506559))) (node (node (node (lf 614411) (lf 1035947770123173978) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 1080958476085805100) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 9150666041026793046100) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130777) (lf 107761535320076) (lf 16712130777) (lf 16712130777))) (node (node (lf 83417800140907063963435012) (lf 7822284261949826400280) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 32439015923739) (lf 1008905279020646452) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 1130480481410842632) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490073) (lf 111061680865316) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 1008905279020367900) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 8486529194683838267446) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781959) (lf 1130512369261789222) (lf 16577781959) (lf 16577781959)) (node (lf 3440993) (lf 122060286967896) (lf 3440993) (lf 3440993))) (node (node (lf 1368229) (lf 131948912230428) (lf 1368229) (lf 1368229)) (node (lf 1062970472097464516) (lf 954868679890862144) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773452463) (lf 666607517010395144) (lf 140203773452463) (lf 140203773452463)) (lf 3892543499)))) (node (node (node (node (lf 1597575) (lf 864785695783780396) (lf 1597575) (lf 1597575)) (node (lf 1053936882281627786) (lf 1144040757645852700) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972615) (lf 9371999937318829768768) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 96766150443016) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 83568655302680) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 8412535051706494795828) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 1117024657037197398) (lf 8120901719) (lf 8120901719)) (node (lf 1148555360443678942) (lf 107762072190996) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 84023517546404981246148614) (lf 9371900836136794882072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115691372719) (lf 9150639001836842729524) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321433) (lf 16845471756) (lf 15101321433) (lf 15101321433)) (node (lf 3178801) (lf 972868784883367974) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 112155286781980) (lf 12013838499) (lf 12013838499)) (node (lf 5973352519) (lf 1116998268757737530) (lf 5973352519) (lf 5973352519)) (node (lf 131407546245347) (lf 1130525564072607792) (lf 131407546245347) (lf 131407546245347)) (node (lf 3342703) (lf 999907975236288582) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630683653) (lf 981884783653765174) (lf 4630683653) (lf 4630683653)) (node (lf 792728653582860428) (lf 9371756731943835041836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 9150621000632472748108) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 7969849198544423469064) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 7527082313574408159256) (lf 5436219409) (lf 5436219409)) (node (lf 134152566751380) (lf 1144013269854797876) (lf 134152566751380) (lf 134152566751380)) (node (lf 136354476007636) (lf 9372026973210245202010) (lf 136354476007636) (lf 136354476007636)) (node (lf 3547567) (lf 107762206408726) (lf 3547567) (lf 3547567))) (node (node (lf 10268893333) (lf 8486529178191163850776) (lf 10268893333) (lf 10268893333)) (node (lf 97322144410151951708749891) (lf 8043645207327418089526) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442787) (lf 1130512368188047382) (lf 15772442787) (lf 15772442787)) (node (lf 3211591) (lf 11811815472) (lf 3211591) (lf 3211591))) (node (node (lf 12148056227) (lf 1035933474257109020) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 1008926169741606970) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 1130514569895690302) (lf 16175177901) (lf 16175177901)) (lf 3449251))) (node (node (node (lf 319495) (lf 1026926277485690944) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 1053936877918699564) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 8486511196778003169364) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114800375) (lf 81373255860236) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161191059) (lf 8633895965198249279512) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 8855355988668131672116) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 8855491123045232099428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 111061009776666) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 1035922479140667420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6778626117) (lf 9150539923744552026166) (lf 6778626117) (lf 6778626117)) (node (lf 61029808365607) (lf 1130496975964553252) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391829) (lf 130855037943876) (lf 3391829) (lf 3391829))) (node (node (lf 56628540203047) (lf 1008922871206674460) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 1144040757645852730) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735787) (lf 138003608223824) (lf 140203907735787) (lf 140203907735787)) (lf 83572212072472))) (node (node (node (lf 1663115) (lf 1026943869403299936) (lf 1663115) (lf 1663115)) (node (lf 11216124826914795126800) (lf 8412724198492798189612) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 47834326425623) (lf 1035947767908483158) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056411) (lf 118756651761676) (lf 2056411) (lf 2056411))) (node (node (lf 117108257235091) (lf 8486367048604578218008) (lf 117108257235091) (lf 117108257235091)) (node (lf 483357) (lf 1144013269855027252) (lf 483357) (lf 483357)) (node (lf 105785658228184424664121374) (lf 1130493675550572552) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293467) (lf 7453340379872779288612) (lf 3293467) (lf 3293467))) (node (node (lf 12953264273) (lf 1080962874132037660) (lf 12953264273) (lf 12953264273)) (node (lf 1026937276964839556) (lf 9371972910223507357750) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16711999717) (lf 1130534359494672422) (lf 16711999717) (lf 16711999717)) (node (lf 3391845) (lf 7453367415764194721854) (lf 3391845) (lf 3391845))) (node (node (lf 11879620745) (lf 1026940568519524380) (lf 11879620745) (lf 11879620745)) (node (lf 8707854107422429315212) (lf 9371900858127027437632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372026984762365821102) (lf 7453160220494521352200) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 105562444922908))))))
set_option maxRecDepth 524288 in
private def p29344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x355a3ccc82102d6094454684110b2a175c3cc86b10e1a222c6be888d80be347a445c67f0cfa22342c2888b216632c2446c67f0cfa223465b90b39a3e429e2658d4a951b01d4410867d0cfe40140b582511aaa35e46ec805f1a3e105c0bb870d0d621b6c04e80bf1bad208620f87248dc3365437082270dc2001c852862b0c6615f40b58db91b2a094434088211a96347c38486a90e3e18546ab80bf0c0e429a410c6810dc20824410824100ea001c852862b0c6615f46dc8d9504a219fc33d8615104a181c5ed8d7b1ba2065c68f841504061c2c84486ad210e1c5c0ae820f1513173465a4821800e18ac319857d1b721a0430a867d0cf62a2454685cd104142c636b87c70d951b863708007215242be6818d89215b0e846c650a98cfa01f4134821d215241fa370c0650cfa1b8403e8269043a088483f801720d3030483450a180f2010c0484d8f8b9a287a5edc67d0cf62f7c2e68bd8904b19fc6598bdb02b22872370cdb91b1210540b5908f000e429431586330afa01946ca82510d0219fc30a8d8d017e181c6598bdb21420e7c1cc80a31b1e361c0a488248d73027435c86e0a1571b6c04e50a980f219f4134821d0472081a850c16b0cf60cac1978331058a0a0c38f86a90dae1c2404e81e72141429e33e8ce717b6082c13f50a580be01846bb50a182ba352a7fac1e30322088268fc19703c52a561058bda951f0cf4240838a904b01240374823808a3fd20b5c07b02d51c9633f867b0a21001e6dc867b04da1c9483f90a1000e0cbc16d81f11b2a347c11486810c2a20843038d4302e6418c6ab48218cfa19ec5458a95151d001e6dc90a10e4a41fc836826d00ce19ec195832f05b607c46ca8d1f066219fc33d8229000e100c2058417104202c40c2850d1bbd208633e867b104a208c2e88820952b174454a400780ea08a405b8006a14740146e950a18e4a41fc8368d82a13f033406990471a994276035800102350a06140809ca137021413d86cd21331f243904d619ac2027284bc7b70ddd425637790938f6e1b6a6b0c6dd1fe6046a392c1f71ac10a0636f82810d6f1adc3925091a12235640bd8d32a12305cc0bb8d46800f094433f867d04f6417c38f800700ba01843548d371a7e1c54802820f0b2a3502847c07300ea3532844c0bf017634426b0c26d00f242240338db90cf60cac197833105b6030c05890631ac2360c69c8d951a9e095c0b980730806017482f80bf1b6135866ca908f1ac1416603c9058a11f08946c146eb8f8e1baa82dc06b013a416c361508d8902048a845c79b0df9422633e81a30441421e126805f0cf6027482f86db06621ac4194870d058a0782842c1730235420e13d900103c142063e38708a0ff1a0433e907d8486091c03e8269033a088283dc67f0cfa40141f88dd51b9a0e646f050798836144239ec7c70e7941de33d907584c60cdc19550538c6e18ac032806705ce414a839c0d9024d1c3e02680908de31bc43cd870ea0e3046c03586eb0f8e1b0a372c7c90dc941be3e787aca0db19f4832c07d20c941ae0219069828a01ba7f7c07f1fdd1e463e58790a0cf1c4404e86b70dbd05ae33f816aa0cb09a410e50638cfe05a603d8168a0c3065c0f0416b81c205aa82fc27b20bb027438f905b8f8e1b5a82cc04b0121415e33f867d0826103c82acdd5200a376a829c67b01560cba828c67b209f028c19747a78c161aee35d87a6a09b0304037504b8c961b04349504983a20af2823c67f208b01ec0b55043883e14427ddc64b1f75410632586708e5f19ec138832a8d7f12bc2189014834f1afc39741a5834a069c31f503f85fe257281ec45720771d9433986bd8d7a1f0a360c6c10f9940e6326866ea06f192c34a47298f961ca2819c64720651b0636087b90ce540d632c8385090940ce15282bea063198c33cc6410cf140be8148516a05b192c339502b833e00b2395c7cf0e5540a63af87cb0ee9409e08c82d08ec31efc3b050258cf6197c35046f78d7a1bda811c48520431d743b3c7cf0ecd407e01380290a81407632e849d0232121a80dc2690431406627585c106da0fda80bc6910c121f343e787a0a02b19bc28a90138f7a1efc3bb50118926403e21c84549e8b005401483769d1b3a341188f44a01b01f40ce82690435402e2738188a01313a40c45007857603740854fcf86923f3a802c07f08320d241ed42bd8c8e0af2801c0d9021540063848fff8f8e1c7a7fec0a50a113fee33d868a9ff302940c44ff780d20e3a7fac063018e052c0374ff38f361bc22b7c56f0aee18fa0d0c0a9015a00b20cfc19f034218fa7f8c06908320e3a7f7c41b07b53fb632f850a9fd7031c0a281869fd3108c0584fe789d20ff27f2c40508693f8e063814503113f8606380631fbf05440374fdd827e3f6e06c810c9fb313a42004fd78b8a1a2a7eac6410cbe19e27e9c67b0cfa2f927e8c0fd038600b27e7c07f08320f4a7e6cd0f099634527e5c06906820e427e4c26b04393f1e0d182189f8b19c42a38fc38f761dfe3e5877e9f8318d43138fbf8b8a3ef6274868a89a70ed42694fbb8ce21a4c3dc8fb98f9e1f327dbc64f094619ca7dac6510ce53ece7d982f9060a26ba7d9c9c305fe2e727d8c449089600b27d7c1a304ce07ca267c4f1087e133a7d6c49908523eaa601c49f095e300a61bc42b086230da7d5c3850759) (ReplayFast.packedGroup 6 0x332a7efc0750419279633e89e49fa71e6c38d4fcd8e3a1dc43694aed80f2031411d870e8e731ef439c46b98d721d6a4f2c1a304ce0882466c919119a2bb4078897c9233246407780f313c9246648c80f51149359621d84ad20791af635e87649abf404c28b476d8f961db23dec7bf0f79357636f809c8ebf1f2c3af47158e2a3ffc13d4d458186061a69fd0631a9d34f632a84f70d2934d60c8821e99fb09c43e6c26304211d4606190588e5f1f3c3e6903685033f3467e409b84ea19ec1088271065e41b41408275042209c431b862b0cf619f416282e706560cc404d8421016715cc301409b82d6423c67890a50e5e02cc04d80b7017e363465680a9083a108c8448d7b1a4e355c6ef8dd71ba241840218095067a132c38883dd0ee21d441dc4cad8cf619f46564cf1849609346b6472fa14a09ec39187b70e1a1cbc67890611ae533c68528d6d03c2064c1018d5e8e5f09ec39187b70e1a42943979061215d1cbe6bb8d010ddf0e846bd428588461432140c275042209c433d867d0e5e0cc419782c503e20b6c2fd86030c0a108421181f703fa422467882850e461edc35786ef1a6a092c1404d3580ba36446c4909f02f64232140c05d04e219ec33e86030846108420e8075050242440bd90471ba634546b48dd9019a0654019833d001d33c66a18d3f074233ea65cc0c1214132b630185850bfd0a0633d867d0bf6180c302840305012f86063818691171f1c38a47998cfe19f46c590051b111b8603e82690cfa087411082230322421a363ca8d20c11ac63db870c8d531edc36342f180be222a13ec5951af1048e02e809d212a048a108c0071b723654108827d0d6235e433e867f200a35dc20a8d3500ba0bc4128867b0c6e18ac17383290dc20cc413487991ada01d404e86d71af61aa4303871f05051ac61088db91b2a001c33f867d0c6e18ac82982e720a21b8405380af04d22f8480283db003200a41a190470d6234fc69e839d073633ec7ef8d448d63423c33e867f200a017c1288d831b52353c0cb84150ac605cc0f1870d0d621b6c6d880bf01392f8613e8dac94fb19fc33e90051ba1157e38b909904fd09f68318d4f1b72001c10886e104d2360c2ca827d082201dc6ca82510d0218546d880bf0c0e157a445c03100d51e660b990631a951b8633d86370c560b9c1974211800e222c10846cd9af2158c6e74211842209f2356c7c90d99174e82e827e85e302fc6bd427d800e35ca108cdb9000e05ac370821105e21e64847867f0cfa09f48028dac84fb36e42b1819700be3654128867b14fa174c10787150e2e1aa4356871f0e1641841628329066209f43038dd08ba736e42b185d30b9617446ca86810cfe19ec30a8dd1197e2fa405f815d210d29f66dc85631b2a0944340867b044a359410186151ba2422420586070abe17441058be88abf065c02f867f0cfa19ec65b8be119720574354809d0e3e1b6c14186b106621c34194855d858a4182178c67f0cfa352c6aa8563200a354a108c79902d61b846ca80071b721a0433f867d0cf616541088d4b0ac6354c4108d5905e2185465b8cf109f6326a178c6071aad08466dc87990dc23654003830d0abe05ac84785951aba35f44108d770aba42942ca841104a21a0433e867b14fa089c178821114be2f9435482410392173c38f8ab9060209f253ec6810cfe19f465681af044a090453e4d5d8d0219fc33e867b099632ec2e78615196d084636b8715041e08440ca815d1aba027410180bb1a01157e6dc879902d6423c3708d95044e157a65cc6d70e2a02740ae8212995b19fc33e867b1976173c65b858f0b1632e46568547206e33867dc877c8ac337444108dde8abf157c2b0819700be165412886810cfe19f433d820f0e2a1c5c35486ad0e3e1c2c83082c506520cc413e85cf152232ec7e98241039a133417b81af19c241be2a3906b8c4241bc3be4d4d85e22f123ccc16b211e1b846dc8d9504a2001c33f867d0cf635b46a6805f0ac63624802882120d6362c6c8841102ee132c04e86d70db21b6c35486ad0d621c7c3a5870d0f320784162832906620a0c834c5cf0b9632ea3ccc67d0cfe158c6c490051b161044340867b001a0efc2e585d10c2a32fa370c16b1b72365412880070cfe19f4370900510421e644458d6d1b2235346c5841700ee41ac02f88211b2219ec0bb9069013a417c36d83310d620ca438682c503cd41ae03280b3017602dc681906b1a3941a64108d91099605dc03b805f044641a404e80b3017602dc68190a11a3941a6111807700be19ec36c86db0d5a1ac437d874b0e1a079c0f182c500120034828832f02c20ee405383dd0106025c68e488b8cfa01f4134821d215241fc43cc065008641a23ccc6e1104205ac6dc8d9504a2001c3cc888b0b2a429c6a588791af9429e03a805f032e347c107870b21271f2438b48799b72001c6ca86e10f32222c2ca8411041201d412886810cfe19f40bb84cb10f229f412082032112027436d86b11ae61c3468f488b80ea208433e867f200a05ac0328d551af237640bb8197082e421c05980bb016e343c8358d248f3301d4410867d0cfe40140b582510f32181c13c888b1aaa35e46ec817700be347c20b9066951b424c386488b8cfe19f42ca8ddf1116017c8538878911710446ef807511161ac43868d1f1af5222e36d809d02ee)) (q (ReplayFast.packedGroup 6 0x17ea843c09d212a04726b1c05b0cf619f4138832b065e17fc3018331058a18142ad8573218a358c6bb4007800e19fc33d90870a21427683b8dc0a11319fc33e83db80fe0f6a843c007083e36a41d08db0a0f70b2c2ca8b309feb107c6e84dcb9a4e022c6c64dc980fe19fc33e841b07b60d0c6e44dbb80fe19fc33e83db0686007c1eb868104c202c40628fd88af709bc2bd4d6b8cf619f48444a1f8cf619f450f4d4984c2421a656c05b21b92f9620f84231ba92f6e185820c943f09bc84e4a1b88463782412c1b7060209ea3e6c67f0cf642b48218d888ddf1b6c3db870d0dae1f1c3618d9300fa27946bf830d2182016c33e90b504be064c85b822103c204c400e8027058a0b2c0938d48851b0a346e784051ba10a3620684071bad09ce12782591add02ce33d867d04d602ca12bc05b0cfa35dc6c4807d04d63fd211bc67f0cf6108c28841e98ac62f62045c25f046d001e6db808b195a372c0f4825704e6001c8714273995a022c6e581e904ae36c433e867f200a0e8450f425785ea07ec6dc868f1b6219ec33e867f200a1a0430a8be90c0e0e846cc41e9995a372c04581e904ae01fc33f867d015e0f6c1a187cd104a435212bc67f0cfa4014104830d05ea09cc31586330afa19ec33e8db90d1e2f7c5f285cb051a2fa20f4c6ef03d202ec05e8dc120ee36720f4ccad20ae01cc0bb808b0dde36e412b805b013a1b6c3db870d0cfa19fc6e59005143607a250fd0771b79286e33e867f200a0e846d441e99ba2095c02d867b1af637040cb8563065e0b140f446ef995a372c04582f51b721a3c33d867d0c5619fc80286330afa2f7c6d485630ddd1d6687283da811732b40458759208e43ac6c247598116372c03f867f0cfa41ec3ac80af04d20f6c86790d4904b0e746dd4759a0f632b46dc8dcb1ad61d6412d8d728eb319fc33e807f044200ac1ec83dd043a088c31590050c6615f482b817700e6016c340809d0dae1f1c365875921de43b411b8615143e13cc50d8825086a35ec2b18dd0943719f42e685cf17b6056450d507ba15a434a045cdcb00fe19fc33e808b015e0f6c1a1907b208e434c1ce8d86a0f7022c057907b04be32b4315867d0cfe372c80286330afa01fc1ed834321b61a3c50f50f189e22ef250fc67b0d0219f430a8a1f02b22f945ef85cb17d1287e33d867d143d436e6ea839d1b9941ee656907b1b25022e6568d6b0116411c6c68d930d1e19ec34082ef03f6185486d8d809ad702ec05a80bd1b1a367411b8d26811732b418690c10c5619f433f8dcb200a18cc2be807f20ae05dc039805b0cf61a0404e86d70f8e1b2c6b5868f20f60874110822300560f641ee808b02b22f945ef85cb17d2185411b90ed21df00bc044408b87ba088c02d809d0dae1f1c365862b0c6615f433d86810cfa022c87682370c2a287e5148a250b96287a876cd270742348a83dc68f195a18ac33e867f1b964014319857d0cf6434c6b6856305de2f7a6b5c07f00e619fc33e8d93043a0884111802b033a0f646b583dd20f600cc0448d2aa1d741dc00350db8c0e2fa26e5c4cb1b5932b633f867d21b632b403f9005083a0f6c6e98343073a372a874c6a90e3132b686d8dd900e6016c33d867d1bbe02f42028cad015e0924132826f04e209ac6cf8d7d1b8636440cb817521d132b68758caca0030a0c8009060a1d7436c6ef84210742374a873c2270419436e873826f04ca092405780a7099605dc039867f0cfa436c875900507b60d0c87683a1074e371a876cdd11b930e746e450eb80b619ec33e8dd71b3635e405e8409032e43a604e90670dae156c3e385f90e3e1814113827ea1b7439c13580ab0996436a873ccad099610746d650dba1b61e62872c01f0161438e6e083a121a9438606180b0a1bf01f433e826b044200ac33f841d07b543762ad9066a1b7132c341867f0d0219f486d807f083a0f5c1ed83430802030c1d080b104d6363286dc3a11bad43662bd8dd09b8b35246e280d305ea0592857c68f215d435e6a384cb1a8143463db86aea15342a486850558cfe19f482a50d58cfe19f46de8dc3200a132c6df50d38f32132c6c850d19b0a095c6e250cf873a0d0c6dd50cd8b2a0efa854c255215115ee33d867d0af50ede12a82f5001600340b283b70425432e8028dd8a193120409150c78dae0272858d0b1049e3612862c5731b31430e149821ca183430412d825d1ae943066bf82591b89428e8518dd8a17f0bbc5e450bd8b2a2f12833d06703c535362ca8d4ca10f19ec33e90869ac742f40f3470f844a34843878d62a17b400414150bb8f961ebe3d78620a13f065c17a82230419304633f867b213e0c3c1898bc8967f19fc33d8b3f18220c545c950b780b642da85cc6a90e450e3e1a0838ea16f00cc03550b59b2640f46b550b380b6416a858c2550496365a2bdc57b0c0542be2ca8dd8a15309746c9509d8aea180a838c05b213a1dc438881e10012000c838509d80b61b24379909ca0af105c82b4a8d951a079a84fc67f0cf62dbc1888b2a8e671e6c399471d8ee21c72846c0d92121356e8468d5aa07b067481e509180ca04a2846c2f51b2508de03c867d046e0872844c265210f18442ff505da1620272829c6d9013941466c082f51b2d411e03e89e4a07b19f403e8235043d40de35486cea0270bd410644d1887e13c42684fff89e2) (ReplayFast.packedGroup 6 0x93c04e86d90f921bec12b82f5178a2f240b2800901ae03541c88bc30a5a194c6cdc5651b0f42ec3c443918ae632b46bb425780e6016c1d08597049e027436d87b70e1a1ebc12b8d8900d215cc1d383910682361a12bc67b0cfa09ac05986030ab6095a3d7c00700e6016c33d867d015202bc21184210dde35dc6de8259013a1b5c36d87c70f6e1c7c38687af0ab617ec30285d30506088c608821d058a41846c447af9aee016c68f82568b2f1724006800700e6016c33f867b0cfa365c6cc8175200a10840598d9b0af636048288d6f04e6065c5e28bc9195a02742cb8bc30db2194c3e485650df61e240b287cb01ae03543d74a89951232c26a6c60704c135266df8595196d34ae33f867b0cfa41446d08bc517921f362e68bc684c319fc33d867d197e32dc2e88cb282c7094c6b7400d801a09840b184030f9a352486c90571b7210446954d498f9a100c20684131a5719fc33d8ddf1bae36ec28647cd880619fc33d8407081610146f290550a1a15ec6dd8dce82c71f340b181752139303e2108dd082c741dc0b14bdb8846377a0b1c7cd001a411c003805b00e637040b18d8c90fb144437747cda0ee1f3400683a110fa287c5ed8dc3104236f25edd047000e19fc33d8a8f8a22286e33f867d1ba636446f3900505ea42f46ec487d801a0e8482380070cfe19f4547887d14352a3e3e68d49001921f63e6800d04c2411c033800702aa19fc33d80cb0162213c43e868f1ab5218e1f088628f9b41dc3e64a8d884236a243dc67f0cf62f245df84f717651f361d087cd02ea1bbc20f8dbc8f9b0e8400690470f9a001c33f867d10f6286e6c28dbd1b7240146a68dbe90f7003482387cd215201cc02d809d0742001c33f867b0cfa34ac43b887b05ea2f145e485950ba22f0c2bc8dd30836373a43dcd91083e362243bc67f0cf642fa3e6c00d208e001c039805b0846108437783a11b7a36240b1c2f504aa027436c87c90df61c5c0b1816500122f6a377c17502ee370a006d07700191b2e546809c8253094c830400d801a3704003867f0cf604a42018511080619fc33e86cb20ae379c20a8411219621ea365c4031ad504a6094800d0e4a001c33f86330c5619ec33e80a9015e107c211841b14363fd46bd8dd70afa158c6588bc3196a165418885cd0f9a303c6598295043904a60068d7b02ea01cc02d800d025235ac860809d000e19fc33d867d0d9640146f086ef05ea2f148578bc88ddf377c03480070cfe19ec347887d019602c412f8d8c8d974304003867f0c6618ac33d867d0afa21ec365856310ee32c45e18cb505ea1a3c2e68d9121b632ca365c6d90f921c5c37d8175000e01cc377412982ea0034003807300b619fc33d867d015202bc09490c1013a1b5c3e386cb0d861c0c6ef8de10d1e2f2417a8d8d1b9640f4110821d005e359c00b80270322088c85b81b7010a04c415880ef021634c2377c6ef05ea065c3a0cbdb02c504a605780ad02ea0034039805b0c6e18ac20e84211bae377c6bd8dd104b2027436d87b70e8204a45478d43074637740a38d2385c604b2094c67b0cfa4252006c129001a19fc33d8511083e0e846de4be58e7e0f5e3e4874a825304a42018407081610146b590548253003433f867b025214421dec07f07ad04a6006841f0846430409483a11aed04a6039817500b6027436c87c90e961c5c36b87c70d96106c20f80af0152001c33e83a117ca373c6e383bd077216540028d22801b001c039805b0cfe19f41d0909f1bca04a46e18d751b7a05dc03490051b7e35ac8608db9013a1b643e4874b001a42d26f2c67f0cfa102420290a28253427c1d080070cfe19ec6b590c110f601a40948d7d1afe1a3c5e4887d05ea35b412f8799819602c2094c67d0cfe4014039817500b6027436c87c90e96001c33d83ab219a1e6417a8bc9218a05d403980070db21f2437d82f502ca03340348dc5025237923ccc6dd0f361dbc36c87c90e9605d400380730f321bba866c06900e605d402d800d8676003486e8390a18b4334862487b8cfe18cc315867b0cfa374c6ea857d0d1e32d45e48cbb10f6172c17a8cbf1b12436e12f90cf8cfa01f410e82970161430e0658188a13f0e84003807300b619fc33e8403213e370c6de8177200a10846df90c11b72027436c87c90df61d2c85a800b02ca0bfc0b050b5a19a0ee46c283e10116348284fc4030742001c039805b0cfe19ec33e8175213e430404e86d90dba1f243cd874b0ede42d48028d2b21861e6417a90cd179243163478dd88f331a0c33f867b0d02431434784ff08520ee461a879901160ff2862cdd91b220ee404583e11a51430e1d0805b000e427c201807302ea430404e90b521861b6c3db870d015a0cec00683930ab6078a695c6d90f921c5c37d817500e6415437783b71a55430e33f867b1afa35fc85fc68f217d34ae36c87c90e96100c05280a9000e01cc82a83b907ba0f7c1f08dcd1a56013c04950b5815e02a4003867f0c6618ac33d867d1ba637542be868f179232ec65a82f50b9636248618cbea13f05d420180af015201cc33e841d0842373c6bb8259013a1b5c36c87c70f921b2c37d87170e96371c1dc8005076e348e6c4808b043a348c11180889b8f096405280a900e60f741ef83e11b8e348c045804f1b12427c04a50ad9a42022c6c24129828e04a284ac55b0c22))) (q (q (ReplayFast.packedGroup 6 0x7a46bc8dcf1bb20b2c2408b28831f19fc0068b2b1766063c0c188eb023234e20f4c6830d0219f486b84cb1afa374c1658b3116520ed423d8b251bc60ff40218fe0831f19fc595887b1afa0b2c6a340d58c6e18ac17580070cfe340467d8d0b050203520b2c2650c6e18ac17580070d0619fc340867d1a0636146c58d6d1a6e018c06482cb02ca10840588079108a20fc1fe83b51069059669b867f02d636246c8848109962d8a0aacd8302aa34fc10280070cfe18cc315867d1a02342c6878d1705ea16545e28281104215f40f48d0c82ab35ac6a784231b5a36dc21090a50806360c0aa908f02ca1f2436c870b013a063c0a280650c6e18ac691418f89961084852842300ca001c341867f1a02342c68882f508662efc29181470aba04b20b2c4cb0842108c20180a901961a0c3a58165028a0b6c6e08dbd067a0ee41ee83e11a42010c04a8fe1051e148c0c742db88460b6a0b2c7170df6132c00381651a150b6e38b86fb0996059617a81650e8105560aa825504a635d20aac1551b0909f61028d0a84c3132c6db41658012065c0b28d79099635f212bc79b0dd105ae2118d6a800f001c69f41639b26158c6b6415584b235b2093c17902fa351c0b58d5881af35d46dc867f0c6618ac33e857d1b7a158c6584007800e02f46d840b380b64002003c007016619fc33e80d71ba240146eb840f0ac1035e00380b3081a104c6eb8dc91bbd00366088b3e800f00340038211000e035c059867b04e20cbc093824b02aa0b140398d7b05b6287c6a18c0f17b6034c0b990c882ab035c093824b0cf6001c138832f058a0cac19880b300e6016c33e90610e221c243b887c70dbe1c7c04e828302ee18145ed85fe824f001c13880d7016619ec19782c506560cc402d867d1b1a01f44f2906d044235ec1118191049a420a003c0b31b82049c0aa80b3001a001c17a867b0cfe2f2433e8bc50d0218543e68de0824f049c82380b31b190556059816300e6016c06b800d024e411c858809d0db21f2438b86fb02aa3704059800700e619fc17a884f02ca0024068820d044608a41128d311a4e359c50f8051014a02420aad0471b19049e059816301ae01cc02d81552182027436b86d90db61f1c3e487b70d861c7c37d870d04ae09846e080070166430433f867d05ea2f1453e812704fa35fa093c0b302c601cc00382f502ca0004066867f109a19ec5e4805b20c2347c03582c5071e04c40938dc484c302cc6e080b31af602cc0b1807300b6055486080d7001a001c130438f8cfe19f42e885cf071e2f12130c67f0cf61a0433e8d8d0c2a37841c8855b20d209821c8c07d013a1b5c3e3871f0cfa1b2c83382c50322304410f822304f5095e0598155001a001c3158633070215f433f867b0d0219f46bd86151bc2158c5448cb282c705d46e0415582aa003405980070cfe18dc3158dc105ea0b8c19c8c111725055606b80b30cfa35ec6c68dc104b201f41358221043a05d40c88223076d035e059800d1b3902ce0598407081610146f2823720a9035617a82cb165502ce00680b30422003434080b30c2a0e84003867f0cf603541c880d7208e15ec0aa8163151d055605980d7208e42a4039805b000e0e8400686810c2a03542bd8175013a1b643e4874b0e2e1bec0aa867f04ad035e1c8867f0cf621f405990c101aa003434086150742001c039805b0cfa035c6dc8d750af6181c6a6807d0ab6174c83382231a69035e05990c100e6016c04e86d70f8e1c7c06a800d0d021854003867f0cf6035c3038cbf178e0e3e188828281af02cc00383a1001a1a0430a80d501ae01a41c883a7071e37321c8c0d5001a1a0405986150742001c1c89047215215ec0ba84fe8af719fc33e8db91b7a361430390051a9113fe039805b013a1b643e4874b0e2e1bec823800d0d0202cc30a83a1000e055433f84ff083e286c43b825689ff19fc6ea8d890c0e0bd45e3439181aa003434080b30c2a0e8400380d7083e1bbc33e867f000e0e84059800d0d02185406a80d7200a430405780a900e6016c1c88db91b7e181c65b85d30b2a088c10e8d848723001c1d080b3001a1a0430a80d7083e02bc054867d0722088410e819104460edc6bf81631af90ede039805b013a1b6c3db870d000e417c0f082c518210e46039805b013a1b643e4874b0e2e1bec0068681016618541d0800702aa19fc50d816304af41546c98d5b076e2f1c21583b882c719fc33d86070d1e32fa06bc6330c5637542be8d4c81ab003434080b30c2a0e84003867f0cf619f46cb8d991b4234ac06b87251b3e1a3c06a817500e6016c12e809d0dbe1dc43ce86dd0f361dbc003868f09fe10c42ed40d7801a01f44f28d6f04ba05d4003807300b619fc33d867d015e107c1108d9f03221a3c83380d59976172c65f40b3874203540598a8d143d02ce00680d702c6358c678824d016635da0b1c67b04e20cbc162807300b6108c2108d771ba609340bb86e1013a1b1c6c440d79b321084059857b1ac6058c6c040d587420034003807300b6165c06a9047143e42c421184210dde36f46c4809d05ea1b643e486fb0e2e059400490e681ab0e842cb867f0cf61ebc43e83a10b2e1ebc039805b0cf619f406a8dbd1aea02cc1268d85032e32b430185f9014e028c30285d3044608a438740d58742165c2e4800700e6016c33f867b0cfa) (ReplayFast.packedGroup 6 0x11403740b3849a02ca3c1c1031fa107a612a81e88f0301d4809477b80e243ba3bcc253214d01ae02d806a82bf01cc0af41e180be0782044c0710111083e03a820e82c301cc0b0408580e202121ddc07707750e2e030838a83cb017c0f241e780be079a08ec05d0239047e02e811e82430174090411b80ba046a1dcc0770771021e0388086842701d410943bf80ee0efa106c67b04191dc63df878a8ed31efc3b446f58f7e1bd23b7c7bf0f011d563e587548d5f1edc35747078f6e1c1a373c7b70dcd1dae3e390c68d4f1f1c35347658f8e1e5a3adc77b0ef11d5e3bd876a8ea71dec3b2474b8ef61d5a3a4c77b0e910cfe3d4833e8e8f1ea43ca47418f521e3239dc7a90e8d1cde3d487828d6b1f3c35a47358f9e1e3a392c7cf0f0d1c5e39b879e8e2b1cdc3ad47118f361dba355c7c90d551c163e487048c431ed4310470f8f661882386c7b10c411ad63d68620867f1cec19f400f8d6a003a359c6b3001d1abe357800e8d571aac00746a78d4e003a384c2f502ea095418d412980be04a237ec0d300ba421237dc07d20351be6028900687a701fc1e9409980f2026204ac07901290b0632382c087ab01fc1ea43d980fe0f622d5c67d0b5507ce03381f2844301f4110421980fa086210dc07d0435087603e821c8ddf01f47e3421f80fa087a352c67b0d491a8633d86a08d3f19ec34f46a38cf61a8a237c64508dd136633f84d88b5f19f42d744db8cfe136a26ec67f09b9135e33f84d6825f0194097409380f2024a048c0790121025e03c80968ab3190c2ac44758c8a11d2238c64508e111b6322846c88e7191423945ad8cfa16b22d8c67d0b6116a633e85a8857f191c15f42c38c8e0b0a0b3c07b02cd137e33f84de872701a41c9439580d20e52374c3491fe11b860248fe08dbf019c7d746dd800e345236dc0071a251b660038d0c8daf001c68246cd800e340a365c00719f11b1e0038cf68d1f1c5410745db8b821a2a2cbcdf502da37b22bdc065027e41ca2b0c53d0059157606c812b80ca04aa178c0bb05e113fe061807905ea024c04881890b8a13a434586470c8a189469785af12322ae2096c06502590ede0618079012602447df8188872f171412043918452089473241e980ea05d417a81e902bd0e3e84c871685d717141fb42db82620a36021806320990a0628f818884fb01a41cb41e983d2084a139c51f0a1d09867fc850e846f16e4121420d8bbe1a920f4cfd30df9078e3b88734831f3c440b5c2cb1d85059639b875282c71f1c37c400da0c600320aec029002a0dea006c00d03fa05560038d08811701f47e4400d9a9e368c006808b0d02185431b862b067236e46ca82e30666055433d8b9d18420c545a341558c0e36c2093c41f0af9048e02f81e281af0bf44ce400d9b5a1a04045867d01ae01f4135821d0442067412380c3003a02c421182610019035e06b8dac80df018c037409d8dba027206bcd730116035c11b805f04e605d4091812705ea065c0aa8ddf080a031c0398d9f017e027436c87c90e2e083411190a0824f05546c841238d0619fc340824307fa048c17a815d024e36746ef82290996295a0aecd2902ab132c006c6370c560b8c19c800c824f19fc1f08a51174608a42658d9e824719fc31b862b0cf634746c88d8d09960f845d18c35062a0b8c5a640d784e605d403980071a0234446818d0500be02fc20282f5032e027436c87c90e2e08341118229044a33dc67f80d580f2013406180908117353c003827d00e6048c06a867d00fa097c10e8223011640f40ba8205000e343c0038d170822340402f80d68247035433e807d04be088404586830c6e18ac34083fd024e108c21081231ab2354c6a88d551a96355c68d815507c20bac69982cb09022d2a091c0d5024e108421186810d06022c1fe867d00fa097c11082090cfe048c6df8dc1215a370c6de815507c2132c69d84811855049e33e807d04be088400e867b219e17fa091c073024e19f406a807d04be0884045816b051a05540ae8d791a82373c6eb8d251bb2096416580d3090202e4091415d82d618ac31b82eb214a01cc045867d00fa097c1108191043a088c81e815d01a6058c265828f0019058e6ef8dd31ad234a419e803907c202e4044800f21a21b3a0aec6810d060ff433f867b21ae350c68c83e1174630d418a8b4c82ab009c00e86370c560b8c09740d7800e34046888cff19ee096401c83e10172417404440d58c6618ac33e80d5024e34fc0ba86ef1b7e35d46c28db9104216542be8dbd01ae158c0ae8bd8824f05546a8816b024d05560b586ee81ab001c0aa80d51a7e058c0c7827d0c6e18ac175867f0cf60bd40b28d791a82376c1658b370d1e410c6ec41658c6e18ac0b2418f800e09f431580d50c6615f40b18d3f0c6e055417582f5031e35e46a08ddb0d9a0b2c597418f82c6035469f86370c5605540b2c2eb05ea0814003867d1a0233ec83d8d1682c7035469f86370c560554175867f0cf636146b68d371b260b2c0b18381208619fc33d8d9121a61a3c5b741638c6618ac6c4857d02c60bbc59740d59a7e05540b2818f00d20e04210882104ca18dc31582eb0d0619fc34080d5019202c403c83fd03d236fc86a8dc110c634820f4c67f0cfa0bd4419884f10a6212c86b83b5059635e20c7c6370c560bac0b580d51b4605ac17a818f21ae)) (q (ReplayFast.packedGroup 6 0x1a2a615c34904f90dfe3b7879286eb0dd400c837e984318ec2ac4c118cfa1a2a607c4f30a2d2f6e271844708dd2f66336859097931d7c3bf85450c3611525e3c6430d152f1622384729787075c1604b6f89ca192c29a83cb09ae2dbc2d44bb383a20b0a5b7c5c909de1a425a6c36d0ab12cfe323868a966f14d42d44b3189ca0f2c26b4b2b8eea1452592c7c30ce52a3e2dc868a95131eec3394a578c86176a50dc5390a6e00b2445c44709ad21462f480b09027204c17f8850909f0a5430a459d80ee01d42ce47ad8f7a1e4a3d4c28f06711676294859c8e6710742fe473184d20cba38dc07708221daa38cc07921c11bc627284dc8d1f361c2b34621809e024a2cbc3bd07b60d0c7ec4561817a02d405d8e728abf14ec2d4452f8086024a27fc01b208910f60708166870f039c0b3437d82f20b2c08d43598176094c0cb8596867f036c0b3431b8b6a213a109c16702d203a426b41e9844a06542af4007800e3caa01ac53f0ac1003e2648508800f3b7c00780351e2207a4003835904a6065c19b821285d3150431f421385d23d3a0b5c4eb02af19143454007819604c41be81971e9e055c7a780cb000e04c419f819704a60bd4109871b0e6605d4198831b058a05ac095801509fd0e0e333869e83d3003c0658f1104a6065c01a813103d2208c7028187066e38ec174c2f50e62286a0f4ce2d1dbe003c01a8f110262032c17481e906fb0cdc0c342e981960ba21acc0cb067f04c40c342f7869a0d2c31f423b89d20fda107c2cb019e04a4378811a831f063c7a74035806a2a2405e8f6a83d33d3c0cb8156806b00d4795415b854a0af201acf11001e2a2401a815b04c6094c19b87a882b7098c12983370d1e42dc5768ef6806b00d476f415783d239ea01aca891e22094c0cb807500be003c3d68115006a05d411d8e87005e01ac36186c52102222c35686e50252084c10782c502ae056c116857b010e1a9c77f8ead07ba0cec07c845306b23dfc02a855506f908ee0ba8253032e01d402f823b0ea23ab4068803100d61b0c362908111161a9c3728129111a084c297865b05ee055c07c843d0c42069c1684035801e3c4454487ad04a6065c03a805f070e00d410982f505ee3a1c017806b0d861b14840876b0d5a1b94094888d058a196c19f857b1d590cfe0b1833e806b094c03a805f0e32424c35486b120a601ac4468403006a00bc1c1855b1d123f2c7474387801e3c4454483871e9d11162db85ae870f094c0cb807500be0bd4109871921262bb435486b120a642dc035888d080600d41c1855b1e023f2c782433f81a205b43538161010e03e42978387088a0d6419f41e983d23a8a3d6c253032e295c76782f504261c6435490b700d63adc01787ac94af094c52b907105963d3a3d6caed1cc108ee111823b0f5a3bfa544ca89001d2a362f8869e951308147164a7d80ca02c252bc17502e63b3a50fc0b5005e01aa50dc3310e120b142bd818e93cb16f43454919821a044c06e82bc91d718042ff887d8a7616ba43dc5e10161003e79e800f1e5520fe3ce837a8e1b108c41f433f867e1c3243bc2711fd1218e20f8394909f14d42d7484d810a03dc37386ce801f003c76f484b8682211620f8ff6907f1a743e447cb8f9603da41ac3e5010d20ce275846e8d1f1a3c361482186823fda3e7c02b06f11f36320868a8f971bac37147c984e21802383c707064d0ad62d785350a7e076a007c2b5001e1f2478847a98d1e1b0c3d447c98176065c1258f6b1cf608a4107855f0e3a1b4c215877a8f5301ac0178e7a8d1f065c84081e1058a0c9a2cbc229005e1ea211ec23d0d150ede275868a856b003c05d8f11032e01d406182b502620edc3a88223030e0cc434743b78262001c7518dab0b2e3bdc02683b68f8f067c0ed42db88423f2a15ac2db056a05347b683ab1ed50ad615a804d0186065c1258ea305e21b0c4458389041d0b6e16d82b487231e6c34542db809a001c6d583b6856b3bdc05d824b044a1eb2007c00f05b60ad47168131018e0e443cfc04700dd0e4612583911cf61e7c77b470784e21a7a16dc00f05b638b22cbc1970496089401e820f0e321c1c3e342e982620ba215ac0b71cf5003e15a800e8713088c04842b5817e3daa007cf11056a065c02f824b00ea1f2c6f682290ef2083c2ad87190e3a425c35886d303c20b142cb857b1bfe05cc069811d1aba0e242018e4b04fa0cec1a0800f0076390a2cbcded0b2e1f246fa479f82de1e7a3e5c8231cf608a40cb824b00ea083c347871d0da63a8c73d83050f9300dc04242b59e220ad40cb807501861d44111868f0662061c0a58e2c8abf092c2af820e856b0ad4716435b8b6e1a2a15ac2b5044a0d6a3dfc02701c60afc0ed42b59e22065c02f824b00ea1de410787190e3a1b9c38386b103c2196c3df8ea301a20ad41adc2031ded0ad601e800f036e06ec07c852f056a0d6c2a2843d20d51f1e15b81b68f7f065c03a83050d1d1ede2aa837a8f6b1d5c38747b38d5201aa3d8c5550f5f0d041bd47ad832a00cc3d4c20f21d201aa3cfc039032a02147e6820e8f3b0d1c1a2863e8f37013411e83f5012907a60b681e88f2f1d6c28a4795849a02dc01c82310f191cc610990930e610ba6021806e83d303440f442e185c218c4174478f8e361ccc18d468f84961a3a3c6c07121351e2e02f90668f0f) (ReplayFast.packedGroup 6 0x13561a183d285eb032c19b818d030e147c0a9415f8cce1a82004c4d52089000617a82290dfe057c00080090ef11bfe37f908b0e3a1b443c0800301091de61258d168e2f01740bd8d5c8e270d4431f413f827e42422ebc0e5025d09e62b180770b2a065c3c581230ef21c4c13c87170bad36a63238fd690e710742d1835107a921c632786490ca219344388c0b05f22eea438cb6b192e0c846cb86a10bee14144398871030a02c248acda9122a228407989e0922b03bc07a89149b5323244bc80f115d1368e3dd877f0a8936862f28d9f8cca1a7a15cc61d057136761b08d998a5215126cbc66706421a8a6cac35f0a89364e2528d9186c22f226c6c3cb07fd362e1f3874b8e961e126c4c2a902020b026c3c5cb0a5a16626c2c4b917b5360e027809890fb01fc03e887c9b030ce413a860a9aff3d7c71a839d1ed135f67838f110b2a3c626bdc76f0f4935363f78d4d039220a418487f89a9b1fbc03c807d1a9935de6bb87ee9af301e403e85c303ae09126bbc07900fa0a3c6bac1c9047d35be0e482c29adb12ec33c47ef8fde207418587f89ad7052c1614d698ba23b2a6b3c0f11aa5358e1188e6a9ab313946ac4d5b885618226acc07f00f200940098d5906f60fe26acc07f00f217041fe47ef85fa1fba400c4e91001355e7dc86928e1f1c3c6a7c75308a91fce27087f28fdf0bfc3f748018b7a20026a5c07900fa0a546a5482b89c20622400c07f00f20ff23f9c07f00f6140c26d47e38876115a3f0c07f00f6138c6a747df8fbe1fcc3f080f50fc51fce07880ef10551f7e3ef87f301e620026aac65d204d354e21c849708ad354632e8119092e03c4243902108ad353e22384dc9a9b0a3c11f456d8ada18fa6a5c5bf0485352603e8079051e090a6a3c5290a8d1f160e48244834f0b440d387c49a8700840974d418bbe185269fcea71dc605b473f41ab835206ac31f4be5881a0cf41c58be5077d1a9e02f81930d4d34f60698d109a7709640be90aa9a73040c1614d378ca61a4a69acf5b074e3dc2699cea5074e3a7a698c421072934be12f82351a57067410c4d2984c6349e19b83268e5f1cbc3dc4d258a523f12691cfc30ce1152e294854a9a431eb42cd4d1f8c16347635d87c083d316540f44d1b805e0f840434d178452345a68cc3ab074e3b4268bc0851f9a3f7a68ac263064d1ece3d986ce9a2701f413480b09a2301748434d0d80aa00b21c7c24b04f60e3c7ef4d0b8c0e0a0a615c0e1025d106620c8c2a8ec309a419342ed8c620bb415f876105fe0bec6868d0b05f60bfc17c8631057e25b2686c65f0cc60bb431882bf0ec20bfc17d898312e625a427b83151a191d8632f87610612344c68889b28ec3197c1768761030618c415f8abf1a222aca689c7610612060c4d34d119a260c2418389511a260c243b08d111345344e3b082ed0c620afc557896b061628ac688c7a909ee0c34686cd3d0fae1d6c24c85168ec30bb431882bf0ec20c14180896a8ec318c417682bf0ec22aa265dcfb90d211d86184899c85db0bb43b08cbb1a1a2aa4182896a9a1b1d8465d830906022672681cabf060e299265dc761197603b432f86490c4618ac6818309060e268c4d989510306269c27b8805134212ec24c8d0d135e16fc34584e31fda3dda686c5cf0862405a681c76105da03b432f8abf155e25ac1858a2b1a062ab440281831565340e1768761155e197c55f8cbb0c92188c31584bb03062acc27b8d030d1616fc2e28abb1a1a2aaa681caaf0cbe2afc55984f709c613ac2358fed1556340c55a849906be3e62686c5cf1a1d340e5558ab30b122aec21684991f4d1d861768cbb0cc6197c324862d05fe0bec17e8d030ec212ec4a6898312e625a418a82a3030625dc27b8d3d0fa21dfc3b68d0d0d12138c275897512de10fc26790bb07660ed4293897d12f216a42c485c912fe343e21690169a1b188c315862f0d1611b42dc85c306aa25f44bc852d0a891d861768d0305f60bfc07686630cbe260c4b9896912e20c543b08d0b830625da681c2fb05fe0be44b642ed8c620af41768d0305f20bfc17e81c912a5340e681899d060607244a84d03860a0c2c0e48a4e9a0326841828b8e85db18c415e810701da197c176830b05fe34046818d0b14ca201452a4d0b8c6233c2684c5270a8d341621c849108ad340e0e48a529a030bb417f830b0c620af40e4818314b133de392877c8ec310e43b042ed820e32ec076865f03060cfc17689a3136626844d388058872124427b902f08ad0bb631882bd035e041c331865f05fa0bb44f589db1316255c4ef831503ae34f44f087838fa2149c3bf854685db0bf431882bd035e198c32f86490c5e0bb44018805131a27ec4ac8783062a0a8c0eb89f10a4e33dc2a3843b0efa27b47dc86950d2613bc2e884df07a227d2176c2fd035e10e417689671336075c1518cf714310bb621c82fd035e340c4a7898f03ae34044c882ed19ed340e21c82fd035e0c541518d0119ee256c0eb8a0499ef149c8374cbb8cc218c465d82ff05fa33dc15e81c912bd34062488cff89ee34f467dc51719f31d6c3eb4cf785f60bfc4bd4761892234f422b87610fa532ee3308cbb0cc226ac318830b14ba33c60e482bc99772adc18489aa996f041c15f4cb389ce1a2a089c4e708d9043e0898015021d32c62e68692995b111c2364c358b66)))) (q (q (q (ReplayFast.packedGroup 6 0x2f40568f6702f6102413980a1066e0632139c06500d23b040338f0f00b20b847a6825905961f646b040ad80d2019476087e71ec6123c0338f0f09de1fa417a8887015a09cc18682cb05c22102139c0691e763d3419b885d066a1ce433a40ad9bce04f403280691d8204cc01887e71ec602f406780671e1e02b40318275049a0bc436186c50d92081c37586e50d6e1edc1be84531e9a03ec13983010d3a342c7b447e79bce01a43f34df5814200440494def82f6046a6dfc0ab0142007c0088dbf053a17142e18378964b11941bb4757890a1d5c5924de780d2018c7154de58142004411c80909bc701d40cb86aa9b9f00dc0b680f89b9b13a44f2487f8c7211ca09ec87f027a1b7603480630dba38aa441c24d110536ee68e86089107094c70a487f91060e9c43f4a578d8601aa446c2310111220e441813d00d23d52442c7c10ce9220e1d0887f827a36ea35cc6b9086921d60c981e090d7173c2b248698b9e0c4c69b483190620eb227fc1550d1504f63eb806900c604f423483899be621d4750413d827a018c0aa8388827b1f5c034846510d204f427f8ea090d3018c2328df309ff0534434413d803e00443eb846506ee139427f83ed027a01941d08ec51ed63b8424084cb10d521b671583a91ea9219e1d1839b1c51205e32786728faf01a43eb87e790ce210c7b2413d8fce205c09e88668f17065c3c54867874621961d08f70902f04f43f38069102e210e1d58f62902f01a47b2480984a622323f3c13d0fad1cbe39790408faf01a40318e2b1c620e7c71745258e0a1c8223fc5bf0d1504f623f80631c66147c09e44839ca20f8c6f7447f827a11fc1ce83a700d2147c7cf447f8a4a04f428f87d707423e5c0a6846910d10e2600f801106f6295c1bb413d827a20241c48de511010e2623f87e90a4a0e24292880908fe120c03186dd9c5217961cc8e2e8907007c008848308d2205a241c3a11b7511fe404813d0fd2221c056806900ce11fc1d083a31b9a3794440886d0c9e19bc3dd87c10efe1aec28c8dcf0a1e19942be85c90bca1824442447f90ce202409e87e9110e1b7429280ad00ca018c3f38e5b1c02378c2318de5110221b4287847f0906210c33783550c8a01a403387bb0f821dfc39d8519076215f431f85e50bd60a7c4428883217610ac294886506da21fa6f2c38510d9378e0318de690cf202409e87e9110e018c43384a91bca378c6f3ce47073239526f1c13d0fd2221c43384a906aa378a6f2c13d0fd2221c43384a910120e744338de39bc619d26e6c39d105f0e847ca4809827a1fa4443806900c620bc4048867095237346eace4d1f220e9c7ce48098a4a04f44048dd4905f04f42928069105e11a43f38f64905f1fa4443806910ce12a425f8f648fcf04f43f488870a4a12d43f38809820e2024184882e8a4b14940348ea09bc71eec3af845a8a4b149443ac3a11d49205e2c0837a8fdb19bc37ac6b50f7114960318df28a330d54292854f0a8a21fa09ec0630a260bd443a8df70a2621d43f482f5102e14643bb86f5027a1ef46f18675029a1fb26f1c8750fd20bd440b80631ca921a600d8011021920c63a487c2902f12bc25284b110d21fb408388310612205a43ac2f51d4a0bd443a814d1bc521d617a8f710fd221d26f1c7e900d2131c2348dac8f6f007c00887b685eb1fa4034806302ae38ac1d58dd31eca0bd4750838988d212fa17ac06902ae018c7158f6700ca3b040338f0f085210cc21880ed0266033c6f186c30d8a1b2437586ad0d6e0df47a68de51cf20bd403480671e1e02840088f3b049a0e2413f4de580c601a471580ed00ca00743bd82230df60bd479482291e75378e03180691c5600c40328ec1026601aa6f0c3f50d15377e2a8868a9bbb192c348488f879616a243ac4af093221d20abc43102ae0e7c4474dcd8fd212fa0abc3990742018c0ab8e289b970cf41dc4d3d82e634f20abc01f0022055c2c5837a82af36fc1cf86dd015a19140ab8dcb1b921422421c06700c638440328e010cce1a5c332869b1b9a210c71f4dc989c61a2a36ec0ad00c619ec33f850d0db9055e6df846502ad36fe00f80110b7a15441bc488f8fd2223c6af86748fb7018c03880770fb637a41f88e2c8fbb1f7468847eb9ba638aa3f4cdd71b921fa46df84bb0fd5376629385449b7f36fc3f48069003e00442c6837b1ba51fae2c787ea9b7f018c00f80111bb236fc7144ddb89ca2cfa6ecc7e900d2018c1cc8e2a9baf04c46eac0a10311374e1d083a71ea9374600f80110aa20dea421c2cb1085372e03480631cb60e847d047eb8fce10c43f54dc99b961fa46e4839f0fad373603480631cba158c72647e98fd2018c6e48e330fd237246e64dcf80d23e9c1d18f9e9b9b01a47bb83a31ecd37260568dc89b9702b47bb8dc98cf2197c2874dc182663b1265dce331d9204cc754477399761dca3ebc0691ecd1e5e34a87970fad36f6008801d0b8217140ed47818f0240721dbc5bd076d1fa66de8dc100d2019403185871d8a3d8c71787e902663a942348daa8fd31fa41c287e49b8f170c0eb8c21057937167b18dc39b5638ba6e0c4bb1b7b007c0088dbd1b7f16341bd4dbd80c638bc6ddc0691b5b3d8c6d5c39d1eb135766c98b2a8f6b19643da90349a2f14543c0c7670ee51de60a490908e3b096c091427d884209f237fc53b0b61) (ReplayFast.packedGroup 6 0x3592704c4fb15ed381617f8974827b14b4326813c9bff1d4c3c24df789ee27b2564c97b060a2b226facddf0f7b1ef43e94de78b9e412a568c30906022712567c981060a2b3a4e1c9c315992b2e3dd8674938f271c568488191022b2a6f2c309141d378e3d186089a770a3c69d4ddf8ca6173c34849c386120c044e14d339a6637ca4e3c3090602271a6ebc5cd0ba23332637c5cd0ba231ba6e8c4f309ee3112455c0f501e622aa6e7c5d11f75321e27d8c868e5f13cc3974dc180aa0dea6dfcd351c6136f620e86149b5b40ec22d4c718b9631c26d5c3850ac9368e27b85169b1b03d46824d6186c2404241ac8891069356614782469aa317348254acd92fe0c145664ad193060c1456841d986e207642ac47bd8f7a410269bc5cf1a6d0dfe1bf85469a7707341234841910e2102626c30512f126de6268309060226da626c971060a2b0a565c97d060a2b2a133c4991899068e0d1826704412aee55d82ff12fd342e0518221004e059a680c65f0d452dbe17d8898966f0a441234ab395662c961848ab985f6269a559cab305fe25da554c88d14af0bec18489a0911b25c417f8aac91130c2417d89ac910f0c0418482fb133922061808309138121ae13585fe90bb2ad417f8978908320b441dc30505f225aa41acab905fe25f2416c96d05fe2aa213cc24b04f100061278000905716dc5b747bf81b21efa3c6c0b70f19200e329886a8fd31f846ac47e780be34ea107c179041d02ce05d80b28a33193c28c47e5807222323eec4e51b191f6e05c88348fb310e46a8477981c21de23bdc0b50ef51f5e2da8b368ddf099c37747b7809a076a39cc3bd07aa111c1a184728e3b108c13580b08deb10b428a46bd8d7a3eda372c0f31aa51b6634486d88dbb12dc33c46d988da18bc33c46c98642057a360c7a30c151a9e31e82e68bf7340417c82ff136d17e617c82ff137114be1b2854a8a33125421c848889ff0c241858a3c87df139c23740e98cb2193c32a8cec801303a400443ed818214ba1c8c44709b100fe325803e84fb15cc13e438386560e0c193437d8b6e14f41e485a8866b20ac82242f58bf202bc2fd42cd809e024211cc497093a128c6324235809201ba0abc64d0a4e368c338413d8dea19c207dc5630e3902b6275847281570e6472b40a18b82190c044c4e91ff5019e21d845480c71dd428d40598c561a2a01fc6c10d21007e38581e0803b19d400dc7c30eb6146a008c13d00c6006c008801d026604d4718401d802202b403280631bf60e8c7634011827a006c03180ad00ca00446fd83a11b81004609e801b015a018c09986dd00221204719851f1bad0046031801b027a04cc717801101da0b0c40180ef1059004600d81310142061c008801f003604f4099855506f20f743db846500c601646f480b9015a101c01f80671c1a033c055801d066203ec2e285b707de086c71682011c2e220c19e80891c3e08a4390827a81f7018c00d813d0266341c27f405980c6006c09e81331a0e05540508058807f018c00d813d0266341c0aa80a1006e00fc01e8de91c52382402cc0fb0721006e056813d00ca018c00d8dfb019e38bc203815702f612041668e1f046a0cd417a8063003604f40328dfb019e1f5c71780ad080e0e64714815702f612041668e1f04721bb40338e0d1a0e055402c837d1ba21edc70481930d560cf471683ed0d150df603180651bf6019c70680a106fa063419b82e11c4e0b2c41d437d89721f9219ac06300361f5c71780ad073238a46838155003e00441bb837908ca377a17ac01b00c602b471783991c5201c43ed8de907ba37d2166c06300ca37ec0338e0d049a02fc3ee41578036018c0568e2f073238a43eb848f00ce383403480651c66147c0ab87e9110e0b3442082e1061a1cbc444869d0d3638d417385630c7615f444042cd8fd2221c0318e3300ca37ec0338e0d00d20b2c1668e270e5e19bc44487bb0d3a1a6c3bf8e350ac6220428c857c8473006c03180ad1c5e0e6471487d7091e04f40328dfb019e019c706806906fa389c1398e330a3e055c3f488870e5e222434e869b1c6a158c440857d0c761464173873710821f04166866e846b00f41008e08811301c403380631c1a02ac02c801d07ae1ab43558de30776064c70b85931c12086c1118235011202dc70f401b8fae01a405683a11b5a006c05a8e7d01f636bc03181551bc237d207dc01f00220fcc592401b827a00c403586c5047203ec09e80ad0742019476280cf0dca1ab4018801f0036004419a83771bea114c73e8dcf05e90cd600d83dd07e239f4043816d05eb059c77040fb827a02b41d080651d8a033c0338f130fae1b1437286c30062016400f80111ed601dc19e86a71bc63be479687b70aaa114c232837901f60ac46f28dbd07f90bc67bd8f6f0b2a3cc2139c17b0902047211cc0ad074236aa056c0691bce02b46e98f62815b04f403280691d82379c09980311ec602f452b8de7027a01940348ec10266033c3f38f63017a02b428f8f6702f6102413985211b4e018c36c82391e760cdc6df868a847301a40338f0f00c6016400e8275049a08e2056cde700d204f40328ec102663d8c05e80cf00ce3c3c0318059003a02b47b3817b081209cc17a8f3b049a0bc436182398ed601d40388f291cf2081c11c86fa85eb379c09e806500d23b0409980cf1ec6)) (q (ReplayFast.packedGroup 6 0x494173409581820252000c0b700013bc60f581ac995710ec22c48d586222352641c44708964112611cff1190632aa5c5cb8b184503a607490d29ddf2b9c0338b00851309141238289044129e62f187db0c291b5e25490ca8d8f29e4540409b8dae026c3634e7586d611242394d639e46358c7774e6f9e5e3d041148e7e9ccf01fc877425f84be3c9473a822d1de9097e12f8225046239ba12fce6704523bc210ec25f043941b628784da8fb7097c13285aa8d9b097c10c409ba0da026c11486cc807700ec3ed50ef868600b251fc2fd05f628fa876c0cf0239422614a82469e9709a41104f37a11200320cdc47308ea18bc31e844b1f6212e40cd8d3da1220b9a301c2710c052fae2408d3c97172fac1878b8a9e43396c79b8f4b01663c82875d05509b92d266de83bc834f192c0d3902c966b2cd45a450e98682438280dc4af2035439e17390e581ca18fa871cf411df608947974b1f957a082c58f50e1854e0aa401650dd814602943014dd18c3211525a4cb9f062a2d22641c4f71905248e6e88922a1b713c46294c7b9b120b04153802c98ab10e463d47bd89de1ef2497c63d05c523d618788f49247311c27d8c549243248449784fb1245418e2529062926b24d4278892c971f2e3c18a8b3a966b0c4c1888b34a1b3198c86a50d781ba037c31f50d5855a0b8a7cac4291f29434e3268c98a19310a456f4f9586ba12947ca47bd8f7a37727f3cfe70956124c4964fe798a6128448f48f99fce12547f384ad11f1431e22683d4928b12844a24fef861a32c27f3cbf7094623da2cbd0c90956431a1e0cfe70b2e0f047f748c1896a2302868c4a9096a243a866d0cd219f127c25a88b2a19b127c25a83071185432e24f8bf6a1933144250891ca18f124c49550c5968a240408c8c08a18310fc3f650bf8a52365285ec64b0ca22e22196c0a3065942de1a083928b3314a42cc4759883a1d6285ad03b0cdd42c608c8ec6a15f426c15e50ad8b9a347c8164dab8b9636aa2a5c54b00cd42a684c82bc916b12d445a500586aa4012853c49f191d42961b38472a1471ef47ae50a18b921a7a442c8850a8d427e12780bf20bd2d8e327865116c5426e0df81cf005942562de8400a0bb193c3288b64910b1cdc4424fc3839e0b021bfc37f0f461dfc3c88d470456421a3b7c76f210d1fb632887ec9aaf19bc7e18d468e231dfc3af8d472136115a32bc6570cba323a297cdff0a5d152e6ff854a89fb355c3d0409d813a1c4427e4c2d89f630b26ebd0950a111d6603f87589abb375c82e8cd68f0b12946ae47498e921e1284eccfb0d29426e07681af058142660fb82e6a12f06bc15e437f8a52182c113822f06fe421a3b9c7730a2d320627984f71901248627984f71241421e294859a9bc710e48434d5d886235726c9c4311b26378a84ad02508463402228c02b08a1424e076845aa11f1e741bc5087894a3a22842c4f10a2d420e6ff854ca0f710ac1f3504b8c9e412a584cb0909b941de216851aa0e702bc13585090d4941c63d585148f031e0428a506f8b9a4002834c3b306aa0fda833c4930956248a831c4990962243a3d5c75b0f55407621f84f1203941861da8d8684ef09dc30547258e4a1e8282ec5cb19a1415e052850e8d23173432b8690a0ab106c1ea501186ba4042829cfb71a3a40e2828c01700560dda826c3690ab134866908670961b413458684a515e1413625784a915cd412e29685cb0ce5410e2858f76a07b410c25284af207908e682184a5095e247411c8c50a087412c2549042a097311c24f8c64a087124c646503d8932314281dc64b0ca219345c15035a1220b82595c53903821562268c4d109e22caa817c41b083a3ada813c52d0b96166a810c6510c9e2a72584c41b0a1d2bd657a8b0909e22bfa57ac4f709e62bd26ddc42b1b75231e81088c709462bda810c4b30936230a53cc8b9093a29e280dc4b5093e248a809c6510c9e2cf2803c0af0a113dbe1b6834307a93d762e68ddc9d033dbc7ae83e31d01401621b846ca003347c8204fb78b9e18227cfc34307b128e67cb8f9f073a395a4becfb7147225f23c9c4f30f253fd606280909fe313ec2798c8c9e633cc451b421b84d2086a7f4c4290a293f4e27d8c8489ff13fc4c04fd18ee215927e6c30712bd3f267e1866e9f8f0c1c4aa4fbf80a211ca427c5bf109d348e6918d989d5b10e4744c3611b3a353e6a7878492db25b418083091d5928b61848e8892db28b44b64fb7860e0c244b04faf8ba2194c34847ed85421fb27bfc36517912a1e1838a8691a703c44694f7b89d2148a7a7ca31061625c2730ce610f093cf627b86909e630c2c4bd4f05861625e2339c385093e3c143394f2b8e4a1ee2782c7c10e821592780c5270c9a3f1277fc2a10cb61ad277cc64d15413bde29685d11b553b7e14d83389da319a41734ecf8536185275bc65f0d3d3ab6183895292db2534181896c9d47193433847138b9218521a7c34f0e2528b61828a2c9d1f0c1c4ab4e89860e257251cc30b14713a1e31784d8945b0c2c5164e73809a024a732c439137139863a9845a86a30d442a04e4b95e20c244f44ac192de0c145604e3b86ca403a413c1cd04811fc63f887f786120bec3fb47f18fe20bfc4134ad18c6a1a2a567cad1159d31f625784b5126d1e4e27b8c7c8edf1e4c3b78d9896571db45954e2781e6) (ReplayFast.packedGroup 6 0x27c009806e9c27082c6b14e0b9c161654709516f8f521fba8b6c02b00520aba8b5c5bf0f9921fe275836d10fe2d328b4c64f22c9459e014844d02ce1bc28b2cfc91b310f0e1e1850109ad2f1e2e18bc6a2c701f403f831aa2c30914062c0c50125457e29c81c5169945760e48240a2b70d946cc503783f615f23e4c41d0f911dee81b877aa2b30ecc2cc48bb818e1e7a44bc8bb11b203d444b5157878a16a28aac1f10b21454e6a587eea2a3190432284c3030612fa8a7d0b90505047e067811ea29b1dfc2a6474b87d61d2c2a6514b82b22ab2835d06b0a8945260ab8a0ea28f060c81e5145849a048a876c08d048d3bfe2938efe9b0f07cc10349e982f243b249ac6430c8a1eba487c9e901e62602461c8c3113e03d44874921924224d449e480b89d6202a690c52d0b963482418c5cb1062361a8a1c2750e8d439e17390e72121450619087a8a27f2f2454447cf802e1f3a89ec5eb0d9144ee06381889bfb13ac1b6846c8f33108c3cc405d80b601740308dfc9b93191433f8dc89bbb13cc6ee50158c9e13c480a40958086025289ccf370686003289bc64b1a4544d66ce84a91f9144ce029846ca047403c21c9022a26317342cd45ff884617fa412c70b0d621c143918824a25f036c06f84d8a25b173c3299016a25717742af492f8c5e24ba60ecc1d17320c545a1512985ea17f421186a2a24f09ac11051259fe21a8a891c4eb08e9187e30f84888bff09c42ff51218c8a32ca88fc02702150476012837881a7034c08e511d8356086288dc41b09a944662649044a0bf092c82f51178452092c13d51158aaa21e2881c1ab0df5427e0b38fdd802a3f72843c029002a16dc2da8378a0ab28ec801c2fb14c13fbe03a80731cc53f7e0ca8225071d3f7601483789fa300ac01482af0f393d3678782cb1e99038607090909d4701148014e6b868641526c0c5b5222935ee14682069a1316fc1204cb189c2140c26c46e58ebe1b9255cc5010a45282608382c292b70c24517487980aa076a406d0e1005a03f415f42e58cce0a940ad9033064232dc0288fdd05c9202e33e85b70f991b062e78d808bcb10ac1af85bb8c1235ec2a241579376055c40685bb141a163c5058a070b9e179413a828f12b6202c4e785c10b6e281450488790d81202e50385e504ea173c4058a090b6a2814293860b0f461dfc6ca480b87ba281c2f2828f0c0a164c2c685c68bcb0ce41868d370faa17942c68a048b77203450389bb02ae16ec4058a0a8b7716fc2dd85b312b6281450485d110f21eec820480d8b0a26ec406815692ef0c5c65848798f22421c10589a690630f7c304480d9416161c506880b8c9641043dc8fb91016256c14785b906723fbc504480b85fa269a403c40902fa427a3d2c7410fa91e3e418866e8bcb173c29387370e820bce35d854510060e64304415793760bcc3e087b90d763ee40ab8587140e163c50585cf063334dc18b860a82af269c0ab8a05141a17947dd858b0632282a2f2c157140a0c544c782cf0f1d0c662e78581140d0b3e0e8815a82af055c1674317861a440a167c9a705fa256a0abc9bb02ae282c506864b05e61ee43958fb90f8220340088223051e17946ac82410f4a282410b89a7062e3eec69b82fb0b92281c4bb853b0abe33c40ad82c3053e18c4154898f00960b3c01681dd069215f218bc80b100e0c3418a83170632263c55c85cf140e07c4103887905c12ae63dc8fb90f821aec3048ddd220e182a3d2c5cd0e8d17960e4878e82af1a3417987bb0efe161450385271b2a273c0ab895b0bca1e3e55c89768bcb0a6c0e483970672056c398415785e61eec3bf8a0d0b0a281c2938d95139e0c1c0ab8d0912ee0d840d789df057a13ac31b8b3e85e70bcc5059041141a161c2c68a07140a149c2e7878f04ea081430587a30f4a1dfc3b8854510060e742f2478f85e6282c8208a0d0b0e281c2e7858d140a1e3c7518fdf0c163f444ad81b3046208944bb82bd05860ce415387510df639aa7efc7a11f7234dc186833885e7163c1794ea38f1e3f7c5039117141644647518a0ca2330a6c0d7895b1fa2446288bcfdf140e06bc3c7895b0b9e445c5028d819a121e0c3bf830d0f46360288cca05222f074418389769fbf161c1794fd18b0e281c19c830d0f06163c50547838f0634da3c7c78f140a0a3c8208a0d0b0e281c19c86530a4e0c344f7858f141634dc2e783851fa21f4a3c7c58d05e74104506419985e606643c78fdea20f02fc204905e8e8f14a439b8747220e151a6edc67f1bb521ae02a8e668e4f1c5439345a78b4e21aa88ac5350b55444e2ef85aa8723138c1c8511189763f523a2c75f0e89443e78a82cb1ea544360ef8566a21710e42425109853e1ad2883d087035e082412051058126091a881c275067143ee0d5822083b317140ec4b4d8b822d3241dc30110751f9605b87e48fbb16dc3ee4cad89c632b209fc0d9027d0fee33190fa87f30fec34483f8800701ac0018122a203197c34f82711a0143fe32284c31b6517de33285f70d4143f632f90fb897a19e287cc05306ed43de09790f585520afa879c1851fe143be25c83ee90a3179c42850d3932a0c145a250cb9fe21a8419c879984ca1e627f8c32301612a8e551830913293c967538e3102663b1a791cf411df639fc3ca8f1487ff01e403f83fe9deb01ec03f84dc8183))) (q (q (ReplayFast.packedGroup 6 0x189489f512b89d24632852c67d2331376e2e28dda8f0f053c3c34ea389d6429204dd07f01350f0e27083c28bff1a742ff414182823a8a11dc5bd0475342614a8d088b4f10742d351138b66444a074c66d01d142262df90889117138c4454fef8b6644aa5f5c0711fdd066e273819a8827104c5f542898b7e0a228e2c64f0ce541ce191907284f3105413c47bf802a1efa53cc5b314f103a632580e88b2f311c2cb51c38b7a36f2815c341069611ca6eac6e907f921b606186209027030c049427f80a240aa07dc10b021e014c65640d382e6034a04ac0fb012a39fa07dc19301f6096c1d08e31104a08147a04095832603ec1cc8f5b0d621c8c12d81af03ba204c7b683f110da3d0410380bf0c0e09fc04a4813832603ec409870b00c20cf41d08e311baa0a32409c56300e201dc4098e7f1eda16047b883991eb64706027834307e20de26eac823028a3a9c763803d019e1aaa436c3a1040a38c2353c62f0d4d219e4368867105d21b64368dd48fd71fac7b1513f8c5a18ec3198cd89f5b0d94253913e8e931d247d6479789ee1e5a187c30f237d357e08c813a902f357c40b51bf854635528dec4b708dd33ae6758d609a3f347c33851bb8dd20baa674c39919d1424e1aa9092a37307c4170505ba3020de27a1c5cf0ca613f271dc6610cf1345625190b099e712ac7574cef8b7a0604428869f0d4a18543338d1499db0d9471d8ceb9bfe151235ec0f10d7a211a674c5270ac9209e2e1828f104d1cf607a845a805700ac0ed41df9e663a0c1148f428243048467585d119dd04862e685cf19d102d66768cf50b9633ca005c0b5005e01ac36186eb0e7a01c402d817b082609cc240905b001604840ef838a904b064c11880b7007220928dbc21309b52a360588507151946d62f5855f0b6216e437751b38cce34f2868c5271bbe1e9440150678b5e16a4135860089fb13f430450638b9e16ea623c49f21a1244e83190671226128462351b189d611b28d7c207235b09b40f951ab857a18c433c51a992a61a8a8d3c2fb14c534362da8d0ca34b0a8c85d50e9a302150480f80170215391633285050bea1a7a4a9c3390f321a8206bc0d712a60be44a840d78606035a034c06921d1390e72283e11c85468e17b8ff6a343005c013810c922f028c0c348cb80a620fa430c861122e03c407a88ca922f245c0778aea812f030c04b46918d2233846cc519f8bbe1b22383c7070d45467602d824d20b5466e1059026903f139c083846f0c7a1124225881ea33316e43e651978b7e37228caca1b03ae422a8c9c0db20894646061918f8096024a842c2031e49362e3b487772109336617b83929843075c6104c7b86be14a46c58d9498431a2463d8c2105811dce2798772987f16cc2dc829c96a3308c66c4869987e310c4348b50911f16dc447518d8c4618ac7eb4fc99f92153279cce1f1e7e0e9c79c4cfb8caa33ec79e4729885a182215cc77f0e520ae42a34c358bbe1a8243dc67d1869178e2f1887aa3174384160518986ca15128c3c36f01591bde0ad8051206504ee33a813b0dee1f0a8c2c1c902b5460e18282f9134946060148019021545fe8bf80f101e625fa8bfc9e701de2bba8bed17d13ba03bc572517d81e203cc4ba517b80fe106c0584f259d8a3a940998e2e997f37945874ca189e2328263fcc7f09ee329a654cca9190232fa748cf2522f63a4409c8dfaa2f704dc09a8df28ad70e142b5517984160e1479451778ba640d2872c295067142ae29d85350b21174e0fd8338849701c412582290ba516ee29385ba8ae3094c2b84c7b86d60dcc2358c7a99fb172c304432b8cf633f4195508b8b861562836c5cd1ab53f3e2db85a894ff2f2c17e8a7e834f0c5415181190946069a02cc62300b1235e1e5844483ab075408482c090b718ec31682e28e0309c405846d187e23e7a0b2c85b11ae0c4c18a88e4800b102405c83e109960584380908b02ca1b441dc8005010d398e17a8601083a16ba11cc2391d4d0f161e285b70abd391e2b98d3084ff088c13f4d3b826204aa686c5350ab10d362b98fcb04fa17f42c8834d0b6a156260ec34104f91a5e34b863e97bf0f747e7425d881609748554bd7803201ba5d8c4e708e52e2e138827d084200940584b8381c643925bfc60704fd2cd60a3909094d71e74686478b82a20a022b8c0750f1515b62b8856c905f29ac4178e4694d70e641ce8e5494630af48198051021924d653582f914c5247e2df829322b9240e60e8bdf061e2e0a47acb7f18360c3c5eb431186222d0418a8b9686230c4c1888b2c91c730741898311165d235e42d88f51205216e42d88e291ab2cd45c548b190ae247a456c8ad1162255c079894c916303bc0788a30915b22c444980f51159234e02981109157013c49a48619146278c079897a90b7235446b48579156234c4c1485396c22ec41878bfe890b10fc242481fa1360b02015c02b06f51ffe3ff881e908f10e424a84569053170441447ff8ffe218442d8857108e082c42947c580f201f43e2485380fe01e403e807b010639b473183b502b2214a414c4eb06da0ffa40ec5c31a75206640e881905fa20a240ec2fb060e20727efc0bf1fbd08de03c807d046d3a5e054807f00f641b2116c22d04523a5a43ec5b910f91bfe03f807d0dfd23ae47585aca2eb02a43f084b70a1145ce1908338a2e3) (ReplayFast.packedGroup 6 0x13847d242138b8a1f32032c01109ca197c2818185224a40bc10980649a9f0d947d686170c32353c2a24a899efe2a22850c4ad159509a6110912704d21a8284dc14d1add421618687a8a0731aec8a1860a92a70044333895288a3009c2284acb9efe2b2a80ac5f11d6d3f4e00890cb0532479a6c1c0991b0601346864fc989ca0f2c8db45a389c2140c31c862d09ae168c7a84035802200d27d2c5030a453d46281869e9e7f004485747ab89ca0d6a394c7ab0e513c162f58d9e9c870d9c8d84dbb9b7619ba5c1cb83212137ae7218dea9b5714b46d54d5f8946357a779c1d7048d3b362db84e9167d1bd637a87291d1713bc8504d3b9a760b026a6cd4d058139b63228e0989ce3fea6b6c20b0edd33ae1b0852719d5353631e83ee978b138c5e242778b9609da69dc63d08e5347e32685cb1a3d205e24d88169a5f443c7634d218c7a0afa5efc527087219641b0906a9783149c1c2854519ee200a5d1cf4d1d992e862df8b3e94b7139c2914a35945a3c1451a4083996e0b0c6bb82a9010605d6008909a810735bc3ab84bb0106296c0ba4b6d8d122962531c5070721296e6b7903314b6193c3288a470616263252dc2c31ade32dc31e8ea30eae123c04181af14b60bf417f895506be257252dc2fd05fe3f244ae4757820e32dc161903305521d5a52cc5a90b5e09ac88e484984d218a23abc2030e9704bc0a9417585fe05d2041c183196e18c46b6863d020e0b0c52c874b015a35bc0e881cf01321d5c5ea8ba51362298c1af842901063a2a3abc107058632dc3a58a59206635340d7863d020e02b4238848f08e6138c0e88a5b05522db44248ba10eae426a5b6c42916d9296e5e08ba30852296a3abc64f0cde1eec3b6863b0c7a1d5c267838107660d4a5b6ca5b178240545da4a5b94b62ca45d0865117bd296e327901517be2e8a3a5c1071ade041c16180551a9a32dc1548b6d0e96296c016c0110059296e1b5885594b60c2c4d4474b820e0b0c02a835514b2353465b86311ada06bc154863d16da34845318855005a3a8c5d289b10852020c3a54d21820e0b0c8198355035e12bc7e4865114820c2c4c24a5994b22f860838d6e97bf0d7c7e44a59934e0c2c52c4b6d854e32da580c0f1108d2bd603d80b0882f2ba41ae8ada849f2bd41278b008823104473e80bf1ce1104605b80b91e7d102e205841708223e92587c69f065d2b06653806718bd294e3278b6c80eb01d403880771cd9233e273847488273ec4239407380e6104a426c44f089a00b23e5cf790c0e3d02288c6a10a211eb606583370539166e3318d6c844b19c43dd87911a3e08942cd479987e618823b5c64d1a411c76560830123a51c6e29a91e08dc70bfc17d89808d6712d424f89288a03331c64884f719c910f61848b12882b05ec883425780fa1c72127ce09161d08de7e98cca845b40e43d6902684571ba42be4227846e1fba107d17f114e03d446741ff861225620fac2ff0616294a0bac2fd12c9058e185889e82c308b472f40859ac6089c1158ef280cb138428084da80033a94042843d1dc20194158903305860afc6a182a900023cfc5768d2f03ea39f47968f13006e05b40cb805f02c20cec84d416181a201cc35982571a7603da000c2c3039240cc15f82a9010a00047a8812b026218c431e82c31d4a10f477080d1056236bc6d880d5220639f4796803702da02dc114884c80030afc15482c320663a94042843d1dc2034403982b1049e05d46b780d51cfa00dc0b680b700023cb43778d2b1e2609ac02f812b1eea04c407b86e30dce058c3b5871b0d9e058420a8f6b010e13245ef8f62810b021416181c901a9048635087990d45021616181c91d4a3b140428f3f1a5e07d47968f13024207fc1078f5083ff0cdc1319075064e0a9433382e6824307fc79240859d4a39f401b8ec5056209d4042819d0dde1bec7898f5105962f84770816d0f960ce409047cb819e1f2c37e40859cfa3a941588f2d010a05b47708be182ce039c15f412182622f847924085845202dc75280371d8a033c04286cf0dce421407b40959ef23bec7b88f65012a3c5205ac1210169479e879833892a7365c1908952a3130d947309188a3cb11dc23c8ecca3c70ff416683f6a3c3073484551df8a4e3652778c2170a7e3bc28eec6670a061a8a8edcdfd0c722d328ecc499087e13c43da51d78ca613cc34a517d8bd6157a08ec013023922c603c823e90af215c45889eb01de2bca088c02900320442348c69110691ec62f7855e881f01543d8409d80e6132c207809c955b06f40e5802c92233d1446948c5a2fa244407a88c4921f243c8eb88bc921f03bc0788aac91a3234448780f101de2bc2468c91d115203d446851d7a3ae26840798898a3af03d407788e6a3ab07ec0d1823ea3a70c244da51d187da081a47ac6df03e609bc6c0487390e6135a39ec51b20521cf2188c31111e9473e5cb8305135118a631886290c6e18f487d51cd95760bec18489aea397038c09751c982ce13725dec2fb1779471e17d8bb4a36b46d48decaaf05fe25ca8dac30905f6268a664c58119912db6328864b16d90ede32283b68eaf193c21f84f10ead33066118cc0986710c42158c32a33303fc082802ca2cf14ec8da4f3d8caa3cf21e3c3c722cd445e05b91169573138455c400182ea00026e5c40d1b95463627391bca27f)) (q (ReplayFast.packedGroup 6 0x206040878f896a127c2fc88e887030c1417c89ac827712d424f892681033ecc273858104b2461452981c902760b0469d835522ca02041c0413ba30a294c33787bb0efe160407689d502750e0630e8bf0810318ec318866f0f821aec3dd875506be356c215878f07d617241c0808123aa15f24eacfb30b0209648c290bf0c3a2fd47ef8b388c3b0c1417c899e8277294c33787b90e561eec3bf813a862716fc890413b862604ec869431394260c1460b413b86262404862813a86270c144ea88a5144a27d46ca83130c3a355292ecd6f03920a3c1cb81a324b7052c103525983de0a1c1034b378b8a023459b5257809601148ea82069aeb0a3c6b781c9021235d440991d4a4ab0a1c110525383920e5c0d18d74a4a31714678863702d5493e2bc81fd10cd35d667881c9040e0a340378d75014618a220dd21907aa0cfc20d524d8c7a0e1c6585241a08240e43e0521f86c20d7c482508f8c8e07548474b8f8c7e1e7423190f890a7214c5c7831305f22c9a7e1c64711963f0c41f41238886010409151478cda451a8d2c49f0952314a600cd51062e42b25c9c1cf00a60b0a41ec83d103e2d4a47dc63d1d4640fa42cc65118022e4c47d8859054646948e7c4430245461e281870682eb47ec0ba82c2a07f0a9c8fd918721c13f7e328866f0f821aec3dd87911aae14a46a885cd215a44c418a8fde92ef17343d187d112ee182a30fc1190c3e35527a7d0e124813a3e31e844b08923cfa530ce8f1e9d258e1808aa490ab215417e903e84b309648e74531825a3452220c441135e0bf44b1444185fe0c2c53042d393a20c145f7425985f2487a091c72b02323554169819304b2048c38586ab0a62110435a524b838e4562920c80d004e3cfa7e9c12b0aba112c1f74d3980520f52515c6651c8a3f4a1f4c1cf1a7105be0b783e8929b28ac920894c973303b45e24ac9861227da4f0c9e1108e27c23c9cb99159108de3c9823697330bec1808b98a49319443268b76972f0bec1808b96a20b005c0de91049207043c48a8ea691c7238c481523f958a0be45574ef98ca23be2643c64d247d31fe63f84f3190d491e923895f05fe2972923c30b05fa26aa922c99305fe2cba532c30b14c9340e1c3833f057d28fe51f8d029487290c18182f91481290e59182fd1485490e0518188a2b30a9c8ac524185fa25aa515c30b05fe28aa747c3091d1d48fe327865116cd21ce27088729ce739cc120523d86120bec4d548738c5a21ca91dc0c3048542f62e2816a94ef29dc18589f690e321c485e523986d60a9c8fd50df85f62cca5d0c1d114112e765d0891f21be00320b1c163116529a653482f906062982534ca6905fa2e7291bc4e1239148d691a82fd05fe0bec4a65235a46a28ac1848950a46b0c2c183896aa4670d7461c523186062922439c6390a0621cc7a8522f9b020c6c2f883d2a45b435c08645e9864a17a40af522b88960702801c2ff13c528ee8018a3b061625fa801c307200507060e981c1005932de1528cb69de7170c77942d985b2054a914c09b0019489e25489de9ce739cc1215225814a0632533d22114cd313662691f6a447461406b5221860a0c0c4ae521f85fe26f290ec3091351486e47682ff11413296270868a846f08dc652441b8722106c90c509f978a427c1c85219888e138c90bd1c901b61372904d20905cd48567d8863ea4270c144d152118c8a19fc223863ea41f0114239520d86aa403a905c14705cd293e19280b081af035c182830b05fe293a904c2a52122036415f51fb821247ea903c4eb240a11bc23683672285481627584491f62450c1b78474a26744cc23748c189522302533c9bd0616299a901c10f1d4d48061058f2ea3ff365c21186c8a3fb060438051fb820200b28fcc309162d47d68fa897905f626a2060c2ad018131361808c4ca3ef2e5c17d8ac6a3eb0bfc1848ab4887b10f450a51f38b8e2cfa3e5c7cb1ee13f7e7ef8608a3e3413c0c451ef825a3b1a8f6c3d10b5136160838d84a3d70a3c6bd8d58951f19f454750398b9a40e28f4c4e91b5117be2f685ef016108ae115855ea3cf06ac10f51e18a121c1a40fc4b9103d474e18691bea3531dfc6a351a19faa365c8ba8952a3331c6411f5129a2521a82041c1070105465631e8112a00f3ec42374f578d12091a07dd12f01f52e0e5c182e09baf375c73dd007064d39de143829101610e0e1c186a49bdb02940c34121866e04821f1c3e31bd737ac1f083df1ced37ae7ab83e51cf5120e6f5848307be0f946f643e39cfa3dac1f18f58a3171fbc7f8517b8cbe1c1a8b6d16d234545668d082c08827061405840118022104a12bc01104ad2bd60088af4a1970044865484d8022213213fc01104fd04860088120955b0044556514380224662546c0111519449600891a899df0044677481f8022207a610c0111841444e008918aa21f00448ca5107802245ea2f1c0110bc52e2e0088b8a94d70044535486b802221aa380c0110e01286e0088a1aa20700448924ff180223fc2879c01121e52036008880c90a300444284e678022399a0cdc0110335438600890e09a270044689471980221c6243bc01110ed02c600880b09f6300447d850c78f221e22857c5c50111168e2818cb1218e136a106c5df0a063d442d1820d0cce1d8488940658fe601927d6c5c51ff53e962e491589eff) (ReplayFast.packedGroup 6 0x6d40d885d50ad2078438586ab0886045c24442d3990e290489a851883cb1d7c3bf829303ca367446d8b65160226420f2c5bf16ae1c4c3a341bb844a048c0dc86750f821aec16985810b1606ec29289630cea1f043a0878f158d06ee2c08c870b16150c33a87c10e8207342e181bb16d62b345b341bb8cda130c77d8223110208140fd8e311e2a00cc0c981bb0e0642040f288750a5a17548e2451996a62d648258b5c85a706e433a87bb0efe048c11285191b3a2a7c46d86e516c909de36f8206844b06e416982770102187c11242c98872194416442259f6a1f043a082f906060894534878f14b9187e30f82770ce63ed43dd875f03a20b0c8498dc68ce709dc04082d317b109de169861f03723ed43e086bb0e821944091866d098619cc2c0810f1d4e083c4308277138622b2339c1230c3e194433684c30ce50b4e2c582d30c3e194489a8a6685a71dac323861f03723ed432881230cda130c0e485bf0526091c2c5828d0db60b4c6e6818a85a71eec3af8305226a27c480882d28ed7187c32881230cda130c2c58673a26a240a30fc1230bf514965b58b6704ee291a28cc3011535089618182f914a906e680981230cde1eec3bf81b9167636745a08581167a404c33787c10e822a8c5a141b9824619b4809866f0f76130c3bf81b90b020894298848b97ee3674602422591ee367447e41b9824619b4809866f0f76130c3e086bb0e821dfc1128bf7180e367460289b9056207442c58c0b03723bea112c123202619bc3dc87670f821d0411288f711fe10e4164c52d027a0e142b482c90a31089609190130cde1ee43dd87670f821d043af8119044a122c5808519070a26fa245cbfb0f1e2ff2112c58b023219bc3dc87670e561eec3bf82250a320e146ce8c14844b04645fc8bfb0a520e14339861f091617242e8830d09de1a945ff41b98a5a2ad43b585cb1a3e33f40ca8225017e09ec29281b896c71ee43dd8bfd0e2230625a3c7b90f762fec60a8711180d2d1618282f913092b1e1808aa093732b1418489b8956b14b42ea910c95471e3c2c58b469387073456648818482091c36f8d7a8f273e9430a430f932e26343c789928247035c3c9858b0316270c3c982930b7e048c1878aa3110e2a7c5508a9d0a521c4c8e2430f8f26270c0918c870cde1ee43958881168a06bc6ab8b97156a2be4563830f11912d1614985bf048e448452fc28d02a9270e3c9818b0fdb16fc149864509ce3fec1948b9d0c291e4e3f68a5f0246321c44089c3039a19bc3e087410f262b36296876b0b96347c104856704ea08fc0ee8d7a8fdb297c0e68d79159a07566c487ed211618ec0ea4acd86d60dcc87082bc94bf048c5ec4a4196f62ddc5bc878f16c928c62e58ce919f9275631e903e894f129c6a747ab8cfe1eaa4e3c67d1d991eb613187ac85af0b5c8e5498788923a8a4abc14d08ce043a44dc19d0df520961268824849702dc12547fd817646721a6c421069909561528a30800b05dc002419984aa06623fdcd7918411fb66bc910e8f1f19646d5452b86ae14ac2a24123915e048c087866d09863a9c2c08915119a19d43dd877f1b3a26da091c8af12da22bc2ad85811102048c3c786750f761dfc3e085810c8a139c2c28956824719d43dd877f0f720c04184901313721fec3fe89bd130e226c8b485291a8e0a8409187ec92af2b3462690bf0e3a17147fd9039138d254691384a70936276a457c8af10b201040419146915f010442c8083115e010442c80830cda16040e48d6f051e060c92e84bf06ea493c92d40839742020a020c04110370a9433481f124110106020848f13aa206a020c9d5008222be2c0885503ea18640d3459d80a624620fac1f513420bf44ab404193aa19b42ce8041098a206e40d88938aba43d4095481b90360c2c17e8899130a34544d1481b90360bfc4578a551a2a290240dc94f12b23454449404190b216746bb8a2b0081167633482a503e240cc1738101212101064ea81a714a619bc3dd877f008206bc0e88d4710a901064ea82bd053e01042c088548083294c4ea81a710b2156c6ab804106160bf42c289b3180211020d3ca5f06160bf44d6404194a619bc3dd87910f72297c8b285290b3a010485d81a714820bfc4a741a7834e0bfc40d88af239e29520d3c95112b2224c0d3896694bf297c17f896093ab21644ddc28f1ade072492b8919136b35bc084828f24a635d242cc08110b2035c0e48a0911cb12a42fd45f98bf2484c4da485981ae02042c081c914120e042fd82590c3344d430c8e888103035c040901b10b11c46294871090b3156c0408581230a1e3c4ea866f0f7609646c885fa8f1f275433787b90ece1eec3c8877f04b20e046cc8d470b3a14a41aa80410f1e26d44dd88e5164640746af8b9910b12c8e59182ff130d239644d82ff11c926ee4dd82ff172926d62fc8b908f1f0c1417c89a7130a268c44c901d23062e646af40818102035a388c43922121c42040c64701021e3c85789b496732ce417f85f90946226a59cc8e509462e42512c8990946268a4eac64f0ca2404c17c8b28936b16140408665230a16048c3838104b23ecc30e842b06be31ec8b283b516c5187630e8b8d05fe26d21c0c38113832e6c17f89c081034614529858104b2275404091350bf502062c29251010127561c08901183e2e6c60481a71689))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c0ef471d96e633346458bcd18c61974151852d070a10e43da8e8b1b351c46388909b08811c46218814d00011c2e50a89f71d5a279a35ec21b1069099e15e82bf00a23f6a0d8c0b50361086e4e086bd0436020c0c18267094a124c644426784ce318210dc21b0ce719cc511421b843612ec3ab421b8e16086a1acce31073a3d9210dc6790c620afc08191ab026205fc678820103ee080c0df80911e820ce478a8e311cfe0d6410d8f2e8e17163425e8587029a0afc81982c3053e06bc000870b170a326c6738cdf18e619742938361087241aa385c43119123184662836121063582372c62b02ea08048f883388d7b18644e045538aa615448ca82bc8ce70bfc5f146199376069a2cec663054a056c0fb920883af371c0eb85998b3a0b0a26ecd931d161e1225cc28f1ade072492b891882eb19e431882bf0c5e46ac273811302022cfc2aa8d77136a06fc0ba83670b8d1256028810d00520e4c7b2858d04060dec41742559d963b143038ebc81b3056c81982a50cc6095406c909889173cac338404d90fe20a41b684eb0b8239d4200804d0022457c04880a507b6406211dcf7b20f208ea221c4b5093e24921e0c6671ea10ed63bf87911b3241a42cc438197a61e3c5e8430f92821e3c49f428987823dea112c447044a0d0c26e41e183c2024c144410584de1a8207fc82910fe2d3407f81051435045e08b8d7903ae371c15e8103061d020604082c9968a2c8a160c4bf1e2902060408380848b13847fd41d58ca22a220e1c07d00f2091208bc1d70b8a0b0408b863b2099045e0eb8d790582444c31d81d8810302041da844303aa045c247848b11c9045e0408117076a110c0ea81c3060a0be42fd84951345070e164848f0ca2041c89183551a46488424783ef089618f431a862f2246191c6a681c314d6127c43742c9891e19b4164903d0917041c1b6912285930b2418289508593123c32881070916448a0eac117088607541828303093e25620eac081022e0ed422184b903aa0be442c8619060a0b220eac10703a912e61da8443091e194408b86710f761dfc040867309720c1417c89a1092a1af44e544b9820e353425c81af1a491af68ad89f08ce7110c1da811701020c145f0895086df0dbc31b8cf0888719cc1da86bd01ae194422142c98ca219c43dc87670f821d044d182c913551af612c86510ce21ee43dd85fb0e2217e2221c6710f761d7c0eb85fb0bf2110c80744b9820e43bc31e86350c5e139c25c8475211e4882339c3b50102041c6b780d68a3312a428c4629895e127c57b4619893e2e9a298cae3070a2baa292c9db070a278a00ec42d0039146624f8ae289170d54691849f095e32121dac83b022f122c08b8525076a194433887bb0dae146406b44d38cfe1994244d24d0c7d110e423835501da14c484543b5810212e46c284e7020e075423a836d0ffe207a1b7c6470b7e35bc0e4829319e23734081824703c2024a0b7c5290efe42ec6a3829f212d045e08b8c0502de2fe432884950cde1eec3af884701da110c6b78a66822f035c32886710f761e443e08d2302de110c323848b022e171404483b5226a0dbc5fe43b586aa18a21b7d03917fd05be221848b010212e408384e708de11d46c2865106aa112421b81070ce2348c3dd885f137a30340b7836f240a299c0e1911282df1db43aa8bef076a05bc26944438c32194433887bb0efe47dc29484890886367456146298b8a0a4c3c9823a88871944221867089131d7c3288489158a211c561461989161864040461f8a52151480286b48c3325b432886710f761dfc27384b923ee348c85f83550e3a11b42e28635224114663af81d71b8e0b0c1aa80ed08b617ea245c0d70bf2122c29286510a32075c601866f0f761d7c30c8bc30c7617ec906908a8c33300c33787bb0ebe03b442385fa8a6318ec5e145198102041c28c452b86da2f1228cc0d703ab1fec6bc81d703aa2f0c73a837321c1122e3288525180614ac33787bb0efe122c3e087410a322d8c3c78859168d146629585250ca2300c33787b90ece1f043a0853118262fe416488170a323052298c66f0f721eec38885fa8a5719442928081020e300c298852b14cd14c65f080808a5719bc3dd877f0a52348c4428355035e34ec27590bf0c391496443882c8a3313bc27b8da1183512261508309217639944db44438f761dfc15b8d46861f0da487041178dae1d7c08b8bf9180a40445f741178efe186408b42d393aa0afa112c44721d60e42040c2d3044a020418281e485a72ce40404225896a0202107c49f120d079624f889e83c316fc05182970c5209020ddc5cd215a35447ae88070c1106e6107917f123506d62188cfc83630bd47bc413d898e36ca091c6512269045e85f8bec8103048c040811716b6237c5b486bd1329045e040811718120be45dc41178246020433684c30a62240417c88f081030894521811703760204643866f0f821d043dd87910ebe089409185c30b16146409e8b6b03622d9a09ec13d11ba2c04187413da02210e42e186470a5a47143c7813d0ba22d3c14f8b89178602240768d0516e506c668f902704ea08248ae4117837206ec0408c870cde1f043a087bb0efe089409182d303ca045c6ce9230822f321c33787b90ece1f043a087bb0efe236441b883916a62d5c5ac8a451aae14a429591c5070a) (ReplayFast.packedGroup 6 0x5d2050c0a1235619e433082031c6236fc7b883a1216e3d92050c1630142058c04185870b1a26d417a820b05ea0a8c2e58f7503be0bfc21889ee8417020c2ce858704160ce47fc83950b0e0b92105c50f010619dc10542e584020814161846905ca1faa12ac7670ed5082e9218b0e8143020c4da8a770106028486183388143020c4da85870b3a4194041889309ba0e5405088a705fe23ca0efcbb506fe29520b1c1df01064684449865f0b0e26d46bb816f224a0c8c681906502c6095415185cb07023ccc18789590416268a187c2ff06162952151c9f305fe2eda12ac65f224a4194191858704aa0a8c08c83811ed23ccc1c28b2f0416292a151cec11d6a3b2c1c285fd0bfe40bc5318ec91d863b142658431194d09562c385cb04aa046492242558b92197c8928ebb0b2a3b0c8178ff1053209520b1c58702de020c4da81df02c60a8c32f8d77224a0c8c04189b50b0e0c3c1c0cff90bf90d6631d8352861f3da4172c385248d0a8e2e59246853f47ec15f41df810626d422040a183be046475d8ec1070a02820efcb33170245e4526416f90c634c475b40a1952a2a2a032c1df00ca123c2cb91ab0cf23f543308fe705ea080c38885cd18de17442498c9680cb028424a8065098606c42c0881b11263b1c0b7829f18a204645af416f82de247214fc2a302320a7a151c99905462df214fc9f90546324a050c49500ca02846bb8a2a8143130c2c881d11766246400c8053008a0e4c1ac8f5a80cb0a7c050806482df05bc44f82ff11d105be21c8e89243502862c3858d097202840b782e50b1a10e4744885482df0c3c0b140a18972161c06c889302de028439681190afd028617a80a118e23b2a14fc5a300ca161c2c684b9053e058c172c8551b3a1df439a82a313e625648cd89a2854703c4172429f8cbe03646bb9125061a12e4832858d0b0e168c33d8065112610e4187829f1d1229045968b770546292214fc4390232197475d829f0702359c4d4820b12b90e063b1875d0e821cac8df8380853f14a41b08ebf20d60a7c7e1430f88723a2418788b7127e0a8c476472d974e0bfc4ed45a3897207d22bfcb59164e29143c782a3a18e466a0b7c8e705fe2272032c06501b205bc15189f7125203c42c68c9105cb0d847308d9c854703640b7889305460b944cb81190b0e28a417a8d6914390b9606c816f0546359c3b187410b0e163421c8e8919ca336c32a8ef6854710e42c68e89128105be6278c791236224c5ae81190b0e028617a8c6f1d95019603280a113ee0bfc5dd40a181b2197c21c82e50afe265c40a89af0232197489282a3061a0b44396875f02de404450a80a113ad15fe21c80d91ace3a243ae872b0cbe16346bb8bd316f6474c89242e5887223cc47082a30cba3a244a0857f0142250c172890c80cb036444989e712362d746278baf0232340c75a815918b213842818065236e40bc2d144958f0a1e4c24a86470982244c6da82611eee3dc461b8431141a2d4418584e51fae2a023c9c7851226125466a8949144e327c63b8cf51ace40a46d144959226130433c91ab0c62198424a82be8f0b244c260870b21861c7619c83231ff206240638f710f9638c42fe85730e1f0e847b2470b9faa25244488c9f12a6224c8588b8683bf060c0ef42e58a5a0d7438741df83be0b9481e870b18ca323421c8e8919911c2e38584bf207a10c47b8470b897e40f466a8a27193e31dc7b884291882378c671811706162a4a292c42918810b9625f903d03620b947b8870b18ca333c5ba8c8d179e149466a470b8862289c17f8be683bf077c33c8fd51c7618c417a82bf02961c2c6ae8f790e2338d41d483a31ebe42dc7b4470b83be3f5471d82f50e1610c47b884a50932312c2e58f748e1746ac33c8631057e052c08181310e1605fc0e4820103ee024432b470b894a126462746579ef238c47a08f151cfe096c05d914f143d077e0ef814d2065077e24781df0e221c742bf870b0f0a263c4ef89ef141e281432b843902de25da3c2c4310f0a173430487a11f723cf44ed8d9313e11e164f589fb1bc6286238ec71103be191c17a871d140e277c4f78a0b1aba283c296865908720e146dc897721763da433b829f19b11c760ef82f50e22123c38e878508623dd23c2c5cb1b1d1c764fb871d09ee28a2388c5870e211dae6458cd709f632a23b3cc81194232a2388c1df05ea1c446ae8767029a0ce41618eab15da340c741816d1dcd1d9e38882f51aba13741ca8f69029a054471a83a10001152e6e983991c51143e28784dd815e0cba0efc65f03be350c0a1912505ae0afa0efc58703be1374503898f13be27bc50589a70a4b14b42e58659054610e41c28d9a89bb197c247854b0d3e34c42c6870b08623d8c7b98ec50a4a120426e89f08a9716342a54757a0e2183238ec99713ee28744d789e7054610e429687b48a97197c247870b1aee426c0bf8431224a419486588771eea3cb481785951ed5077e2c3865f091e1c440ef91010d3e340c2e48d310bfa02a4817858d07d2426c7a7814d057e0b0c31e863b035e137c1a983550e3a29fc744854b18a91c765388c5d1ada2ea20efc48f0cbe161c388871d0b1a218c32f83e91aee426c0bf8f4f224a419404890cb10ee40bc283848f029a0cdc15f82c30c7a18ec0d7835306aa077c17f8bcb0a962efa0efcc5f14e2)) (q (ReplayFast.packedGroup 6 0xa9c16181090f6a1fbc14f8637043648e4235836723e5086e020821b014346ac0058083043a36fa020c00b037e073c0418189013e0a7c02083410142131410e86e48e1f1c3c7b840418016010404180a1098a3fe42c2850e8143163c020c04101421ffa020c00b0106161c10e8041016915de37492290aed1fae8d888291f61071e0e3836b053d1ed600580831369086e0058083098a0286336800b0662028410d429fa1c20a7a39ac429086224322d8cd2108e5087680d821c8b473484238416384aa30cc2188c2c816b0cc405a821a8017002c0b182030015158603f83c91e9d02de37d87010b61002e0058647016e158439a85b31dbe0cbc0e881cf037e07242d187eb0c2a161469888668e6b158405b800b0e6a1ed40ad91590b3217fc68685908f6b002c0e881cf037e07243f587b48fff07442c847fb87423a8209bcf15026e3ae23f5c37506f60d0c2db837d0a7a04342d747b58016158439a81c90fd61ed443347eb8dd234c489f85b111360ce23dac561016e130c2ce876786721d9c17247358ac202dc2c384c30e6a1664103857910cd1ec62dc8d588e6b002c2c081cf037e07243d8853b06ea0dec1a187348f6307240df80b70b0e130c005856110ce1ba429d85730f4316c437d83388e6b16dc22287b10431158605b800b051e08048ac8599057a0b0c31d86cd1232006417286e904fa16c205bc0b702b60af415386db07d202dc0ad8d77057a4384153800b0ac2081c2ff817f03de23d42c841ef83de02c419c83cd22ce13722ffc5870929158600583e9016e0af431d82a9054e0a3c36687110ac21cd42c885ff10ce1e4e37485730b611cd605b85ff23551c466868e6706351af637482e48bff02dc0a682c28ac30dd47338444816f002c05b817f0b6635dc2f18ece8aa734c42d840b7837e07441f4800b0cfa060c2a98591097e05fc39a87111aee3d3c2f7837d06ea219a039c6bd0ac21c3c7038e4d1be2388c7008e5b016e093403945619e92395476a8f9d1dd23e9c126856100e5154e00583e9040207dc2a98d771e9e14f401481c90672161c0df81d10ece1bec17283750bfe11123b5cc37188231dc7ca8cd4865f056c2d982bd067218ec30a8a790bbe0cba372cf6510ca38c22d6cf0f07423c4a2d3c5b90b4e0f248b045ab9cc616aa055ce490156393a086c26b043101962d585ad00fe00d2005c10d02c6002c086915902b6019436dc29b0b0a125232bc05306f5043600588bb0f26002c03281c90b1e165c3b586e50b1616140e781f70db616f43078097021a3a4432b410d86ea0434014839310cd1b6e03283390016162c37285970db63b3c59f82711a621e848198e91065e219c35e869d06ea0fcc7188ec71eca1c2c73f47a1821a00a41bd88668f27002c032858f09851e161ba82e48ed70a6c032469984e22144197400b8016080c6b5400b80ca060c14d85850b1e12fc39a800b02b60af415384948017019409f82bb07d205fc0e480911dbe40340fb858f030612fc81e86db0b0a162c14d81310c0a0cc432386571a6209c435e8867107e0dec1ba8699078e0cbc14282c51e4238c47638f65001639fa32bc29b0c0a0cc432b4735a0661cd2129c25304b638723b3c16f09ba0e52385c00b1eed1af67088f1d07423c7a339c0bb050642e403546199a620d4a032c0650c321af41618065029a46ac33981a7057a18c431b863d051e19762e1865c8ce71c2c33946bd866201940e886bc8e6b43dc0a9472d924e24c427d89468d7b1c2c35e440188020ef2388c647057603f42bb40658c8e1c440328203057a0b0c31b86310c76011491642cf80520064086406580ca19b438885970e16492c45781d1059e41246bb8631092a048485a871d8f821aec39647118e2235ac10187118e220af4318815b00ca19b40c1903d0e3a22bc6bb9125216a1f0435d83390e5b09d414792470882172c305471d8e220af4153815b00ca0cdc4578494871b0e34058471183a21c2c03240038176093413d87230d521ac4001470b8cda22bc2c8406586620192372c893054a099a32ec2c30206191c08b8ef30482024c05190fa8aef15dc17b81a1234517fe4358343038e0dea2cace250b2a38522d1c4c1030a1484048809b0d1515fe018802f1cbd154e81882a50cc6482a2a5ce1b1cba1654729450f872a219a25cce0b1c1d12568d783388747396472885951c3102d603280a101690e062e38ff507f10c3e64f8cbd09f633d20bac79f00de042416140b5816a080c0b1c823058502d60b184e702aa2cfc05a85531c623dc42c883a102ea3d9205ac16309ce055459f8083136a191c18782e50dd20dfc1fc85c7176641242c0845f0c62218c698869f23ce02d41058e35074e3d7a1bfc4e700f23a3c3a88472861f15442e387ef05a50b963f5854b1b850b4e234836705a5058e0418163043b087425884991255087649d84a11919082e7ba8f6b0b2a3cb20efc4eb1d1e46c423783670202275479f4193832638bc1cf8e2a83270e8c421416382c6020c26281b10ab6020c0ba8f6510ca38c4146820303fa081473f8efb1e2a3d040c98825228905d604189b51b6a1ba42b985771eda3de42ca8f2f00fa191c74791e682c719ec04184c50e161c747b88c37086213ac5e78da9043a480454040a1810602842479031235619e47ea86e48143028404184b71b6a) (ReplayFast.packedGroup 6 0xa746c3439d8002035a1c0c5f10d490dfe1e384e51d2e00b219dcfff195d0cbe10c85aa85ef0f4491b42f187c62e9417f89d885a705ec77242538a16094a0d0c53d00ca0684300429f87921112125c50b04950a2658484d884a708047bb424b84aa3dda114cc7f196a13c464c421b98fe3342100cc2316a233042788ca283df1e7c03780450585077e11f82470b7243ea0e3c5b70b55069e9198c6882eb1a0c33f86810cfa003489c8400816f01e403f83f8816715e4103409d87423b02041c94106c2246a003c083000e0e741d38f8281073e0471b83a11ef901ce26a9066808311b4344855880173b5468c8e00800f38e41cc8e3c8003002c0418001018e05d2000c00b0106191c003867d000216cc43d829b22423724805832f1ff2142404f80c3039e06fc767829f0b1e16140fb8d310052131410e9091208a01cc748846b10cd0006003800b010602745c98001008236240ad82bd058635dc31882a700d248e414f8e670b2202dc103833922ce02cc8f840b78b2242ac0fd82990bde15f204cc66f0f821e9c22040418016001c04e8001008242ac5c9867d0c8e07240df8d77053e3a3c1a18099057e11bc3188b6c813302745c981c90016001c00081d11aee06fc14f83431d1e164410090ab0cfa191c15d856d0f410106855867d010613142348465138e2cfc0c282c3206635bc5d9811d210e06fc100886b0b2228ac05b8338800302740058001058611a48d54001813a2e4c2c6800b000e202c7ee811d1d1e1f3c7338587216e19f40418331039207dc10080410132224c00080b4816f137405b40b583261b92000c05d1fba191c25b846908ca19dc9218ff9223a059c8e48beb0a12000413c80b5074238cc70f8de91bf6385c4418228816b3cec7b38ec11e5239e4126822881431cd449c842b12110276003800b013a42ac05082bd1a1a18f42c880b508da1a2443386e90ae6157a05ac2bd054e0b0c084815b1aee0a7c318863d0cfa020c2628467167e16e405982070d9a1e4c1a985a10af902ce0c281fb03dd028604e800b0c8e07240e881cf037e08042c88d77053e00a405085a303be0aec04c857710cd028600581bf039e35dc14f8029010608040e48647098a139c1bf85b10576086a04ec0070016161c04e815b057a0b0c8d5863b054e119c2ff90a50d9a0b943748552813b002c2c380830392073c0df87ef1f6202740898ff90a1d027625b809b9ff201d61ca82e48083020c2ce400780161ed402084e7000e056c15e82c30fde18dc1538109167e0a7c03a836724721b6c2e340758d7a01d400382070516010400584e7057a18dc59f86130f6a0b0c084863d022612dc24787ef054e0a7c31d863106a60e041a6858110c61a7c0d380b501d21c7433740758016010400382bd0c7a044c153863102b607ec19c84950a3e09b42ba8b0e800f002c02087b50c8e071c05987ef039e06fc76f829b030a3a3c14f8091013601d42c78585000e0fbc52d82bb0f3a1a6c3354007838e3b7c14d81cf0f6a01040c280910136002c323808301661fbc12585852242183c2c78893037e0a7c03a834100ba0d0c6e68029043e074430281af0a260cc424784690a3e0afc84f842502ce18c486580b10492000420880a1000e094c7198e031c5637ec1d184810139094e2bf8253074219cc3968f4684f316b470640a185e209e405080e90cde0b4c3dd877f217e215213ccd7d05e2094c70f8e2b1c6a38b470b83a304f1094e1d087fb02663b02125cedf037e16148d640758d7a071c14d80b3037e3b7c00587b50fde3a3c0e78041030a024404d84e70b62044c0fb85852242183c28f84b7053e0cec10f86050a260cc44459193049619ac346918b0806104479c8075000e094c12682830e421c7c1eb876507760efc2ec8e811bd6132c77542539e1a3c4c105c3a71c1901d679c841100ea094c6be82f10416016c12683a71bd61ae40bb8eda8497002c02084e70b620aec3da81c70fde0a6c32381bf1dbe073c0c2809101360a7c17b82e48167071c302800b00821ed404190330dee04043a880b308d240c414485550f9e0de408e821f10d63b7c14d81850682059c09f831f013602c489084030c1e102c125813b128a3272125c05d0e1e381c70d8df11c46092c700440b83261c3c2a542898b7a372414440b38082002c15280830c8e02cc089862f0c6a18e40fb90e68167010400581c71dbe1ed481987510536026c890851f037e087c041881b058a0cc430781f70165092e0b9824a8167181428986bd01650e8e0bb817b1bf102ce059840308160e546bf40b3834e094c79c820b1afa0e9c0598f2684a70e8c24184b904a6105405f82830e4e10d220ac5951c410b4e6ab890a838f1ed4005841500aa1fbc0e387b50fde002c020841500aa0b4c27381bf030a077c14f80930b8e0d0c59f800d066e026a169c4e708d20afc3f7863721c20b4c59f836b0b8d105600580410f6a160c08987ef1d1d08a611484148b07002c02087b509ce16c43a881d109ce12dc2d882bb020204243238591037e080410dc57705c90286495893309f6252a020c7b50016020c020815b057a0b0c31b8631054e1fbc084829f043602841a1846b24322cfc30786130672490c7fc8509161d0286020821b0142002c16182bd0c6e056c04184c508ce160c3e686130ecd086e0058041057a))) (q (q (ReplayFast.packedGroup 6 0x53c0b7858d020e1e1201cc03903160c94081839d039233c40db82a703c2164201cc18b064a03f4083810300020e748c281c919e216e431882a70f8a0a7c016821506b60ca42c690fd00710d6e1938c34865316441ce85b919e2062c192863b054e03f408187c5005a0cb48c281c9053e1b7c19443599d6e39ec8124353886210ac4e743478b5e16a42f98d2a83170d4c000804b1faa197c1a3818a86a746141ce431ba45e0d0c18d434d814a47820f9c4b71fa904160f991ad02090d2669c8166868f147c383408b81164194350429389863dfa025c04b00020a1a0a5c019002e17cc2f8821907a616ba025c39d0002461404085b9000e052c29d86650bd6012c0fd822a80970e740e48001230a02042dc814b0b021f1400382bd1ade17ac8be853b0cca091c8e0804b21c20d242be81fd05c9052e0a5839d0002461404085b9000e177c1498614865b0f342f885a8829719b42c8839d0002461404085b90f8a052c196836906e24384678432d873a07240009185010216e40a587c5000e0c9402982bd054e0aa447a8e670fae17c4194ce770392474477943259ade0e72188c1611d290c3e1e9911b07010c0e333867b2366407c87342f9883a46da178c02506f60ffa01ac06500fa00d48f6802c85b70d1c2a042cf8846419a164d1dd0a060f0427083250e6646da14ec5031f9102262db8088835b14d40d68710834302040d04287850e0be417f89c4850f26c41828b9e83f311a40fc422988320b6c2d4421b8b6e0efa06bd1e901ad064e27581928343068449a41f9859e195a062c53f018907be1c281df89423d92062c035018a01f403241d19f3e39ac84f40b381660e8c137820683430bf41818b9e831f149c2b28cf70a8d059631e83588297074468641178146029430040c585ea00d42d2859f014e0682059c26505390106114821a800f01041f48001073a33c40e48d6f0c7a18ec50480ed000e162c2c085c31af2371c2c68117053e3d3c1aa834306821b7c0db87d720ce052c2e480a50846464c8c782470af608140c68001018a05940008329016647942fc41658002031419480010166063c22d87630eba1d4c35d8fb90f8642d41878d5b02c9063e0ef8ed91746063c2658c57070a31120efc83d16aa13ec5b041b787d2072408b85c3053e33c415386310c6e18f492a865c82970d4c3eb40c591aa214c178903b1b5902ce7208f8707423e2a003c39d0392001c8d5804121360e7201cc3750b7233c431d86370c7a2cfc27683d10c3216a2003c39d03de33c431b91e903de0e7467882a703920104003829306de16fc48f8247042a16141f68d86800f0e746b780ed00820724504800106520dd41a680b30102075c2c88cf1054e18c431b863d1ade07241f481310c8e0ac42ad800700723bf2003c0c5000e077a062c14b24b100e61118287018a08847428f35007206540db87030e0a42043628809143e3c6c0fc8e3681670004020839d039228246b78cf107d216e43e28f4f0b2216e4076834d06ea0ca41648247000f0fb40598006859316e431d86310c7a0b242af8349206d0b262dc829f042a0dd42d3832c853f458412041ef873a35bc07680410392282467882a700020ca41f481ef05920a7c188835b123e072414983e919e20a9c6b78561042a3fbc0f9925a8623000418888d510a60bc404083610ac2116c7f787530f8642d214fc39d19e207bc000804107d20a9c16481c9141235bc0768329069a0a7c1adc081097e40f428582011f190a7e0008041073a07245048d6f07d207bc67886371b5217143e28f4f0c7618f42b0829f06fa085419687af07e6091c076834d0652081481e84bf08150d3618888d510a60bc41b0845b0ec61d4c39b87c30cde185c2a241ef80820e740e48a0919e20a9c6b7800106520fa41a6808103c223541ba835b03af075c0f78c6a86b73e040a6876a869b0e740e485b9069a0a4c48f82470b0a09de1f68276869b01041f4839d0b721f147a781c914120d321a9d0670846340c26f434d99e218ec2dc8637167e13b41e885af042a16a431e81c906ea0cb61a6835285e32354254885282eb19f416182bd020618f4318863b02e90b261bf83c70042203205bc67d039e07440df86470ac20b2431d862d0a7a0afc46580b710190b262db8445021a16a20f7c35d06c230ea0ebc35f06c2309a0bac6470ac216dc52c416590d22fca020c04103de0294000832d051a05d405180c90c8e0e7467881c90c7a18c40ef40418082000404f818680830004194840100820bc41ce81c91ade075c48c85992356012c0b285971ea505960b288d5010212d42dc8fd905910bc602080010802191c247839d19e207246b781d70c7a18dc31889190b3203b400c804b1bda245c28f8521067e077c3458da909b20a4461f83db01020bc42c383930652001c18888e30a4e17ec8c4861c85930c4446a85fb159618720c9c67d06b501a633f8ca48083000419484010c8e139c1ce8cf1039235bc3f6863d0c6e18c4153810923f60ef4020846d1c8601a47e991ab0b22496443681df03f60b240b2819285930ca40c988d5096a34bc16443bd873a35bc67882a90c6e18f4000840109ce12dc2348ded02ce147c26c8da9167e46442dc8081077a0bc20c9c19308173e2471f83a11f091006000818a808318ec31e923900810efe33e816a8747) (ReplayFast.packedGroup 6 0x1a40174117805e001c0c181ac821b12bc853402f805e0a3c04ac007246901ce0f28bc4805f160401a80fd006a00bc04a807306421b24333867b0c86162c894826f10b62e0a039c035000e162c0394095805e45cc2c580070306025207ec5c30482091c1f680e98346081a050d0d5206902568e68ab3036e491c218905280e728ec0fa894c806b03f410c8034807f051417040358b02028401780351a1a0dac07e803f0d92365c9178ffd04ad00fe29a8d0d0b1603f42da80a100e602941aa80070c42356404a83b30fae172401f8a3e812b03a433787bb0eda1d5451d907b012a07e201fc0e90cde1f0435d803f04aa18246dd81628143085c01ac0fd0cda40f42da8d0d0a6a1604828858b22c600bc05080350fb60a6408686671519043614785b50a6a1f6c19740a18b6a16042c585351a1a02843d891410c42029403940a19a1a414429a85b50296062a01acd0d1e8a41442da85810b1600bc01a87b12282045a01acd0d1e8a41442da80a100921c4408680348143360c33680fd0c8600bc68685350b16160425f800712223d141aa9163040e07b410790910dde3a4412f80a1115a3aca107c67d02a60b640bf82df151a18fc07484370cde1eec3af845514c1072625a820e81fb16d407e864309ce304207ec5b51a1a03f4147886d048d03f62da85351a1a458c017858b0b0203f419091dd029503f682880fd03160cbc0e4828b0092081a12cc307219d08461478210848b0c2417d8984819303241234233830a178a0fac97d06120c1c19c8967061a35420f2d181083500be0d4802f0b8635644138581051e09da0d2c0072399026604a896e805f162c01781a9000e06b4034c069030612d40f240698616060c867402f800e28ec2c080690352001c643866f0f761f043c887410d7600bc04c81a503ea0c1c4ac895f0f1e25820fac835106225ea0d2c30b061220d44188a36805f321c198802f013302547e3896e812b0c2c4ad402f8cde1f0435d873b0f761d546dd842b076218341f5802f04a208cc3c68309106a33f451b40698a6a34342c0867d000e190c33680950cd601a404c81a5207a42d43dd875f1e8a41441aa82af0c7e10dc22a81f4834b14d422384e324220e1c14440998b16025403485810b6a14d46868007013241440c540998b02360c2da85350c8606b43368073015e16ac36f866b0cfa069488e8b8f08ba175c0b484dd1a5e3dc469f8353132d01a62da864300d2162c2da8535012a343404c90510b02062a04cc6430cfa16d465940958cda02542478099207a3dfc0a54099812a026410cc007035b12bc55940998b6a190c7044095835219b404c824504b206b42da85351a1a1604114866d097e414447a8094835b17cc122866d0352343404c858120a223d412c8f45000e0abc10c81ad009208ac2c5866d097e34347a28007122204ac7b88e91014109660c18292848b085c04c422b82fe059210bc5b51b9102660a58d0d0cfa190c2da81a90d161194235831b1c1241cc2c585810dbe321c29a82291b060cc410c8027208a3bec78a80951cfe34fc3ca85c9013107e64e689cb099e273a0f9cd3f1e4507861e5888f09ca419c21191b681cf19f41e5888f11ae085c016884d0de22cc40738696839f1dec50f4117809e024c08b803483933d148288377109a0bda0dfc643048906a60038840834b01cc0c580af035216aa0a5c5b51a1a14d48288f45034a17cc0a582190e21019e2548066836f06dc53289b2836f0bf417f89668357138426c41a59b021f5c10c80af09a9040e3ce8102832711440d2417588c218fa025c04b0d8d05968b181008287075c7ad41098cf62792083c53b0455040e0cf82e8820317cc2f880b081b31dd43d186f481af16cc6a040b78cf606ac13440b3864617da048c44710e6134a044c64f0ca22ca417f898c809b14ac026404b916a12cc24d88b280731ca483b4007800e161c0254007800e022401c82670096198c15282e7028640c201cc0070112024401c80b7009502460258663054a040408382671a7902268198006807300e4044804b000e198c1528fd52066024426081432151024602582a50b1a191c8888267060500e60258007206212dc1fd80d8800f022402580390002001c33d8fd50cbe024405984c101ae0f1c3f481090586040c7a741098096163432381bf039e21342a090e10c7d035e6eb917a8167001c000867b01ae00e2048c04b000e197c7ea867b0112163401c80010c8e13ac0f991111b5205d40b28101021207e422f80b3037e0aec13f81e1069e0d3404883f88167001c025865f00023f540ba8165021200e433d84eb1b5244440f9858f057a0a9c4ea83c706b20d3403780b282eb197c8ba870682cb00e447d82be811300049118088816f198c13381b6811300e42db867d0096163400080070b1e3f5432f816f091e02240e48cf10f8a42f46ed8d6f23d20a9c15484c10206053c0828561005a081c0b2827506aa09641ac85c91f6602dc30485bb0f463644801829e816f10c430587a30efe1d7c6ec8ac08113012c0038fd50072191c0448193098202dc0ba4325a20217f214fc77f1b2237645d5426783ee056a01cc0010072488c00341e18cfe485c1a8863e831f0e140c741d183a23f7491b41b7800e0a9413382e683170cbc057807281fb07ac0f6832e8073062c19280391faa)) (q (ReplayFast.packedGroup 6 0x55c27986bf239908b64ba82fb134907b691a81d503ea03f42db867d052a05ac82087b91f721eec3af82a7061208b40f68266854f41043dc8fb90f761d7c3368b0d054e07b4777836115cd0a9e6c88ae484cf019c4ef422d93fa27742578d9083ab075407e41f581fa19f42db816b03aa060c0fa41f9934a019c4d041f5a0821eec0fa82fb111a23046c841f58c9607d4184890f111a06b46b28ab083eb192c4b589a51342389c44c41bb848a06ea0eac7ab0c4e18944478b310b921ef207ec00701f9019e1b0806682b7352c42790e50bc2061438040fd82b603f4034415b831603f60ad830901f9065e3e7887881fb006c0d7902101f9056e00d81af02b6091432880fc82b725a4328801b035e03f633880918f761dfc1af854c8037001c00d884081130d9422c401d8c8a111c4398488803700bc07e801b000e02440cb815b016600742c2817f156648d48e6828f0f5208b42fa8d9f09de022435f401d8122406c00d819702b616140488007156647340ea82fb061200744cf41d5800e07547da81bb952e0bfc4b44197800e06ea0adc01b005e19b40ad809502fe0a3c3d48591032e0c8c2df8d09220a08820adc0070122056c55984b3036f099c0d6415b803602440ad8007156647340db86490cde1f0c3ad81d505f60c2483b899e83ab1f0c3ad800720ee062a0dbd1cd03aa0bec1848675133e1f040db87c283ab3be433787c10f86062c0dbc6bb0eb61bd20adc095051e006c00380d70cea20d43dd85290efe36540c5806985f601a207ec00723e9006e00d8007005e47d200dc01b095e03f40488007197d03f600d84af01fa0244198830902ad03f600d8091000e18a200dc01b03ca006c003809993060bfc55f401b81220cc404c82fb0612452400d899f205a1f0c3ad90770349006e048833101320c248a48307205a1ee47dc801b053603f44aa85bf232e07b44e640fd81220cc404c8309229240b43e1875b0f821cec3dd87550efe03f204cc0070316026481687c30eb6001c04881a520ee2aca04cd02d0f723ee400d800701220a6c0db809915b216fc0ad41b7a05a1f0c3ad87c10e761eec3aa877f000e024407e8ab282b7465c0fa401b805e006c10b809100360cc417d83092292295c253899e80370244003866d161a00bc0ad8b0b162e2b6c81684290035056e0038091036d052e8de864f0a3219bc3dd8d911119045e6ef8477100502460c18117012200bc336814b0122056c91a41bba28248d20a5c28f0f5206140a59155040d052e14783ed00de1ec411f80171e95045e048815b054e48d2048c18303aa001c0a582a9066200bc0488a35087a417411181630ce21f043dc86bb1f721cac157830911422644408880f13e2284c15084a31aaa06ec18681f9022d0abe003885c83f3391405982ae81230ba418482fb02960754322809502c607e40488889048a269451289a30a5243020fcc1d505d202540b1830909ce294c33887bb0f721dfc0fc81d514a619c43dc8fb90f821aec15482e9012a058c00382df060e0cc416c42df861221c451d89d70ce2058c3dd82df14410ba60ea8007204219c43dd877f012a058c41a90bf03150b9e519830b12e50b7e3bf90be83ab060c0ea422d9a2646620eac007005e47d416f82fb061209141168a5703aa267a16fc007031606b4850888c832f0a3c2dc87b1220a0fb424a414b829602540c18007005e065c16f816300e6321c33887bb0f220ba418482e7142628444e8906113fd0b9e1848c870ce21eec3bf87b909ce07e624781f905ce351a174c19705be321c33887bb0f2200bc00380950306058c039883505d22c4456d906116050ba616f8197190e19c43e086bb0e821eec3bf82e885bf052c0c18c4685872304116ca57095a099a0cbc007055200bc43886710f760b0c21e414b812a088c00382a9066200bc0a5816305be492433787c10e821aec21e822d05f60c2450889d1142633f42e58196845b19bc3e086bb0e822c4456d8979106a33f42e582ff032f14b41168d1f085e159c0cb838e85bf0aa404a814b02c6001c33a87bb0f821dfc3a086bb0586321c1748309106a0b7c69142e9990e02540b18007106a348c51890bf15b90b9e159861e85bf28c485f89d285b30c2417d81e50fee22243fa81ba85871dfc1618309143a477c4eb42c39632477c56f42bd861228a20a5c183000e00bc33a87bb0ebe052c48a82bd0612278215ec91511922ba46a98af88297001c0c186750f761d7c15e830905f6295c0a5899e857b1d7c446814b117e1d7c0a5896f1ace2b5215dd18107260f6421242afa2de104a154c095054f34244278d4b0b7e0a6c0c285e3220a449a152c46f2266416c236429f86da1faa112c4e304490a6629e832c85271124721428b900233ba144c0070f8d09fe0fb91d484ef19543cb40fb89c603ec5ed427589c2130c291426f9d0e1a7a0f2c30905f626ca0e8c2fb175101ce22381e503a201ca133c30916dd085e17d921c841f213c2e4874682c719140b141f9914a128c4fa41f595ae07b63898ddc836f062c44684a7156506b644a82ff1179062e4b782ff1555058e33e85b91965052e1b28dd1151103f68ef80fc822f47e450c40fd895e3fa4214835f217e13cc27b83e717ca0eb2034c309133d00d624f84b5125900be0d48035051e00ba01ac03501fa00be01781172036) (ReplayFast.packedGroup 6 0xbda02bc1fd00ae043c00180c30b1a041c273864303ee176c0174107898a0a4c08340c38006030c093c4e707960912061c58d098a0874149858b012f0c0c7b840578006163402b84c30b2e3a9c04b800303ee00bc2e086431f7a07c4430864d0b1619bc3dc8fb903ee00bc0fd81eb024e254c40e808f04fe215c061884d1ef220ac17a41279df63d0411788ac812f163446840578006049c27383cb03d607ec19c82d505ba139c32181f710fe025c02b854f06e6485202bc0570021049e2c684c5043a0a4c5ed895304a6041e0fb802e81ab0b0c75340c38a163ddc490824f01e6248c62d90db18cd02ee317836e80eb0c241ed400392a6000a02ec423024d000e09481f1020e030c03a8331030a0cdc001828d1176208c0378235002a42440b386a71762130c2cb81f28007041c18f80c3030a02c419b81290cd2083c0f8855b00ea0cc410380d50446017405d8ed10d4e1be41f78e910b2e38c47a080031e2902ee070813f2122039455c83ef0b2e3b8c75380bb121e0564462405d820e0cdc0948669041e07c4061818500ea156c10380d505520b3c0e58223063e02c420183310986148428f9151217a08f4208807302d22fac0a18ed102ee0ab415a805d02b63cb479483a11c2d056e2b8905f1e11050e09f8b351fba066a06ac0d503b6445400a80512122059c3538bb10986165c69f80ba8253041c18f80c300ea061419b80b1025216440ad828d1176208c0378049002a0ec4848801b0d4e2ec426185970285056e0618107063e06140588075066e04a42c8820703ce09ec2df815b109e072c83e84231ef6024a13dc337040e0c7c0c2859104f61a2427384e91d9e0dd45c5886684f7148c18d8863032e0b920f3c5910986148428f915122420edc43d847f0c1e01cc0cb81e70d4e0aec23941e78f7e2cd2094c0c300ea164491a815b054d041e157807506720a6c2c840bb9e2a0c7c19882c5066e3d0412681e70d621c8c05d828d11763c8a05dcf151e8209347188207017609ec1118d2b0f6e39ba061d13b00ea087426280c3098a08747fc83950dc9030e33481f1041e0abc18f80c31e5e1bec11085b9020e15cc37240c383e23c5419882c502521ac439190c30312030c7a091171cfd01d633185870b1e083c03a836d05a60bd41bf8f4b246a0a3c1c082d9051a080c11f42d986ea198c320830d0b1e043c1f48207035e34cc16c891487d30b541ceccd905c90dfe2e9837e85a70e7403a427f8372215c2e7886080eb0b4c1f3831f2062123c2c78075246a0a3c13f91f486e301bc11a920e80eb40c4260858706e242947fc913b08ca01d21b8d0310982198c18f820f0b0e1bec1b883372276081a1b8c663041e163c1b881db0d1200542d5863b1a790b4e7fc866307ce0b540fd81f7063e083c1f482d30e3208fc91a43e9863e48d438c87b087cf1ea491a4325864a3ada055c0ab14710f6e2798df6815702ac1d083a71f250f4691d8e72879b303c81487e283b32ab411f40e78c8614d40ec80e683a713dc0e943cb8b860734321882723d6411c34543c9840615621b6c6630db909162c6832e83a719547d787a51ded03fe29a836d09d603fc59581d31f620044122914285270a4c8ed922b1bf90f0e27983c2878f13dc1e1c51519f2377a1b8c663041e0dc40ed88791f7d0efe2148c3885c30b8481843bd94320ef458b42e1828e0b821dec0f518d90ed673383fc876729cc07a89648763470c1fc41619cbe05841188e9a8747460481541b383661b021cec007206248d41c7c521214909fe0038835239a2acc7fc818908621c64063851b04fe081c3ba81af23510e364b280ef11710e0614787a9042217143e6907d011a402217ed181130d0aae15582fc86ff436481a418f8366063a1b8c6630c820dbe31c863d21cd0d6e1b08ad2865b0d8419643598a5e02221a9c6591b3a33dc77b435186be1d248ef434f90660de4238434d8dc62af418489b0865f13fc18391a684ef10c413b43238e32090a0dac32303690cb62528653070a13dc811432999c23762191c7250f1d0c6e2de80b12386478a181cc370a4a335217ec1bd1de10bde598888f11ae415c12b42f18b6e2cc41e581d485d310c483142e383e23b4216fc05103b50b6642b81b90f06218203cc07d00f2090a169cf4b03460b8a167cf4b055d0ad61c68aac855f07c433491b921aa4242154c5b910fa17bc08342a783ee068c68442858b9a0ed2133c01305e109161b3837d0792186208bc7890fa2045a116c4e91dea0f0c058421b80fa22c2107c027055607ac69e40e981d209020fcc8f9060223020f6c1db033a0ad20eac2cf0b5105de0bb82d31d6905de0b981771d91055e05f80bb1c5d048e2db850d050a455a07ec0071082001c07e812309d619140ab92350b8a3fec0f2809883770c244c5414b8b920ed2091c1bb029609140918a568377052c0dd81231119052e41a81d5246a052c41a81ed0ca206ea0f6c20f01fa19c43dd875f03da0c2417d81f883db1eec3bf81ed0f560d5431386250a9a2cc444788d7035e2cdc12b420f82ae07920fac309133507b62e283cb0f561f746a486230c4a02342d782151519075610d80fc82af001c0ab809520821f0407e85c5207247342e28295041d055e0038835000e07b40ea81f50c960cc40ab830905fe2ac455984f30d7e2aea0abc64b045a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c243038f1881ef3c4c05c80531d3200dc00280f71c1a04dc78887b31a3504de09a80f78dc200ee78980531d3200dc0028f0d074e00ec70686cf0dce0e9478a8137040603dc15b8eec826f014c74c80cf01a2057a09ac6e904f103761d58f1480a7014c78a81f91e25014e06f813701ba04d4786805308d20d043d790f909d217046ea40dd81be06048c784e920b204dc06e84692375037606f8181231e13a482c8137237604dc06e8242826f06043c3827881bf04dc1438f1501be3c3441183a91c19037e1498f1501be04fc7874293826e0a1e0a684c081bf014c09b8d711ae61ebc12190b70a66435c330903d0581037606f80dd068235c46b982868487001c46941379e2604dc0fc8f14846311e44228f1683f30eac4118e0c83e33c5409fc39f1e2504e61fc82eb197104de2348f0d026b3c4c0c08787041503860038057025900160028f12819b163c26240058262060400280cd01c2383480483ec81c3033400281310302062429084e91e2a463c0f840cd9ae635c400280e1019a090c78740e187da3f5c65c40cd800a04c41468e0d03f200140988d711ae6033474c813302723ae478a826b025a02ec2b790b6819b46441f98de0800b001475c80cd030204c41188f0d000a3ae411a8e0d02663a64234827a819b3c5409b81351c1a208c74c4005800a09e40989091004235cc096800700ae3faa002c13f1d3239a409880e11dae05b484880cd04623c3442586e91e2e001478842319cd202e4098818107ca0e641d38f0f1c1a080c03782051dda006478482310fca09f43698f190d6e09445bf42878ade0e4a13dc007021d09ae0718b3484870e84706422d899608a60b48ed683f30e9c78641f182723a620c0c181014a07c44108f0c83e33c4c1d380c71c190606063827882bf3b5c3bc8eb882b7161c2c787a905ea0842075cded122e2bd453e80ea825704ac0af815b0b1a0a1a0afc5390a6a209c7a587a882b703fc85e858d01fe190c0af815b097d057e2c0812b0a6e0e4c2a785350b1a162c07f818102be0bd40f8903d1f523e6c1cc8fa282bf160409585370726153c29c85350c5a07342c5822903f20204116815f225209ac1cb42298a6a18b431c86430485060609585390a6a18b40e685c903021a84114822c848702dc413422d9e960e5a114c00704370a3c42041818b0204ac29b83930a9e06040fcc20510cd06060e685c3048e073410d8581025614d429b83930a9e18b40478a1b10ce0a340fe80c101021ea439888268257073407f85c30c86422c0958180833b344c12b851083031a2c1f98246825707348458161169a160485b82050b1a04aa0b0c0ff03e104ae25f80b481ff170c31a867d0cf618ac31986370cfe16042c581cd05ea03fc095800d0da2091c102815482570844195412589d60042091cbdd05f6048a045c5e923fe09a4045819d0e324222091c007163503fe32185590d0218fa044c0071ef6022400d8a5b01fe046e2aa837481ff3dec52d80890036080c07f8181030a07e46df40ff9ef6022400d820314b603fc433811b084218443808339136d046e2548dbe81ff004c012837704fa219a044c58f0112296c7bd811b0a86075c07f81af0a46138409190831c9632ac1848a028113046c07f81af0a46138452d8f7b160e2b845788125087602241ac8763106a1cdc2ee91df1635046e07f811b162a260418581cd1479049652d81228237046c52d8e4b1ef604941ae830913b1049607f8a5b159e392c18481831152043c468855519e5046e1848a1681ff162c3088f7b14b60dd429186890b1e075c092811b1e0603fc43383ed1046091c746827b1d5d04962c781d706ea3d62091c8d103062b3a08dcf7b14b6163c0eb8375073e3d5407fcf7b04fa006440985230d12091c19740cb853a140c2e284e90c4e188c26c8f510d4609c4116808d1a16032c121400b825242dc1c980290256002a073c45d06f5025e0b08310809f005c88f402d800e19f48b18057012a1c6c40e804f039a0aac8a0858d22c6089c073802d068a0da41b584bf005e40f404b40e7812a04c438d85350b6a1604114858b104e085440e81cd228216348b18227058a0334092829307ba039c07f8b3702460fc40b4903d097e02c47b681771eca3b8c7638f770806132c19e83b902363fcc3a74293812a1c6c436881c8473131c11c4227800e19f40c180570526089c19090748527060c003867d00ae00848bb427b876628f2131c0cf1bdd09161268874846f38b471984cb1c0506c60d88237192908be0ce800703b5083e1948dde83c3124427b8cfa829713a42de814b0c29039e38d83690b0214d42e080e703c107ce8b68ff683e3190c0ad41e781460c9a0cfc451033d06c611b833a8337147c0b381aa82b717047de414384c64092094c395072602945eb41279d22424400a802901ca0d3c1bd410787460e4a06ace791bd20e8473e40c38f5a081a050c8631a621a7a02bc0570142000c2c680c30b16160408384c30b2e043c06a886110ae06e46f3830d07cd041e083800309ce0f2c91a41078006041c146881d2469041e001858d00ae030c10e84c51c62041c01785551a69041e2e09235039a47aa061c0030c86015c05d80a10186163409384c30b2e043c4688ea681871634262821d012f16042c580c3012d028633383210141030e12981b10a6a) (ReplayFast.packedGroup 6 0x43340e2829f006a04dc0e490411a3a41b209fc48f005e139c322847508de155c56840db80b2110a030c059188e123c02584431cda001c01785570226233c22580510215012e003848f0cda31f4463802f060e073402540598276311c03080db000e016432791b480b319ec85e852900b23f12030c0db0446311c80d84e700c214a407e82c5091e00d432590410b9a41bc85187bb0f723eec3bf87910c3e05f419981992261036e12c8007096a06b2030d01b034a311c273864500c2001c7fd85bf2469018603080db1a46192c01a40db891e0d5411d835f03910186623813b027e123c33687e117b632b41aa822501b6087400e80350c96348c2218061005d04fe09d866d188e087400e848f088e32b46fe8355006a44dc22141378d66162c221413597020e145b5411f84ca050a08bc0550511042624c80e281f312743c040f79a8e20d2075c0270042481c0ae40e7800e06da05cc0b91a6d00be8ed802e81cb24541af8361243e27240778ad281c710c41e340dd8cfa056a069c34501cd033e2f683c481970c3c1ec40c58a76031205dc1cd025600ba05cc5270b9e1f443e987d50efe1dc4179405da20e459c02e4087928212ac6344073800e2aca02cc1af003501362e79000803b001c281801d1e0a01cc026808701010136026800700e62b3a026c587003b1384281801d225e01cc02687071efe18bc0cd404d8a06007405d833f072209ea00ec67f00b23dfc33380b9017649342618447003a48440cd829d009a407a05dd1dd0782140c3f984e105f247f205cc0590782140c270867f017246dc2d087cc817301642c782c880b3016405c80cb017602e2065c073041a140c2708f510c5e135c65881e7064e02bc0c3828b069102ee03980ba817301cc02c820d0a06138435186a50c5e188c2f384d71962059c014810907a9016605c85031a02016205ec8d101fa245205cc073017202ee13883268173140c75b80598b2201cc28184e100b2135c317870680b3140c27080b91ea2106405d80bd00b2154417240bd82a2148a05dc50301721a9403987611b0202f405d8f6f178902f605783828177140c05c8eb704e902e62c5841d017217f42d081be8173138433f8bc70a0644042f981a100e7025428184e10cfe2f1c05c80bb0196135c05e83cf157240bc003818300e6130a05ec4e10a061fcc06580bd151e188c87986a2819713840658fac817b138428180b901760d2426b40bb889e059a05cc50309c232c426d826f0c4e11347e0841d151e0f5205bc0070359024e6b08dff23bd022e1b285271bb233b43bf8116810f365c420407b90c20e14461407786124522035c0f101de2a6a030c36b0381016e02a837880a7193424585668087008c03e801300fe076c2dc85ae807b265c2e78992806f0a542df91ff0cce17a48cf808b064500c600381d115cd0026846909101ca11c2002cf13000a3c3401b820a800b00dc7068f1301ba00241a08ff704fa42dc6b88d73000a09ac0a3812d017615ba002c009083e3c5c01b8e0d1e2602f478c840300a63a6401880431e2201dc0028eb902f600f47848251216500f6004841f1e2e3ae40bd80371c1a02f478c80af00b6010c788807700a63a64002803d0d861aa4375825d04c63c2c1628d26807b00dc70680bd00a63a64018800500d500de01b8f15001200f41a08181009201bc0a28eb90462014c74c80cf00863c44789840500ee001460e8203040a3c647768f0904a202fc3038d1103d205ec0bc8f071e2e3c2c20f8d12807b3c347898037074a3c5201bc04300a63a64002818102a21b847f0828d002a39a41f183f9000e00dc45f816d01ea3b5c4828c83066a0dc2004cf0f03e2002402981811ae62cd40a3802101ca038c07080ea80133c3c0c08eb904f20024240847b1e2e1e2c78a4009810e010c7888f0f00121bb41eb8dcb099200f41168f16807b3c3c0218f11067a103475c808701260e2c00486ed07ae0eec29685931b96132437981e30ab6060401e82571e0e01ec0308f0b04520cc42e480431e221334384865b058e1a3a030c4230d3a180a01ecf0f00863c4419e840d1d72021c049838b00121bb41eb83bb0b261bcc0f1827900a63a64067806100ee3c646be85d50ba2080c776803d0d56064405b8ed702e601ec7a583311e160bbc18e407b830201ea05bc0431e220f5c6e584c902d101ee0c6851f03e100260218f111e1e3ae4043833d081a09e40298e99019e018403b80050302047c13980d313d20b1478b8ed71e16080c776803d00120eec3a686af032a3c1c68987310a0e05a2004c18100f621dc0218d710b260022049c0531d32033c0218f11067a103400281811ae21cfc3a183d71fe60eec08f827301a627a42c982c51e2e3b5c785807b10ee00266be80090e621a6c05b40879e260f740218f1107c20f7c734886d1e19010e0218f0d1e260e6407c404380861ba43708278808702e4734808700863c540c0809307e23c4c1d28f0c8173014c74c8171006d021e78a8e0d07563c4a01dc4e706e900de01b80531d32021c0678eb9007606040a28234806f38340298e991e2602e401b800500d61b143568d1b026a3c42043cf1301ee3c54043839f01f31ba4787408781ee3c5401d8f130172014c74c8037000a3c441f080870d9e1b54373871501f20eac706839f094a3c3c7f28205183a)) (q (ReplayFast.packedGroup 6 0x1df43bf8fb90f460c62030cb6502122dc2028c04b0082173c0148355007a19e4324862b0c5e161c2c690b700c20814101806d06720c3434987d10faa1dfc35d8dd91ab6208c02883750116084c516408b8d121e641238a2c80a311bc419808b070a30ba025c0290082161c7ea90b700a2012c05a8c8f03de24f205acfd50b0e00a485b804b008210c405a892d09623dc205ac38509323d92025c0511faa012c6f2408b88d63a82025c04b1faa12645de404b811601440258029056205fc09886790c56161c81886410b1a02d43a5812f11a611ac06f87cd03f607dc81885870dbe163430280410cf218b43158fd50672125413687cf038e084c1fa825f150629ec0da8a9081bf42dc3028d2f0d160cdc103879b01be3d947188ec70f9639fc386870a816b03ac7ee408b807a022a028c03d00a20184045c8231d4d01862c38029216e02d2028c1830cf218bc0148587216e3f547f3918d104602d2025d0311faa07d2014c04100a2163401484310212012c1838f43210a29d2025c0510052010408484310c0a0ac47ea804b225a0c2404584f3195a27b2028c58d00521814158843100a212647b84051808219e43178fd5192a012c04591b118620d7c7ac404b894a0182014c587009600a44338d311b7e38d41d48f5e8053012c02082b10b92173c2e5803d0cf218b42c38fd510ce10641c98029003234cc08581830222334c36c85a8809719e4317803d01e203e4028804a81f300f472388231d3e3a9c1cd8ea081e3208c23840518082173c2c68fd5061227ac50c8ceb13f5012e4118eaa808301042c3923c8083001c2c3858d0096010457586790c5e139c0c182a522563cc2025c04b0b0e3f540038b1d00e613dc0288add01e22c442c48b19093210a413b83170ead03c6039804b0932001c2c3804b1faa2c740208aeb00e613dc79880f109c6410a078c00700e6012c7ea8587163a13dc0208aeb20622a8433c862b0c5e11b48b590a506aa1a4458c4051800e161c0208aeb0cf218ac27582131e61012e2c3804a8083161c020804b800e2bea020c007007a161c7ea8b1d008220140394041a062161c33c862f007a3f5458e818312f62a8422981ad021e04643ec84971d2613bc27b84fb185601cc0d58b04807b036c01e804b0cf218c407682bf0b0e218201ec58f0096161c07686790c620afc01e897b05fe2ada01ec0ed0cf218bc02585871faa46345ed80411066014401e80db01e203bc17f88ee81e3281c4e98a01143a228c216843f01f1036e176867880a3012c33c863101da0afc2c38afb061227ca025c58f00a2012c33c863101da0afc31785871faa022c237883308e21a2485b80b504060fb46ac803481172b8c629858d00eb313c62480b9061a1ea40d98a6e80a3012c076858f0b1a014433c8631057e18bc2c38fd5070a01d48c68bdb08e201cc285824f216e12647d04075870a2bcc5778ae90b9e042429390d10bca01cc2778f7b15a501462c6858f009600f407686790c5a18bc2c38fd50542014403a8833006201ee03d8c7918da06d42938c7523b20bc462d407b8212074c6398c6905e2149c8ec8c5880eb01442c6858f00963f5403a80ed0b1e40c47ea85870cf218bc025858d00a201ec5ed84710a1642dc7ee874b1fc60e147b28f6708f23b0203dc07517b611c485b83850a163d947b384a1124101d60188059021231b41a88c2880b330941a88c6880a316342c786790c6203b415f862f1faa0fbc0288183037224540728bc110ad014607686790c5e0fbc2c6858f0c620afc32485871faa44ac0c1827f122a063c456404b8096014407a80591faa27ea02cc04b0cf218c407682bf1faa16342298ceb0779014602586790c6203b415f8fd515fe16346758b16809701d402c804b0cf218c407682bf0b1e1634028897f12f20d845e0407580b210e40258453007a19e431880ed057e19242c38fd5054203d4079858f0b1a060c450827f00f6149c6cd40598096016407a80f30306227a02cc04b0cf218c407682bf12e6014607881830359012e33c863101da0afc025805900e6163c2c68afd00a22be202cc04b01ea163c2c689ef13e227dc028c36105d1012e025805101ea163c2c68a0b065a2852028c03d0cf218c407682bf206201cc2488051035a04648f7405189ee124421c803d0cf203b43248051090e1da43bb851680a304540a9909d059607f478a404b80a201ca01ed03100b2163c06d813700ea03d44c68997007a01444c7403d80b2163c81880db00ea03d44cb898d0b0e00f409b86790c6203b415f808b0b1a012a045c64901162624895818f129d01d603a80db206206ea09bc07501b6161c8188b5901ea264a03ac0db0b0e40c403a8309132501d633c862f01da40c45ed8833231a036c2c780590c9201cc86f807502122d2a03ac5cf085a01d480b40db8b1e016433c863101da0afc324862f0b0e3f548188aa1154a173c06d918d10662f6c0398a99049e343a06dd0310cf218c407682bf153640c42c386790c620afc5508a9d19d602062c68a9e80c30d847ad40599faa19e431880ed057e40c40fa8aa680a3173c0f0404b953e03d44c8402f843200bc0c1802f0096020465b88408097127c25489db0096000452b8ae280970c1436b403585ce0c1c0ff402f988e0164025806102760164623848f01b600bc003813f00a2) (ReplayFast.packedGroup 6 0x16442ef85b31d9d00b6024858b005a16340918087030608ac1818d810fae3dd436f8419000a158c7b140878b1a162c0248087030a022a043c58d0092039c016858b010e022c00e81651b02024c3eb86df0aaa0d0c10383370195024e6c0802d025a14d42da80070e36343459583471a561bec05786a507a60a048c08e9081171314181821d1ee1021e29a82350b6a0f22041c59100ff0024073404980f6001c04a9141009101ee05d809480a70a5c876404d8b9e1a3429382c500fe014c6fa804d1e023eec3e082450e821aec35888031f6e101c05f807a810301fc33a802f0ce21934327808105f60c045c8913d176d0206338807f000e19d4017864d0c9e2bec89e8007247d01fe33a9041234a001c82086710c9e2bfc1838a7b0cea00bc0b1810c803f01d400f404f809e1ff203ec04f216501ee02787e680eb013c355407188624322036c505033901ae1af835a80c343ec228822080a312dc005404f800e1fc2011cd4b00a1002614d80090046454c2d982330c29008e0118009026219f40c4809f00ad008e09880090b1e0a6c2c58023009e0ce480580d7209d013e09880090b1e01ac43d4023821e02f411c40098262163c03080230b1601c40278131098a049c0048e90809f01c4098858f0b0a0184011804f00da0554273805708fe2062038c1310b1e018401180710b2e04c42618ea680e301842c2858b0b1e0a6c09888d110c2233448a864d096a19bc3dd877f1a8e36640d780e5040e052c0d182a7098e438c456406d8c8a34b476f830d0642234443088cd1b9e215a027c1310b1e0184011858b009e191405e8d2c809f163c2c591530262018401181550b0a0a6c198860500da061403a8e91009e148428f815708fe3c9465d840900f6041c17282cd01aa01c403e824905061adc38b809d1bf501f614d831b0f9e065c6c3407b817a34cc1c483751f96108402c407582aa0382036d15302620184011815500da0384748406d82620332027ce9d1d7a04cc70f402382aa16142c58023009e3b7a035c64500d5013e14d804f021e12547a583b700960b7a011c06d00463b7a036c645021d01ae81e813c80470c840aa85850b160a6c035806d0d1616fc16f802300ad01b6344810f0c2a4374805406b82aa16142c5829b040e0b7416a806b21d205d4087406b8536081c16a82dd0b0a162c08781eb02aa01ac0368463073901b631f82db08d901ae0aa845f21d218fa030c131051a031c11a806120124252030c20302620a3484480c700de005c10f82351046163c2c5829b003601840358a3d14da2a141c6835f1d3d01ae6b1809701de2c7a030ca2312ca384c4d840598b7a1852028c07d00fe029c05488ea809716fc14a83d0809303f48fa40438c060842020c28d019201ba01ed163008500ee23a8049200d00a644b806b131603cc4b4400b8b1e001c01490310016020401d80291faa40c40058aa70082173c54e8527007a01cc1c285e521a22a642778f7a807b00a47ea9031154e01040848a9c801700a400580db0359002e0148041007a161c7ea90310016012c57f400ba062161c01e80410076002c0258041005202e418a8aae801704c40148041007a161c818858d00162be2025c131001500ee003804b007600a4020803d0b0e40c455281ad001704641c284a100163b4c2ae8eb08097001c014804b106a3f54590803b0082074c0c18072809700a402580070b1a2c4a025c007007600a401e8fd51642060c039805100962b7a028c80b100a2bba025c03b00e60d44020403b8052001c57e40298052163c564804b00a200ec249849900d900ee014858f0b1a0184150804b00a2010433c862d0c5e161c7ea803b030600c403d805880db060c018403b808200a42c783850b1a0184150804b17be00ec0d38f650052163c2c68fd519ca01440208587072634c40c1837d198e074c66f403b80a2163c01d80290b0e3f547c88863030614047cc40618096163c01d8029008219e431685871faa40c45c48b6b16ba16345bd813509260d8404983531f222d3c5c284191a623f3a025c58f007600a433c862f1faa044c656850b04aa03c4025806107520e9472b40619f2e0eac72440518b1e00ec01482b10cf218bc2c38fd500a2044c2388cad01e209542859181072602aa028c0290b1e163401d82b1008200f47ea80511fce043c74f808701060d84250807480a30ac401e92028097044c656824a8077163c01d8029008219e4316862f0b0e3f542c690b7192233941c281df1282012c0c18cc70a02074c7d08cdf1fda0bc41df8f9c8097324424c8183198d00ee014803b2062163c86f403b86aa0c1c15080410a4e00a433c86491faa0bec8358dd90efa3ee4395803b061a0b44025858f17d1012e18680290cf2192434a847d0b1e2eea01dc0290562163c3d490548053010401483550096173c036858d238e3f54158802900a201842c6803b0b0e42dc277804b008213dc1c281df0a4624da01dc4ef011606c4274803a811703ec272837480c301842c691c680c301040258ddf0fa61dc43b480610b9e00a430286790c92161c85b856b070a0774401861b091a3d347b4870d1ecd0186025802906aa0104030808b0a86083c277852314b613a41ba408b8b0e00a485b8051008240c42c688db03de2d92030c58d009600a41aa80412062173c030806d9bb2))) (q (q (ReplayFast.packedGroup 6 0x1dba00ec00100fd0046008801c808f0044091404580222b3a020c01104a500fe008832e807700441a6402f8022075a013c0110401008e00888d080430044621401f888e016a00dcfe102a9004603d8007002247d200ac9f101ea3122008c011003603f400a81af0122020200ac01100d2001c0c5801180c20c2400889a305f60182008c061002a004418082fb136601244ce4011802a03f404087bb0ebe358400884e50046018404a85c505f626b414289af232e295a00ac30900c1004603082fb00c203f404087bb002a03b415c81af0046025400885c50602007c0368b90803f007c00a80ed01fa018404087bb0a520ae402d87b90c9e10fc017401581fa02043dd806100460ac43bf802700c200540108023056202b441a852900c20ac48da843700c203f404087b90c9e00be15986b4802b03f404087bb00c2008c158877f01ed004601180fd012a02043dd8061002203b401082b9035e0ac43bf8015004f0d546cc8834802b05042758045002a053c23681fd0d4d0046008802181fa02043dd875f00b6019c52b8060802b1714020401180220054010802709d63f8401d401181fa02043dd877f00220d546cc801f80c2008c444401181fa02043dd875f00b6019c01180610efe02542e2801f035e011c0de8d4705f600445d6401f812a0184158802300b603f404087bb0b8a19b4026828d208a014c02f8049030609040d1803f005e142c1868f4b10920bec0398191003e1cbc8788ea880bf221c030401f800a0b142a1801f02921a9c17180ad0b2220d40a584be803f3d6c77180d100be04c41ab836300ea007c376824d0dfa3d040a48ebc80a70ac410d404d812a018415885c51ab22102008c4eb07fe0042011c023012a072c07e82ab035e03f404087bb00c245341b08355057203b417d830914ae1fe4092402380c2221c04a85c50092008c026829500a601e2026c095051e0e5c10a85c5166e012401180b1019e03f403082b1239a48f402681e480f3178c30a406d851e03a2030c0071082001c04a80fd00921ea41868061106a089c050807300b61cbc04c406181fa025400380810f8201848e680490b8a490404c40618b8a0a3c03c8007001202dc0bf8ecf0b92178c3a3883480af001c41a402589ae016a00ecbd505f6001c58a40198b8a13a4041401380ae147c0094017835a0c1c45640138b1a006432f86a300ae12dc25e8013003a001c33d80610b1e161c0c28017004a024c11a8dc10185009602b852122023adc32f801900261fbc0c28101003a1d6433d8007004a000c09c82e480c3197c00c8706804b108405340198cbe1a8c0098007064225b2009cfd50026080c05c80130cf6006404384e9096e004c08d82e48033004c33d801d0cbe12dc055801905ca0dd402a815d09d217141da4019839a004e03082911faa0184009851d1d6e12dc274865f0d460064210858d00d9006600386890386197c33d8a4f014e16341ba820505c9004e00980a90a0a0212009c4b7097a028c009802522e23fdc00c837705c900662e2812b0031028e08f80b0810b3adc32f86a30cf6020c2e28bc70e023adc210806d840a12dc3c24061803a197c33d80b5047e3d5c042806d0a46440425b80a3202a0182051c0b50cbe08fc042806d1a261a8a036c01d00d9021602b84b7003a02d47ab80a3047e197c33d80850b72018205acfd5016a147475b84e907da139c2c6837505ca15cc0b740b5816a027c25b84bd0b1a0a341ba82e50173161c0b740b5a1fa002c6a24057801606a200bc057002d018602b80608167015c08b40af80ae040a055c057033d029e02b81f2814b015c66c40a180ae1eaa04fc0571f59027602b887a812f015c535409380ae3f42045c057107d021e02b823c810b015c7fd408380ae1a2a037c90f134203cc4b5405d89ca016a021c05709d61714872858510f605ac26e804280b7001c02d82fb1c09016e4d283091561015e6d78057073e0e946d380831b49015e02e805702a236ca02bc06f00b61a1430a8e4700ad01be6838daf07420e9c0378da50c8a103c6d3406f80de016c10340838c8a190c1ba86870d0a22ac6ea406f80de15e402bc0571a0d01be32186410b21016e02d80570d0a1ba4343806f1baa22ac1fb406f8c8619141ba8da5074e36ba02ec64121fd016e1028d0680af36bc1d08da6805b001c02b401989d2099a00bc67b03260412001c00b0b0e005c2c688630032017414780170016000c2c3851f0b1e016c431913b00590176001800b002e147c2c7858d0c82001c33d85c70d16255c02e846520162f147fe405d8a3e130202dd1ff0d92254c05385fc803344440a88784802f3adc6808d971a52161c001858f064a108401680170016054407340179d6e002c6808d971a52161c32f8003000e04c42c78325015202948178421005a0a3410186e100de0f8c00b8015003209a40ec808514a20bec517402d8cbe163432080070cf60b943e78fd100b61252001c0030b0e000c02e817f005a039a02ec6650bd61bfc782853b01660174865402d800619942f586ff0242035c51581310092022a001c02d0006001c04380828007000c32f800b030a0e3c28f87ef202a440a001c65f014200b40058641010e001c33d84c122760b943e7811d08ca000c0908a8f020a065c1034087805a021c005911102a205bc3c24087805a) (ReplayFast.packedGroup 6 0x848428cfe803b00dc003800b091e0122003c037001605340a88001004e004c247800700860094016803300560d741b08ccb077a30f400e80470d9600a2019c0270026323c0118c948057403c0158762805b009c017801319a2008c66e402b8e761cdc6ec8fab0862332a012c01100260af40064017806e0034005848f08621cf400b4021945a003200ec013001a010c543401b806e0044000802f0026002c24789e713d6278c07189da802f001c2188035006e00bc006800b091e00ac7e64005806e001400b8db1003a198c017800b02a201046e28393083202941a58387004a0082002c037002e36c400e858d0b1e00040058375012a084c14785c502fe1e640a88005048d005e01b80170012163c0164017806e006c00e800b1d4a005c74f83a702a237ca00bc037002e006e01b801d0b1a001c00081110cae006a016c431034900a602e8212803700dc01780070002002c088814f007900260048013001a0004198803101ea4522009c011008606940098001001a001c10b80231551004e01b8013164a0032007c6530caa0a8a006c037000e000400e803f00e600440068ae315fa008c2c68af8801b00dc003801d007e01cc006801100e2161c000800b091e003c00d8ad300562b7200dc037000e007401f80730852003c2c380010016123c00d8aef00562c6200dc037003a00fc00680730852003c2c380010016123c014802d0cbe05bc2c6837501b23e3c3af900f003500b601b8587000e007401f8073000200cc5794029806e001c00e803f00e6003c2c380010016123c27b83c70a2a00b4575400f806e1634007401b800e0004298400f801a001c000806b082d003601b8587006e002c2478007012a011400d800d001e03fc0b0821300e601740148aff00760a8a014c0370862002c2478007008e00a44bd8159156d003e01b800d0036003c005848f000e2be45888b170093038c00fc02700e5003604a800f000e007c0068b12803f00dc00d80950016123c003858901fe058457e8b191642084c039865909ee01746c5801e8037025400780070022006c0958b12803700dc009800700e6025400d8045001e10c4024897b05462adc0ac8028809300dc0058013000e01cc00d848f008e04ac57c4047886213c432c83851a2e442a022c037012a003c003800112e22b8c574858901fe0584577821300e60174218914b0051010e2c68036806700dc005848f000e2bfc5908b1d086200aa007c0370b1e003a00ec03700070004001800a801f00dc003800f035a00fc039801d0046001c0008aa8804700dc218800b091e0d845e48062803b00dc0078587006e001c0d6803f00e6000457783610016123c57e843908aa1d8c3a0873b0e6e2c6432c83850a4e408c1d683af0aca15a42a484f509f210cc019825b00f9003e01b8001001604c4001c0230981000601b800b008600bc85b846508d212ec0288001214a011485e8bc71fba3fe4370800304c21ce400e9119001d011600c80368003000491a4043806e002c25d804300a244ea021c0370b0e002c25d80510135010643182e4807b0e4c172403b88620f0a017c587006d007e1c28484803b007c00e402da052403a015d00f0e8a3eaa00dc05d013d003e012823707423d9c76e84cb1ec100162aa800f0b0e0012007c055000e17142cd802a800b15540fb801b00aa055433180050c7218ec04580af22220312002c55503ee001400d83dd000e05543318131005a00f40178223037a2ab4007809710d60d9c4a982e10426234c1c3906703aa0b5c02e8403046e05dc01d402f80aa001c331822f016607b403280d3125e3f543e4400f805a001c01e81f7000a006c1ee815507f6198c0988223037a2ab443583670106017433c88d3223200bc14c800f166a00940bb8073084e08dc01dc57f039e013c738402f87f64894833402d8aaa07dc0aa8663005a18f4059907d05c100b62aa805502aa198c2cd808a805312642684025804a3daa013c183004700dc0288587000e002408780231d3e3a941cc83a71d4204a46f9402380a2001c0878009002f161c00590b71d423a941d086e11be5002601380070306008c004800d002d008e00380270306008c01680290026215c0178315007500be00380270306008c2c388610372004c42b827f0ca61a4c3e887d30efe1dc427e858d122a149c6ec8399100500b60038027007e1f7c00985870b1e089c016827f005d00fe25e800a807701bc0734037800e00ea017c2f51b71009e0038051007500967b984cb1dc1007600e80248043137c02d401d89c6016a00dc663018100260038008803319ec06e400d8b1e0032008c58f000e011401f800d852a352c00e800d00320164872907f011a023c43b801b0111003600e8185052a16fc30a85c90b160034017801d0022352c73982090ede08cc02b401d800201fc6a582950b7e1ea40bf801d0d32185200ec5bf0b1600346a58953207a12fc6da80410106139401783751eb500360008d4b052a16fc8cb801d001a00dc013850b0f5200246db80e7217a05fc025910500f23d2a006d19700020a542df84e7062602740c1800d14be41f200ec001003a060c03f400d801a2d246de82fd1e6d0076427801d0b0a011c0bf90e5061a465c02d858b0022352c14a85bf0b92178c428805700861d1c039804b0faa475c104802106be)) (q (ReplayFast.packedGroup 2 0x123c0048cc716e6333422b8eff0eb9003e0138013001a0cc4007801d004601da007c01f006e001c01782a30b9e0054007800b091e005c0118773007200640148c2e802b00dc003800b029a0544013800d091e00041ae8361003a3214617801500421b2c1e68028803b00dc0038027005e002c247801d1986) (q (ReplayFast.packedGroup 1 0x6a002c0370b1a0044006800f159200dc007800700220034005848f0872001427b85170eea1d7c8078d8d06c22852002c037000a009c017800d0016) (ReplayFast.packedGroup 0 0x35200dc0018001004e003400280310612)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29344 : (runProg 6 (evenMask 217) (s29344,get4 s29344 0) p29344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h78 h79 h80 h84 h92 h93 h100 h104 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s29344 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4084 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5031 u78 78),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1976 u104 104),(R Z5617 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2876,Z6760,Z2876,Z2876⟩⟩,⟨⟨Z247,Z4654,Z247,Z247⟩,⟨Z1206,Z5296,Z1206,Z1206⟩,⟨Z2207,(R Z5793 u107 107),Z2207,Z2207⟩,⟨(R u126 Z3197 126),(R (R Z6998 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z476,Z4834,Z476,Z476⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5390,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2429,Z5980,Z2429,Z2429⟩,⟨Z3449,Z7540,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z802 80),(R Z4950 u78 78),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1765,Z5500,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6452,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3778,(R Z7771 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u93 93),(R Z5051 u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2022 71),Z5651,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6833,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4745 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),Z5322,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2251 36),(R Z5815 u107 107),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3259 u128 128),(R (R Z7130 u28 28) u92 92),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z518,(R Z4868 u107 107),Z518,Z518⟩,⟨Z1586,Z5416,Z1586,Z1586⟩,⟨(R u80 Z2493 80),Z6068,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3546,Z7627,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4969 u78 78) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1825 36),(R (R Z5533 u93 93) u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2748,Z6532,Z2748,Z2748⟩,⟨Z3826,Z7827,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4342,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),(R Z5208 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2097 57),Z5750,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6853,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4789,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1339 u94 94),Z5341,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5837,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3341,(R (R Z7250 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z574,Z4891,Z574,Z574⟩,⟨(R u65 Z1689 65),Z5437,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,Z6212,Z2556,Z2556⟩,⟨Z3645,(R (R Z7693 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u84 Z894 84),(R Z4987 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1898,(R Z5560 u93 93),Z1898,Z1898⟩,⟨(R u126 Z2815 126),(R Z6584 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4456,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5232 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2169,Z5770,Z2169,Z2169⟩,⟨(R u121 Z3046 121),Z6911,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4810,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1388 u92 92),Z5371,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2377 126),Z5859,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R (R (R Z7357 u28 28) u92 92) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z4933 u78 78),Z621,Z621⟩,⟨(R u36 Z1726 36),Z5472,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2631,(R (R Z6364 u28 28) u92 92),Z2631,Z2631⟩,⟨Z3710,(R (R Z7748 u28 28) u92 92),Z3710,Z3710⟩⟩,⟨⟨(R Z938 u20 20),(R Z5015 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,(R Z5581 u93 93),Z1928,Z1928⟩,⟨Z2854,(R Z6688 u104 104),Z2854,Z2854⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4094 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5038 u78 78),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5621 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6796 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z270,Z4670,Z270,Z270⟩,⟨Z1212,Z5303,Z1212,Z1212⟩,⟨Z2213,(R Z5798 u107 107),Z2213,Z2213⟩,⟨(R u126 Z3207 126),Z7010,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z486,Z4852,Z486,Z486⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5396,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2449 u79 79) u107 107),(R (R Z5992 u28 28) u92 92),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3498,(R (R Z7578 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R (R Z806 u78 78) u79 79) 80),(R Z4955 u78 78),(R u80 (R (R Z806 u78 78) u79 79) 80),(R u80 (R (R Z806 u78 78) u79 79) 80)⟩,⟨Z1782,Z5507,Z1782,Z1782⟩,⟨(R u116 Z2703 116),Z6468,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3786,(R Z7787 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4260 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z5055 u78 78),Z1079,Z1079⟩,⟨(R u36 Z2041 36),Z5716,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2953 121),(R (R Z6840 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4749 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R Z5327 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2256 36),Z5820,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3318,(R (R Z7134 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4873 u107 107),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R (R Z1602 u79 79) u93 93),(R (R Z5422 u93 93) u107 107),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u57 Z2512 57),Z6092,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R (R Z7645 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4973 u78 78) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1833 36),(R Z5544 u93 93),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2766,(R (R Z6544 u28 28) u92 92),Z2766,Z2766⟩,⟨Z3830,(R Z7845 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4378 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,Z5216,Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R Z5755 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z6860,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4793,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1355,Z5347,Z1355,Z1355⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,⟨Z3357,(R (R Z7254 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z581,Z4901,Z581,Z581⟩,⟨(R u65 Z1698 65),Z5441,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6232,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3658,(R Z7723 u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u84 Z901 84),(R Z5002 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1903,(R Z5565 u93 93),Z1903,Z1903⟩,⟨Z2825,(R Z6612 u104 104),Z2825,Z2825⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z5244,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z5776,Z2177,Z2177⟩,⟨(R u121 Z3059 121),(R (R Z6961 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4817 u93 93) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u92 92),Z5376,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2388 126),Z5864,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3417,(R Z7388 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R Z4937 u78 78),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1744,(R Z5477 u107 107),Z1744,Z1744⟩,⟨(R Z2637 u52 52),Z6392,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3719,(R (R Z7753 u28 28) u92 92),Z3719,Z3719⟩⟩,⟨⟨Z943,(R Z5019 u78 78),Z943,Z943⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5585 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2860,(R (R Z6721 u28 28) u92 92),Z2860,Z2860⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4099 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1047,(R Z5042 u78 78),Z1047,Z1047⟩,⟨(R u7 Z1993 7),Z5631,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2911 116),Z6814,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z294 u78 78),Z4724,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1220 84),Z5309,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2243,(R Z5804 u107 107),Z2243,Z2243⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7043 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),Z4860,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1557,Z5403,Z1557,Z1557⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6012 u104 104),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3505,(R (R Z7591 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z811,(R Z4960 u78 78),Z811,Z811⟩,⟨(R Z1814 u100 100),(R (R Z5512 u93 93) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6484,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3803,Z7799,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4306,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z5198,Z1088,Z1088⟩,⟨(R u36 Z2047 36),(R Z5724 u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2957 121),(R (R Z6844 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4774,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1288,(R Z5332 u93 93),Z1288,Z1288⟩,⟨(R u36 Z2260 36),Z5828,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3322,Z7154,Z3322,Z3322⟩⟩,⟨⟨Z546,Z4879,Z546,Z546⟩,⟨Z1606,(R Z5427 u93 93),Z1606,Z1606⟩,⟨(R u57 Z2524 57),(R Z6152 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3608,(R (R Z7649 u28 28) u92 92),Z3608,Z3608⟩⟩,⟨⟨Z871,(R (R Z4977 u78 78) u93 93),Z871,Z871⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5550 u93 93),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2771,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2771,Z2771⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4403 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5224 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),(R Z5759 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3022 57),(R Z6869 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4797,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),Z5351,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5846,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3376,Z7268,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z590 80),(R (R Z4923 u78 78) u93 93),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u65 Z1704 65),Z5462,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),Z6260,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3668,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u84 Z905 84),(R Z5006 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1914,(R Z5572 u93 93),Z1914,Z1914⟩,⟨Z2836,(R Z6636 u104 104),Z2836,Z2836⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z5270,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z5782,Z2186,Z2186⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6982 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z453,(R Z4822 u93 93),Z453,Z453⟩,⟨(R u30 Z1455 30),Z5380,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2402,Z5870,Z2402,Z2402⟩,⟨Z3427,Z7508,Z3427,Z3427⟩⟩,⟨⟨(R u30 Z669 30),(R Z4942 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1757,Z5488,Z1757,Z1757⟩,⟨(R u116 Z2644 116),(R (R Z6410 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3756,(R (R (R Z7759 u28 28) u92 92) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5023 u78 78) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1957,Z5604,Z1957,Z1957⟩,⟨Z2865,Z6727,Z2865,Z2865⟩,(R Z4059 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4192,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u93 93),(R Z5046 u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),Z5640,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R Z6824 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4737 u78 78) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1225 84),Z5316,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2247 36),(R Z5810 u107 107),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3255,(R (R Z7097 u28 28) u92 92),Z3255,Z3255⟩⟩,⟨⟨Z503,Z4864,Z503,Z503⟩,⟨Z1569,Z5409,Z1569,Z1569⟩,⟨(R (R Z2479 u16 16) u64 64),Z6036,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3521,(R (R Z7596 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z828 1),(R Z4964 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1819 36),(R Z5516 u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6508,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3821,Z7812,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4331,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5204,Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z5740,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z6849,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4782,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5336 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2281,Z5833,Z2281,Z2281⟩,⟨Z3328,(R (R Z7217 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z561,Z4886,Z561,Z561⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5432,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R (R Z6196 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R (R Z7689 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4982 u78 78) u107 107),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1893,(R (R Z5555 u93 93) u107 107),Z1893,Z1893⟩,⟨(R u126 Z2807 126),(R (R Z6568 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3858⟩⟩,⟨⟨⟨Z88,Z4437,Z88,Z88⟩,⟨(R u7 Z1146 7),(R Z5228 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5765,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z6877 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4803,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,Z5366,Z1381,Z1381⟩,⟨Z2344,Z5852,Z2344,Z2344⟩,⟨Z3384,(R (R Z7353 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z609,(R (R Z4928 u78 78) u107 107),Z609,Z609⟩,⟨Z1717,Z5468,Z1717,Z1717⟩,⟨Z2611,Z6284,Z2611,Z2611⟩,⟨Z3689,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z909,(R Z5010 u78 78),Z909,Z909⟩,⟨Z1922,(R Z5577 u93 93),Z1922,Z1922⟩,⟨Z2849,Z6664,Z2849,Z2849⟩,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4633,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1198,(R Z5283 u107 107),Z1198,Z1198⟩,⟨Z2196,Z5787,Z2196,Z2196⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z6994 u28 28) u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z462,(R Z4829 u107 107),Z462,Z462⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5384 u107 107),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2408,Z5960,Z2408,Z2408⟩,⟨Z3441,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R Z4946 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u100 100),Z5495,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2649 116),Z6428,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3762,(R (R Z7765 u28 28) u92 92),Z3762,Z3762⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z5027 u78 78) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1972 u104 104),Z5611,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2872,Z6748,Z2872,Z2872⟩,(R (R Z4068 u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4086 u78 78) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5034 u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1977,(R Z5618 u107 107),Z1977,Z1977⟩,⟨Z2877,(R (R Z6769 u28 28) u92 92),Z2877,Z2877⟩⟩,⟨⟨Z267,Z4658,Z267,Z267⟩,⟨(R Z1207 u20 20),Z5297,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2209,(R Z5794 u107 107),Z2209,Z2209⟩,⟨(R u126 Z3198 126),(R (R Z7000 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z480,Z4837,Z480,Z480⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5391,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2430,Z5984,Z2430,Z2430⟩,⟨Z3488,Z7542,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z803 80),(R Z4951 u78 78),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u36 Z1771 36),Z5502,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 Z2697 116),(R (R Z6456 u28 28) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3780,(R Z7777 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4240,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5052 u78 78),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5652,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2949 121),Z6835,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4746 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z5323,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R Z5816 u107 107),Z2252,Z2252⟩,⟨(R Z3260 u128 128),(R (R Z7131 u28 28) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z519,(R Z4869 u107 107),Z519,Z519⟩,⟨Z1588,(R Z5418 u93 93),Z1588,Z1588⟩,⟨(R (R Z2501 u104 104) u128 128),Z6076,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3547,(R (R Z7633 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4970 u78 78) u93 93) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1827 36),(R Z5534 u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2757,(R (R Z6536 u28 28) u92 92),Z2757,Z2757⟩,⟨Z3827,Z7829,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4350,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),Z5209,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2099 57),Z5752,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6857,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4790 u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5342,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2292 u100 100) u107 107),Z5838,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3351,(R (R Z7251 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z576,Z4895,Z576,Z576⟩,⟨(R u65 Z1692 65),Z5438,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6216 u104 104),Z2560,Z2560⟩,⟨Z3647,(R (R Z7696 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨Z895,(R Z4988 u78 78),Z895,Z895⟩,⟨Z1899,(R Z5561 u93 93),Z1899,Z1899⟩,⟨(R u126 Z2816 126),Z6592,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4524,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5233 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z5771,Z2171,Z2171⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4812,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1389 u92 92),(R Z5373 u107 107),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2380 126),Z5860,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,(R (R Z7358 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z623,(R Z4934 u78 78),Z623,Z623⟩,⟨(R u36 Z1728 36),(R Z5473 u107 107),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2632,Z6368,Z2632,Z2632⟩,⟨Z3712,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3712,Z3712⟩⟩,⟨⟨(R Z940 u20 20),(R Z5016 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R Z5582 u93 93),Z1931,Z1931⟩,⟨Z2855,Z6692,Z2855,Z2855⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4095 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R Z5039 u78 78),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z5622 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6806,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z271,Z4693,Z271,Z271⟩,⟨(R u84 Z1213 84),Z5304,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2214,(R Z5799 u107 107),Z2214,Z2214⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7011 u104 104),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4853,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5397,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2450 u79 79) u107 107),Z5996,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3500,(R (R Z7588 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R (R Z807 u78 78) u79 79) 80),(R Z4956 u78 78),(R u80 (R (R Z807 u78 78) u79 79) 80),(R u80 (R (R Z807 u78 78) u79 79) 80)⟩,⟨Z1791,Z5508,Z1791,Z1791⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6472,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3787,(R Z7788 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4276,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1081 30),(R Z5194 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u36 Z2042 36),(R Z5717 u107 107),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2954 121),(R (R Z6841 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4750 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z5329 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2257 36),Z5821,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3319,(R (R Z7136 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z543 u107 107),(R Z4874 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5423 u93 93),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u57 Z2515 57),Z6100,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3572,(R (R Z7646 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4974 u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1836 36),(R Z5546 u93 93),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2767,(R (R Z6546 u28 28) u92 92),Z2767,Z2767⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4380 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z5217,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z5756 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),Z6863,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4794,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1358,Z5348,Z1358,Z1358⟩,⟨Z2310,Z5842,Z2310,Z2310⟩,⟨Z3372,(R (R Z7256 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z583 80),Z4903,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1700 65),(R Z5455 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6244,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3663,Z7727,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5003 u78 78) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1905,(R Z5566 u93 93),Z1905,Z1905⟩,⟨Z2826,Z6620,Z2826,Z2826⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4590 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1171 71),Z5245,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z5777,Z2180,Z2180⟩,⟨(R Z3069 u107 107),(R (R Z6972 u28 28) u92 92),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z436,(R Z4818 u93 93),Z436,Z436⟩,⟨Z1393,Z5377,Z1393,Z1393⟩,⟨(R u126 Z2391 126),Z5866,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,(R Z7391 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4938 u78 78) u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1746,(R Z5478 u107 107),Z1746,Z1746⟩,⟨(R Z2638 u52 52),Z6400,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3722,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z945 84),(R Z5020 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5586 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2862,Z6723,Z2862,Z2862⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4103 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R Z5043 u78 78),Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z5632,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2917 116),Z6817,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4734 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1221 84),Z5310,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2244 36),(R Z5805 u107 107),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7049,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),Z4861,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1560,Z5405,Z1560,Z1560⟩,⟨Z2454,Z6016,Z2454,Z2454⟩,⟨Z3506,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R Z4961 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5513 u93 93),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2719,Z6492,Z2719,Z2719⟩,⟨Z3805,Z7800,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4316 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1090 30),(R Z5199 u107 107),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u36 Z2048 36),Z5725,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2958 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R Z4775 u107 107),Z334,Z334⟩,⟨(R u30 Z1293 30),(R Z5333 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2261,Z5829,Z2261,Z2261⟩,⟨Z3323,(R Z7163 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z548,Z4881,Z548,Z548⟩,⟨(R u30 Z1608 30),(R Z5428 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2535 121),Z6172,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R (R Z7651 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨Z882,(R (R Z4978 u78 78) u93 93),Z882,Z882⟩,⟨Z1871,(R (R Z5551 u93 93) u107 107),Z1871,Z1871⟩,⟨(R u126 Z2800 126),(R (R Z6554 u28 28) u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5225 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z5760 u107 107),Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z6870,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4798,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),Z5363,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5849,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,Z7274,Z3378,Z3378⟩⟩,⟨⟨(R Z596 u92 92),(R Z4924 u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1706,(R Z5464 u107 107),Z1706,Z1706⟩,⟨(R u116 Z2599 116),Z6268,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3670,(R (R Z7737 u28 28) u92 92),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z906 84),(R Z5007 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1919,(R Z5574 u93 93),Z1919,Z1919⟩,⟨Z2837,Z6644,Z2837,Z2837⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4612 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1177,Z5275,Z1177,Z1177⟩,⟨Z2187,Z5783,Z2187,Z2187⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6987 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z456,(R Z4823 u93 93),Z456,Z456⟩,⟨Z1458,Z5381,Z1458,Z1458⟩,⟨Z2404,Z5871,Z2404,Z2404⟩,⟨Z3428,(R (R Z7512 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4943 u78 78) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z5491,Z1758,Z1758⟩,⟨(R u116 Z2645 116),(R (R Z6412 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3758,(R (R (R Z7760 u28 28) u92 92) u104 104),Z3758,Z3758⟩⟩,⟨⟨Z969,(R (R Z5024 u78 78) u107 107),Z969,Z969⟩,⟨Z1968,Z5606,Z1968,Z1968⟩,⟨Z2866,(R (R Z6738 u28 28) u92 92),Z2866,Z2866⟩,(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4197 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R Z5047 u78 78),Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z5642,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z6825,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4738 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1226 84),Z5317,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2248,(R Z5811 u107 107),Z2248,Z2248⟩,⟨Z3256,Z7107,Z3256,Z3256⟩⟩,⟨⟨Z514,Z4865,Z514,Z514⟩,⟨Z1574,Z5410,Z1574,Z1574⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6040,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3522,Z7597,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),(R Z4965 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1820 36),(R Z5517 u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6512,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3823,Z7814,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4334 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5205,Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z5741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6850,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4784,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,(R Z5337 u93 93),Z1322,Z1322⟩,⟨Z2284,Z5834,Z2284,Z2284⟩,⟨Z3335,(R (R Z7228 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4887,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1659,Z5433,Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6200,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3627,(R (R Z7690 u28 28) u92 92),Z3627,Z3627⟩⟩,⟨⟨(R Z887 u20 20),(R Z4984 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,(R (R Z5556 u93 93) u107 107),Z1894,Z1894⟩,⟨(R u126 Z2809 126),Z6572,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4440,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5229 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5767,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6878,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4807,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5367,Z1384,Z1384⟩,⟨Z2345,Z5854,Z2345,Z2345⟩,⟨Z3385,(R (R Z7354 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z611,(R Z4930 u78 78),Z611,Z611⟩,⟨Z1720,Z5469,Z1720,Z1720⟩,⟨Z2613,Z6292,Z2613,Z2613⟩,⟨Z3696,(R (R Z7744 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨Z915,(R (R Z5012 u78 78) u107 107),Z915,Z915⟩,⟨Z1923,(R Z5578 u93 93),Z1923,Z1923⟩,⟨Z2850,Z6672,Z2850,Z2850⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4646,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u20 20),(R Z5284 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2198,(R Z5789 u107 107),Z2198,Z2198⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6995 u28 28) u92 92),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z464,Z4830,Z464,Z464⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5385 u107 107),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2413,Z5964,Z2413,Z2413⟩,⟨Z3443,(R (R Z7527 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z4947 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),Z5496,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2658,(R Z6432 u104 104),Z2658,Z2658⟩,⟨Z3763,(R (R Z7767 u28 28) u92 92),Z3763,Z3763⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5028 u78 78) u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1973 u104 104),Z5612,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2873,(R (R Z6754 u28 28) u92 92),Z2873,Z2873⟩,(R Z4069 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4088 u78 78) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5036 u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1981 7),(R Z5619 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z6773,Z2878,Z2878⟩⟩,⟨⟨Z268,Z4662,Z268,Z268⟩,⟨(R Z1208 u20 20),Z5301,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2210,(R Z5796 u107 107),Z2210,Z2210⟩,⟨(R u126 Z3204 126),Z7001,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z481,Z4849,Z481,Z481⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5392,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2435,Z5988,Z2435,Z2435⟩,⟨Z3489,Z7546,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4952 u78 78) u93 93),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1773 36),Z5503,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6460,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3782,Z7778,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4252,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z5053 u78 78),Z1077,Z1077⟩,⟨(R Z2024 u104 104),Z5714,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2951 121),Z6838,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4747 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),Z5324,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2253 36),Z5817,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3261 u128 128),(R (R (R Z7132 u28 28) u92 92) u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z522,(R Z4870 u107 107),Z522,Z522⟩,⟨Z1597,(R Z5420 u93 93),Z1597,Z1597⟩,⟨Z2507,Z6080,Z2507,Z2507⟩,⟨Z3550,Z7639,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4971 u78 78) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1829 36),(R Z5540 u93 93),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2758,(R (R Z6538 u28 28) u92 92),Z2758,Z2758⟩,⟨Z3828,(R Z7834 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4356,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1127 u94 94),Z5212,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2100 57),(R Z5753 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4791,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5343 u107 107),Z1341,Z1341⟩,⟨(R (R Z2293 u100 100) u107 107),Z5839,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3352,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z577 80),Z4899,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1694 65),Z5439,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6220,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3653,Z7708,Z3653,Z3653⟩⟩,⟨⟨Z897,(R Z4989 u78 78),Z897,Z897⟩,⟨Z1900,(R Z5562 u93 93),Z1900,Z1900⟩,⟨(R u126 Z2818 126),Z6600,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4526,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5234 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,Z5772,Z2173,Z2173⟩,⟨(R u121 Z3055 121),Z6953,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4813 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u92 92),Z5374,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2382 126),Z5861,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R (R Z7359 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z625,(R Z4935 u78 78),Z625,Z625⟩,⟨Z1729,(R Z5475 u107 107),Z1729,Z1729⟩,⟨(R Z2634 u52 52),Z6376,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,(R (R Z7750 u28 28) u92 92),Z3713,Z3713⟩⟩,⟨⟨(R Z941 u20 20),(R Z5017 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1937,(R Z5583 u93 93),Z1937,Z1937⟩,⟨Z2856,Z6700,Z2856,Z2856⟩,(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4096 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R Z5040 u78 78),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5626,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6808 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z289,Z4709,Z289,Z289⟩,⟨(R u84 Z1215 84),Z5306,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2215,(R Z5800 u107 107),Z2215,Z2215⟩,⟨Z3211,Z7012,Z3211,Z3211⟩⟩,⟨⟨(R Z488 u78 78),Z4856,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1553,Z5401,Z1553,Z1553⟩,⟨(R Z2451 u79 79),Z6004,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3501,(R (R Z7589 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R (R Z808 u78 78) u79 79) 80),(R (R Z4957 u78 78) u107 107),(R u80 (R (R Z808 u78 78) u79 79) 80),(R u80 (R (R Z808 u78 78) u79 79) 80)⟩,⟨Z1803,(R Z5510 u93 93),Z1803,Z1803⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6476 u104 104),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3789,Z7791,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4278 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,Z5195,Z1082,Z1082⟩,⟨Z2044,(R Z5718 u107 107),Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4768,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z5330 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2258,Z5824,Z2258,Z2258⟩,⟨Z3320,Z7139,Z3320,Z3320⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4875 u107 107),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R Z1604 u79 79),(R Z5425 u93 93),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u57 Z2518 57),(R (R Z6130 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R (R (R Z7647 u28 28) u92 92) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z859,(R (R Z4975 u78 78) u93 93),Z859,Z859⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5547 u93 93),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2769,(R (R Z6548 u28 28) u92 92),Z2769,Z2769⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4390 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),Z5219,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z5757 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z6865,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,Z4795,Z387,Z387⟩,⟨Z1361,Z5349,Z1361,Z1361⟩,⟨Z2313,Z5844,Z2313,Z2313⟩,⟨Z3373,Z7258,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z585 80),(R Z4921 u78 78),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u65 Z1701 65),Z5456,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6248,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3665,(R (R Z7734 u28 28) u92 92),Z3665,Z3665⟩⟩,⟨⟨(R u84 Z903 84),(R Z5004 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1909,(R Z5569 u93 93),Z1909,Z1909⟩,⟨Z2827,Z6628,Z2827,Z2827⟩,Z3880⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4594 u107 107),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1172 71),Z5266,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,Z5778,Z2183,Z2183⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4820 u93 93),Z440,Z440⟩,⟨(R u30 Z1448 30),Z5378,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R Z2396 u78 78),Z5868,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3424,(R (R Z7491 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4939 u78 78),Z657,Z657⟩,⟨Z1755,(R Z5480 u107 107),Z1755,Z1755⟩,⟨(R u116 Z2640 116),Z6404,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3735,(R (R Z7755 u28 28) u92 92),Z3735,Z3735⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z5021 u78 78) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1955,Z5598,Z1955,Z1955⟩,⟨Z2863,Z6725,Z2863,Z2863⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4112 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1053,(R Z5044 u78 78),Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z5638,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6818,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z296,(R Z4735 u78 78),Z296,Z296⟩,⟨Z1223,Z5311,Z1223,Z1223⟩,⟨Z2245,(R Z5806 u107 107),Z2245,Z2245⟩,⟨(R (R Z3234 u61 61) u64 64),Z7083,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4862,Z493,Z493⟩,⟨Z1566,Z5406,Z1566,Z1566⟩,⟨(R (R Z2475 u46 46) u64 64),Z6020,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3517,(R (R Z7593 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z817 1),(R Z4962 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5514 u93 93),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2735,(R (R Z6496 u28 28) u92 92),Z2735,Z2735⟩,⟨Z3806,(R Z7808 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z5202,Z1103,Z1103⟩,⟨Z2054,Z5731,Z2054,Z2054⟩,⟨(R u121 Z2959 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4777,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1296,(R Z5334 u93 93),Z1296,Z1296⟩,⟨(R u36 Z2262 36),Z5831,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3325,(R (R Z7178 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z550,Z4882,Z550,Z550⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5429 u93 93),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2538 121),Z6184,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3611,Z7652,Z3611,Z3611⟩⟩,⟨⟨Z883,(R Z4980 u78 78),Z883,Z883⟩,⟨Z1879,(R (R Z5553 u93 93) u107 107),Z1879,Z1879⟩,⟨(R u126 Z2803 126),(R (R Z6556 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4414 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R (R Z5226 u93 93) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5761,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z6874 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4799 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1378,(R Z5364 u107 107),Z1378,Z1378⟩,⟨Z2334,Z5850,Z2334,Z2334⟩,⟨Z3380,(R Z7283 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z599,(R Z4926 u78 78),Z599,Z599⟩,⟨Z1712,Z5465,Z1712,Z1712⟩,⟨(R u116 Z2602 116),Z6272,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3672,(R (R Z7741 u28 28) u92 92),Z3672,Z3672⟩⟩,⟨⟨Z907,(R Z5008 u78 78),Z907,Z907⟩,⟨Z1920,(R Z5575 u93 93),Z1920,Z1920⟩,⟨Z2838,Z6652,Z2838,Z2838⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5279 u107 107),Z1182,Z1182⟩,⟨Z2188,Z5785,Z2188,Z2188⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6988,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z459,(R Z4825 u93 93),Z459,Z459⟩,⟨Z1461,(R Z5382 u107 107),Z1461,Z1461⟩,⟨Z2406,Z5872,Z2406,Z2406⟩,⟨Z3434,Z7518,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z719 7),(R Z4944 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u100 100),Z5492,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2646 116),Z6416,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3759,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z5025 u78 78) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1969,Z5607,Z1969,Z1969⟩,⟨Z2868,Z6742,Z2868,Z2868⟩,(R (R Z4065 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4200 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1073 u93 93),(R Z5048 u78 78),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2019 71),Z5646,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z6828,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4741 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1232,(R Z5318 u107 107),Z1232,Z1232⟩,⟨Z2249,(R Z5812 u107 107),Z2249,Z2249⟩,⟨Z3257,(R (R Z7118 u28 28) u92 92),Z3257,Z3257⟩⟩,⟨⟨Z515,Z4866,Z515,Z515⟩,⟨Z1577,Z5411,Z1577,Z1577⟩,⟨Z2481,Z6056,Z2481,Z2481⟩,⟨Z3524,Z7614,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4966 u78 78) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1822 36),(R Z5518 u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6516 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3824,(R Z7823 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4336 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,Z5206,Z1121,Z1121⟩,⟨(R u57 Z2091 57),Z5742,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),(R Z6851 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4785 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5338 u93 93),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2287,Z5835,Z2287,Z2287⟩,⟨Z3337,(R (R Z7238 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4888,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1672 1),(R Z5434 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6204,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3642,(R (R Z7691 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u84 Z891 84),(R Z4985 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1895,(R (R Z5558 u93 93) u107 107),Z1895,Z1895⟩,⟨(R u126 Z2812 126),Z6576,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4442,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5230 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z5768,Z2164,Z2164⟩,⟨(R u57 Z3034 57),Z6880,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4808,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,Z5368,Z1385,Z1385⟩,⟨Z2346,Z5856,Z2346,Z2346⟩,⟨Z3386,(R (R Z7355 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z615,(R Z4931 u78 78),Z615,Z615⟩,⟨(R u36 Z1723 36),Z5470,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2625,Z6352,Z2625,Z2625⟩,⟨Z3707,(R (R Z7745 u28 28) u92 92),Z3707,Z3707⟩⟩,⟨⟨Z917,(R Z5013 u78 78),Z917,Z917⟩,⟨Z1924,(R Z5579 u93 93),Z1924,Z1924⟩,⟨Z2852,(R Z6676 u104 104),Z2852,Z2852⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4648,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1204 u20 20),Z5288,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2202,(R Z5790 u107 107),Z2202,Z2202⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z469,Z4832,Z469,Z469⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5387 u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2423,Z5968,Z2423,Z2423⟩,⟨Z3446,Z7531,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4948 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z5497,Z1763,Z1763⟩,⟨Z2665,Z6440,Z2665,Z2665⟩,⟨Z3775,Z7769,Z3775,Z3775⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5029 u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1974 u104 104),Z5614,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2874,Z6757,Z2874,Z2874⟩,(R Z4071 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4093 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5037 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1984 7),(R Z5620 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2888,Z6775,Z2888,Z2888⟩⟩,⟨⟨Z269,Z4666,Z269,Z269⟩,⟨(R u84 Z1209 84),Z5302,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2212,(R Z5797 u107 107),Z2212,Z2212⟩,⟨(R u126 Z3205 126),Z7003,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z482,(R Z4850 u107 107),Z482,Z482⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5395,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2441,(R (R Z5990 u28 28) u92 92),Z2441,Z2441⟩,⟨Z3491,(R (R Z7568 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R (R Z805 u78 78) u79 79) 80),(R Z4953 u78 78),(R u80 (R (R Z805 u78 78) u79 79) 80),(R u80 (R (R Z805 u78 78) u79 79) 80)⟩,⟨Z1777,Z5506,Z1777,Z1777⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6464,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3784,Z7779,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4259 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1078 30),(R Z5054 u78 78),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2035 36),Z5715,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2952 121),(R (R Z6839 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4748 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),Z5326,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z5818,Z2254,Z2254⟩,⟨Z3317,(R (R Z7133 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z540 u79 79),(R Z4872 u107 107),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5421 u93 93),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u57 Z2509 57),(R Z6084 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3551,(R (R Z7644 u28 28) u92 92),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4972 u78 78) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1831 36),(R (R Z5542 u93 93) u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2761,(R (R Z6542 u28 28) u92 92),Z2761,Z2761⟩,⟨Z3829,(R Z7843 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4372 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u94 94),(R Z5213 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),(R Z5754 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6859,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4792,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1353,Z5346,Z1353,Z1353⟩,⟨(R Z2294 u100 100),Z5840,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3353,(R (R Z7253 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z579 80),Z4900,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u65 Z1695 65),Z5440,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6224,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3656,Z7715,Z3656,Z3656⟩⟩,⟨⟨Z899,(R Z4990 u78 78),Z899,Z899⟩,⟨Z1902,(R Z5563 u93 93),Z1902,Z1902⟩,⟨Z2821,Z6604,Z2821,Z2821⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4562,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z5241,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z5773,Z2175,Z2175⟩,⟨(R u121 Z3057 121),Z6955,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4816 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1391 u92 92),Z5375,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2386 126),Z5863,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R (R Z7361 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4936 u78 78),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1743,(R Z5476 u107 107),Z1743,Z1743⟩,⟨(R Z2635 u52 52),(R Z6384 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3716,(R (R Z7751 u28 28) u92 92),Z3716,Z3716⟩⟩,⟨⟨(R Z942 u20 20),(R Z5018 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5584 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2859,Z6708,Z2859,Z2859⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4097 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5041 u78 78),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5627,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2905 116),Z6812,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z292,Z4722,Z292,Z292⟩,⟨(R u84 Z1219 84),Z5307,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2242,(R Z5801 u107 107),Z2242,Z2242⟩,⟨Z3231,Z7016,Z3231,Z3231⟩⟩,⟨⟨(R Z489 u78 78),(R Z4859 u107 107),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1554,Z5402,Z1554,Z1554⟩,⟨(R (R Z2452 u79 79) u107 107),Z6008,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3503,(R (R Z7590 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z4959 u78 78),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5511 u93 93),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6480,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3801,(R Z7798 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4286,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1087 30),Z5197,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2046,(R Z5719 u107 107),Z2046,Z2046⟩,⟨(R u121 Z2956 121),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4770 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u93 93),(R (R Z5331 u93 93) u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u36 Z2259 36),Z5827,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3321,Z7148,Z3321,Z3321⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4876,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5426 u93 93),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u57 Z2521 57),Z6146,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3579,(R (R Z7648 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨Z864,(R (R Z4976 u78 78) u93 93),Z864,Z864⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5548 u93 93),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2770,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2770,Z2770⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4392 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5222 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z5758 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z6866,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4796,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),Z5350,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5845,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3375,Z7259,Z3375,Z3375⟩⟩,⟨⟨Z587,(R Z4922 u78 78),Z587,Z587⟩,⟨(R u65 Z1703 65),Z5461,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2589 116),(R (R Z6256 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3666,(R (R Z7735 u28 28) u92 92),Z3666,Z3666⟩⟩,⟨⟨(R u84 Z904 84),(R Z5005 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1911,(R Z5570 u93 93),Z1911,Z1911⟩,⟨Z2830,Z6632,Z2830,Z2830⟩,Z3881⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4600 u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1174 71),(R Z5268 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z5780,Z2185,Z2185⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6978,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z452,(R Z4821 u93 93),Z452,Z452⟩,⟨(R u30 Z1450 30),Z5379,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2401,Z5869,Z2401,Z2401⟩,⟨Z3425,(R (R Z7502 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u30 Z660 30),(R Z4941 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1756,Z5487,Z1756,Z1756⟩,⟨(R u116 Z2642 116),Z6408,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3754,(R (R Z7756 u28 28) u92 92),Z3754,Z3754⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z5022 u78 78) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1956,Z5602,Z1956,Z1956⟩,⟨Z2864,(R Z6726 u104 104),Z2864,Z2864⟩,(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4114 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1056,(R Z5045 u78 78),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z5639,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R (R Z6819 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4736 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1224,(R Z5313 u93 93),Z1224,Z1224⟩,⟨Z2246,(R Z5808 u107 107),Z2246,Z2246⟩,⟨Z3254,Z7084,Z3254,Z3254⟩⟩,⟨⟨Z497,Z4863,Z497,Z497⟩,⟨Z1568,Z5407,Z1568,Z1568⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6028,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3519,(R (R Z7594 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),(R Z4963 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R Z5515 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2738,Z6500,Z2738,Z2738⟩,⟨Z3818,(R Z7809 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4329,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z5203,Z1105,Z1105⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z6848,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4778,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1305 30),(R Z5335 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2280,Z5832,Z2280,Z2280⟩,⟨Z3326,Z7209,Z3326,Z3326⟩⟩,⟨⟨Z555,Z4883,Z555,Z555⟩,⟨(R u80 Z1640 80),(R Z5430 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2541 121),Z6188,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7682,Z3613,Z3613⟩⟩,⟨⟨(R Z885 u20 20),(R Z4981 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1888,(R (R Z5554 u93 93) u107 107),Z1888,Z1888⟩,⟨(R u126 Z2806 126),(R (R Z6560 u28 28) u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3854⟩⟩,⟨⟨⟨Z87,Z4428,Z87,Z87⟩,⟨(R u7 Z1145 7),(R Z5227 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5763,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R Z6875 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4800,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1379,Z5365,Z1379,Z1379⟩,⟨Z2342,Z5851,Z2342,Z2342⟩,⟨Z3382,(R (R Z7322 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z602,(R Z4927 u78 78),Z602,Z602⟩,⟨(R u36 Z1715 36),Z5467,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2605,(R Z6276 u104 104),Z2605,Z2605⟩,⟨Z3677,(R (R Z7742 u28 28) u92 92),Z3677,Z3677⟩⟩,⟨⟨Z908,(R Z5009 u78 78),Z908,Z908⟩,⟨Z1921,(R Z5576 u93 93),Z1921,Z1921⟩,⟨Z2848,(R Z6656 u104 104),Z2848,Z2848⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4630,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R Z5282 u107 107),Z1197,Z1197⟩,⟨Z2194,Z5786,Z2194,Z2194⟩,⟨(R u116 Z3105 116),(R (R Z6993 u28 28) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z461,Z4828,Z461,Z461⟩,⟨Z1464,(R Z5383 u107 107),Z1464,Z1464⟩,⟨Z2407,Z5956,Z2407,Z2407⟩,⟨Z3437,(R (R Z7525 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),(R Z4945 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z5494,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2647 116),Z6424,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3760,(R (R Z7763 u28 28) u92 92),Z3760,Z3760⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5026 u78 78) u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1971 u104 104),(R Z5608 u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2869,(R Z6743 u104 104),Z2869,Z2869⟩,(R (R Z4067 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4204,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1074 u93 93),(R Z5050 u78 78),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2021 71),Z5649,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R (R Z6829 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4742 u78 78) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5321,Z1235,Z1235⟩,⟨(R u36 Z2250 36),(R Z5814 u107 107),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3258 u128 128),(R (R Z7129 u28 28) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z517,Z4867,Z517,Z517⟩,⟨Z1584,Z5413,Z1584,Z1584⟩,⟨(R u80 Z2487 80),(R (R Z6064 u28 28) u92 92),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3545,(R Z7623 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4968 u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1823 36),(R Z5519 u93 93),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2746,Z6524,Z2746,Z2746⟩,⟨Z3825,(R Z7824 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4340,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),Z5207,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z5745,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2964 121),Z6852,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4788,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5339 u93 93),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5836,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3339,(R (R Z7249 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z573 80),Z4889,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1680,Z5435,Z1680,Z1680⟩,⟨(R u121 Z2551 121),Z6208,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3644,(R (R (R Z7692 u28 28) u92 92) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u84 Z892 84),(R Z4986 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,(R Z5559 u93 93),Z1897,Z1897⟩,⟨(R u126 Z2813 126),Z6580,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4448,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5231 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,Z5769,Z2166,Z2166⟩,⟨(R u121 Z3045 121),(R (R Z6891 u28 28) u92 92),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4809,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z5370,Z1387,Z1387⟩,⟨Z2347,Z5857,Z2347,Z2347⟩,⟨Z3388,(R (R Z7356 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z620,(R Z4932 u78 78),Z620,Z620⟩,⟨(R u36 Z1724 36),Z5471,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2626,Z6356,Z2626,Z2626⟩,⟨Z3708,(R (R Z7747 u28 28) u92 92),Z3708,Z3708⟩⟩,⟨⟨Z935,(R Z5014 u78 78),Z935,Z935⟩,⟨Z1925,(R Z5580 u93 93),Z1925,Z1925⟩,⟨Z2853,(R Z6680 u104 104),Z2853,Z2853⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4650,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u20 20),Z5292,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2204,(R Z5791 u107 107),Z2204,Z2204⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6997 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z470,Z4833,Z470,Z470⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5389 u107 107),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2425,Z5976,Z2425,Z2425⟩,⟨Z3447,Z7533,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z801 80),(R Z4949 u78 78),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1764 u100 100),Z5498,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2694 116),Z6448,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3776,Z7770,Z3776,Z3776⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5030 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1975,Z5616,Z1975,Z1975⟩,⟨Z2875,Z6758,Z2875,Z2875⟩,(R Z4072 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29344 ok29344)
