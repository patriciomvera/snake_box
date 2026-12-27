import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 909828290939273254) (lf 57349)) (node (lf 10625756950164884619280) (lf 8265096191712208519192) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530505150531) (lf 1116994970223198266) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 1130494776941264932) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187977) (lf 1008889885857349643) (lf 111057654497354) (lf 1187977)) (node (lf 15503646887) (lf 918828888023990316) (lf 15503646887) (lf 15503646887)) (node (lf 113263389532354) (lf 136353804124250) (lf 113263389532354) (lf 113263389532354)) (node (lf 202317522141232) (lf 16442441776) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10403094675) (lf 1116992771199516683) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 8265060178308352278580) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1130494775062216712) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 1103512765085892696) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307280507029) (lf 1035953265466703883) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622745) (lf 1026938374999277622) (lf 12416622745) (lf 12416622745)) (node (lf 1843421) (lf 134700107284500) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 828755799856988180) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204357) (lf 3359079) (lf 972870984309342250) (lf 1204357)) (node (lf 15100813465) (lf 8412724187497681911832) (lf 15100813465) (lf 15100813465)) (node (lf 13758931077) (lf 117661435412556) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846534) (lf 137999715991588) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13758734477) (lf 1008900880973791239) (lf 13758734477) (lf 13758734477)) (node (lf 58827831877675) (lf 1026938374328188972) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 136353804173432) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 16845832296) (lf 2023635) (lf 2023635))) (node (node (lf 10268876947) (lf 1008918473160097799) (lf 10268876947) (lf 10268876947)) (node (lf 12282388627) (lf 1026938374865059892) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 1103512759717183496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 101164197412872) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 6641602569237720039448) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004372998078634) (lf 9150611981338590085174) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690018337) (lf 138001058545686) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 891813891356016662) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 936853188446388286) (lf 2483134469)) (node (lf 55528357404707) (lf 6862999537914772619308) (lf 55528357404707) (lf 55528357404707)) (node (lf 14430036163) (lf 1117004866230616140) (lf 14430036163) (lf 14430036163)) (node (lf 1630363545428901930) (lf 134701315325990) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433745) (lf 117659824193547) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 8486529217773582450784) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 138001863475268) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 116556688949255) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 8486529193584326639668) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 1103490769752735756) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 7305577262904345001996) (lf 3260685) (lf 3260685))) (node (node (lf 10403094669) (lf 963869286504759320) (lf 10403094669) (lf 10403094669)) (node (lf 12819325111) (lf 918836587021303866) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214162190496) (lf 134700509560858) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293509) (lf 972862188216320026) (lf 3293509) (lf 3293509)))) (node (node (node (lf 73735) (lf 3408255) (lf 114361558171728) (lf 73735)) (node (lf 15369412773) (lf 8412535047308448284716) (lf 15369412773) (lf 15369412773)) (node (lf 14564335753) (lf 9150593983432754987092) (lf 14564335753) (lf 14564335753)) (node (lf 69826438324327) (lf 1103512761998884906) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957257) (lf 98964502642699) (lf 5435957257) (lf 5435957257)) (node (lf 129753983254668) (lf 819754095341912116) (lf 129753983254668) (lf 129753983254668)) (node (lf 12396644407632502292496) (lf 1117019159479009382) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153058410315284696) (lf 1103500669518282826) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1253401) (lf 126450683035659) (lf 1253401) (lf 1253401)) (node (lf 135802505322663) (lf 837769593363054646) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 1103473178103300116) (lf 15101272277) (lf 15101272277)) (node (lf 3326231) (lf 76972793659404) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 8264979098121896673304) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 1026922976333479994) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 134700912214048) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 828753601907441700) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 101166210678822) (lf 548869)) (node (lf 1319071) (lf 9150539907251877609496) (lf 1319071) (lf 1319071)) (node (lf 55531042021381) (lf 954875277229064268) (lf 55531042021381) (lf 55531042021381)) (node (lf 65428391780391) (lf 137999715532836) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 352267) (lf 83571944275992) (lf 114356189380688) (lf 352267)) (node (lf 11208532105) (lf 918828889097732140) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 123159664476256) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 134706147213360) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 918836583665713163) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842879504) (lf 9150503893848021368884) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972369429) (lf 138001058430984) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884026638398) (lf 134706147213416) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715094462601) (lf 125352782102535) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515673) (lf 1026920777310224438) (lf 1515673) (lf 1515673)) (node (lf 69825498701915) (lf 1103512760522489876) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 101165002637332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3391851) (lf 104465953177648) (lf 1335431)) (node (lf 2886000675) (lf 1008889887871205400) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 8486511192379956658252) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 134701314867238) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 253969) (lf 94565113888775) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 117659287928876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 1117015860944044122) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056371) (lf 1130512370872401982) (lf 2056371) (lf 2056371))) (node (node (lf 117110136283283) (lf 112157300195339) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 117659824799796) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1130485979237498892) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 972852292611670024) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 7822194189957278826520) (lf 50031738740763) (lf 50031738740763)) (node (lf 483381) (lf 1035927978309894198) (lf 483381) (lf 483381)) (node (lf 1585320401457315872) (lf 1130514567211335702) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424567) (lf 1071957876451164182) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 1071961177267748926) (lf 4630814725)) (node (lf 55528894275589) (lf 810742496966901804) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503909063) (lf 1035945576267300948) (lf 15503909063) (lf 15503909063)) (node (lf 15906676909) (lf 134701583302698) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 1008905279020367883) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 1035922479409578028) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 1035951066711900256) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 1130514570432561222) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615582834835) (lf 14362034187) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 1035926877456089140) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549291054346960920) (lf 1103496267310956556) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3211535) (lf 666609716973174796) (lf 3211535) (lf 3211535))) (node (node (lf 14832279693) (lf 8486313005409049673752) (lf 14832279693) (lf 14832279693)) (node (lf 12819292319) (lf 8412670162993851039802) (lf 12819292319) (lf 12819292319)) (node (lf 7181475939) (lf 1130511268944838682) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 972878685319921696) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 14362402827) (lf 1071975470918910040) (lf 1122439)) (node (lf 8412526040113556504708) (lf 7527109346167288709164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118761216065672) (lf 9150611997831264501844) (lf 118761216065672) (lf 118761216065672)) (node (lf 16040902862) (lf 134702925594672) (lf 16040902862) (lf 16040902862))) (node (node (lf 9731940489) (lf 918834388602028086) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 7822257255745224917044) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 1103458883646619656) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410180837560) (lf 1103512764146368586) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 18143619768329) (lf 136347495645191) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 8412634131997808754742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 137998641790996) (lf 15101272217) (lf 15101272217)) (node (lf 3195163) (lf 1071957875780075532) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 9150422813661565763608) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 102263037837370) (lf 5570617411) (lf 5570617411)) (node (lf 1603338648727339076) (lf 1103490771094913056) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342673) (lf 972867685371478052) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 93465468076074) (lf 155659)) (node (lf 15100813471) (lf 1026938372986011672) (lf 15100813471) (lf 15100813471)) (node (lf 13758931139) (lf 954875278302806092) (lf 13758931139) (lf 13758931139)) (node (lf 108203214755541699262988326) (lf 1103490771363348516) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9887797105876965343236) (lf 819749699241558060) (lf 1071975465952804952) (lf 9887797105876965343236)) (node (lf 12349391012) (lf 954857685043019820) (lf 12349391012) (lf 12349391012)) (node (lf 44535388872717) (lf 125358687731812) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 138001998348358) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 1008908577555300363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 8265096207105371308084) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522515988) (lf 1103492968507588616) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162371) (lf 828744803935240200) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 1117019159478976523) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341803) (lf 100064014581814) (lf 4228341803) (lf 4228341803)) (node (lf 69825364451407) (lf 1130491477466808342) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260715) (lf 7674755343157132083220) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3244399) (lf 12348882992) (lf 1597603)) (node (lf 15235063971) (lf 1026904286380720152) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 8486529206778466173004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121032807) (lf 1130507971215212582) (lf 8121032807) (lf 8121032807))) (node (node (lf 253959) (lf 94566456066055) (lf 253959) (lf 253959)) (node (lf 102815948431523) (lf 94565114265644) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 1117018059967332442) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056518695862450) (lf 138001460740158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925125) (lf 1008922871206674439) (lf 12147925125) (lf 12147925125)) (node (lf 1387137825643986964) (lf 98963160776756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108004270019068102) (lf 1130494775330652172) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211529) (lf 5903624713299868942348) (lf 3211529) (lf 3211529))) (node (node (lf 10404369013426501148682) (lf 8412490000317058220056) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 69823216705591) (lf 7822338323837052616762) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890896033) (lf 137998776385558) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244351) (lf 972859989193064470) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 1071964475802632260) (lf 10000375941)) (node (lf 12148056227) (lf 810742498040643628) (lf 12148056227) (lf 12148056227)) (node (lf 14564253893) (lf 1026937269984641108) (lf 14564253893) (lf 14564253893)) (node (lf 7449960551) (lf 1130511270018580522) (lf 7449960551) (lf 7449960551))) (node (node (lf 927837191354318982) (lf 1035926879402246196) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11068262641749675245580) (lf 94566456573996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 123153758896224) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 134703462727750) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782161559) (lf 126458199326731) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 98964503085108) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 137998105378828) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 7010501415318493364236) (lf 3326223) (lf 3326223))) (node (node (lf 120956615032972) (lf 7822239225953552613400) (lf 120956615032972) (lf 120956615032972)) (node (lf 17248542881) (lf 954865384040333370) (lf 17248542881) (lf 17248542881)) (node (lf 7181459523) (lf 137999044821018) (lf 7181459523) (lf 7181459523)) (node (lf 3162443) (lf 882793494203629600) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 819738704125280280) (lf 891817186803892286) (lf 1122313)) (node (lf 10847144912192639614982) (lf 8264979109117012951084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 1035944470984310868) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 134703462531120) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940553) (lf 100061598367751) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 8412553066105004310580) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1103464381204840456) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 138002668699728) (lf 2056413) (lf 2056413))) (node (node (lf 48930482233365) (lf 8456454155) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416639157) (lf 954863182601158710) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 1130507970007253012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 828744804740546580) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 918817892907712536) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1008908579568877626) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 1103496268653133856) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473749) (lf 1071957877390688292) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 101166479114282) (lf 548883)) (node (lf 1319057) (lf 117657945751576) (lf 1319057) (lf 1319057)) (node (lf 125907840311491) (lf 1026938376475672652) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 1103500666968145956) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11611021453) (lf 954857688062918700) (lf 11611021453) (lf 11611021453)) (node (lf 12349374600) (lf 9150539918246993887276) (lf 12349374600) (lf 12349374600)) (node (lf 1495239061920055308) (lf 1117019165787357286) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007251) (lf 134704671424600) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 1116994970222804999) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 9150539922645040398388) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 1103500665089097736) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 720650714149552136) (lf 3227907) (lf 3227907))) (node (node (lf 119309428007049) (lf 9060728938) (lf 119309428007049) (lf 119309428007049)) (node (lf 32439015923739) (lf 9150593966940080570422) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 1130496975025029142) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211569) (lf 828750302432985110) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3441009) (lf 118753564753968) (lf 1409359877)) (node (lf 12013887651) (lf 1116976278525526040) (lf 12013887651) (lf 12013887651)) (node (lf 1468229558381068294) (lf 9150621000632472748108) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 61030076604459) (lf 1103496269055787046) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 918833285130780679) (lf 647215) (lf 647215)) (node (lf 102266259734699) (lf 8486511174787770613804) (lf 102266259734699) (lf 102266259734699)) (node (lf 6376005711) (lf 126452293746778) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 1130514570298343492) (lf 2007221) (lf 2007221))) (node (node (lf 7822230218758660702340) (lf 1035944469373550603) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 8486511179185817124916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108004270018969750) (lf 137998104920076) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326217) (lf 666609713886167052) (lf 3326217) (lf 3326217))) (node (node (lf 102265185853586) (lf 774702707247513624) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823216672799) (lf 8412634134196832010298) (lf 69823216672799) (lf 69823216672799)) (node (lf 1153045214430691536) (lf 1130491477735243802) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3547567) (lf 882790193923751962) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 1071965575314260038) (lf 13221666949)) (node (lf 12148121765) (lf 7527091331768779194412) (lf 12148121765) (lf 12148121765)) (node (lf 14564253833) (lf 116556688998484) (lf 14564253833) (lf 14564253833)) (node (lf 8523735143) (lf 1130517867088445482) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 1116991672695062580) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 819754094268170292) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 1035953267077333092) (lf 5436465229) (lf 5436465229)) (node (lf 1693419988264484952) (lf 1103512763877933126) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7895918115861830975622) (lf 14362402942) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 837769592289312822) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930391) (lf 1130485979774369812) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162391) (lf 7969759128750899150860) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 7527109335172172431384) (lf 2214846487) (lf 2214846487)) (node (lf 140750240546976) (lf 1035945574522470458) (lf 140750240546976) (lf 140750240546976)) (node (lf 15369789603) (lf 1103472079396962336) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 909815091967901728) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188963496369373188) (lf 117657944915975) (lf 972886377472131142) (lf 1188963496369373188)) (node (lf 12282290339) (lf 9150422824656682041388) (lf 12282290339) (lf 12282290339)) (node (lf 99740291179273090748661770) (lf 123159664394330) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449747505) (lf 134704133701680) (lf 7449747505) (lf 7449747505))) (node (node (lf 1543675923) (lf 100062672109575) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 837768495193604148) (lf 11745452199) (lf 11745452199)) (node (lf 6107586579) (lf 1130491476527284232) (lf 6107586579) (lf 6107586579)) (node (lf 2007277) (lf 1130534362313244752) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421438472) (lf 1035951066443415563) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12416639129) (lf 954863183674900534) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224209946) (lf 1130514567077117972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326241) (lf 828752501322055700) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 9150503878454858579992) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1026922978078392378) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 137999447474208) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277145) (lf 101166210220070) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 936849888703545382) (lf 90117)) (node (lf 1297089471455674384) (lf 8412670144302153367576) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 55531042021443) (lf 102263037968442) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808365607) (lf 1103475378200330276) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1253513) (lf 1026904284635267079) (lf 1071967769371410506) (lf 1253513)) (node (lf 127005875298467) (lf 8265060173910305767468) (lf 127005875298467) (lf 127005875298467)) (node (lf 13826097355) (lf 14362329178) (lf 13826097355) (lf 13826097355)) (node (lf 202317119488048) (lf 16845094960) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 12013707411) (lf 100064014286855) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 8412634130898297126964) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1130496974085505032) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 16442523742) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88520954929289) (lf 125351439925255) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 1035945574254034998) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 137998642167828) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 101165002260500) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335429) (lf 3457383) (lf 972870984980430890) (lf 1335429)) (node (lf 1335331) (lf 8486511163792654336024) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 112157300310092) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720846502) (lf 1103512761596231716) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918828891648401540) (lf 1008900883591462956) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 32438747488291) (lf 1035945573582946348) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724033677) (lf 1026943867054456922) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 134706147819630) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 1008918473160097803) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 1035945574119817268) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 1130534357481406472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326211) (lf 1071957875511640072) (lf 3326211) (lf 3326211))) (node (node (lf 7969822190145161560200) (lf 6715389545532692463640) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126004372998078618) (lf 1026920779055136822) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 1130507970141470742) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 972878684648833046) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 972881985465417790) (lf 4630618117)) (node (lf 55528894275619) (lf 7527082324569524437036) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 117661971988564) (lf 15503777987) (lf 15503777987)) (node (lf 1630361895557480490) (lf 137999850209318) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695889) (lf 98965106933812) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 1026915280154820652) (lf 3288703019) (lf 3288703019)) (node (lf 6375989319) (lf 1026943867457142880) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 1103512763743715396) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256524826167014998022) (lf 116557293273172) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11437260579116744491030) (lf 1026919678201331764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865689) (lf 1130512367516958732) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 7453151215494289850380) (lf 3293453) (lf 3293453))) (node (node (lf 10805747853) (lf 810731501850624024) (lf 10805747853) (lf 10805747853)) (node (lf 12819325103) (lf 963886880972767290) (lf 12819325103) (lf 12819325103)) (node (lf 9445746396616225063072) (lf 137999044444186) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3342661) (lf 1071941381092343834) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3441023) (lf 1071971072872398928) (lf 188423)) (node (lf 15369281669) (lf 819749697295401004) (lf 15369281669) (lf 15369281669)) (node (lf 118761216065732) (lf 1008922873220038740) (lf 118761216065732) (lf 118761216065732)) (node (lf 69826438324303) (lf 1130534359763107882) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 837769590141796359) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 9150404814656219037748) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 126452293779558) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410315284664) (lf 138002266046538) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143619768341) (lf 7114276871) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 837769594705231926) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 1130494775867523092) (lf 16711885013) (lf 16711885013)) (node (lf 3490073) (lf 972878683977744396) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 8412553050711841521688) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1035930175722438714) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264549) (lf 137999447097376) (lf 57731139264549) (lf 57731139264549)) (node (lf 3490125) (lf 7969759141945038684196) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155655) (lf 3375457) (lf 1071957877524906022) (lf 155655)) (node (lf 15100813471) (lf 954846692342661144) (lf 15100813471) (lf 15100813471)) (node (lf 11953868503918561476612) (lf 8265096220299510841420) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808136231) (lf 138001058660388) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 1116976279532273688) (lf 1071971067906211920) (lf 614411)) (node (lf 12416508041) (lf 9150503889449974857772) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 1117015867252473952) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 138004682096688) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 117660227526714) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 918833288486420532) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1130507969201946632) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018081) (lf 138004682096744) (lf 17249018081) (lf 17249018081))) (node (node (lf 119307280507017) (lf 125352782102539) (lf 119307280507017) (lf 119307280507017)) (node (lf 2039993) (lf 1035927976699183158) (lf 2039993) (lf 2039993)) (node (lf 53332690034719) (lf 1130534358286712852) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162411) (lf 101165002719252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3441003) (lf 114361557975088) (lf 1597575)) (node (lf 11208532131) (lf 8486529178191163850776) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 1008918473831350348) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 137999849750566) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 94567060553772) (lf 385041) (lf 385041)) (node (lf 90068884532267569981440010) (lf 1008900880974168108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 123153758814298) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 1130514569895690302) (lf 1859795) (lf 1859795))) (node (node (lf 12147957909) (lf 117661972357204) (lf 12147957909) (lf 12147957909)) (node (lf 3557187621) (lf 1008905279020679220) (lf 3557187621) (lf 3557187621)) (node (lf 135804250415255) (lf 1130491476795719692) (lf 135804250415255) (lf 135804250415255)) (node (lf 3547567) (lf 972852293282758664) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707987) (lf 963864888458182680) (lf 50031738707987) (lf 50031738707987)) (node (lf 483373) (lf 1116992771199942710) (lf 483373) (lf 483373)) (node (lf 1585320401457250336) (lf 1103496267982045206) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522871) (lf 882787997316579350) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 936856486981271620) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 8264952087519248678956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023044291) (lf 117661972119636) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906480301) (lf 138000118186026) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 1026919677798285319) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 9150620983040286703660) (lf 3288703013) (lf 3288703013)) (node (lf 14027448519) (lf 9150621011627589025888) (lf 14027448519) (lf 14027448519)) (node (lf 16712130775) (lf 1103496271203270726) (lf 16712130775) (lf 16712130775))) (node (node (lf 118207768879251) (lf 123159664713824) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503480342) (lf 9150620987438333214772) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1549304248486494232) (lf 1130517865075179532) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3244303) (lf 666609717644263436) (lf 3244303) (lf 3244303))) (node (node (lf 87971266199692) (lf 810731502924365848) (lf 87971266199692) (lf 87971266199692)) (node (lf 860289795624386718) (lf 8486457139288823463994) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778806339) (lf 1130512368456482842) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 101165807943712) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 774702707851493400) (lf 12348883038) (lf 1237127)) (node (lf 1368103) (lf 7822257251347178405932) (lf 1368103) (lf 1368103)) (node (lf 118761216049288) (lf 1026937271729553492) (lf 118761216049288) (lf 118761216049288)) (node (lf 16040902830) (lf 138001460478000) (lf 16040902830) (lf 16040902830))) (node (node (lf 10805715085) (lf 954863182198259719) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 963872586918740020) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 1130480481410842632) (lf 15101206673) (lf 15101206673)) (node (lf 2056379) (lf 1130534361910591562) (lf 2056379) (lf 2056379))) (node (node (lf 48930482233367) (lf 136348502523994) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076626847213796245654) (lf 918834386655871030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711884953) (lf 134702523645972) (lf 16711884953) (lf 16711884953)) (node (lf 3244315) (lf 7969849200743446724620) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 837753102030815256) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339044) (lf 1130512368859136032) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375445) (lf 90166933192740) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 936849888971980842) (lf 286731)) (node (lf 10805780625) (lf 1035945572240769048) (lf 10805780625) (lf 10805780625)) (node (lf 14295802051) (lf 9150539935839179931724) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526599) (lf 1103492970386636836) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 837764092583575559) (lf 130849266532446) (lf 81000834017446539126980612)) (node (lf 11141415048) (lf 8265096202707324796972) (lf 11141415048) (lf 11141415048)) (node (lf 1495239061920104516) (lf 1117018066275729508) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023669) (lf 138002266783818) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 1026922976333217799) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 8412670159695316156468) (lf 3691405331) (lf 3691405331)) (node (lf 1531270608053633044) (lf 1130514566271811592) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 675614717204676616) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007061) (lf 126452293746699) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228341787) (lf 8412724203990356328502) (lf 4228341787) (lf 4228341787)) (node (lf 69825364451359) (lf 1130493676490096662) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309867) (lf 909808494898135060) (lf 3309867) (lf 3309867)))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 130854232637488) (lf 873787397950718084)) (node (lf 11476983971) (lf 1035911484293300248) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1026932872340865100) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 1103490771497566246) (lf 8121032805) (lf 8121032805))) (node (node (lf 647175) (lf 94566456066059) (lf 647175) (lf 647175)) (node (lf 102816082649251) (lf 1116987273641672748) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 125352782102618) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 134702925938750) (lf 2040053) (lf 2040053))) (node (node (lf 14295408773) (lf 1008922873824018516) (lf 14295408773) (lf 14295408773)) (node (lf 99517816152213) (lf 1116991671688183860) (lf 99517816152213) (lf 99517816152213)) (node (lf 972895731106496662) (lf 1103475376589717516) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227913) (lf 6051198665889813790732) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 8486276976612030644248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 963882482926190650) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345441489) (lf 134700241584150) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277119) (lf 972859989864153110) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 972886383511928902) (lf 11074117765)) (node (lf 15369281699) (lf 9150395803058917769260) (lf 15369281699) (lf 15369281699)) (node (lf 13356277897) (lf 1035944469373599828) (lf 13356277897) (lf 13356277897)) (node (lf 8523735147) (lf 1130512369530224682) (lf 8523735147) (lf 8523735147))) (node (node (lf 1187857) (lf 1035926877187244043) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 1116987274044571692) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1117015861346893920) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 138001997611078) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 14362402922) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 1116991672091082804) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043093) (lf 1103512759985618956) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178773) (lf 7969732107153134878732) (lf 3178773) (lf 3178773))) (node (node (lf 120957017686156) (lf 8264961083723387158552) (lf 120957017686156) (lf 120957017686156)) (node (lf 17248493729) (lf 117660227158074) (lf 17248493729) (lf 17248493729)) (node (lf 7181459491) (lf 134700510019610) (lf 7181459491) (lf 7181459491)) (node (lf 3195211) (lf 882793494874718240) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 837753097467133959) (lf 8781623061066245931070) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 8412553061706957799468) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 1117009263874359380) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 138001997414448) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14027071633) (lf 1008906381149601846) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 8486340042399976734772) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 1130485978969063432) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 134704133898320) (lf 2105589) (lf 2105589))) (node (node (lf 48929945329673) (lf 1026943867054456839) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639157) (lf 8265096208204882935862) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 1103489670777962516) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211553) (lf 828747003763834900) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 8265060162915189489688) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8486529196882861523002) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 1130517866417356832) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490133) (lf 972867686445547556) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 1071957877793341482) (lf 548899)) (node (lf 15100813457) (lf 1026904284635807768) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182403) (lf 1035945575730430028) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 134701181026340) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 13758505101) (lf 94564040146951) (lf 13758505101) (lf 13758505101)) (node (lf 1400875) (lf 954857687458938924) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 126458199523430) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007219) (lf 16443179102) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122309) (lf 1116994970222805003) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 954862085505450036) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 137997836861448) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 828753600028393480) (lf 3252619) (lf 3252619))) (node (node (lf 6789122479188201341064) (lf 8456585227) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276715) (lf 1008906380545622070) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357382577569822) (lf 134700241125398) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244337) (lf 720658410059857942) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 118754235842608) (lf 2483101701)) (node (lf 15235113123) (lf 83571340296216) (lf 15235113123) (lf 15235113123)) (node (lf 1468229558850871302) (lf 1035940072937799756) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 58830516477995) (lf 1130517866820010022) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81605370723245044590002182) (lf 918833285130780683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102266125508770) (lf 1008900881645305900) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449747535) (lf 136347495776346) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 1103500669115629636) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 116555346771975) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 1008905279691817012) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108003719927611542) (lf 138001058463756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 828743704692031500) (lf 3178765) (lf 3178765))) (node (node (lf 10805797013) (lf 6862999526919656341528) (lf 10805797013) (lf 10805797013)) (node (lf 11732412989545260630046) (lf 8486421110491804434490) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1013430876934635680) (lf 1130493676758532122) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178821) (lf 972878684917268506) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 936859785516154954) (lf 13221798021)) (node (lf 11611185285) (lf 7822239236948668891180) (lf 11611185285) (lf 11611185285)) (node (lf 14564335813) (lf 8412724220483030745172) (lf 14564335813) (lf 14564335813)) (node (lf 7449927727) (lf 138000118562858) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 1116991671687872523) (lf 5435957261) (lf 5435957261)) (node (lf 95119165653132) (lf 8264961099116549947444) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510223437) (lf 1117018059967381604) (lf 6510223437) (lf 6510223437)) (node (lf 206716307161192) (lf 1130534361642156102) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7896026202252887867526) (lf 123151745499147) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841255) (lf 8264979114614571089974) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 1103469879568367636) (lf 16711885015) (lf 16711885015)) (node (lf 3227927) (lf 765688909446594572) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 7822257240352062128152) (lf 4228128799) (lf 4228128799)) (node (lf 17181425824) (lf 1117010367815286842) (lf 17181425824) (lf 17181425824)) (node (lf 15504007363) (lf 1130493677161185312) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 936836690403262496) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188963496839159814) (lf 117657945825304) (lf 7969930299621600002122) (lf 1188963496839159814)) (node (lf 15503515811) (lf 837764097147093036) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 125358687682650) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047094321) (lf 138002668585008) (lf 7047094321) (lf 7047094321))) (node (node (lf 1812111379) (lf 100064618692662) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 7822338320538517733428) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 1103472077786349576) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 134704670687320) (lf 2007261) (lf 2007261))) (node (node (lf 88520954929301) (lf 123152416636939) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 1103496267847827476) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 828753600833699860) (lf 3195173) (lf 3195173))) (node (node (lf 53328528793625) (lf 918817895323631640) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 1035930175990972474) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 134700912672800) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 855785095410728998) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 972878685722574886) (lf 155653)) (node (lf 10625756950164884619280) (lf 8486457120597125791768) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042086981) (lf 1116994970625966138) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 1130496975964553252) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 106507) (lf 1035911486239457304) (lf 972891875701358672) (lf 106507)) (node (lf 8486322024707295297670) (lf 8412634126500250615852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13691871426) (lf 1026943874704900192) (lf 13691871426) (lf 13691871426)) (node (lf 974947) (lf 16442523696) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 100064014286859) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176664260774) (lf 8486421107193269551156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 963886882651390098) (lf 134699301601288) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1720444884563640382) (lf 16845176926) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 101715631349911) (lf 125351439925259) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416622745) (lf 1117010367546851382) (lf 12416622745) (lf 12416622745)) (node (lf 1810645) (lf 134700107366420) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 936849887495585812) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3309929) (lf 93465468452906) (lf 1597573)) (node (lf 2617548835) (lf 1008889886529028120) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 1117004865827717196) (lf 14295801989) (lf 14295801989)) (node (lf 1071983720075411622) (lf 1130534359360454692) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 139275) (lf 1008900880973791243) (lf 139275) (lf 139275)) (node (lf 58827831894059) (lf 117659287765036) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 1035951066443415642) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 138004682702958) (lf 2056419) (lf 2056419))) (node (node (lf 12147925139) (lf 1035940071326973959) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 117659824635956) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 1103463281961631756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3350935) (lf 882780300735184904) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 6862963498122637312024) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 1035927976967716918) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 1103489670912180246) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 101165136855062) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 104465953439806) (lf 2483200005)) (node (lf 55528894341157) (lf 7822230229749414133804) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430101703) (lf 1008923978503028820) (lf 14430101703) (lf 14430101703)) (node (lf 13355938164155175485482) (lf 1103512761730449446) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302663) (lf 1008905279020367879) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 9150611975841031946284) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 9150612004428334268512) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 1130534361507938372) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856673923078) (lf 116556688949259) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512784544503578662) (lf 9150611980239078457396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 1103492968776024076) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 7674512144379207122956) (lf 3326221) (lf 3326221))) (node (node (lf 14832378005) (lf 8264952076524132401176) (lf 14832378005) (lf 14832378005)) (node (lf 12819325087) (lf 954865381624414266) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 138001058578458) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 828753601639006240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3473791) (lf 118759604600920) (lf 319495)) (node (lf 125905692565637) (lf 9150404810258172526636) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362498449544) (lf 8486529211176512684116) (lf 114362498449544) (lf 114362498449544)) (node (lf 69826438291535) (lf 16443179056) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436088337) (lf 837769590141796363) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 819754096684089396) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 1117019159881777254) (lf 15101206735) (lf 15101206735)) (node (lf 9445854497302812229816) (lf 134703731245130) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 13745439023113) (lf 9060565082) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 918834385582129206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 1130496974890811412) (lf 14564368537) (lf 14564368537)) (node (lf 3522841) (lf 101164465766412) (lf 3522841) (lf 3522841))) (node (node (lf 4228112407) (lf 8486340027006813945880) (lf 4228112407) (lf 4228112407)) (node (lf 6644342851) (lf 102261695660090) (lf 6644342851) (lf 6644342851)) (node (lf 55531981545509) (lf 1130507970812559392) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211601) (lf 765702103586127908) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286727) (lf 3408225) (lf 972868785286086694) (lf 286727)) (node (lf 10805829785) (lf 117657945456664) (lf 10805829785) (lf 10805829785)) (node (lf 11953940561512599404548) (lf 8412670172889455689804) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798918) (lf 1130507971080994852) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 83571339624455) (lf 118754235891800) (lf 1155085)) (node (lf 12416491657) (lf 918828890439909420) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 123159664640096) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 138001461477438) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 102263641817146) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 963886880570114100) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1103489669972656136) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105593) (lf 5460866824533992112136) (lf 2105593) (lf 2105593))) (node (node (lf 119309428007063) (lf 126450951569419) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622809) (lf 100062672404534) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701903) (lf 1130488178931875862) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 1071957876316946452) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3457387) (lf 118759604551728) (lf 1335443)) (node (lf 11476967587) (lf 1026904285038542872) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 9150593979034708475980) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274597) (lf 134702523793446) (lf 7047274597) (lf 7047274597))) (node (node (lf 647185) (lf 94565113888779) (lf 647185) (lf 647185)) (node (lf 96218878664867) (lf 1026915279752085548) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854109071898132620) (lf 1035953265466703962) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 1103496270666399806) (lf 1859763) (lf 1859763))) (node (node (lf 14295441557) (lf 117661971939339) (lf 14295441557) (lf 14295441557)) (node (lf 3557187605) (lf 1026919677798596660) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 1103472078054785036) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 5534689831825006821388) (lf 3383707) (lf 3383707))) (node (node (lf 10404224882845061103626) (lf 774702704831594520) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 434221) (lf 100064014712886) (lf 434221) (lf 434221)) (node (lf 1585320401054597152) (lf 1130517865746268182) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162431) (lf 8781532967083465801750) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 107764488323140) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 8412526040109193527340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 1117010369560117332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307430383788) (lf 138001058709546) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1695903) (lf 1026919680147488820) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 1035922480751755308) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1035951068054077536) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 1130517868967493702) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985504407) (lf 123159664394251) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 1035926878798266420) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297240) (lf 137998105296908) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3260687) (lf 8781316788803793485836) (lf 3260687) (lf 3260687))) (node (node (lf 120957017735316) (lf 9150395792063801491480) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819308705) (lf 954865382698156090) (lf 12819308705) (lf 12819308705)) (node (lf 6778806307) (lf 1130514567479771162) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 101165808025632) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 810731499300257799) (lf 130854232637534) (lf 1368199)) (node (lf 10846928735012479320070) (lf 963872586381869100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1035944469642133588) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 134703328297008) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940557) (lf 954863185621057590) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 837768492777685044) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1103463281693196296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105595) (lf 1103500669920936016) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346057) (lf 136347495645195) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651826838) (lf 9150503894947532996662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150593986187843240088) (lf 138001058529300) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3277083) (lf 972854491634925580) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 7822338305145354944536) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 1008908578226700346) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 1103492970118201376) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 972878685588357156) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3375461) (lf 972878685991010346) (lf 548875)) (node (lf 1319065) (lf 117657945587736) (lf 1319065) (lf 1319065)) (node (lf 15369543875) (lf 954875279644983372) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526567) (lf 1130514568150859812) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887797121270329483274) (lf 837764092583575563) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 101166211170440) (lf 8412670155297269645356) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104460) (lf 125358687895652) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056437) (lf 134704134553680) (lf 2056437) (lf 2056437))) (node (node (lf 46730922074131) (lf 1035930175722176523) (lf 46730922074131) (lf 46730922074131)) (node (lf 12282405043) (lf 8486457135990288580660) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522401300) (lf 1103496267042521096) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195139) (lf 675614717875765256) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349897) (lf 136348502524010) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959775259) (lf 8486511180285328752694) (lf 3959775259) (lf 3959775259)) (node (lf 12913288357932669026382) (lf 1103473178237517846) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3391789) (lf 972858889681436692) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3375473) (lf 972881979022753840) (lf 1089541)) (node (lf 12013854883) (lf 9150620972045170425880) (lf 12013854883) (lf 12013854883)) (node (lf 1468216364241534982) (lf 9150611993433217990732) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1621361843598311524) (lf 1130512369261789222) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 385055) (lf 819754097288069172) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 94566456442924) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465227) (lf 126450951569498) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 138001460822078) (lf 2007269) (lf 2007269))) (node (node (lf 14295670933) (lf 1008922871206674443) (lf 14295670933) (lf 14295670933)) (node (lf 101716973625493) (lf 98964502954036) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068054) (lf 1130496974353940492) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260681) (lf 6124985642184786214924) (lf 3260681) (lf 3260681))) (node (node (lf 12550660251) (lf 774702705905336344) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705567) (lf 918836584605384762) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622460577) (lf 137998776467478) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309887) (lf 828753601236353050) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 108863999950918) (lf 13221601413)) (node (lf 125905692565667) (lf 810742499382820908) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335815) (lf 116555346821204) (lf 14564335815) (lf 14564335815)) (node (lf 7449960527) (lf 1130514568553513002) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140957193) (lf 98963160465415) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125925) (lf 6863008549512073887796) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071971074416656582) (lf 1035953265735155812) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1117028512710705334) (lf 134703462809670) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782210711) (lf 14362165259) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 7527109351664846848054) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764505) (lf 1130534357749841932) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195157) (lf 738667311682322444) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 8412535036313332006936) (lf 1302559) (lf 1302559)) (node (lf 12752191648) (lf 1008923976758198330) (lf 12752191648) (lf 12752191648)) (node (lf 15504023779) (lf 137999044902938) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 8781532972581023940640) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9739988966106397196292) (lf 918817891967762439) (lf 1071961172301643838) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 8486340038001930223660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 116556689129556) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449944145) (lf 134703730999344) (lf 7449944145) (lf 7449944145))) (node (node (lf 936836693155217544) (lf 1026920779659116598) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7449468967) (lf 837768493851426868) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 1130488177992351752) (lf 5704933395) (lf 5704933395)) (node (lf 2105581) (lf 138002668781648) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233353) (lf 1026943869403299936) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107974297) (lf 8412670160794827784246) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275530) (lf 1103490770289606676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244321) (lf 6272631656766815633428) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 8412634115505134338072) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1026922976736215098) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 1103500666699710496) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178841) (lf 1071946878650482724) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 7969849217236121141290) (lf 77978150488493595035746308)) (node (lf 1843361) (lf 83569997987864) (lf 1843361) (lf 1843361)) (node (lf 14295867589) (lf 117661435248716) (lf 14295867589) (lf 14295867589)) (node (lf 131407143297191) (lf 137999715909668) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11610988677) (lf 94567060422700) (lf 11610988677) (lf 11610988677)) (node (lf 32438747504683) (lf 117659287633964) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 136353804124266) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 16845832286) (lf 2056439) (lf 2056439))) (node (node (lf 10182836929063844724740) (lf 102263037575175) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550856883) (lf 117659824504884) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406084) (lf 134699302060040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 972878683709308936) (lf 3260675) (lf 3260675))) (node (node (lf 7969714099905612644488) (lf 136348502573176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276699) (lf 8486529194683838267446) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 137998776008726) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 720658410730946582) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 1071975465952673840) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1116976278928293912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 1117004865827848268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545429098570) (lf 1103500667102363686) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187975) (lf 954862086109429812) (lf 1187975) (lf 1187975)) (node (lf 102266259726498) (lf 9150593961442522431532) (lf 102266259726498) (lf 102266259726498)) (node (lf 5302214727) (lf 8456585306) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 138001863393348) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238247673875) (lf 116555346771979) (lf 30238247673875) (lf 30238247673875)) (node (lf 1098979476296204436) (lf 9150593965840568942644) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777753) (lf 1130507969470382092) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 7010429357724455305228) (lf 3195149) (lf 3195149))) (node (node (lf 10805797005) (lf 7527082313574408159256) (lf 10805797005) (lf 10805797005)) (node (lf 11732696719070832476190) (lf 918836585679126586) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1153045214430691488) (lf 1130494776270176282) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195205) (lf 101165405290522) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 111063023288394) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 819749696221659180) (lf 15369347237) (lf 15369347237)) (node (lf 14027366537) (lf 8486511196778003169364) (lf 14027366537) (lf 14027366537)) (node (lf 8523735119) (lf 134701583761450) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731785) (lf 98964502642695) (lf 2214731785) (lf 2214731785)) (node (lf 129753983303844) (lf 8412535051706494795828) (lf 129753983303844) (lf 129753983303844)) (node (lf 5436448785) (lf 125352782151780) (lf 5436448785) (lf 5436448785)) (node (lf 206716307161176) (lf 1103496271471706186) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7896026205551489900678) (lf 125351037190151) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642841239) (lf 8412553067204515938358) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384921) (lf 1130491477332590612) (lf 14564384921) (lf 14564384921)) (node (lf 3277079) (lf 855760899175481356) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 963872585039691800) (lf 6375612447) (lf 6375612447)) (node (lf 17181376672) (lf 117660227452986) (lf 17181376672) (lf 17181376672)) (node (lf 15504007331) (lf 1130494776672829472) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 972865487422292000) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122437) (lf 117657944915979) (lf 936859779476357194) (lf 1122437)) (node (lf 12282355879) (lf 7822338316140471222316) (lf 12282355879) (lf 12282355879)) (node (lf 113813212455107) (lf 126458199326810) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317522337872) (lf 134704670638128) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1812127763) (lf 100062672109579) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 963882482523537460) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1130493675550572552) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 138003205570648) (lf 1941725) (lf 1941725))) (node (node (lf 84122774184073) (lf 1117015861950873696) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 954863185017077814) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 1130517865612050452) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 747678908312502292) (lf 3227941) (lf 3227941))) (node (node (lf 53328528744465) (lf 963886878691065880) (lf 53328528744465) (lf 53328528744465)) (node (lf 8338874188302428700867) (lf 9150620990736868098106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 137999447556128) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391835) (lf 882806693175001126) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 101166210596902) (lf 286725)) (node (lf 10805829785) (lf 954846691000483864) (lf 10805829785) (lf 10805829785)) (node (lf 46734412128261) (lf 963886882180726860) (lf 46734412128261) (lf 46734412128261)) (node (lf 65428391780423) (lf 134701180649508) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 221195) (lf 1035911484024225803) (lf 8781623070961850581072) (lf 221195)) (node (lf 12416508069) (lf 8486421102795223040044) (lf 12416508069) (lf 12416508069)) (node (lf 13826089154) (lf 1035951073959657568) (lf 13826089154) (lf 13826089154)) (node (lf 974931) (lf 16845176880) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 918836583665713159) (lf 10403111059) (lf 10403111059)) (node (lf 3288702993) (lf 918833287144243252) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 137997836484616) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 138004682096734) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119307817394327) (lf 1117018060974129252) (lf 119307817394327) (lf 119307817394327)) (node (lf 16711622837) (lf 117659959017526) (lf 16711622837) (lf 16711622837)) (node (lf 1810637) (lf 137998642249748) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 972878684514615316) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3359083) (lf 1071950177185366058) (lf 1204359)) (node (lf 2885984291) (lf 9150593950447406153752) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 112158642487372) (lf 15369543813) (lf 15369543813)) (node (lf 1108012517094375590) (lf 1130496976098770982) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 139271) (lf 1035922479140667403) (lf 139271) (lf 139271)) (node (lf 90067113590792198824411146) (lf 1117010366875762732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 123152416637018) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056403) (lf 1130511271360757822) (lf 2056403) (lf 2056403))) (node (node (lf 14295408787) (lf 1035940071326973963) (lf 14295408787) (lf 14295408787)) (node (lf 6863008549520194945170) (lf 1117010367412633652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 1130484879725854732) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 8781532959386884407304) (lf 3482023) (lf 3482023))) (node (node (lf 50029859659795) (lf 7527046284777389129752) (lf 50029859659795) (lf 50029859659795)) (node (lf 1126002723126591642) (lf 9150620988537844842550) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457315920) (lf 1130512368188047382) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 101165136936982) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 104465953521726) (lf 4630683653)) (node (lf 55528357404677) (lf 963869287846936620) (lf 55528357404677) (lf 55528357404677)) (node (lf 15503843527) (lf 1026938377012543572) (lf 15503843527) (lf 15503843527)) (node (lf 15906676941) (lf 1130534359494672422) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 1008905281637974068) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 1026915281496997932) (lf 3020251173) (lf 3020251173)) (node (lf 7449862223) (lf 1026943868799320160) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 1103492972668338246) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856606773254) (lf 14362402906) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 1026919679543509044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1549304248956297300) (lf 1130514566540247052) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3162383) (lf 7969660049559096819724) (lf 3162383) (lf 3162383))) (node (node (lf 14832377997) (lf 8412526029114077249560) (lf 14832377997) (lf 14832377997)) (node (lf 12819292335) (lf 8265096210403906191418) (lf 12819292335) (lf 12819292335)) (node (lf 6913040483) (lf 1130507970409906202) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 101165807566880) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3506559) (lf 118759604682840) (lf 581639)) (node (lf 125906229436549) (lf 819749698637578284) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760544960648) (lf 1026937270387376212) (lf 118760544960648) (lf 118760544960648)) (node (lf 110621361574202983892762670) (lf 16845832240) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436219409) (lf 918834384642424839) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 7527109350565335220276) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 136347898544234) (lf 15101206733) (lf 15101206733)) (node (lf 1121531563521802424) (lf 138002266128458) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48929945346069) (lf 7114276875) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 134700106907668) (lf 16711950553) (lf 16711950553)) (node (lf 3162395) (lf 101164465848332) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 837753100688637976) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1116994970223067194) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1103489671583268896) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 855774093315014692) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548871) (lf 3440993) (lf 972870983906361386) (lf 548871)) (node (lf 123705863954585) (lf 1008923974476496920) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940565910645915652) (lf 8486457149184428113996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118798886) (lf 1103489671851704356) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887652990688889487364) (lf 83571944439832) (lf 1071975465952723032) (lf 9887652990688889487364)) (node (lf 101166211170440) (lf 963886880033243180) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336231399437) (lf 1035953272982913124) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 134703329247300) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1008908577555300359) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 954862083089530932) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 1103490769484300296) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2105569) (lf 828743704423596040) (lf 2105569) (lf 2105569))) (node (node (lf 101715631349909) (lf 1117019160485757030) (lf 101715631349909) (lf 101715631349909)) (node (lf 1531963) (lf 1116992771199811638) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 1103469879702585366) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244331) (lf 891794096388620308) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3506539) (lf 12348801072) (lf 1597587)) (node (lf 12013838499) (lf 9150611964845915668504) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 1008918475173527628) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 138001058676774) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385035) (lf 1116987274648551468) (lf 385035) (lf 385035)) (node (lf 102816082665643) (lf 1035922479141044268) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854107422429315212) (lf 125351439925338) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 1130517868430622782) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190661) (lf 116557292978260) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557072917) (lf 1035926877187555380) (lf 3557072917) (lf 3557072917)) (node (lf 135804116066455) (lf 1130493675819008012) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 5682263784414951669772) (lf 3178761) (lf 3178761))) (node (node (lf 10404368998033136959498) (lf 8264916047727113371672) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 1116992771602710582) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1103500666028621846) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211583) (lf 891795195900248086) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 107764488405060) (lf 13221568645)) (node (lf 11611185315) (lf 8486313016404165951532) (lf 11611185315) (lf 11611185315)) (node (lf 14027382981) (lf 117661972283476) (lf 14027382981) (lf 14027382981)) (node (lf 1957999) (lf 1130507971483648042) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 1035926877187244039) (lf 1695919) (lf 1695919)) (node (lf 3288702989) (lf 1116987273641803820) (lf 3288702989) (lf 3288702989)) (node (lf 13893198023) (lf 1117015860944126048) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 1103500669249847366) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171548823) (lf 126458199597158) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957911) (lf 1116991671688314932) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509781) (lf 134699570495500) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293455) (lf 828744804203675660) (lf 3293455) (lf 3293455))) (node (node (lf 120957017735308) (lf 810731504266543128) (lf 120957017735308) (lf 120957017735308)) (node (lf 17248542905) (lf 9150539925943575281722) (lf 17248542905) (lf 17248542905)) (node (lf 7181492323) (lf 1130517866014703642) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 7969876233336327274528) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 810731499300257803) (lf 130854232637544) (lf 1630343)) (node (lf 10847144907794593103878) (lf 837764094731173932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829040083011) (lf 9150621005030519259220) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040706222) (lf 138001863180336) (lf 16040706222) (lf 16040706222))) (node (node (lf 10805715081) (lf 117659959091254) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 8264979113515059462196) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1130484879457419272) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 134704133816400) (lf 2056429) (lf 2056429))) (node (node (lf 18143619751945) (lf 9060728922) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 918834387998048310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 1103486372243030036) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 1071933684510949388) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 963882480644489240) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 9150593969139103825978) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 1130514567882424352) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424597) (lf 101166076461092) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 101166479032362) (lf 286739)) (node (lf 15100813465) (lf 1117010365533585432) (lf 15100813465) (lf 15100813465)) (node (lf 117111747289283) (lf 1008923977966157900) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 1103496268921569316) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887797121270128132100) (lf 954857684640038919) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12349390984) (lf 954857686116761644) (lf 12349390984) (lf 12349390984)) (node (lf 1495237412451287052) (lf 126458199359590) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 138002669437008) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122323) (lf 102263641948218) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 954862084163272756) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 1130517864806744072) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 828750301493461000) (lf 3219847) (lf 3219847))) (node (node (lf 119309428072601) (lf 136347495776267) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576050203) (lf 1008906379203444790) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 1130494776001740822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178801) (lf 828747003898052630) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3408241) (lf 972891874627551280) (lf 872488965)) (node (lf 15235080355) (lf 1035911485635477528) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 1026932873683042380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076801099) (lf 1130514568285077542) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647199) (lf 837768495797583924) (lf 647199) (lf 647199)) (node (lf 95669055742114) (lf 8412724198492798189612) (lf 95669055742114) (lf 95669055742114)) (node (lf 5436465223) (lf 1117019159478976602) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 1130534361105285182) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283269) (lf 1035944471588290644) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319140) (lf 8412724202890844700724) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 134699570036748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 6272559594774731063308) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 9150359763266782461976) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 8265060181606887161914) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345375905) (lf 1130534358420930582) (lf 141302345375905) (lf 141302345375905)) (node (lf 3350935) (lf 765696606027989018) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 108864000032838) (lf 11074183301)) (node (lf 125906229436579) (lf 6863008545114027376684) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027382921) (lf 1117009263874228308) (lf 14027382921) (lf 14027382921)) (node (lf 7449960495) (lf 1103496269324222506) (lf 7449960495) (lf 7449960495))) (node (node (lf 2214731789) (lf 98963160465419) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 7527091336166825705524) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 9150621013826612281444) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 138001997692998) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 136353804247160) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 7822257256844736544822) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 1103464382010146836) (lf 15101272279) (lf 15101272279)) (node (lf 3227925) (lf 828753600296828940) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 9150404799263056248856) (lf 2214846491) (lf 2214846491)) (node (lf 17181425848) (lf 1026938375267713082) (lf 17181425848) (lf 17181425848)) (node (lf 15369789635) (lf 1130534358689366042) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 7969903254934091546656) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188959098322862084) (lf 954846689523597323) (lf 972885277960503364) (lf 1188959098322862084)) (node (lf 11745419427) (lf 837764095804915756) (lf 11745419427) (lf 11745419427)) (node (lf 99739700883462732043010058) (lf 1117009264277127252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449944113) (lf 138002265882672) (lf 7449944113) (lf 7449944113))) (node (node (lf 1204243) (lf 1035927978913873974) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 9150422829054728552500) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 1103469878763061256) (lf 6107586627) (lf 6107586627)) (node (lf 2105565) (lf 1103512764549021776) (lf 2105565) (lf 2105565))) (node (node (lf 10330573015638421454856) (lf 1035951068658057312) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1515703) (lf 8486457137089800208438) (lf 1515703) (lf 1515703)) (node (lf 1558297154224275482) (lf 1130512368053829652) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277089) (lf 738671705970737172) (lf 3277089) (lf 3277089))) (node (node (lf 855771900802187414) (lf 918817893981454360) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15235342531) (lf 9150611983537613340730) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 134700912590880) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227993) (lf 828755801064947750) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 8781505956480817807402) (lf 1106053)) (node (lf 10805780625) (lf 1116976278525394968) (lf 10805780625) (lf 10805780625)) (node (lf 15369609413) (lf 1117010369023246412) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 134701181108260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13758472325) (lf 94564040146955) (lf 13758472325) (lf 13758472325)) (node (lf 58827026571307) (lf 1008923975818674220) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 14362329194) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 16443179112) (lf 2023651) (lf 2023651))) (node (node (lf 10182981044251920580612) (lf 102263037575179) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388643) (lf 1008923976355545140) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406036) (lf 137997836943368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3285391) (lf 101164197330952) (lf 3285391) (lf 3285391))) (node (node (lf 7969822186296669536392) (lf 136347898544139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911211163) (lf 1026920777712959542) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 134702523662358) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 828753600967917590) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 130849266532400) (lf 1409392645)) (node (lf 1351717) (lf 6715425585324827770924) (lf 1351717) (lf 1351717)) (node (lf 13893165251) (lf 112158642618444) (lf 13893165251) (lf 13893165251)) (node (lf 1630363545429098538) (lf 137999850127398) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302673) (lf 117659824873524) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 1008900882987483180) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 136347898544218) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 134703328591940) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 1117009264881107028) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 1008905281033994292) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 1130511268005314572) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 7231790286609372577804) (lf 3244301) (lf 3244301))) (node (node (lf 14832378011) (lf 7822230218754297856024) (lf 14832378011) (lf 14832378011)) (node (lf 96114251522628260181950494) (lf 9150503897146556252218) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1153045214430625952) (lf 1130496975293464602) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3227973) (lf 101165405372442) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3383707) (lf 972891881070067792) (lf 1105927)) (node (lf 12148056197) (lf 8264961094718503436332) (lf 12148056197) (lf 12148056197)) (node (lf 14564237449) (lf 1008922871877861460) (lf 14564237449) (lf 14564237449)) (node (lf 8523735087) (lf 138000118644778) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473609) (lf 98965107228724) (lf 3288473609) (lf 3288473609)) (node (lf 129753983303820) (lf 8486322028001467220020) (lf 129753983303820) (lf 129753983303820)) (node (lf 6510223377) (lf 1117018060370149476) (lf 6510223377) (lf 6510223377)) (node (lf 206716307046488) (lf 1130517869235929162) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7896026205551422750854) (lf 126452897726554) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 8486340043499488362550) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043033) (lf 1103472078591655956) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293463) (lf 972854491231944716) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 837753099614896152) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1008908577555562554) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 1130496975696117792) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440973) (lf 87967910314016) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10268844169) (lf 1008889888475185176) (lf 972888576495386698) (lf 10268844169)) (node (lf 15503581351) (lf 963882481986666540) (lf 15503581351) (lf 15503581351)) (node (lf 113263389532354) (lf 14362165338) (lf 113263389532354) (lf 113263389532354)) (node (lf 202317522337840) (lf 138003205521456) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 10134659219) (lf 1116992772206690358) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 918833286070501428) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1103473177297993736) (lf 14295916691) (lf 14295916691)) (node (lf 1153058959936815324) (lf 134704670769240) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 101715094462613) (lf 1117015860944044043) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515701) (lf 1008923976489762870) (lf 1515701) (lf 1515701)) (node (lf 15101305037) (lf 1103500665894404116) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 765693303735009300) (lf 3162407) (lf 3162407))) (node (node (lf 1297054836638023696) (lf 954846689926742040) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1613893) (lf 1035930177333149754) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1130534359092019232) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440987) (lf 891813892429758502) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p39699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7c895913b05fe0b748cdc233057946662fd843ca27744ac7128e47044a019414f82bf0dde1bac89d80a9016a075474582dd05f60f2c8c5c33f2329452e86b8308a2773a2c8958e47053e0afc37786eb05ba0bec15e802d22f6375c043913b22f2038c8a5517985ce01948a1512ba25607548c5829f05a6398c0448e8b05ca3c1c89c81f51b6e018c0f78dff01c602ec3a3871322f1465e15f8308a2d345a43bf519183be05028bcc2bf22e71e5c184512ba29644ac8cb8d22a257464417f8e47018e3a2c8bc918b053e3a2c1698e6304520b9419f91732255465e1468ea4a32b0c2486b826ca327215c3bf519183f21bb437583cb231f0ddc1ee518d90b21da28c5c29f23131bbc37582df05c20bec8c3c22d0579461686e849f093a3b6c7628ef907c245f4783518390ae1f128bec4b700ce078c8bac0bb0e961c6c3e48434a2df02ec89ec7690ecf21643a4471f835e1da43b687170e3e1d243eb80bb001e11da14fd13d1d490a7607e806301121bac8b780bb053a0a7c60181ad17ca1d9c2c487130ee208028b7c0fd00c645f28a3c0e303fe02ec8a08770a26b1aa434e806b00da0dac89a513da2a2398c89e8069018e348c1e68dff228e3a2a89ec3cd1d164544731913d058238948b78dff051a348c8a3c06101c6451c172808922ea07d40f98f071b6e375c89c8169230303f48bfc0bb22fb1d2c38d875b028545d637583cb06a60d446db8e4702d245d28bdc1f3225945be89e91511cc6032c17f8e471d160b04712916f079a37fc8bc828d1a4545e68ba816102de05a46c58db722ef03fc0ab517581c6451c03281ff0eea1c6c399807aa2df4544731913d1d160b0471282c51aaa0bfc723822905c60cfc1a98db7051a348c8b98dff037a070c8b7517380ca09b43bf87130e5e037c8a3917302d20014039517380ca05a40a0826d22e31d744198784a2df375c07e81df00ca362c1468d2302ca00e406f916d828201cc8b5c75922d3215c397516790b21d528acc15d229b115c298513da2a2398c375915914de2ac4152889b229a022489e5159a29a454473180890dd645644588a7b15a20a9489ece8b227a452a8b1c85f107d456e0719142a2b33c1c044915b22b24534375913922c60f2c19f835f1c8e019411482ed04da1e0c38d874b0176034c0358e8b227e036406f8ef91aaa348c02580d109c6028a8b1d139019e0b8c17f91531c8e3a2c6eb8065228615c489f80d922c63baa8b2c49d0905458e2418ef9093a35528adcf071b6e018c8ac86eb2272456c04585711bae458c1e583771d49458e8a682e31d1644f48a18dff01b245860de8d54a2bf1d7c114826d22bb1c843c3515b8b12456437886ed0dd61a9c34e8eeb21ba454429d8e63153e29b41ca8dd7037200bc24384c9043a16fa8acc6f10dda1a9c34e80cd03ea07cc0f78f071bae16242b88eeb21ba120c29d8a9f039e12742df515790c220a642d8828a2ab1e1c05d87210e9d454e3759144a2a31bac8a7c2fb057145368a3914b9bfe0f34752514783aa1bac0eb81d9228d02c605a80b1229308a4136512ba25636da8a3cdb71bae451608381b8a2870c2405d87972283215c3a3513f81ce0c243cb87130e8e02ec25a84b7226d44f607183090f2e1c4c3a380bb22773c1c89cc4c3097e44de76d90dd1dd544d637580c5018e0f2a41dc6eb017e03041e547278e4e20ea899c6bd0e0a427684e86d8a263135c253512f84c24362896c6eb0371428635e90a0a2570d4c75251298d7a449e29e86dc8f571adc20e85830a391cae39587aaa24b08d411b86b0a1e3161c878512384d60d12890c5110e531fcc36e872910a5447e887872d8e5a217203fc07f043e068288ec6bd0e0d446e425879f90b61e7a88cc6b922311cb639688490db9446618a8338a22f1b34359870d06f61b9288ac6bd0db9444e1178032a2231fbc288510f8d8a1c1a3d3c85f0f4d44362d3910b8fda216c40651098426441e09681cc8aab1adc27d85550b0a04b428f51058d96156c38690f89087210c34847ef909e1fba881c10f021a1ac2880c0f307b943fe0bc87638e521d8a87ec7eb0ff7217c3fd50fb8ff6217c42450f98d661b8287bc6eb07460e9419182b6a1eb00b401785dea1e708ec17e82b6a1e3086404d81cea1df1a9434b90b6a1db0bec15a50eb85f20ada874c5830c8e10a425350e789e213e4205801d0f76215c38850e58e0619f442e885f1069438e2d3884d109e203a870c3a3074e08b486fc2fb056d14e61f98538a1bb133c86dc3f3090d436635c837f066d30c6618862d0c6630e2618cc350c6230c286bc77f10ae1e5a1d3c6eb074d1eb642b87aca1ab00240028001096e10d40a190d38f964346419875ca19f0c5c19b4231819200ca117c22f04621ac2374c70d0dd1433636486e68b5716242d5480590ae2012865c57f0961432632586fea18f1bac6014539899e11fa299c5390d4214ca2d8c5b70b621bfa862cd130ae2346a861c44f0a6543061f6849b217f132423f50bd84ce095c01950bb8d8242e62a286dca16f161c37f50b585fa0ae2859c233056942c62388640a15f1b6c2f590ad9096205e42d8816a15715fc37f50a988e215ea853c61d21294296082810f0399428e27284eb01a1428636d909f8e0a4276424909b90be217284cc6c10db9425e27e84ff0065425611982f90509) (ReplayFast.packedGroup 6 0x454c6df91a70dd60f2c19f82731cb61e0c0f191ef8e3647b63a580baa3d707d437582fb05720f2c1698353051d47a633c8e58a3c702ec3a3874b0e261c6c39787c9235746ac03b4cd5816607d48a9829f014a335476091e2a3cf211c3e451e585f639328f1c1f5014a02cc14f86eb0cee397c17d82b907960b4c8f0c35305213b0617591db08ba19dc8e38ed71d82390c26283e123bf37ac21b91dd8f0e20243e651db8112471c17591db1bd61e0c38d874b0cf23b346e78ef1098a078c05d51db8cf238ea8e3c06500ce38d266ac0b3053e029407380a705d61bac6ee8cd5238e396471d82fb23b309bc8e8c2230579471e041804b03ea01ac37786a90d4e1a9434e869508ba11842f8853102ba056419f8353005a03fc13982910672389c1698268a34337e41e68e9c9bbb038c05382eb19aa37ac6ee83cd1c5d37ae114826e99ab038c05680a70f0e1c843e6843b1bd60f3474840a581660a7c715806505ea46bc8d080a503ea454c8ec8dc31c9608a474191cb04de1e1c39087cd19aa10ec7394cd59c56472c352869d21ba39dc31186390ae232d214ec4890145029614e80a51a0e03748e340a581660a7c8d080a523b20a740698e67009638ac72586ef0d4a1a7434a828d0c463a1c70485f305ba17fc0518cd50cea39ea66ac4a3093a39bc73b85e70c723352052cd9d053a034c05291a1053e46bc0598e2b05ea032c06681f303de370c6f180fd01ca037473d8d0723aa0a3474385ff23a1475637683dca3a3012c03286ef0dd63824112826f0f021e1c38b87210e2a1f348e8803107be0af400e82dd0092028c2518e6ea3a3121c22b8e771ce647361f3843c853b0a7c8d780b31c560bd403286eb053a032c0ea81f31b86021c05d874b0e361e0c74385ff04de088c1149181857a392a14ed1a1016638ac14f91d523b2392c14e918123a10a7611482f500ca47348a98dc3235e0bd403287830e361d2c14e80baa3b31bac17d82b905a60f2c8ebc3770521475637580870112370c725912d05f6474e01682bca3a346bc17a80650dd602ec3a5871b0f06473c19f83cb05f6392c11491cca39f0194375826d2292088c72591c985f60af28c0d1d1230247160de8de2a3430a7c8d780b31c560bd403291891a7245440428e4b2392473c8e280bb234236740f38e82a3a3075c0ec8dc322a636728e7c22905ea01943a5871b0f06473613791cb8bfe3a1a8e4cd3901ae471e6f183cd1ccd471604281d503de02ec06b8de2a35f130426291a59cee437473951a1a2a6370c14ec1e31d0502ce14f86eb05fe0a748d080b303aa0f2c1bb835f1cce1bb41ee81d501520bc4044806d1a760b1418487970f321c4c38b878b0e7a34ac07991af01a206ec264808f000e00fc15486391af134ae33c86771de902ce14f91a1053a46248a882ff00da1bac05981ef079a0f2c1af8e671a76467425984bb098e03440798ef081671bb41ee82f1011246248a882ff0dd60a1c1a8828b079607d405991c5233a34ac6948d2f234a33aa8e2cde31c12341c8d28d9ca33b022416280d9001902ce05984c1098e13148ce91c3a1ba3b4a8d0c29d231245448d0829ea38303dc07e917b1b7d46fe6e590dd1b9946f60398005028146ee04783090e7a46e642c879890771324068429d853a0a1c376883b236f07bc1ee51b5908e1d6a8d9c75b2363211c3a551a9a1a2050241dc2ff233e0a74895806d053e1bb437583cb01a20f741af81bd10760afc8d4479d8e421e728d4d1a9235f46b46e881e71b1946b60ef81e31b6146a68d48e66a357002421b51a9a34e12cc00680df051219dc68f400d85d60c248a18797001a018c03387131b32369c3c590dd055218e46d451a7810e02246df4e0b81ce037c68b483b8456014c37786a90d4e1a9434a80a303860ce40888269046210642f8429d85fe44ac036829f0dde1bb437586a90d4e0b7414e883b07960d441af919f07ba03440de81c30222382c7268da11cce371417881df010e12cc35386a500c6450c07380df1d2e342402584c90996028c11884a307f946066e181df1b39382e7338e0b058239326edc7d308f11d6642b875890770bfc895829f03aa07d40f981ef23420224178883b1c12364c6dd8ddb1c3a038c263918102d2382c1458cfc90770a7c17f912b23420bc404481ef03ea075441d8de31b3a3a0c26391a5234e341a8c0c0632301469e1458e66a34b018c01d80dd02d2468e0399141817637ce8a0872e90770a7c17f912b053a468411382f1011207bc0f981f503aa033437782dd00da1a9434e82c11076468c1a88285061218843cb90dd0e261e2c15486391b52018c8ce483b814e038c073883b1be645946f751a38cf2368474b80631076459474951a19c96466e33b8e5e9c4320cc3b6483b85e20224260863915620aa43c687170e9202ec0718db90ae237e214ec02d22f600c401186ef05fe44ac16e829f0dda1bac13c827b10760f2c05180cd03aa07d40f78489090e0f74145919b053a36746c98d8d1b5236c416086390ae22ac214ec063233a18e414e8ad10cb22b2214ec4c1053a0b0433b8e20853b378c6e18d071d0605a406e829ca337466c6cc519f8dda03ac1ee519d85e2022473b8e151bde3b8c16080e3098e450a8cdcddf1c9636fc72d8e5501c60bac04380fd098e15c438f512b8dd6466a14fc6ef0dd6)) (q (ReplayFast.packedGroup 6 0x215c3c54d2b9a5647fc69a51df9caa4374729517985f61bac15c82bf22f1475605d91b3906245228cec8470f053a5e0b281409a77037c06c8cea9a570b341628e0499ab1dd4390c8470e651c6e03291f88e2f05a40ff43999c6e437471a429d80c602ec8d98146814b47841cc829f014a0bac0598065053a47544b180cf05f61c5c86e8487005e0f7c8bd871b1b4e3664262860b23bd1c6e8d390dd00ca0bac7268e911b8a08a4262860b03be09bc8ce87831a761c6c8b2874b1d2e039c05d4717853a1c5c749429d853a1c5c14f80a501661a9434e86231bfa43743908cd523d246248b28d2a99ab437439091e50cee33541508e5ea3cb1bac17d82bd00624792721c377079537f633b8ee6853b1c5c1cc80b30dd60a746fe8da9240236626fec29d0e2e0e6405280b3053e1bac352869d1bfa43743158e431c4e480617d82bd12c600c48ea91e5890e0ddc76bc0cd0795390e354869d1dae0dac8f28e429daf437403182eb06ee0f3472180cf05f6121c7298ddf005e0f7c262860b01c607648bd843d0f92469c8f74e43a1ba1bac353869d07960334243853b00620af4729860b192d37f63758e551c6e0bec15c82bd12c60afc0168def22f6038c0ec8dcd010e45e42638ee2853b1c5c6fe8e9301660e646fe91d512c6033c14f80a5090e00bc8bd8e2f0d3a1a9486e862b05d6390c6d3860b23620a741628d289c870a6c1758e911b8a131430581df233a46c414e8d3a9bfb022438b8399014a02cc14f83cd1c86480433b8dfd03b23b9c071920921ba131476b5207a1ba120c6a1849d1d99481607180df19f11c5e052829f0e2e4814071920ca40b0a7c90392050e2e4784260808b014a48240ec920d879a37f2905c22922e70aa4389c78b0e2645ca904c2c322f1481e902871723c2019414f84c101160294175920722a248249058ddf03b202ec3a5871b0f064834681828d1cbe38142ff822504dd483603281d901761d2c38d87830e8e1c4c397816900e6001c72f85ff04dd482e1e68716a413454407183cd1bbd481e14f80a523360afc90291e1053e13040458399014a02cc37582fb057a258c016917b240e45e40718dfd8cee37f2903c1d903be36e2902c29f07320294900c6771b691c5e1cc8da10e2e079c74e471781660e648ea896305f61a748f0829f0982022c05282eb0d4e393431c919d1a7606f46e280fd24023a742b8871701be342423092038a6a31fa38bc06501761d2438b8769035d480614f80a50cf23a5a8ffc2c11a5d47f65d68659174947e601c8072a3c30a7c05980a51c8719dc72149638dd61aa434e81ef079a0dac1e543998166258c1cc45939c6e182c76443998b2602cc1cc91e123f238da8fdc8590e7947e6059829f21ba38d42fe8e42a3c30a7c2c983990bfe478486e8ee6a3c30a7c390c60b0bfe3b5a304c33f2291180e6de8dcd0c1643746e5439983ea454c2c980b3053e0e646de85ff1ba90e6614f87210b2602cc1cc86391c7e15c432c8cbc87330a7c3908593014a0b0c1cc4573a13620521ccc5ff0c06182431c86ef0cb22b4465e90c705ba09742b98399047e33748b1c5eb0d22458c40a472183ea454c2c9829f0166389c6df860b1ca6437472a8e5b0ae219643288cbc8b2707d48a9829f014a0bac059872121ba164c4b18e271cb636fc72a84c719c7396c2b881e30116019467180bb01ce037c72c84571a05338e04580650e921d2c38b871b0ed21e0c1378017035d258e0fa86eb05f60ae415e83cb049e47822c9c1f50e42454c14f80a505d602cc2c989630c7246c46de8ce31c7d46c60448065045237ac15487811bb721643c64ce3853e02cc052872103ea164c4b186390d4a1a742b886231969258e04481f521ba454c6e68e371dc6078c263917901ce037c76f84571a25164e04490dd22a60bac15f82c1058a19e433b83070b26373471b8ee303c601946f584c722a920c68d887828b27130431c8ddb0b26019467189628b27130431c8ddb0112164c38d87831bd6390a333c21d07b9164e3a588310176199c0f1858f03ba164c653821d1b71376e0448d4d1c3a38fc778805300ca03b40518deb0912128c3c08ebd0e2e0f8c6ed51f180ca37aa671c5711b790a7616082bf0112471c175867919aa0c1c1508ce3196a47c432e80ed22ca0a7405d91f78352164c6e8429d8112471c3a4874b0e2e1c6c3e987831bd638d471b8e0107ce11e4029829ca3e302248e38e3b1d9a373c6f584c523e21e0a8fac653197147ae0eb80bb01223b063a388570e75377602a80a299ab1bac5ff865317f51c8614f80a50e4246248a8919b03ea454c390918901661a74352862b053e02941758ddd1d82335416291e99592476e3298acc99ab471c6988d4319d637ac26291aa8e4302cc34e86a50c5607d48a980a5053e33548f591a723d21c8470591da8e431c848b2c4c922c91c8617591f30e42037c67a8d13218a18e465a51f3898213147644721a38e1bac3908e351b963b246f586390f062fec65a91f18e3606a48f64721a3e237ac3c391ab0e42344c3e691cca3e31bac6de8e370c720f9c5fd8cb5086e06a4392c7cf01761c943a851ab8efe1e1c38987210e5e1f348d551e9816647ac8e3829f014a0bac7138e531a06131406f91e923e2033c8b28e5507ce10dc3e287cd0e261c84397878700ee001c13751f183ea) (q (ReplayFast.packedGroup 6 0x3740ea81fea4db01849365277872e0eea93ac7210f351cce3ba88470e6605a4939c0dd24e3018403d526f89ce170a936c03b00e549ae0b480dd05ce45b2934c5fb0ce5499e3398e8aa4cb1bc434e86ed0d4e0224042808b1bbe34d472a90dd22ca14ec2df8e590b462532931c2e91c9546f603891bca4c301848d1525f85de0b947354df380c237ca92ec61d0ce5496e01b80391a6207046b1525980c200f403a525785ee398a702d1fd1c9a0a1c7025199819a032c0628eab21ba121c754803107be46641424ea59c4a0a1c75251bd81ba48146f1516d80c21d7c404878704da005c003916c8ebf018439b875f237949562639138906320c4139525390661eca928c1eb03e6493e37683daa49b12fc2618da921ba369a925ce6b068236723b5d1b50ed51d9e00e80bb0ece1c52924c74f054e1e4e4048792a30f1bac70491871c95491e6eb83971cc549162438e76a47f0784043923e8f7f211c3df5243845a0b7a920c0ff0f091f3e3db87cea47f0eec0d687b510121dba760cec1017548f63a480baa4770e5c89ec0bb227a06b291cce4b072e39aa91bccd503fd48ce03080d5246548d60b28d6ca467023c03a92318e421cfa90ac0fd028148361cb82a6a417022415351fd8dd644828e8c06101ba07640ff8141231346d43ba4d5d8de244b408081d3011a454c6ae8d5902de36423a2c7e90f6e1d12895c79310121d0a890c23305f20af26f9cdf300e9390e224853a9c1713c42a191209b431af436d4ba590c21ff642d87fc909b213c42649998e9e02ea47dcdc722a6368a3f6cda122a637123ecc85b0fd9084690a87d9042223ec7358999019603345d2866f1d6d26668a988fb133239ac37581b9005a390c8958e0b1bca1bc434e86ed0d4e19bc26684d31d5e3ac42df853b0b463222895ce6b1c9e0b9406790c7060238c491391b0a18f382c7354e438dd60af417e8e0b9d6e2e9633b8eb4933323ec8a98da300c639ac37581eb037206f4016802f020234f46b8808501b200fc047873d0e76216442b87490f16266415e80cf05c60bf42438eb71d56130405d8b9f83ce3ac24cccd3d010a39ac72782e5055208a41138e311c1a0a1c74649179cd61bb437583db03d606e40de802d020234f46b8808501b200fc047873d10b21e6418482e305ca0af472748fba2a61a9434e86ed0dde1bac47d891707ae0f6c1c5837f03d606e40de802d043a0b7c17082bd050e097417e8623133244ac4cc83b1171a2eac5cb8b9f174a47f42c4862f2125266637590c717ca30045f68bf517f616243178f0491f71aa434e871386ee0da2108d2150fb2371c70589171b860ba437686ef07ae08446df91a713320b746de828d045233d415480df0e25084637687d91b8e0f5c1bf821105fa375c47d8e4322570ea45a84e0b84221f64354869d04fa36e61bb836691f7375c72190c684231f646e392150dda36e46de88fb07ae0f6c1bb82109b731bb4895899906ee0f5a4cccdc70dde245c16e82871b89245e375923114ed23ee3ec86ed07ae0ddc1c5838911f508460f682111b1a37441a08bad171a16245cb48fb80ca370c3ec8dc705d2485448b899911f62eb447e8b8d1b721dfc42b87970612034c0688e0b1bae390e3808dd09333245c6e187d91b8e0ba490a86ef0dd60ec41a08ad11332339c6c68157005a0af46df82dd236209746ea862f19b9245e6e187d91b8e0ba490a86ef0dd629dc48b8b6118020d046c68157005a0af46df82dd236209746ea862f17e936e603286eb229209b48e88dbe8fb348548f48dc3241a36f417380650fb2462405291f70dda1bac6dc9135233e0f740f783cb01a20cfc26884cd1b9a373c04580e724160c246df879b057a211c111878304d936e66de82e700ca47dc72183cd019a07546dc921d1ba2038c86e8dcd011612fc8a1520d8fb247dc377912b241a0a1c16e523195a20ec453152158756485491786eb06fe0eb457a522f8dda0f5a916c21d07b548ae155878f108e1e0c914cdeb244f17ec3345215857e1bac8a891f723d236fc6e28389079a47fc90a89e71b7236340b48cf4a4431bac91052258dd647dc911c1f30795488615d82b9005a032c896521f807a01da90cc62f215d48561468dc3058236ea8a9c1f122a5482601b80391a7a07046b851f7860602928f4c1f322a61aa434e86eb014a0c0c72183cb24120daa6aec16902ca35740de8d26a38f128c051485d90be217488e47558eaa216439851b79b7e18e46e650c5a18a33d2705c4b309a213348fb914301ce3bc476f85711b9d1f668f486ed0dd6029418187d9236e0f2a3ecd15123d248340528303226a1aa434e833f06d607d43ec84d30cdd1f668a991a7242e471c90a80d3015a03640739219243a13442668e0b1c76352c6e78ef11dbe3b348a4804b01460f9c2b88787091220243ec8476a43b1a9434e921b8c4e19ca90cd20f1cb1485e17282e71c4d48568e383090f36211c3c19215229238ba90ad1c71c4e394c13986011cbd484e0038076a42303cc907c4cd01a1483605283030dda1bac1ee81ef07964826140866aa383018c72d91c103ce051a900c3e700390e6626184bf073147fe37581f506a60f2a8fcc10122f547a605283031c864796066866ea353477c25f8e5a9c871bac721478580d607d41a981568ccb46a4032874d0f0a02ec3328274a3c3) (ReplayFast.packedGroup 6 0x4afe2b8929b257b1344337529b9d560c0c94d52b9a57213349448e4f25770c0c33752b980d6003437886ef2572134424192af090e393c1f6830323fe12c48cf80d0a573395475582fb253747fc74952078ae206a4043800d0dde1bac1cb9207253a47f417e82b9057a088c11692af1d924a6c26592b781a24ad607682e0a55f1bac17e82bd00624aae2688486a53701847648edf1c6e134c07084b905e619cc931c5fb22a9481e1cb85710352021c00680610866130c8f5918109ae03cc26692891caa4ab424180d5006e0344244809105c63b028c0c4c30ae2021c00686f10dde480c2688483090e00c41ef83ed09624604075925101a20bf472c520380c21bac72a8edf23fa0bf40709202a3d7130c2198571010e018490384d7099a4a2472a8ddf255a120c06e80370912498c8f55289899a1a9434e91fd05fa486a903c4c30ae2021c37886ef0dd6481c2688483090e00c41ef83ed096202348c09251255a4a0e17e82bca4a3021c8bec0e122f9460637582e305d24602903c0610dd637bc72a80dd23fa0bf4901c2bd1c6e08b417991bd9c2a1cce05d803b25050036928800d01be370c00680e101aa037c39980cd01961bac8de81ef2556481c94492a5256a480c7588ee31e0e0e5c9265203a56a4a2400680d501c203349559207237a07bc375920317ca2fa4957870125354abe94486eb24062f4c39991bd03da032c066800d01be038495592a51df24abc76d5203a56a032c0668733001a037c07092ab254a4a2406a9207237a07bc0f6869d0d4e0e5c75b8eab0c72480c8de81ef001a038495592b5072e3abc22a8ea8a56b032c0668733001a037c95592a5251246f40f791fd1c9e396c731870119061ccc00680e1255647f48de81ed1cb2394c957c69d0d4e115429a52a5a4ba39ca944c00d01aa038406692ab240e46f40f781ed01be1ccc8fe80cb0d3a1bac353929f253a0e5c94492a5255e3b8c38092b50a6a2f7295ad2ab019a003406a80e1240e4abc76f84551d914abe95591bd01960334399800d01be03540709289254a47f494e81ef253e0e5c0f692af0dd615c431c8ed3256a3bf40b6820d13cd4ad600680e108aa3bc2944d25d25123b32959c5711d0538163758e04a56335548b28ef8a52b3ac47578d3d0ae24a52957d2a71a5245946d652ad9cb634d472c857122ca3952955c6a7237a1a740f684330a7607bc00680df0e6647f437592ab24722f4a955c00d01be035495592899a723a0c8b29288a5570034066843301c203540388ef11a9615c476f8483093e11928ded1bd001911d623a9244a553018400480748ea31d4405d52a79b6215c46d452a59e0e15c489b5299a35e4a62951c06125094a8638083bca53f3aa475890dd0ae23aaa94ed1df0ae2396a94dc6391d554a6672782f11d6d4a2e2448482a4cf059403a525782ca050a8dbc211236e375a922c63908f546be1779256a3331d1c42b872f00c2487a89cc72f243e3af2752c4871ca93a1e39087e6801b1ccc92881d5019a032c030800d1b863a1c73581ef03ea02cc6f18d9d1d0619cc92e816901fa17ec73984c30286434c21d4e87801a03340658e87235e19bc7454e878e6647f40068e4b05de49446e18397234e075406680cb00c202ec3a488590ed21e347438e7321ba39dc92e8e8b0c720aac00b81ac88eb0bbc1cb8019003606cc23a82aa9d0f494439991fd234e003472582ef03aa018405d874b108e1f240668e871d4a10dc1ef83e724893a9606680cb0bf617f49334e058e022f72006c0cd019619bc0064de580c2478a6d1c7250875003694c92510e6647f48d381d500c202cc949800d1bca371c75b8e4f1d6207b47028da3017603f43a4919910b215c43b483950365003639991fd01664a4c3768ea51c0a00341ed4e0589824a2a006c733016647f49498ea524a2469c0ea806101761d1c42b8797001a1c0472d8e9d050e4a6c70e400da4a21ccc8fe91a701664a4c0ea806101761d3441987b303da0ef40068d99072e3632006d2510e6647f48d380b32526075403080bb0e9a20cc3d983bd0e8e215c3cb872f03da3a940068e4d1c0a0a1c01d830900e634ac0b281c31ac90036928873323fa469c0ea839704220a840064ea5a4a21ccc8fe91a703aa01847318f07227202ec3a388570f2e3a9494dc2c106114a2e263928aa333075494780bb0e96211c3e49199067e0a7294cc6ed03f21ccc06680cb0cde4a628e8c16923a14a6605983daa3e747cc76d84bd1dd54a5e3a380baa52b45947555293a4be0ba47275291845245528dfc4bf098646fa947c4bf09863aac86e8ea8a51b4a3417a82f71c614a3672382f31d6d4a2e26291c3a3863b8a399c73303da07d492752898ae239da943c7c9086d4a1605d92838e8e215c3978076a5030e4c5f4527f9c9e39543808571197149ee3058deaa49b18e45f247338e6649440ea80611b1a365c6d8808724f6493493f8db705ea4a042ff8db4a4ff1ccc9288d8d1b6203340658d97249a49ec04381d500c219cc2fd927f22aa0b9c6ce5155a2aa09ba940c26f0f0e20243a780bb24ff037c6ce527b81961bac1118229057a3662399c733075e04ec928820903ed1cce93d87330412379293ec0cd019619ba93dc0cb02761ccc4b180cd019649ec3378dfea4f7193c0525279801201da420c85b10821a42399c73302d2)))) (q (q (ReplayFast.packedGroup 6 0x43048cc8e50a3ab47f48dece59230b398c33c8e4a9d7b003437580d301be035407092ad057a00a406884c91cf5350e0d383af251a06a486e925503c6021c03086eb01761d1c42b873b1d7a3b9c15c82bd0062350c242513d806e024a6a1c489057e025603080bb0e8e215c39d8095014234c46a1860b1bc93b9e38081a70d3a06a486e86a50c561bac94e8e270c160e4c5ff4ebd810e1bac73182b9057a0afc018822d090a389424491850076024c6aa41a98ae206a477385711d7a39540d482e3034e3bac92a81e3010e01841cb87011cee037c05d874d227320cc3d983bc9d7b06a417181a70ae23bac92a81e3010e018417d8eab1cee1c0406f80bb0e9a20cc3d983bd035215c417d83931d5506a60d385711dd63af472a82f124aa078c0438061035244e405d41a9834e15c47758ebd1caa0bc400686eb0e96211c3c181a91d560f2c19f81ab016638da0d4c74d10661ecc0d44ebd834e15c4775925503c6021c75e913981be39da773d1f71d553af603086eb23fa0af471b822d05ea46f20d5c061229106a6775839703c60bc495041a7810e01840d481ab034e437426892af090e3b4c72d83ed1d7a00f47738ef122ca353406a92bd05c60c047418e3f058a08a415380770e421e3a773c08700c2038425b866f05c60c0c75881e12509069e0d581a9010e018477181a7099a3b9c171830106060bf47418e3f1d62396c06f822903c244f4769913908e648aa89cc06101761d1c42b844f227144f625e91550c023c12773c1a7099a06ac77181a9010e003403886eb1d063a4c72d8ee703c246b475891ff07960d7c14b4ee785ca037c33985fb00c21ec4769925d1c7e08a46f591550f0611cc423878f05551ec606f84bd1bc9069e0d58ee3010e018477880e1096a069c06782e306020c0c17e8e3f1d62396c11481e12279069e0d3866e886f12d403091cc8547018421b41a783563b8c77884d31da60f9c1518eb1034e396c3d89201235938768a4878b23551ec60d58ee307ce12d403087b11dc612d4070808700c21f24423874b01760b9474141a7801a1bac1e5833f1de20384043806123fa0af471f8223045a387401d80770e5e215c388801d034e4752151c1ab09a63b4c1f384b501c2021c03081e10546396c17780bb0e96211c3e487b1886e1e2e2fd866a8547018437591fd057a38fc11682f30e6638720d5c08703c60a8c1718301060606ac94f8e6b1c62460475a41ab8356135c15182fd06020b8c067857103c606a4043878b21ba459424383df1d72468403086690bf63b9c3d88e349dcf018426191ef1dcd468606f80d51a713b9e03092869d7315c40f1808700c24ab48ef80d5006e130c942478b85fa0c0417180611caa39dc71b80df04523b9c8c08ec9089e3ae401e80770e5e215c3c5919f85860a9a8c0c0df098618046f247b1845219a42fd826f22aa1e0c2c888470f620ef20d5c2a306060b8c067857103564a7c7558eaf090e0f7c92841ab85460c0417180cf0ae2078c04381ab2302437424383df244e078c043919f1cf63b3406f917ca33f078c043806101c212e492892911c6946060308edf1c6e038425c8229227b489c8aa42a3a57219bc151913d0ae2078c043800d0dd612cc2688eab25363b7c1e592a701c20cfc07e829d05ca39da89ec57103c619bc04384b309a23aac76f8e5501c247f471b91791ced0a8e1518ec1801a13348c080d100da01bc90e4e938dd60af40148ec085474af40d582ef1d2615c40f181a9010e01849538edf01fa038425c913c835715c40f1808703560a8c268802b090d3a4e006806b1d2613340689181875e1bb407983da9d831bbc37582b9057a034411692b49d2701ac0d482a305de4af42b881e3010e018476f80e1097202ec3a588470f921e0c74986730bf63b04764925d1bd638da760c4b91d4b018421d4e93810e15c476f80e103c6018425c80bb0e96211c3e4874910b21da42698ec9035a37be00c8434854715c40f1808703564abc8ef918123d506ae76f84b9240506a60d481ab054637bc74980c70606467c7584e939b6200343758e931d620f2c19f91d123413a4e3758397233e396c01482bc9bdf06a404380611d4a37bc26b8e9305c60c0c17e92951c9e4a3c73580d5006e0b14760808ea2fb130c6f24def9d4a021c37886ef1bde1344241848707be0fb4258808d1d260b8c181929522fa4a7a749d2bd1bdf3a942b882a30356003437592a71d560c0c1e5833f23a237bc1e68e929d4b15c43758397240e00a401580c701920af475242a3835606a403582a3233e3ac41819201a3fe3a728eacef1010e12d49008e5b05da4752900cef1096a021c8bc8e82a33f021c00686ef0dd60e5c72d91fd05fa0ae495782bd1c7e3b8c111822d05e6387401d919f1de2133495b519f80c2038425a9155017617ec3a4867310b2134c38a92011da50a8e035920705464a7c181919f25731334337519f80d6481c151929f060600348ff85710de21bbc94d84d10906121c06883ed233e12c2151c06b240e15c40d581a9010e0034030843309864ae495f84d7099a4b0494a8eab01aa00dc241848709120f7c048873f0e7a211c42c87190e92007415180baa5831334352869d0dd60c0c1e5867306be189a95fc57100d6481c37886ef25361344241848707be0fb4258808d257e0b8c18192512529) (q (ReplayFast.packedGroup 6 0x1d2442c87690e8e215c39780951c3a31fc8c3c3971d8906ae15181ab010e01849469187017607845ee86791cd5461e3a588470f92486a6f7c4330d3a1a943158e6b1c563a2c74187010c1632e2151c1ab257606ac8f58d55010e0184151925f23fd0e4e043806124be02ec3a588470f921d2442c87690536025491c8def03650a8e1c982a31d7a0b9c71842a38356021c03080bb230a4abc17e9269054546160438e27244e49421c9ce6b1c964abc90141ab83560e4c0598d55035647f41c980b32532021c03080bb0e8e1d2442b88590e5e1da48c283951d8b02540438061250d387637592391d162f943298be898ff19e473143938356033c00686eb072635548f791ac872713440d591fd019e10cc04a800d00c21a7437586a707260f2c19f835f0a76380470e8c7f054a2f4a70ec08700c202ec3a588470f921d6c9484e019caa36641f391c10ec21f3c21a439389a2033c0438061256213440d591fd253d06ae0d587c5072607845ee86791cd6018471591cf0c1646aa1c9c1ab014a06ac3e28393053638747008e3e9c3b0a6c3e280951c0238c49508e469c03021c03080bb0e9221643b4874710ae1cbc04a81a524a201dc305800517ba491c0d94d439cd64a8474547c5a51a350c89d43938dde033c37584d7035646f415c82bd045a0b840188433010e018405d874710ae1cbc1c984d5090a127c33c8ec4872738ac8c38e8b044a0e4a0d5c0cf001a018437581ab016a078c6aa8e3f1d060f2c19f87c51c3a396a3e2c0cf0dd60af415c8223057e46520d5c7c5053606ac399d21705da38aa0d5c7c5001a033c375873307960cfc268808700c202ec3a588470f0638040d58e369c03021c03080bb0e96211c3e483e708691f1637580cf0e6613440438061255a0af411692b5256e0b9c71b8e01007601dc39788570f8a1e2c21b52b7819e018473b918707ce00ec03b872f10ae1f1421a52b5819e1bac95682b9057e018405d874b108e1e0c8a191cf801a033c37583cb067e473c71552ad9c96389c173878b24a11cce26880cf010e018437592b5255a0af411692031c6239ac70682e70e65480e04380611d7a480a95ac4d1019e021c03092b1a4be02ec3c582a2a55b134494fc08700c2392c72782e92407480c05d4edba53a4a7c76d92ad25424932956ceaf09963aa2950c6eb072e1c045f44edba53a3be42658edaa53f39642658e52a53b13342698ecca5371334778524d8dd63b4c72d8f0721ba0e5c9268ee29d23134c748529587ce4912948c43500320f9c0a38da8a5171bac5e9522b8dd648aa943c1b3000a01da6aac1e103c63ac2151c74b108e1f243a488590ed210dc1518d551d5549e625b9278906320c405d528585da4522940cef1097e3b7a93dc8590fa5486e030921aa27b44f423b5279897212d48e15263810e0bcc928c06101761d1c42b872f00ee001c8aa522b8e024a0290ec3970361486e219843508760f7c1f384870b263baa903c019035d480e03087490e96216442387690f9210d46aac1e1012a021c00c83e703660e5c6aa52018d4a1a74171921aa3ff02ec3a3874b10ae211c39787c924f210d28f7c35f079544d689a80d0a3d70c0433751df860249728ecccd504094756030926297f707840438bfaa27b018493c51398b264a42782d19705750e4e03083929dcf0d048b64ebd85d20bcc7154eb985fa19ba75bc0610dd638d472982fd23b135562198e552512480a5fdc0fd077f0d0414e43938c1645520d3ce3f1e0e1a9434e86eb1da618ac3058bfa812b02540d38f071d0606a633b8f04812b069c0d4809507260efc6aa80d501c202cc94a4d55812a069c0d48393077e2f74178925503c6021c03080bb0e8e215c39d80b31cd619e47578d5525291ece16287b29d4b194475243bf83c6021c1cb83bf05de495403080bb1d6e1d34380913889d313a40684eb7a4aa0bbc03080bb0e8e215c39d8e8b1d6e19ec7854eb7a5623be46aac2c509921ece945913c872706a41df8095034e0e4c0d490dd0f66495404381e317ba0bc403080bb0e96211c3c1927b014a38c23d9c0a51d510e4e0d3869d03524374352862b012a078c04386eb072e0e4c3808bff0ca2300a1c9c39301aa038495843939c8e08a4177925500c202ec3a3874910ae2164397878d054e3a2c76282c507da355424f8484812b069c1c9809523fa02cc7274095834e0e4c5ee925503c6021c3d9809505c60bec94f8e311cd6182c728c0df1bc902563d981a707262f740d48ebd012a350e17582f51c55025637582bd0062121424482b9057e437492a81e3010e02525eec29f1d6d1ece1c981a9034e49540f1808700c2398c7138e4f05ea2f7475e91ef0f652f760d38e631c4e0bd494e81a9019e121c1ef92511d711ece3ad800d0dd60f2c19f91c11b3247fc72643938352069c92a81e3010e01846a180cf05c6121c1f6839323fa3944725803d01be4a121c9c1a91a86033c243803105c6031c3758ee705760e4c1dfc0df01c246848b28e7a8727069c34e81a921ba121c1f6802f090649540f18087034a003403086f10dd61a9c05d87470e9a215c419872f0f663b1438091d522ca0e4c1df833f17ba14ec2988157030e073a8eac6f10dde466605084b09d8b018490f8ec49dcf069c7738e629a8706a40d3925503c6021c0308ebd1a8647f48d780bb23aa) (ReplayFast.packedGroup 6 0xbcc7134d3da4ae35f265ac03924cd31fe8c1872e8f17025400686eb1b8e1e2c727490d812a00343758dcd1caa1e2e8e981b888eb07940f48db122a637421c9c78b035701840458725086d025600681ab01a6037406f80e1012a378c73d80a5060613341e69134812b06ac06f8095072611d46a18e828f6738c45ee86a50d3a18ac754860b196911d604a81ab01be0e4c7358e8b1c963a0c8fe87011c5611d48e58cb888eb06ac06f83931c9647f463f43938356038406f80d3012a003437686eb08ea13341c98e6b072e243406883011c5634f473987b316b20f5c925838902ba277c0ab852901fe39fc0b98d689a7b11d426681ab01be003406991a10dd6025407083931cd60e5c48680d1060238ac8b28e77015a02a404380610dda0f9c3d98b5907ae492c1c4815701ee10d40d98ce3a31a1f1a3d9c00d08ea13340d580e101be0e4c73583970dd60254069890d01a20c046714475835606c607080df1cf506ae0d580a5035606c425992ba835706c404a86eb08ea06ac92a87b3072e2f945f486631e0d1ece0d881ab24aa3ac20d5c1b1096606ac3d991df06024af47608ea9097a3aaa3d9c1b10f664a3c75847b39a7a1bac04a8475072e24343d9800d0dda38fc7698ce316b20d041eb8db1071205744ef81570a5203fc77e81731b0534f623a83970dd602545f481b10b1a2f7c376922c99c71aa434e8db88f6706ac3d984750362130c75881b1098612f404a839705361bbc3758ee322ca0b7c6a687d3858a29ba0d5c1b103561f4c76690dd25011f4e0d881ab09863bc23d9c1b10f66469425f8e828f6706c42618e8288eb06c423a92551e0e131426091c28e9f0df41b34475836211d48d484c31cb511d62598eb8872739ec72582fd1d2506c61c980a507260c0c0d5800d0dd60f2c0d8847505ca1d3c95c833f010e38ec1af8dad01fa077c14e474f836211d4172800d07261bac18183cb067e06ac043806122921e1c404874f0176078c94d866e88eb00341c986eb06060f2c19f81b1035601843d984cd257a11d43e9925d06be380472947d3836200340d5839306061ecc26684750ce617ec95e8e550d4a1a747138627242e338a3d9c00d0dd60f2c19f80611cb247f48a882bd1c760afc11182e723290e4e0d88095010e01846aa839323fa4a4c05d874910b21da43e98e1d1d8a1ecc69e8bdd1d5243747559207248934f66aa8e908f673b1470e81ab1aaa021c03081b1072647f494980bb0e9221643e9874710ae1cec04a8e671d5e2f7494a8eab22ca13243d98d3c9ccf3b146aa808700c206c41c991fd2526399a762ce1d03620e4c8fe919b1cc538760d58d55010e01840d8839323fa4a4c05d874910b21da41808e1d1d8a3abc266867323be17ec6f28ea89d8b0254748c0872439387618091fd1cb2133433991df0bf637947294c7f8d4a1a7431143939aaa3a446aa808700c20e4c70e925f01761d1c42b872f18fe3b14754844f243e3a9a762c08700c2399e05d874910b21da404a921c98ff06ac6aa80871c3a497c1c9929d18fe38ea70ec1ab1aaa0e4c94e8e1d1d72393a70ec1ab1aaa0e4c94e81b105d244ea1c9c3931c3a497c04a808700c202ec3a488590ed2399c90e8e309ccf1d2c4238783099a01849144e1da4be06ac04380611c763abc11481e122aa180477a439388660e4c26692892402393c0f09184872706c40d586eb1c76396475782f305fa0ae40f08ec4836306c41c980a488eb0bec7494393836206ac73d8087001a018437584cd06063a4c1e586731c960cfc2fd8393254a38ac1768e8303c620c21c9c00d0606133433986eb07961a9434e84330c4e0d4473341b1812a021c0308e6b03c206c474582f701761d2442c87690f1a1f4c1c991a51c3a47f423a8e4a9c3b39ac74580951d061c0465e86a50d3a19446f7c62319710e4e73581e1036202546f791fd072506c673581e1035639ec26681b123fa0c041c992a4836306ac73d84cd1cd6078404a808700c23af405d874910b21da475c923903610e4e1c98e4a835749e40d54599872e0d045ac41ab9c3a029470e85990356355470e8e91a51a021c03080bb0e8e215c3978077010e018405d874910b21da404a8005035d06ae8fe9299235a0784043806101761d2442c87690e8e215c39791fd1c3a06ac04a81a5249a48ac7484ec5857e021c75bc06122853a469238ec48b3338740d58e6b1ce63a2c86e8e771d060784043806105ee02ec3a68833100e1d2442c87d30e8e215c39780950e02166426d913c9c3b06ac00686eb1c3a0c0c1e58eb723d60d447484eb79d6e4aec00686eb06060f2c19f808700c2134c71a8ed305ce078c8bc80bb2366394a75bce7309a64aea70ec1ab012a021c0308e1d1d6e47f48f5929309a635547548e5301760e5c3a488590ed21e340d98017233d3ade6aa81ab1c3a3adc04391871c623ae41738c7f1c9d461e04380610356387417480bb0e9221643b4874710ae1cbc8c381ab1d6e44ee33782fd23093ade0438061019e134c6aa8e351d520bcc05d874b108e1e0c3c58e3500c237ac75b4e1d810e39ac73981e109a63ae48ef8e4b1c563af463fc2290547475433441ab812a1a9434e8433054606ac059913b0c5619e4715860b23ea32d20d5cd55054606ac8fe80951c3a31fc8d6c67917b931fe15181ab23fa4a6404380610176))) (q (ReplayFast.packedGroup 6 0x18437580bb22f21d2c7488dbf108e0c0c3c18609079506ae04a800d00c21bac0d58dc71cd623ec8a981b9072600b401780f702020a8c7558487019e12cc26884c90f160af494c8bdd1d6202240f3875d01750a8e04a81ab11f6371c375800d037204046b8816507264824108808b054638c48fe8e4f1d2618e45ee83bf173e49821dfc4b3097a477c75442a3812a06ac47d8b9f035639ac04a88fb1b8e1bac00681b9020235c40b283930e361cbc42b874705ce022c03080bb097e3ac20d5c09503560a8c8fe8e93073211d486e846d012a003437583bf226e46946e581b9005e121c26486791d990efe86e800d00c21a7437586a70b260efc0dc8393005e03dc0808487090a12cc264853b0c0619943ae80bb0112021472d8d35037a49923aec0610e96211c3ad86791a7a36b2332c0611cc636dc70e8d8a8c0702541088e831b3a35a47258e8b0e02381401c816501120a849198aa9014234e21dfc09500c20efa2c9c09500c2454c1dfcdc3234e375c06f84c501761d2c42387c9077e121c1ef8434877f02546eb8dc3099219e46e7439989a247aa151c09508ea3af40d590dd08da025400686eb054646946e58e3501be454c0dc81011aed0a8e0d58ebd0362437400686a90d3a1bac35382a322a606e41b7802f090e0efc2648dad1c763be4778853b06821c045c342a39d7a06c4236809500c2375c6e18dbd0c06131406f92512356004c13741b1a1ba0254006806109a24abc243802f07da44b46e48dc31b9636f46df803d01be01dc39788570efe37ac3008dd48357025410881ab036247f474891531bfe06ac0d891fd1d221bac00681b902020e4c8a991af00c20a8c6d48d791caa00e40b280891be602ec92a8ee2854706ac0d891fd1d221bac00681b902020e4c8a991af00c2022c151875d01750a8e04a821123fa0e64030874710ae1cbc1518639196a3592151c74710ae1cbc0308cb51b1506c604a8475035606c494682a30dd600340dc81010726454c75281ab251a06c415185930cca1d7625f84c11e0d1996910808b0dd600340dc810101ee0e4c8a9806101761d2c423875b0cca022c3af466580c236746b486651c55164e375800d0372040407b91530eba377a151c0951bae3a446e18dcd1b9636f404584c108ea037c04a821100c202ec3a3874b10ae211c39787970f060a8c6c683410ca220c2151c0df0dd60a8c0168f04854701bc04a8061054649b40398dbb006a00f4116803307d63722151c00d00de01840b08157067e484c13641b18356025410881b123fa3a448a983931bfe46bc74886eb001a06e408080f722a610cc8f9809504220184151808b01761d2c423875b0732164c31c92571b15164e03092571ac90e666f18db68547018472a8da91af202240b2917e8363025423a81ab251a0a8c8a983930dd600340dc80f7020210cc8f980610b2602ec3a588470eb638040d5928d0546454c2c986eb001a06e407b86a90d3a0dbc1c9843323e606c41cc92210ebf0afc75b45938d4e1a74219853b0d4a18ac0458eeb0b2625421ccce7724963674045829c83630a8c8a98393086647cc03081b11aaa35f40449138854710cc8f980951bae37346de84750c16022c04a8e511b8506ae0d591eb012a11d40d582a322a600341c986eb0372040433782fd1d7a01843af8e2724b6365c6b18e3f011205941cc91a28ebf06ac1519153001a0e4c37581b9020219bc17e8ebd1d8219a474b8229011201842fd91d51bd612fc3c38db11b0620241a081650ebd35de6d38e671aed3b066b28e671b310a8e75e80951b9a36f404a8eb91b7e08a40458dc301be11d46e891bf05453a9671b8e979b5235e4733c34102ca45b21c9c0dd01be47148d041b187ce12f40458ebd0dd600340dc810101ee454c03080bb0e8e1d243a5885710b2211c39787150eb61e0c0d883931c03365c92b8d6287271bac00681b9020203dc8a980610452007401c8d59068245220d8c6eb001a06e408091531aca36647338e268357025400680610dd6033c25984cd09a606c423a839322a606e40168101057a3a4c0d58ec91b4e35dc0458e0083571bac067800d072606e401682bd1d2604048a9809508ea133433585fb03553a4e92f92931c9506ae0d58e591dbe39ec04487b09ccf059438d4393812a11d426681b109a612cc0678dc31b9a373c6e582e90725377e0308db71cc6391c0f2834122be399a3aec6eb001a06e408080f722a6025410880610116130431c8e271aca36640b2834102821d74419874d0176037406a8ddf037a34d26bec09508ea1bac00681b9020203dc8a980611cc63c1c733808924aa1d74419874d0176037406a8d7c9d2302548db4e739b3247446ef4d558d3a1a94219862b1cb636e46aa4e6780c236dc6c586651c8d06ae07084b3019e01840d5890d1b5235e470ec0891c0300e40b291a29bff07946db8da91bc718e46cc466586823a5a1dfd1530d521a741b786eb019e00340dc802d057a040407b80e10966025423a83bf0cc935f68b08dfe8ccb025423a84330d3a1a9431591af00c23c1c72d8e3f1b62360c044860b04520d040b2866517510efe8d780e1012a08440308d7d1b72022405d874b108e1f247528db7077e391a6dcce630c16389a6bec4330d3a1a9431591af01c201846aa808923c535567318e271b321c041a08ba89a87) (q (ReplayFast.packedGroup 6 0x14da054c0a9016236f40068cf50d2a1a9434e86ed0dde1a9c1eb828d08ba36ec6e485f708c2375422b85e71b9614c43138601191d02c66e78dc30cf63752054c0a91d56431c75885711d1a003468586950d4a1bbc14681a708ba3a9c2fb80b11c1a39ac3778e4f05ba0b0455685e71d69069e7578e6b0cf63ad2058c457251102a60d580a91cee37f477540a98dda0f5c92781ab0152069c05886a50d3a188c0d485710e0232f43288cb8834f02c475e81e1010e003434a86a50d3a1bbc6918e471e0e065414680650ae20ddc31185f31e160a8c1a08db703da069a151cb8b0c5a2e220d3c00d1a4601a434e86eb0d4e055c0ae802d05760afc89f8ef908ae118429840b19d163a0c2b887011d1638ac352869d239637ba054c6ed07ae493c0d5800d0572164c05880a91a02389c71f874b0e660e4c95040b18412493a054c1ab249e0ae42c984c1060a1aa434e80b101d60a8c1b7839900d2199406884d70996069c05442a3a49e130405880eb03560c14375806b01a202a415183970c7219941c98be48153003468180a909961992058c065249e0ae40d58ebd03c2021c3998d3501b202c405d4593801a1bbc3758d231cc6491c783828d0ae20b7471283bf858229ba15cc00d1a0e38ac725875d0cc90a9e032826e83570a9c0d582fd23c90a9e37781ab05fa1bac15c82bd045a0b8492780eb005203440d8c4d30d4a1a740d841aba4fa3af40f08087035638dc72a806504520e5c92782a7072e38dc0328e771d7a07840438ee3077e21643a487af0b263b7c0068d1308c201a40f0869d0dda1a9c1eb9277032a0cfc1a091591b51164e07384b901750efe04387690386180c6bc42a79caa39dc37786eb05be351c16280d914de0a9c53d878d10b21d2405d85911dc506ae352869d0b261334927875b0eba1ccc3a681aa87270e5c0f08571072621643d7846100d23af40f0869d0dda1a9c1eb9277032a0cfc8ac83be8727021c3a341ab81e63af40f08087001a34041c990c51a3608a491781ab030a21643d7806b072e0784043800d0d2a1a943779277067e055c016802101ee06cc3b688330f220a9c15f82c1014633f4251837f0be209a2399c3971d7a078404386ef0dd60b7c3af8733058a0364537889314ee15c42398e3f017608a4924475f801a1bac86287d319d51d761cb80f3001a1bbc37586a71a0e3a0c2b8922f051a0b747048a6f059234e402580a30386117423087ab1ad239bc73f850d17891d6e266800d0d4a1a74681874d88ae189c334471b8e9a02ea2c9c5930e36493c3a5ce27072e1d6c71f471b8b26493c332c0651d7a0784332871b072e1d6c77884b50e951d6e332804b01de1bc434e86ef0d4e15c4917828d05ba028c253845f08a614c4945474b810e3a0c07380bb0e9221643a3c7690386180c6c1471b9c96396433d8e5e8ccb1bc437786eb05be12b433283970e661c6c73d8ef1058a15c453747338dde0b7c3758d391a9a15c45378d2b051a48ba38dc6eb091a29a45da82c52565199637782df0d521a743758e4b1a6a396c72c8571091a2a045da8c271a560ec4146836716c918262ab85c28b273af40f08087001a340468b8d031a0e019407384b5072e08a405d874910b21da43c682a7058a33ac2c981c319de180e07d81ac8b270e5c2c94399801a34046798d23218a346c1a083988b3315a42e145938dda1bc42df800d0dd6431468d8d1719f2168c5ef40a98152396a23ac4cb01a10efe2b892a7068238fa1ccc70117210e4e354869d06de00343758d0119e6342c8628598834f0e4c7588f07072e18e40d343938d3a1a9431585711db60e4c3d9863917b90e4e375839725422f8c72386011e150a8e00686eb1a16344c69183970c7243145f241b18c4e19aa0d5c7690ae2003490e8d0a81631d3441988071cb6395473184c11b7e393c38085710b3502a673186a50d3a394c3158db924fd025604a82ef05da38c204acd431c9d00360d591e9035611d40d5800d0dd602540589153037200bc24380cf015102c60d88095812a06ac05281ab001a454c375830301530f2c4b1833f0dd600340dc80f722a60a8c05491d103ce37e2054cd9103ba36c204ac2a3015202d40d58095001a01843758dbd1b8602c48a882fb057a0afc1e58223231502c604a8dcd054606ac00686eb1d2236fc18183cb067e02c43c3866f0cd6202426684d30bf61f346e784371b950a8e0d582a307260efc1cc80b2877f0a8c00686eb0b2606e40178487019e12cc26887c5077d164e15181b1835602546de8dc305ce06c405242a3872606ac15191fd0b2647a404a8dbf05ca370a2c9c1ab0546003437582ff07960d4403680610dda164c0dc91f901ee0f7410c80d10966180c05d808901162432301c1ab001a1bac17f83cb06a20cfc030874b108e1d6c30192350281180e0d5800d0dd60bfc1e58351012a1fb22c9c1ab054611d600686eb05fe0f2c1a880951b890a8e15183938726037c04a8dc2854706ac00686eb05460b8c1e5833f08ea454c0dc8963005a03dc15e87331ce511d604a8dbd05ce370a151c1ab014a0a8c25992bb03550a8e0d582a323ee0efe375800d037203dc0169153035601841e58963057a0cfc6ae8e73011202ec3a3874b10ae211c3b8875b03fe05046c842a3812a370c6e68dbd054612fc6e842a3812a373404581ab001a) (ReplayFast.packedGroup 6 0x373e42686dc9b9317243214dc78e1e1bfa6e2c4f10af5370e17d839f244536ee03287cd23ce45748f68013054d36e604584c10fa136de07580d08ee707fc3b9808e9b6b47ec3e34db187ce36b621e8da998fe01da6d3c063104a434c0a34d9d807a365e06f80768423266410883ba9b2716040e94d91807a10f463f80748b83192c25745bb8b821bdc2dd4d8d83b601ca6c5c37d02bd360e0f28341028135f606d80430922024a6bcc5df0d610fde2c286fe87eb0fdc1fa86b09aef1f3c21a4d7181120bbc91d4d69a2d20a9a1dfc341077e45c41364d6589e215d269ed16904d909c669e82709ac712e43e84d5d80d607d40684d59806e12446aac0751aa348c404841ab80d606aa6a6c0d5006e01d26a5c3c501a1350e2a884fb0f5534fe1f084348e9307d403587488ee747ec3b94d3da3ba10ea69dc03d00e534e624880909a6316941004d2f85b21bfa695c5a1040246240a14d29860619c2691c6f507b9347e01682689a37049412880329a2f143408f4d1387d609ba685c3cf0dfd342611782689a0f01dc8b487b29a0700ec03b4d01a2ba1cdc9384cfd899609ba67cc1f519eb03fc0ab4cf38b8e42ba677c41f0c8e43bc2f84ceb8eb21eba65ac72f24e12fee07691c697c71c849384857858a0b94044884f000e215a5efc0890582089c42b43f1a2d601d21f7c3f107de1ac242cc1e30fa10aa606f82e500760b0411382a910b21e3a5eec3d10dfd2e7e40385a697170b9c5b2c0d900820b34427496386da056248bc08f10b21cfa486c8590f3523ee0b0927086db1b4c1b3436586ca1a8c1b6485f84e6216e8ee843c90b31c8403b407b80c201ea04bc065012d1c7e045871e90af0b948b9484f810a46ea423c06522a920c60328830908b13dc87347b181161ec2421c2e7230120fe03391aa907b0224906483381c21382416c08b2529209e1798bfa904b12fc8e64823810a48ca410c6eb21c106c606781b090370764935481985da46c203bc06100ed01e6030807880eb018403a41ad810e06b2136c06504d9024e04280928553022415441af810e06ba0d9c087036510e60338438811f02140474479811611e221ac067086910f6033843c8877019c21d427180ca09c213ac06504e909ce0328272828f018c0a3414380c6050a0a2c06302890506031814088ef022c23b4091810a0242409c4db09250aae04482aa88f7022c23d46658d6619921c9c1850725204642788428f53213c3d44809909e20623eec85b0fb91e5642d87948e33211c38c47f7908e1fda3abc8470ead1f4642b92968e23215c38847b990ae1f423d2c7b90f491d963dc8764900f204c40848039026200a3f9c8130fe51f8e40987e28ff320f441647ed907a208a3f0c83d0fc11fa641e881a8e47217c39147db90be209a3e9c85f10411ede3db87e88f871edc3e147c9901220923e2c833100d1ef641987f88eef20cc3bb471590b21c523dac8590f791dee42c877a8d2321143484723907e1a4200ec72300391c7638e801c8e331c6400e47158e2a0072388c711003901ce06e806100e51ece03292848f5f03f403191908f1b1614884460383ae180a3c5c6b321991ba635986e88be71ad42f9433b8d720cea3c3c06d214d0a16036828487471bac1d1451f8d6e147a0abc06b02ad0576035815c82bf01ac0af415b80d6056a0acc06b02b117c635a85f08bf31ad42fc45f58d6a17d22fbc6b50bed149635b85248a431adc290451d8d6e1472291c6b70a450ce635c8338867b1ae419e43378d720cda371c6b30dc51b9e35986e68dcb1acc37243a58dd60e921d0c6eb07411e0e0bf92408eff1ae4867477d80da4252006c00d1a451db60068d1a8ed3003468b475f801a341a3aec00d19f11d6e0068cf28e9b003467a474b801a347a3a4c303241d1d1e0ba82008e8701ac0f6818502ad01ce91b80728e7b07b4035817b22ed180e04386028b6312942d8473380d607b40c181568dc3192c16e46658ab61b2c370459385d2038c1844473a3721e32226d18903fd0efe0f080650682485203dc0df00f509be037844c842320243da40bb8dee0f5a054c7b70fb5025e8a482a12295011691780a922a600340228d131d5639dc6d4828b051a3af40318e371c2a0d04112826d0f0e20243a1924f037a351c04ac08501b20b34020808e808b069410891530d521a74377808b01760a2c146836f034e493c0de82e10376488404a826f008a34ac48b808b03ca025c8a184bf08e638fc1a08a5c812f1a9434a86ef0be6039c06c8d311a963544697834108ba29842f38d3e808b025437782e1034e1aa434e836f011638ac6b48d391c12392c9258045059208941368a5d0f0e11c44048743012d09be0d38d971b3a36d46c98d291ab234ac11280d9007e023c39f88470efa1e0c126862d04dd02ee00686ed1a160f6c04581bb037a454c0068d0719e634ec6758cef05d2018c0f2803f077e023c39e88590e9202ec25f8d1a877f003415f82c52442340a1ccc02f08610a8e0068d08834f018c0328d968153003405481a719ea0a2c6e241a7815200340d380a90dda0a8c14583d685470a8c1cb80a923fa003415c8399050e34221ccc00d1a0e1bbc3758cfd05ba0efa1c9c06d03da0d540ab42b9801a4312151c0a923fa0034681828b1c9906ae0f680d0835300c421841a79a160a2c74640b18892))))) (q (q (q (ReplayFast.packedGroup 6 0x4f43b352478e5e49168c18434a48336d4048523b8d9a0dec8cd52398c921bfa91ac1190a2948ce037806908d136461f08d90a45f01bc03584fb0a6d48ae78e816b1e2145c613a9171028d48a60b48fcaa44f0e2c910c06d00d20a5a90fc659211548763838b9f973e219a90dc01f0052191c3258268a42b19242fc521380de01b4906c5d50c4d482639a87cb255210d2903c2e7108d20fe41f82a6a4070af4900c31d074547be17a82a69c8f391c09c47d58f7e1f5284ac2ff23dd1dbe1f6847e8e830e5c1628741035a001400b90948e831dbc71087930e8220f4003808e836715c40d9509585ca42528fbc1df01fa051a8fac3cd074147ce1fd86b0903305ec0ac43078c16022c31c8229108e0c1c40c50c98d7243228f5c7f9100147a61bb83d8a3cb212c40b85e8a3c71bac37f51dd8d7e1b628eac4fb0da61ac267ec46719fa11aa8e9c5630f551a363468330a39f17242f4511b8b0216fa1bac37522311a2631986890fd217ac342868d0db61e8688d83308d131e8442883310d121b6a8e6c1ef1e09472e2c491cb0d161a1c31e91570e050a7e14f83030cd5472e2c48eb5236d471e35e86d8a38b0e2c8cd51c3839e073402880a2a38317542f851bf8fc620728dec6d30a6146ee32991b98b92394c31e51b78b1215d28d9c5c9102a1f6c31e51b18ca2173c31e51af8c96028416f51ad882a109c019439980420e628d5c809107146a6364919aa34f096416d51a584b20cf26b4cd6900ed468680c8f67058a40c28cfc1130a211b962ad86e4a3371c34371519584420f728c8d09b0e093abe1d88eae8d231a448c5c7f30a1d46262c384aca30f020c2ae844908cd46162b0851ca3031b3c058517f8afa153c4934fe7876242827aec2c905823d727a8cf51058a3f9a8bcc5c90bd545de356833aa2e715048b6c4f10a2145962388642a2c71bf40e74db1897a36c2395c72b0db54586360834722bf1b74395c72b10a945662c48576a2ab08541ec46e58d961b928a8c81110c5157e365855f0dcd05068b58140a29708e411d86b0a2931ac411d83a6a0ef022417289989fb3022c25f87d087030bcc0f491ec825f0e04097833c9fa33f642cf85a51fa13f6683b85a31f9d3f5e7ec907f0b463f5a7ecc59f0b4a3f6289fc6c30e0944f60f780d0a2773d9c01f8f8a90bb2174424513989e215da89bd0ad0db544d62208032869701ac1a551298b9217b288fcddf0c7d444633f91098e4e2142876c84b0fb21442873cf4702da3cb21a5c06f0a6503ae07980eb1e890d0e1a186890695438636590f8a19f0b0490550cd806e123404850c78c1610ea862c57108ed42561629094a14f015c09c5095811e44ac9054f0b8c3a0a12783c1df01fa06b268bc0471a2d3c1617d80d09df3037c03a4ef58e6a01d2778c50d0a911d56286875500e93bae07c80fd1e5d1d563aa811e9dc712946ff4edf807201d276dc06322fd3b4e02d80329d9b1b44358447385ca0c24239920a9d9313142fe843c9d8b07c4083815e9d830e7c8764ebd8c7e3ade1d7829b07413ad6401886710021fe4329863d1d631a143814eaf8542194c80f466387820c741d045918b22198c3814eab8762447a754c5870142074a2b4c5690b793a9e24585a69d4b2be41d68a7a9d2f171c2f54e938c1e1f4c40a4e918b8e458a746c5a91d17201c4334e838e1a0f7273fc38b0dd1394612c8336932704ac1c08338932315f46e349798afa14724b0c6530e09254620f85f08a4325844bc85810a42264438589511cc525864b08993010e022c0448e3f10021fe47284e7b8a3a39de35585f092a314844c8855b12a139ce3fc8e4e9cdf20843bf4e6b8e1a1bfa731c21d0b79394e2f48e31901220aa6ffc0ed014537be40087e1092d26062c485a88a4337bc42589931b42148431989809bdf14844c088291bdd26363ec88170bd21a2c28749398fb2143a290c521109620a44c648a7862e0cea443c6d30a7514864c986bd224e221c4bc88a713261af436e853f1272254421184fb0a41221e4538dff1cc6399c49c8e311ca6150c4434e6788461492729c8a7042e394a731d1291325397e130833c9cb31c3c2dc4e538712389e04181a29bff37fc40087f9131b264c04580891ca1249e27d851e922b10a42fb48d38da605441b448a7914e258471389790226021c04585811cb2234c1d489150dd61c3c10e86ff0d6e1ad449c89811b8a13c471d87ff0a7a1fbc2e1851309ce101449348a79c4e25e44c688a7075a3964469498d8dfa1bd44c986bd01160224324898d1302194c7278633105620a442688371ca539664b08113026a04ac49c88870a8638ea72ac6b90dfd394e33e86d909ae14f42dc4e51931a393e32986409c9b08741ec4e4b901a169a713ce271272392c2a289510aaa221a725c96113261af4043808b0b1237442bc4e478b0a147271fc5890af138ee043808b1b8a38de2788e35a2221ffa718d1151325389e4c9853f0d7a389c715c84b0db9389e089808b01121f6441485110d16190c4c64e2584b20cea70ec1330a4538562ec85d70065383626b85a69c13022c04486408437086c10580d09c0b04b428f4e0184c20cda6ffc087011615f44b08dc5127137f60c981cc9bf30c5c1d04df3811602146ea4def9bc626326f5c37f0efd378e04580891b91377e426882a9bab136c24a4dd18ffe) (q (ReplayFast.packedGroup 6 0xf04366837b21d60d9a2b5c56b1cfd4f7e3e98848a433171c35f9218a7bb1b441b553db8baa4f6636893bca7af2b3c9eac3ad169d4f4e87592e4a7a343ac1bb92e4a79f2d4c3308b4aa79b1b3c9e5c4490a6146fe24b91bf0bd94ece35f93b2a7932a5c1d68b16a3e70fe48f953c78a7e32129e2c5cf0cc218f29e1c3ad152d43ce8798626a7830c741e083a2a77f1b4497253bd8502189a9ddc7f30a294ee61fd85dea76f0ebc3d38344a76b46b42f853b38c5e1b6a9d8c40523c94ebe3678620a75b097416e53ab8b06126c264851d09fa121a9d4c043109d4b8e9718532a74f425c28e851f07da4e960938032a747273c85d8ae4a743121c26484b0a1f743ec2bd4e1d8b0610ac70e539f86ee0d929cec2d3051d4e6e365855f21ba445c29885330a02140c2439399819a055a9cbc02d005e0af40678486a72b0854754539387522fb29b2c0cb019a4d929c8c70f271f0874273911aa71b00bc0128138a7170ea45e753898cc232b25f4c3a917d14e1e1868330a70b0284982537180564dc29c1c23f05c14a9e35992a6a7031aac310537f8a0200ca9bec73d0a754dee08c8e0aa6f3054496c5377a69a2cf2103c20701a14dd61408624a6e706d40e753718192121a9b7c3fb090d4db607981cea6d71b3c29853698d9614c298bc5cf0d864c5a9b3c7f3103908ee11d822d0be54d9615e8031090d4d065879341162d4d8e35f92d723614d8635e853f1ba246da9afc63126864c6698c8862a6bb140c01951dd8c6247729adc41f23814d6628783ff0be14d5e32c863122651a3e3478510a6ab18cc33f53118c664c429a9c3af0e094d4642586daa69f46dc278853f1c694d069a08b1aa5d31af4974882aa69b2ccc8cc8b52a697212c36f5349875e06941d14e379c6e46da9a3c829268b20dc33e53438d8619643815341a3322c4299fc65918d93f1e8158fc70b4640ba621c589188546de27891b6a67b140c358533b89e2371487e850ea673140c0a98886a66f333c2c48cbaa66b1ca428a53338a7e1452998c633215d4cbe08c89e69cd71acc7355317a62e1912996c65118e1217642e86dc8c8b173c3308644a657194c319909ca65308b42fb5327a38e2ca2992c41f0bed4c8e3299132a6431084258531f9c9e194c98ec7f910ca1c1298dc2650bed4c664268da09adf36046b787011b114c5e408882aa62b196489f531383d60342988c84b1b414c3e300909ca61b0de41b2530b84ba17e2718ce310bd54a6e29e853f25354c2635e90aea60f212c36c530584ba0b826efcddf1c9d4c0e22a8624a6030ea45ed527f88a60a4a6fbd27f0b3e16946fb52ff875e0f6a97ec6bd0d822b92957c53f164d4a768e3909915c949fe6fa85a31df54996403882ea41314fc2a089cc860f0b94183474185d21d02755c6c51d55346e12f8d1a9a5707746954d7183c235c2427c0d9109d3a4e3168e92a3cb18bc8f251d58d8649fa7aec0e124113d467ae8f50870301941c0474781ba1d1a6d3c1e71b4d0efe17983be90af036442b403f81f600fa049c0410125472e032929ca333194c8e541b383c606ca8c2c6b723a9431e0f38146a12b13148634d3981b634e26acc0db1ab120f6177883c9e1704ec932482d897a20b2412c0671049397e2be918488ef12d423b4dd78b0e466240cc1ed103137360fa90949b9718b474b4dbf86023c2a6dec37f1cbd18ae043808b1b9a43746e580891b7e47f46de92af1bae1a9434e862a86eb04ac1ba455f871a157a859c2f921654bee0298268a5f308641ed52f78c1620fa97ac6af074d18ae305862b0a414bce26d85a6a5e338fc4b3489587520eb444a52ef8dea0f6a976c8ad0c922612975c633238d4ba642686daa5cf087488d52e5863a0d9a971d1bd0e794b8627385b8a5bf154428e52dd8a3a1a8487c51c58d92471296dc6850c854b662ae8532a5af377c36e52d58d5a189a969c16f00723632968c31707454b3e1f08438a59b0b042c952cb89a24b2617e866c907f36b441f52c78c6618c45f9505da0ba41bc31c9018a58b10148944823806e208a961c22505e609b2960c6b107de4afe2ee8032a56f0ea45fb509d8d7a4274381447787c6122c23b52b5874e0f2a875c23321d54ace8a582bc8f0b041c3c24ef980723be2958c6250c420d8c367815e8cd708ac14246698cd2033c3354e938b8e3a5c32c8e92a55b479c21a51e58d7e171c8f286daa55324ac29f894aa3df182c8f752a78e161bfa952c6990d2614ea950c4f10a1d24e627889388e5b1cb438150778f0209b23c9d20b0f2641da3b9c0d70ee516be2d985af0dfd4a7e0f38142a53b02241148714a5370d2c4ab403f807e047a94cc48f01214a5e3558522a52b180417380e31b7610f400a801b240d4a4e037806d0d9e189a948c0c9018a01bc03580690056009c353869d090e44b429d82b9128d4a3e884867ca51b161c291528ba3b201d2944c6cf0a754a1e397807481270b34049528590a21b7a940c22504d949fe32c860ca4f301bc03586ab0d3e14ea93bc6af0d4614ea935d1091b41499e1148846a3e30bb48f8526190ba368292fc79d061149760ec8204a4b71f2c8f390d123da00440a152578baa17ca314c2f31dcd1896314869f0c49495601b91a2a49f005421e524d8d7a1c0a8ccc64b2331492e11292069b5b006c0038daca493171c2f4413d827e) (ReplayFast.packedGroup 6 0x864051547f87f6161429285230d5613bca3885f528ea2c7c9a686a10a7a51ce8ee947324262342a3ecb2b160242a459d547b817a51e62768464a8e7094ca39547783de0732a3ac84b0ffa2c9458e90a915f94d365a78b33161211c49a6547384c6425a9bbcb4f16662c242389376a8e3161432394710be217e435685d7104207049d054718c8e161473b8522a74f0de49d3546f8ca64272a36d467074551aea33803328d306dc86f546786460c940195399a1ba120c9cc853aa8cb285423889eea7434e84257546384c617d2a30c6bd281a512ea2d86dca85b1ad437583230bb21ac2a09c4fb0b0a4b7a9adc47123314b761d68abca51f158c96e43fb87f6108c2c283ad21722aa21fdc42307f52e7e5cf8702934f4a3c8e348398b9e198475e913e87f720e42c283fb075a2acc9ad8a9c87f720e4a2583fb0b0a16241d69413134e46642388a8b26b629fa4d3c647134e203440588292136194c38187090d0a0ebc31f85f1053650b2a09c3ad159e4fae2b18e7ea1d31a1c1d7863f0aee0a6c9f549a78b0a191c87484af09ae169c29e851d0a4a1aac35781c11042245241cd44b0b0a20e44d383ad153a42e627d92de934f1af42c483ad2826194c8cc924d08e2218ca2f884d2172269aa09c3ad0b122a2426d90e515921754a098a6328be26d42a290e32175517e2c2812d0aca1492a2ec6f500a64be40515413a782198c368942f036a06dc8759456a1cb1af432c863121c939ee096941291571b4414085d50c4520e61fd944b0b0a191c87484af09ae027c45586bd0b0a20e494485f10baa257ca2a48ab8c8e1af42c28589115639eca2dc84921365166329924c9157027c32383ad115651542f8544ba7e6512c9fd545787820c741b792e506f20562a2ac5850d5617642eb93a50a45512e211940d289616141d68abd26b62a7aa29c65308e242c49e9863d05360ebc34583a528a30694854544b88460fec2c283ad28962a0c23886531142228c35e838f28a2297c18685910c622ae42ea85f5047e098c12990970a3a148c29e81130f431e8436e5451a782198c0d2829b216220ac417884d10061b74854853d289f13bc28e544b8d7a161432390e909ae512c41cc839109a39eaa25d28923822ae29d3d3c1078206f41ea5369a22236829adc4fb0aa61472944c6590c6219f273dc6dd0a7a39ea735c64726b5387635a864727c50fee735846d21ba512c1d683fb26d22aa48cc8a9c87f70eb49b890dd0b0a39ac236944f15a60fec53386c11c3a120c24280cd006200bc01283f907da4e9c291853d025a1b740ab884b105246c455492891599513e1d6944b26e21614735944f1c3a12140188025274e154454e544f88da4662a26c647085217c2a25d0dd1cd60e3c1fd83ad14be2afca258abd26d22a7aa25caab1142437423685910c622ae421185d5238217d4323848309921344a24c46527db0a2431245918ca61b146d090a11096214442483b7077220a4393909b1c9e18f433f867d0b22174c073879287f7198c1fd848327da12121fdc4290c8e198c99480cf090e0fec2f8543f834a15ea9e9c6530c7a1a1438253d18782198c36993d0a73707e40e64e6b9cd650341d6846d27a64e6c56753d3875a2a5c558936115a1487e375803306464b028e9c66307824f4a735c6eb287e487c8e9864d27de161473551d3a87e51248e993eea89313eca23c3ad1549487e90f842928830fb4242521fa81a510424184c909a251141d68a89159e2b448e284db0b12487c5645445875a2ac29b4c4fb26d151062c194410a3a0eb42b18acea883191c73b543fa81a51049b89445090612140678031004a0adc33183ad15862a245588a630c66136c2c293a70d821b6c29e943e975b1af43608baca88b0eb4a21cd4315495106a068e1d09061214067803107f20fec1f682b70cc617c437e851d0a7a0eb45448ab114c6136c36086dd287f214c40385a70b122b4270ec647085250fc2f885830852148c32393710d5a17641fd90df090e04042648e1ca87f191c2148e76a87b044c344543b82ae14eaa1cc855213150be375942ea86f0eb454e54358b1231ea9b4c55326d150ce2c48c8aa86343ac1d04e538b924f143178e529c3b160c70e803307da12c40e08522a1bf0e9c86f83a2a85f0c748c25127909a449aa16c6ad07414ba697493c4a857176412985f2a8530ffc89454278d9e1ac2a12c5650a3d508e02b8522a84316243ff88631c7e4d269a4911ca83f19849e29157227d50761d68a9aa6534ca415b541b875a296a9c0d3810a6144de89b91cea83306941d3518ba39e20768c5881ca82f13c46405415875a2a7aa09c21503a550461868b66a81f046428853298bb24ca2a06c3ad1575502e55883ad166150265a89407875a2b429f7c3ad159d4f8e37590b68c8b13c42e786610d864f14322882b10c220449f787048c8b173c27887fd105221046e293e30c89501643394038cc21b0c3815401875a2aca9ffc3ad15894ff61868e2b908238aa9fdc3ad15554fe6202898c955b0eb455653bf85024efa9fbc2c71b914fd61d68ad2a7e70eb455f53f1875a2ad29f7c3af06160e829cdd39b15494fb60678031056d4e6e2ad939aa7c70a6c9f153eb834a0e929f4c53f17254f9e29e8468a7cb1a4c34b8620a7c7069418583a6a7c30a6c6e453bba7762072366c31d0cc6))) (q (ReplayFast.packedGroup 6 0x2a0c5498a5f061a2aac38684f108e2191455c86c90dc643e41c6853d135e046428887f10fd61fe484d87fb28a539ce3288ccc8ee720dc41a882921361c0c38486851d79174635e944a89e7194c362870282372eb454484db21c500960128257023613cc57f8b0f16562ccc29f8b3509b62c7453e8b2f0baa1b3c2248627275e43ac180866f0cc61dcc06683a725ea1abc19285d08ee7112436781b5036e1dcc36785d50892189c46186b50dd60e74358850104f608c48d6946294fb4a2488491dc913b21443f6860e89e7046c279802526ed202e2ea931689e7009408d825709e6202c44e853f14fa11c4a3884db16524d8c5a684490d9e39cc2ea8627275e1ffc87583010cde4af44268663099a4e8c2ae907a9ce714fc9b18b4d0d9e1124a4581a528aa4f0457286c125ea189c2ae826b21d64e8c1d383a510920c2c9db4a7d8a7e13c458585890ca651bc926863110c2219c58287d90ffa201c2ea851126b2522c2d481130dfa24e60d2939a913b095c57d84712681202e58b8b0716a23774278853f09b6169c872880d10162d243ec87fd2136175428892a126b2522c88e811307fe1bf40d283af0bea51740e844f384ae2c442788b3b160211c459f8b1f0ca613cc44e945514fa0ebc49c4a7d96760e9487b83a321d60bf418586a30c46191459c49398d7a2ceca0f87051672218c89392f4913b2cec0d281b5036e51f440088030ff2219c9e293d31c9e2ce41d7829b0d9e11243b9c3a10d5e14c42e8c53b0aba055a279cb3b2782198c0d2829b1ce651f2203c11922e50cb636793c28237009408d9401075a2af45458ad326b62b3a0d6c27b0c4d046e12b8025035a4fec1d68a9115620cb452e830d0d8214fc36e88492136212c41487d90fba1e7c44d889f15020e3c55a85d10d1613cc27a811b26660cc420386530c7e1c14177871d844e1c643c7920a82372a7434584ef156a227408c811b0a1626b410a855d0e3a4f34557471d8cc2500c31f87050b1e0a6c1d783a5074206dc19191ad1f9e3f443b984988ba31f6442085110a1e17142e7811302320ffc55789ad238208542fa86fd03a6194c9a9945c865b095c1d68a910a7e2ac4375831d0cc62ad414d90eb0d7a0cb4277868b1d9a2abc33092d70c7d0cb635e853f0dba0eb41e0884b10921f642888119065a26b439183790b9e4b943688aae8b17189c1448466835b009453e92d9075a14fc278838f25b6524449c847126c222c4533830d0d82373c36e884b0fb2210428785110ba2174c45987ff080e045c38e91590aea38842c581ac92730eb429f8bad15a2373c36e880f10963a9c49c5159875a13c48ac90a915a14b6e1d6853f09e24f0433181a5053645645688a8d08e242a43ff88011b9e1fe496d54978baa17d2753c53f0b123a9c9b0531788924eba96cc4f1281a0eb45418abf08e21af49bd89af292e297c18686451572175498b87ff0f522a7c22486cf0c4e09ac1a4813b25b14c5e85481a5153e157497a464589e2191414d9316a5eb515422486cf0c4e14c487592f4a92f4f0433181a505363714739ce731001525636893c38892189a53eca7d292a095c9e184712332507253ec257075a29f2a4ac25728fd524e3f087f0a92313c429f83ad14b22a34544830d0d824d842c48dcf0dba218c42587030c6e2102a47c1ad1c421c72871d0e30db95236a2a882121be17dc01186fd2901522e88f8dc5161611c45a85481839a52040e851598a7e4562a44c4f12151521e26d94858ca619f28acc6bd22b1520ea2a88210be53b3635a85d51d9951c62389360a2b3374488fc4f122b1254613185f8885b17642eb946a8567447c36d40258c8e0acc012947112a100962c38647004a027c21693a0a8ff0eb4549547b98c6151450554798ca64282a39c30d0d820d12a38c5d90bae49e4a3550c38e7a430aa2ac6ad0bb2437a159c41f056550b68428fdd0b464232282c02d0a0a50b29d3d467074133f61d68aa68567161c32382571cd651cc9d0809f05664e9c331856d0daa51c40348cfca74f191ca398587274251547358215274e1b54a38942d00d201ac1c4819b038217c435690dea8e7175c2f854718b0e191c9d09455013e50b4a354ba98d7a1b0435f8ba8a6534f041e081b502b20d92159d329018e0acca3554558d561abc28285f7289306dc41042578846095a6eecb510b122cc23c6c585025a1e346ee81d0a69b161429e8525025a51d4593528f8b9e194431f4e778c4e188413f866e84af095c2c28563251e147437a8e76a64f2ca41fdc5891639095e2c290b907f651c412b812d026604d49bb9475269a1ab4a3c85f10dea4c9c31886ad0d461abc591948328cd4c9e58f937728e64c9c1d78853100e0f6c0fc85ad09b62bf29a6d47104ae04cc093934d28f251ec1e183c128aa1ad437586b10bea1b54129803308860ff424192bd09925122a3dc133024e0e8c0dd947b28fd51e6034806f017a0324a3c54838886189c31083fd04fe4af2a3dc5d90bae1754a2a823104de01a4a3d534d8d564d342fa81a5104151d68fa8b1ea8e74ddc592932316514d3612b86ab0d4213bc1fd8135025a51c458f934d23ea51d4a3985f4a8ff4bbc2f851f58a8a270212bd4710b0a148c35784fd09fe520c0d2947f06760ce485e825704ce02f406380a3056e47d40e95483a1be07340e880232903) (q (ReplayFast.packedGroup 6 0x436220cc30305fe18921c6ce4b004a0e345628419062e527220cc0251c960e346348ac5198a337c658949d0b12336c4c99329145e2e8420c87eb22e6044c19d942710410e36725838d157a37aca37438d9bd6392c1c6915715a6294c56785c9264a0c745328ab309e22044a5053259c962b3c5698ab309e2162499281a5223e1ffc40088030fde1fe44338407107226dc565881114ca0f041bc86d1276d204618686c510214c969e083a314ca0ebc18686c522a2443a8abc38d1bd6455c18e830b1c964c941d68e4b169e2b8c2e486c5166613c440894a18ffe20ac43190e8a2af0e346f58e4b27aa392c99285c922ae0eb49e081a50cc60a6c599911f10021fe4a35c6530c7d455e7259325075a392c5718b330b12455ca13c1a5223e200c43384f2a2af16242e49157074d4c961d68b529bd70e349928deb062e20840d28e4b1952333c2e48abd12fa334c32990f91c6211b4238862d06fe094412f8c2d19960ce4a3585870382176c221841109520ff427186a11ced4c9618b8e4b071a264c994932515a629944db94a115654ca618b899328964ca2992c38d062e264c7259325284e32ec5d58a39294310643f594a48833162484d87fb0832443aa13ce4b071a4c9418b8993284e16246f58821034a447c3ff88030fde219ca5094a5a2e6528e0899482a94313cc4eb54279c960e34992831729060c5c6f586eb190225ac35c86531c6218b468d8cb70a02176ca135353880a4eec9625325862e339c65f90d910424c94a41833503760f52992c1b5047e0c5c4c98a3d264a31044ce83c309d24d4ca41c37f06714d4e0d285870382520c3f887eb0fd21fec89493531b89520e089812b22e628f25d2c589223e2e94887438d9c962a64a418e4b18c231dc18b944b1326315c1c68b7b2653198c1e0837121d64edc3699328871b162463985c9153252841c683af1bf2455e14d87738ca613cc8ab863e871b06942c48317221e21843fe8e3f08e2304c2c3865326820b1c161877306fe0e32a50c589062e31cc96883a7075e0a6c3299340a93f0eb4589549d875a2d123a2c74509c1526e0738472a93318cc71854918106119aa46c3ad16651ee63dc873aa15b13c4a46823f21594a163f492849ba3374489c548d8a7e0c5c19d811321da1b7a879c44921e61892a45c2c125b138c67188837102e20a48bc82c725b142b685686de8f270b943c95483875a2c62a3ecabd28df0eb459e5469875a2c429fec6c127f933f667e8b26a8bb1b64856d0ad22f151562a18a0ea66718cc36c884b102e1f648bc93330a214be697c80d0a6cf4d9c9625191875a2cda41ad1911069165e38d87c50b2d392e8828e4aa863112431253b7863a50c49724e4ba76e392ca29d415163d512e0169468a86f1ff42bb4e738ca639caa14c1a503994ede88293b68dcb1c34372541f96424f861d68aa0955b2ab459653c3958e0eb45a353b7a76e392ca0093e127853a367468706a80b3b140ad802d064a437aa00d4471649347e02b8d1ea7c316241c591c50cd2194c83653c58ae645e29e1caa9075a2ca23b9c5892332194c23687090ee61a0443084d7102e50a425453b79c964d629cdc21507b94d66a1b8b1ca63b4c741d683fa9c971c3418b83831c960ce40dd83dca6a70ffc23684a8a6834b648ab87089d633ac431f5333822608fc19d53258a823af2874c5890b92194c38490e90e0538c62e4867f05860b2c71892d8a63b162454e52f58b12283296dd31d25b3172431f51498dd6452486f52d782fe06140e651eb883a517a898c4450a6513a627184e8a1f337148f5863ca13f11c42494ebd88e21014950933b0fe206943fc93e1074d39be1fa826e9c970c5c1c18e6e9c0307340e78c0780a204e25cfcdff014603a4232450580621412366d09f0db919963239324871b070419c43878216056a133c46d2261095e280844107f9009601286d71c0100963668025199e1c343328c88804b1b3412b8e1d0e1a00944ca826684af1b341c38025062e32ec673858904ae31cc61e84db132628e42a090f91c950e1e1c683870e1a199459246cd871a301c3668b2b070e32a2366cc070d9a3874386802512d6099a366cc071c02095c1c68387161e2bfc59a865309b61c34366856b0cca2b644e183fb0d8a15045cf4c07980e38041c683871d4f1c343328b1e980f301c70e870d1c01301e6038e01804a0c5c8974c07871a095c3868665180e2ca48cc847115f9301e386831707061b8c19b83390dd21aec3648821022606ec29e81a507b20ebc6038ebd0ffe20043f787f922da3a9a603c5890e0e21843fe90f91c7e11c46034387862e0e1c70052bd84c217d28eed109238d456628086b0a17b1324241442d8ca64da220cd159223d099e18b8647290606dc133842d0be217cc20c90bc9b9f162435e853f1b9e1ffc431911f223a45660d283af25a1449e8b387c6a1f313c43ec87fd0a1e144488f83ff02260694a4642678262099c19d4dfd9bfa447a1c6c329004a1c341d6838d0cca2a92872d10d25410e361d690e506520094386838d0cca2a742389199155143de3ff87ef2541439619480250e1a387433283ad14fd41eea408fd180aa07427e7c2870c4d3af66109489189d3a9e60a8c5918e211c48d84dfd90065012322c4270be9065e0cb8dfc871b4fcc012870d1c3a1b3412b940d075a) (ReplayFast.packedGroup 6 0xc4609e811d281a17241c6813d023a4fcc35e831128fe4fec27883ad27a2297c186875390824c42188d07d153d06b62ee81ac827b04743a9813d28122cea09ec7530b0a1adc188813d023a512c3758a25118e2cac653853d163e13ec493851d02660ffc3c68b391a86394c2388b00994f1d4c08e8a250d6e04f418886bd28962c7c27d855527a21b7442588491052426c41c90f316712896a048753827a0c4435e811d0ea62cec62f8993144a528465347538ea6047409e8a4b20fa0c423a9c13d062204743a9899320fa2a4c2a189ae8ea704f43a9831094ff11242ed8626943b0ffca274311823a3344188811d143a29fc59f4aa5a3ca2ce253fc5850b9214f408e81350676249c28f8525047e208427783ff034a17b440a87fb18f242a420e8c2e943b0c4409e811d18c62cfc2a1899314510c4608e831119a127fea048b1e9387105c29143118b9204f408e8b3f21b208fc31989fe827b04747258b3d023a392c1c68135067616144be944b22ad047650e813d0622151429f811d075a2a944da8555152d047650e89c3023a1624458c633263251623c6c6cf25810c4e2c4854519fa26aca2f812d23d60ffc3c6841314fe12140d2847122520cbc7c9411d943a0c442a2813d023a0eb4554855513710c4609e89c3143a0c441898589288e0eb44588555152e13c49a492ea91630eb445488ad0b121af44da86dd1092214c42693492136201ca1084f7223a1c0c2d385a909760bdc07281fb0ea24f4405484790912046a189c311280e04f2188c9c3143a4a1409e89c3143a0c4408e83130aaa0eb44dc93d1116622c42e48a67294a42ec27b84f91096212440b88290f4e1e3c2388d4315191e3e2e4838f0c7a372414d82f107420ebca39822924161e3c8ce871923e209243178e96862704f41d68aa8827b2874188813d0a8a14fc1898b251396155458b431386262874188813d0a8a14fc6e8907d8ca652627ebc53d266247d49a68585042a04b48f58413084a074c57e84851bfe11c47eb907c8627287409e8545062204745948555139d04f64e18a1d062204f459293590b120c4c4e585550c662c5c8e3943189e24d22189c5890d7a235446b940b1092214c42693492136201ca1084f7223a1c0c2d485a7096a0bdc0fe81fb0ea202a4189540ba1764f445705349909621243fe909b269215da9acc31116a204f609e89c3143a4a141888a54827b270c50e831126b204f494293a38aaa2ca209ec9c3143a4a14188813d26b2270c50e831128162b949d186c110962144414872709f6161435b85c90c66526432889ff226e2d3416382cb07fe1b3c6e486830a464524236847109ae07042548b0aa8170c4459453599386287408e92858b124caa6e8ca47148a15544d04aaf90ba0ebc1d181a51ba1217635e885c93870c44a05935927a2270a4ffd2850bd5270e4e1935913fe1adc27d8555143a512c9f883ad14ba26b485d884b109220a484d883921e62aba4e1d35927a20c449ac8b3113fe1adc27d8b350aaa270c50e944b15b242ec42588491052426c41c8b2f21e71b3c8a481b502ae154429a49ffa6b22874188811d21e650c429e85450a7e27fc5488215048a0e24041943d034550c6188940b143a047435e831126b243cc1d6889b113e1b7442888490e4e426c329863328b24da4382867d0b1a163ca13c2e927eb039c8a150f3961e14fc59885c927ea0e8414d90eb21e6471c42588491052426c31f88390c9e50c459750f38c5e2cbc36790f2a7eb0ebc3199322a79f0ddc8e9535986224d62998d2af161933f629f8a8e943b0c44725838d143a33f49e886b709f64cc42c493cf284e06941d68589159e29942e486c527ea0a6c1d083af0e0e21843fe8e3f08e2350c545542787460e9c8a483af05361aec367870710c20eb44148acf1596198496c53cf8d6e13ec9988589169e2b8c36293cf034a509c14d83a1075e1c1c43087fd1c7e11c46a18b08a84f2d3c2e48ae327eb16243b953cf969e0e8c1d39149075e0a6c36793cf268133f6725831119f94cc69fa8b52943b392c1888781a91a2aca188d409071a047418886bd0a7e373c99489930f0228745c690bb10961f6486c837f047e0ce408985110d164cc2a04c13529054c962a28a0ca25344a423888150ff615e28c5c551124d455e12f8251215a425c2098522a15b094412f80328f0314fc3a9c6bd2649100e36882810bb6110c3134311823a0e344c993290622315449d893d140e2de42c485452176212c4248853109a1ff484d88072842447492685a90b4e0ebc1db83b909760394968923d034a49ec2bb84f70627136c23c4311871a047431983130a8a0c42189d329132627fc4e8858921b208fc8bc8815213613ca188c6bd22ad04761c69427215a047418893d115510c4608e83ad027b4f44594411da81214fc2e494a70c660eb459a88dd11c22b9494e84f10d82212c428884910a6462c391945d0fb220a439387a70ec6100c204831106260b2c16385110e2a1c4496c87310f021d4c32a86570ca21a0c26f8077054e047409e923d02ee076c1a154a7956a13c4a52ca5527fa299a856d427071a4ca44c990ad197a2eb451d94a1a946382a856d3290a7e172431990ad28df2e443608deb215d509e1c69427283a2c6aa13cc7513264ca45058b7d0a8a4ede36093258c66455ea2e8deb847e)))) (q (q (ReplayFast.packedGroup 6 0x1c3c10e85810ade41f42e58b868c7718cc97f93228adf2084360863b0d824ca42e486330db25174a3786091096194c2b74821a6520094387882114b618cc84c88510e4e2a6c329867d1113135c9734821a6524edc83e8b7c8fcb3adc96c4753a15a0cda385ca5d14ce1af431dc4f1266518263299111238d15662ac869b004a160437585990c9a371a2e5c55724dd156601285810dd6172c30485590c761c3c567864d1caa4f5231dc0250b9618242ac863b0e1e1604375864d1caa1e0475e8a8b075a2c2231dc5cb0c12156401285810dd631cc6098c5708e21734387855709ca19342418ee10dfd1566012870b0ab24382304c5cb0c12009231bc8172689182627385cd8e1e08742c086088b9716642e585cd193a307c75e8c808b9b166462685cb804a1604375864d254d16669c880248b231b145c2456f9052522a27bd27b0fc910262738598871b13c4547424189e2313209eccb70c5a1944718411b8b0a147a012c117004a046c55b8241022e009408d8ab72322502408b802502362adc09e8241862e464209ec1170236009455b9191022e046c0128c5b1946392c6628cc70d7a264ca508a208237009408b811b158604f41208317281109060128e4b022e046c66d8cdd18ce2b0c6578dcf027b0eb45a1411b827a1a8c35784f70482161408d853d124e147491781330826519a08dc025027a0c5c08d81170b210906012813d062e0c2c08d811727861024556838d0b1213c412044f7822e009409e8317283d090635e86dd26c2212c42488291082426c31d86371d6104f61208025027a046c08b856f0aaa13dc0128117023609042c8caad278616242e8456f8482009408b941e8483502409ec56f27a2046c08b8025027a4f0c2048aad0b121af4557838c827b046c08b8025048216442e58c510a7e04f22e5c9931b9e1624501945b217504f6a258993004a15bc08b8c51023604f442587d9048216444148849213620e465686cf0b9606d40ab85cd09de390a2e6c993004a045c628811b027a212c3ec94a30a21172e35c882122920cec277919e8b23046c3608025022e264c6358cb3294228c22b7d44b022e00942b793290cc643ac9e19435278206d4a2b86d1034a2ab49f08b131bfa2d022b7c117004a507c012811702360c447258993048215b4a028c95286a3ec42b7910f10c6213409e90bb1b9e280a2b7c3af068237e4875900c89ef15144d883ad138d102629f838da93e2a52191c54514210c469e38c4684832dd45c48dcf174504f65c490bb143504762c2918a8237009408b8e4b158a527418b94090719045e08e8317022e046ca068b3a8237045c08e832506461abc09e8585048214f428f851d0266046c1d688a309ed090608d8241022e047418e838f075a228452f8aab157e091e2e493fd0c664cac2b785908237046c120ce4b022e047418b947c827b04f41c68117023a0c7418585c9075a2a4c52f8aab157e1b042788752827b0e3408dc117023a0c5c525907d167d045e08e832506461abc725813d022e161408d853d0a3e1474096813304821514209888928cd09064ca84f68237047409e81170482091c18e83ad15622b442c494430235091e120813d1c964fba120c117027a047418b8e4b169e377412085551396502c42988070b4e350c26d8b0684830c5c5924117827a047418b838d022e14fc9e44117823a0c741c6813d175a0e3c12383ad15622b4445688a9152e298c278858927fa1b742e585cd109621243ec87fd21364a84288911f223a102408b8240848f047418e838d027a2eb418b830b071e235c46a8b51162e2cc46ee84f10c664a7442588490fb21ff4420898d2136144488f85cb0b9a102488e80fb04830784a47413d823a0c7419283230d461abc09e831104822ca42c288a5075a091c2c28a670d8218cc89b83ff25bd2ca6120813d023a0c74594853f075a2a6c5488a5b0b1218cc98c84f29653090409e85c9023a0c7418b83ad0f1e091e1238a5d0b122caa422ca5d14b64dec4d142478d7a1b7442588291bc6212484d88510e4e1ff43198653265643a499193690cfa16342c7889b076e4fd2120c311023a0c9419186a30d5e329c594811d062e04f4729813d023a0c7418b830b1fae1724319907d253a238459a88dd15ca212c42986c11082201ca2e91370b4e090412384db10893f5e2e4863320fa4a7459a8ae510961b04414884128ba15bc9fb4ca7827a047418b8ca70a7e29147c9d07d1635329e09e811d063a0c5c1858ca71ca729249428a54994f41f46534dd181f648fa653c5c9166a2b9458d84f10d822104425863325392cae9958a6696531614452c53d245e147c28e813309ef104c0194311827a13dc1d68a9d06224a14554478fa94e2a6a27bc11d062e4c9c09e8e4b163a3f5c9958b28862713c4715431186262aa209ec311027a0e3472583ad15662b4c6a1935b15150c4608e83171c9604f41c68d4326ed04f67258aa71c96047418b83ad164d047608e813d281a329c9e88311194e13ec59585c9023a161409e944b075a22844528aab14be2afc360830d1ba2368489b884b10920ffc40b882910821e9c28e84f709f214f43c7856f28c1374645184fb0b0a1adc375862f15721b3c2a886b1124e14742ed8133243d329e08e8a9f075a04f2595c13d023a392c96e4a258d9e1ac43c6c5db257d) (q (ReplayFast.packedGroup 6 0x203438387012499228e02f87a100da031c91388bf12ae228c47788f3118e22dc80348f390ba15144a548c7914623bc4a18545071221ea451c06d00d6228c46383af06de0c7447948c790ba15141bc887a914701bc036806b20aa401c1b2938f075e49843138601129d21a611f8292818b3e949148f1e80bf03144ac893712ca031448588c70f42228c36b86bb00be21a443d86dd10ba1cb4429864f05ee201c2d485a703f607f425d871b24a625bc19f83a9077525be037806d0c4a1b5249bc965018a242c451893711de0e24036806b1f4a401c1a0896e926f24dc1d7896f90ba25624b2c0c511461e84350853d2552151443d895f8b0a38124a5c12d10f5250e036806b201a0d047d8493780da01ac9864891875a2242499d23724e124be2c2812d2849242e06280c691e70ea448548df87124882463c0c5117d0b2e16591429187182c98748b780d60d047d248a3818a18169138956818f1e844ac8589128d03160628551069503161a586cf0da61b2c35d80c5131e236447f830d0f42267449f806f00da009c00f855d111604e44b581190b12101c2788f7d1f1e18143f540c58a7a1b3c36986bb0d461e8445188bd11be234436e80c511861624a1840c58dba21243d388df116a031c062806f079622dc18783b10d9a0d142ff860b20e1228e35d86cf114624dc2ae888526f6257a451c6bb0a7a1e8436e88492136228c4a193430b1224ba451c6bb0f420ea41d6855d1146223c9bd896e914718c435d853d0dba212484d88510e4e1fb4425882900be4d5c9a181e90b124d244b247a18f4223cc036806910ff0ddc14b47a180de01b403492210f42119c14983ff06fe231c949897726c225f41d691e5114609744ba47a1a4424d844be929312ee1afc4a5806d00d214f42ae855110fe24cc149823f06fe231c08c830d0f414a4e4a5927925254e3e036806b0d5a1a7c1b55377862a43629b0c94b0ab60d2a876d0ed0db14d6696c823f05360b729a6c649252e17da9a4c6590d7e46c42e7863f25124da425f860f0452039c3c952e788464702901c2fd2296480a749c6c31d254b760b1934895570284555525b8e1e4b9a48ac6471229024e06c8092a293192496e481981fe2062152c6eb2291025e15280968957018c92d44a989561bf4254485b8c16216c8f7534983b245ea9a2c4490aba11a299ec5610b792b865b083a915c14cce2f8942b23594cc618d8338a4270c8418f86d12426175420191ad28c6392a995cf871e3a05947d153298b12443a98cc09905c14c460a9836a9f27392c7c952ff81d2028a3a0c0d90e814bd60e58ec503354bae356869f06d1186e30d86b09b2708746c952e189e2144a96fc4ff03714b762ec82550be508ee11d82bca58307ac0dc52bf83a6073c08090a6a54f016409c529da8663202942c033036e51b28acc50107f943de3699158a01f43dc8db4fe98a8a302a7f1c41b09fa148a7afc6cf26793d6680a902d058a3d8a7a9cf53201e3d7c1648fe89ea73d4c16082cd1eb13d4e7a982c51fc549be1d790a0a47f3fb47b182cd2059487e0f881589a73010c69c51f9862e0ce28fac1f1020e055a8f4c1f30371156664085591939467e94881cf03a6452408091f900b201147d7c3ed00653d7624285d707da17da538c3ad075229c2789c3ab07522952380c2f70e0216a42d381db01ca07fc3ba87710eee46d47898063028600443e84f139f5e3d74789517b81f2050a8abc53f13b54526018802d037245ec066848700890fe61fc847ea2530dac1b3911d83ea05626e8c2ef072e37424b1c96306c909061208c80a1e71b4472586b0a1d30dac85dc10b0d613f5e8168fed058240527c9c6d326793af609280329d630c6418d80329c970c7c7254bfb80aa2fea72ac34f0d61394e29585270d61392e19080328d9b1af4366472d8d7a1cb2621cc43188938ae369850306421ac26fec585212e00cc093851e9bf31c2489f8cb70b12332a6e7c0a12311352e0a88364994f04ac19e4b2b8a7e2d5a594d2f5141d2abe3d488628b23040c08286b084271af42c842078426081a555c5870b812a4637b81cc951304040e74a59821214da4cac099039d249e35f8c9a8c0b181439148d7a632493246ac3c31a9522a62c08dc6914b007c015806900de10c42334897804a1604123853d0e1e4b823f2c7e512c1211654785431355091e12380250ac200943c7c5810e1e398a385cec5039918ee2c0841d09ce14942e586f50962070c2dd45cb8b0216e22ccc29b08da190a147c23f051d15be2e4863c8ab311c460f42479142091c2ac856f175a18cc36c884b279216644c6840515120eb4583456f804a1c3c2c086eb1caa4e44326439d97521b62189c39d07b5091e37580250b021c3c2b7869b0dfe0c7418b830b0b9208742ac838f0c9a091c31d878f0b961af4189463b8e1e087431d83ad09e212242e4870b0d7a38aa2b7c56f0b920094387821d0ab216041c788a1048e225ca5385cb0d7a3af427888a527fa29642048844914b1c3c9c78a42912f0e3c4508247004a1c3c10e863b1d7a0eb483e870b8e1e4e3c585463b875a18ec59a42478b921c2c5488897148a296c123878e91430094387821d10430f048f4470b875a3e4a2b7d329004a1604375870f1caa08742ac864d104215bc2e5870b09e21b0499945cb8c762ad22b7d329004a) (ReplayFast.packedGroup 6 0xfb4a4641a98d6a1adc01181a8a9970bd49284e459d9e14246ba4e339c6617fc3008ed89c6739142fe8e3299db142467654c9893a14e2a63cedb095638d600c84349b1713c471a8574833b068c6c5819ca98b0a0414b54c389b616b2a60c42321714c163249304a97f11249ed54bd81ce4e3a7bbc2c9058a3dda85bc64b216d52ee01b8c7f27f552e635186ad0c4152de35685f4a96b0a2c31352d58d464b52671c34110bd20964128ce30365522e018802f064d4a5e12c8ca6a377160c2149297122912b625884ad07fe11b48dd53cb842a04b4754531b8c9210bc98d536f8852375c55584c926de097448a4e278aba389a9e3c405239d2c5658a8b18a77b1a5c349844927794d4635a86b919e718cc3188b40962b10145844a2381c2037c73c4a05a3061fd2284d3c70a7a1bec35a86930de61a64a458a050a1a2c5408c94b50a7e14245088a210a6249042dc4509940a4f1ca45850d162a0464a5a853f0a12286429e86fb0d261bcc34c8531279649042dc8cf31445142650293c7291614342848b15023252d435e894f26a152d629e86b3142e4f2c51a86b30d6a28bc2e385e9102a1f4c29e86930d3214c421991d5147952ce03c94b198fe22faa57c3ad295b039c1844b158a7a1ad434986b30d721a6458a8b27168a4f2c5a58b530b8e1b0c32c85e9102a1f4ca57860c962b1ae429e86b50a862704a5689c6940b4f1c29e86b50d661adc35c8a05161a2c6458993cb163652c458a4a05a9164f1c29e86b50d661adca5989fd140628249e58cf3140952ce9e381731d3e4f1c68e828d065e387aa58c5c729623682679c32f19e552c642887ed0d261a648ea94af886614c2a56c6b90d6627349e591e5139152ae17a82e71d1152a611282e7054d529e63f80789ddf14f46fb8df10b421694777548d893e10c2920c44f1d7d123606d88bf091a4902a31c0e124b1083e10785bca78f14f49e386b50d661ae4a4593cb29425294a469462a94b1ad435986b7291d4e2e9c58b18a9471a4c34c81ed0a69528635a947f0a8618cc3188a2aa93f31742a28a04a91b52343168b44848b27341228a2ea93314fc2a18a22a91f31a43168c6ea91b1ad43599463023218b4517548b8106044c29e9483871208540d1547f8d6a1adc318863318c94f2e349869927954f1e29e81130d661adc35c93c7164e313408c8a1701060854a4153c7822651fc2a1853d0df61ad4a458083278e068c0ce837d0e154f1e35a947f0a86522c3198217278d522e3198a10a907502c0d1819d06fa3b12a3fc6b50d6e18cc623547d8a862842a37c4450a61518e35986b9146a04645a5487b808e21ea594cb2914310dbe368836ea78b4f144b05461a0123e9c1a090468567173c32886310565516e1c583d687ef1adc1fb54578b2200caa27c6b706ce0dac0fa90e9230a05624c6c98d260d512e15883a6a74b01449d2544784ba510e32485f2a87b160c214851c9f273e4c01953c9806e4a8a7cdc1df03ae078c7cd42038b46080a9d3c06101be0b9438d524d806200a401193a69f634f2493647d58b12493223cc5851f6110361f184790faa103297fc04b25fd50c60298dfea84f016428e5425a71e4b62a10c6470bf1507e2c28522a81b0bf4908540b8df60732a04c2f304e5217e30082f310bd3ede04480871f6d501e36781ad14fe00caa02c4c525ed4fee06a8076a7ef0ddc1408290a7eb160c292485b898a08941f0885aa45748ac0ba81691f454fce07e8142a7df1dd49ead1e7117d4cf62be933ca7a30b14172830884970ea412553c9a4ea0c229dbc3e7097a10f29c7c227058211ca5efcf391e662f7c79b5361806200bc19383eea6b318e442b4d3181ca34c29a4c1ed0399487e083921ea68f013409c4dbb899e0fcc13748479b7610f400a801b108d4d1626384bb0b4d0d26031806506914c3e37a82dc8c2318bc308465d8cba1634381530d81fe056a954c1f502b94a6e0a881a099e71afc6795293875229a2937c4fb0aa214c2914c05b04d1048e758803302460ce28a8c083268926be8a88706935348a44d7853f135148de54c8abd0a8226da914c5450a862a4a422c845154d46ae32c86311fcd45ee329863722f1442e33e91ab0bd141c632991370ade122c33e50558b0612c2108c1e9097208427d8d0970a393e5625c81e9284d3e3e1e483d49efb09849bb47e98ca61fa2794c6311b41381628185368ae74c542b98dca9aab1874233499da38a0e2c91d897d8efa0a424bbc37912eb08541ea496f86e244624b2c0e70972450a3f4c5c90fd21fe49ac85ea92b3194c93783da92af4d1c31e495380b63eba4a7c8170fb217bc4a5c32f0a25251e885850e92870abc012493783d603cc41d490b838e1bfa00ec7cf003923ce0f3917a918f130c69f48c385f2034245fc4bd07ce10d245bc48f1aa9228e2d081dd0e8d1d5601c875490f70f8442ec50d08151c06802834120851816037806d0c49031e38086050a7a256488a88492136031ca2c89528e03255c02f919b0716255a302c60512b221ec38080c700de01b4035806920f240347d88f291f2a1cb442e88c3098a10ec07c81e502ca1f2c868814290f718143d0870100d601a42a2887b042a0672380c959004e007c451813902c2044c49587a100de01ac03480c7128e489c278929b12ae41e428886bd269e1fac3ec84bd2136))) (q (ReplayFast.packedGroup 6 0x3d2425c84e1091214e2138c82709ae3d0c7c884b509c107ae06e817500e906ae2558434802f09c47a2950b04e23d1441381ab1e6207ac78680171e7a07d40f98f2d1dd63d2413a82cb1a563d1a165c1eb1e1a10ec671427588763d040b58274802f09c47a288270f5e07ac786801703563cc421d8f41121a3cd403281d505e61c6c3bb8f490b46081422c82ca815f05ac7a3401784e23d14413890d1e6a021c0578f2f03e207cc79680171e7907ae0d58f3104e23d14413890d1e6a07ac043800300223cbc0f881f31e5a3cf40b483f11b0507ae1388f45104e1ebc4868f3503aa54ac92841ab84e23d1441387af121a3cd40ea81ab03d607bc7868f2f24c63cf2413c0e101ca549a3d7c5fb121a3cd406680cb1e9617fc413443b84e23d1425b87af1e5a07c4797808703aa243479a806503da3cc407281f51e7a0bcc8f691e7019a032c21d90950bf6209e3388f4c8f5f09c47a287af1e62039425b890d1e6a01940ea88271e7a07cc79780871f62368c48690db833a3cd27d8c90d2a0a3cd2413c2711e8a1ebc79884b701ca243479a82f32a0a005a3d7c2711e8a12dc4868f35035607ac0f78f0d1e5e3cf4070882684e33ce47a582711e1a547c798890d1e6a075417380e308ae3d0430094ff108d0efe1a092c284e33d2c4868f3521b6037479881ed03d607bc7968f2f1e7a0d0413887af077e4344003885f8e6a01e2138c90d1e6a3ec486d80dd1e6207b479681ef1e7a09c48be8f4084e30d04300885f003609c286dcfb1121a3cd40ea90db1e821804423952b85e63cf4a95953b22d649c2a95c1ef03ea3cc40b48f2ca1b7243479a8fb108aa113c79f803d033a54c44868f3500ca07548d180871e5e07c40f990daa9970bd4a654fb19e92130c7d88f40a2fb1154a9850db9dce3cf27d8cf49019a12fc86d8f42921b07547d8890d1e62547c0f681eb03de3c348738f2f1e923cf40438f3b050e3ce479980df05d200eca9a917c921b2434a95517d9e8a11547a084c3254524367d881691e5a3cec1aa82871e6600ec0f88f2f010e3ce40fa8f3d05d23d248b88f4d01ba075448692cd1e6e1df43c385fb22fa3d027d8cfb11e7154de07180df2a4f3cc4a8f8f0c9f63032c79d828b050e3c3479995370e6e1e74a9e8f3d1f623cb40f68f31259a164c79b82bf2a4d3ec679d828b2a7a3d24a9c87591f623cc40f58eeb253d54f6a9c87592a7707540fa81f31e5a3bac0a155398e5e54aca9bc07b1e711ebe0f681eb1e5a1ebc797553589724a8aa99c7610f9e10ea967d2cf1e7d0b2e7a395311e1a0754a8f8f3102d63cb479d81f105160a347978f351e723ccc043806505e6038c16555319e8e439c0ba81ed1e6154be26284bb1e8254b622a8f44aa575474786552981be3ce27d8c0cb1e723c3479e82e901ba538c7998fb1057e0b0479b952784660adaa91c2eb1e71491e05c80ab05c60f9ca9185fb0cd63ccc01d924700ed54960fa815eaa4702ac6d8803b2a1d548618084d30cd9547e0d5951d85163cea671c4591e8106ae8fb8f351e9603bc034951d1e7e53ec7a284cd2a3e3d041f095211e6e473417e8f3d03563d2479684c319c5548679a8f4b2a3e3d04300951d1e7e47c43c487cf259d547ea7d84571e8953eea7d8f4aaa3b3d2c22e94fb1e8947de7a69171a3ee3d2a13ac4591e8d005e0f28063068245c48f6829d233a005c13a51718022004c8b85207811208a4903551b83b2076c796835f1e7942ee08490baaa3305840b481571e59545e17282c11f6154568c194f50f0e1df47a085fb0875544e0698f4501d603c422a8f311e1a3d1c0ba9270aa2312ec7a2550f9e760a1c799550da9da3ccaa6ecf49230605240b080d3086a00540048f3b00ea0d541a987211e6a0e0479e540983b60ba43e8414d81120bbc8f64149829a34040a49169830a3cea680c18d1e7509ce8b48272833b0b9c79c414daa163d1422b94ff1e8105260d183551e6a3c340a88161067e02b42598d271a4a068c1ac834f06a63cf40a48f45096e3d049388e6f0e5e17eca04414982a205240a68d0101e20672680c151029a01ac0b0833f015a12cc6938d2529ba3c340d1835506b20d3c79a8d011e8239bc2fd844f1e7e49643979409a3265022680c0ad017212cc2628f4d01a20bf479b82291a0209b2a85c4b91e913b4e1f78ed2aa1301b46938d2524da01d47998035045600f401983ef1e7d541e79d83551e5954163008f4aaa0703bc0758f0d2a0300eca7e54ff89863d22a7ec0e100ed53ee33d8f38a9f30d5479d54f7898a10eaa7ac3511e75499e0449266a50f09cc418919300064a1a8f7c01b23dd53ce17a9404a9e3430479f54ef898e3d22a65c5ff1ad2532aa76c28d1e7553ae0f48f48a9d33cbca73c1e31e9135a600180131ad153969388f0c9dcf3cb48738ee6a9c70a1c79d54dfa9be3cc43a181071e5e0784a70c3cd1e79537e0eb8f2f071247d2a6ec1891e7547de33b8f388ed747dc3b58f069bf31c1435e8df8a9b7150c2a28c5aa9b32f3c2a08bee8c234ecc9ef86109f3319ac14c4f179f923c5c0b68f98a13342645d146118b8e184255fcad3157e14fc54d471781ba1c5a91bc9a9246d535e0aa94d58da614d2a69c587094d3e46a698f91091e3d12a69c49109163d0aa68c3e11d91533e7848ed50c163902a66c05b0861523602a86b50d6e) (q (ReplayFast.packedGroup 6 0x132c8ef8292815f1dd439081ea815302bc7a094ff1e92051c0578f4101ee02a479690c70ec21f3c0f383631e7210d4a9b80150539051e0a38f3501523cb40f380af1e820d8c19f8f391e7654dc14582871e1a3ccc01d80770e7209d495187cf0bf6493a0a3cf3901523cb40f380af1e82051c786951f1e624a547a54147aa6e02a479681e7015e3d041b1802f108e182c7a6814701164aac7a1414781523cb41b181e71e7603dc76d829d02d20d04a708f30815f02bc0a38f350c3a47da0a3c14701523cb41a081b31e7a3cec0ec84aa83673ce41378f0d036602bc2fd83632a6e35a4928426f828e02a479682ab04e2005c05781b301523cb4a8f8f3103b209bc1f88f45104e17ec6938d251e760a3479c8f331e96492c33b80871e9a3cbc30c8613220509be2fd827f05f63ce479a8f372a6e481a0d9c1b31e1a051c0548f2d04de0aae79e834104e3547479a426f83663c342598027002e020406883031e9a115ca8841b3828e0cfc0548f2d005a06cc87381692a5e3cec7988f4d1b7e0aaa0d9c1b3015a49c20d9c0f7016e02a4796872f0eb2050a057c0af1e8a115c786844f1e7e00f422a80a921ce3cb407b8f4903ce050c868885e815f3d2441384d7005e09c4137850301523cb41b180f703ce12e40d98f0d2a3e11640578f311e963d1c29a85bb1db6168436585210c6225fa0d9c0a91e5a0d8c07b8487028606cc76d4487828e0cfc0548f2d21ce05a42288f3b1e623cfc01e827505573cd41a094e084eb0d8c3be8f3701124a8a138c147067e02a4796836301ee00b406784b3099e132c26982851e923d0c7a28f4d1e6a079c04588271db63cb405784871e19051e054814721a21cd41388f0d1e7209d487384511b3a3cfa13ad53724e109c60a387610f6e547c22b845308b23cc47a28f3f1e8e169413a8270800f365c003826c828f02a4796814703ce3d220a3c0a91e5a03dc0a340afaa3e11640578f30836743440018ef481530d8c07b802f020e3cbc04380a9055645c47a6830305fa0c0479c8f3d1e6e3cd4a9b839700ca3d249558f43036612fc8b744c18cee3d2a243d4cb1e950aae08394e881530aac7a180a9005e121a155c7511e9a130401380170152034406982ab1e7a187c79a8065020e3cbc043836301ee1ebc0a983cb1e920e3c0f1916f03651ebe3eb8f410ea23d342608027002e02a406880d305563cf430f8f35020e3cbc1b180f7005e09bc2fd87af1e911f5e3a88f4d0c3e3cd43058027002e02a406880d30c3e3cd40838f2f06c612f442381d71e62547c41f8f0c8f5f019404381e310621c6c19f8e2107960e3c0d94751804e005c05480d101a6187c79a8065020e3cbc043836301ee00bc0168f4903c6121c7a184bf0e3638840d9838f057a3cdc93492668153187c79a882d0fae3cdc25982ab1e7a01940838f2f010e0d8c4868f41099e134c7a48f431e9a078c2b88db90c721d4439780a90f5d243630f8f35105a1f5c79b84b300ca041c797808706c603dc4868f4d09a23d247a181e30e3638841ca81b2921b12cc0838f2f06c6182ca739266905b041c41695291e1920b6a8f81ca8faf0aac79e87d71e760d4ca6f47d78966187c79a8065020e3cbc04383630e3626648f68e2122ba479c4168f4d0fae133c7a0860b23de12cc21e47d7820e3cbc04383630966187c79a80650e36388407b802d0fad1ebe259847b07ce0f8c7a08f3f08a6114478687af24e120b607b802d09a21f5e7a4890d1e850aae0838f2f021203dc01683af05561f5c7108ce309a220b47a44ce3820e3cbc01781090fae38841d780f7005a3d24243882d9e8606cc1cb8ce28faf0aac3eb81071e5e078430f8f3500ca021c1b18027002e1cd438d84b301a23d2425c84c32a263d023ebc027002e034c41380d1099a3d12155c1071e5e07841d7810901ee009c01680171e9a0aac069882701a23d1426584c91e823d247a185711b461f5c4168ce399c63cda6d1c8271e8a3d242648f430ae238840d742ab9e9a187c79a82ab1b0717fc7a542ab820e3cbc0f083af0c3e3cd4032810906c600b46718f3704520e5c6c182ab0c723d0c933802f004e005c25984bb090213a47a24d83810e0d8c6ed94ef2479338e1d182bc8c3f53e430f482580764a8a30fc10b021200b46938d25050a20947a086178c2e187c3584825821604240168285020e3cbc1b1951d1e1a54a4a738824921b06cc1c782bc904b3494693861b2a3a3c347a684c50bf6021c6f24673a18e3d221f8c02701e211d21b1c3632a463d321b1d0db05c603dc016867309a613447a08f491e862094142833f06c63cb486390d3117d0d8e01690db05c620941428d271a4a041c085836306be3cf490183f0904b19cc2698f4109a23d0c1f38f4921b602e407b802f0042009c6938d250bf610f43e3918d104a0e3ca3381b30c36043c79748258ce617ec2688f431e92134c7a090db05c603dc0168017057a3cdc1778f3d0796373419f8da71e5919ce171802d0ce60af479b82e51e7119ce171802721b600bc0108d271a4a519c41286730c37185430d4825805e0e3c86d82e301ee043c2438f2f1e8619cc2fd861d1e8220947a447af9e8e05d479d84ab879a3cc221dc1e929be0d4c79e40738cf63d2a002c16903b2001403943f185de3cda13ac7cf1e7e09d47a082cb896e34fa13ac5a5104e) (ReplayFast.packedGroup 6 0x53fc7a08787090d001e001833f000e3cd4a8580091e5a06140c48f0d01d63cc440d8f38800f06140c48f0d2a1603ac1028f308007000c0c48f0d00123cb40038f3b02d212aa003c00300123cb40c48f0d000e1cd400987771e62076438b4013879a3cea003c18501a60624a7240039e72061406981891e1a01840048f2d1e7a079400191ed233a1f4439780131e6a0d040034013802600247968f3d03ca06247868061030a034c00187d10e5e01cc79f80c3006a00ec799822b030a030405e81891e1a02a414285fb00663ebc1f58f430f623d02061c0091e5a3cf40f281891e1a01840c280d300061f44397814480e70624786803d030a034c0c48f0d0152005c309807501d61302001c1851e7a000c798807301d5000e0c48f0d0006002479681691b19004e79e80131e6a030c0088003067e002479681450e5e1d64339414583123c3415581848187002479681e5030a034c0c48f0d00c21f443978771028a030c3098f3e828b002479681e5030a062478680eb0e2e3cc2061c0091e5a07940c48f0d030a034c05e80a91a4e349479d834d06ae006c4128f32803708ac769401380123cb479e81e5030a034c0c48f0d0c520cfc0048f2d1e7a07940c280d303123c3487381691e6203ac79c801b1e7e11447a085270006004c69e8d96803700f430992a30e5e004c8c9826c8013030c0048f410a5206247868f39028a3cd414e8775003601cc7a2401b818600247a08f490a523d1c0c48f0d030a034c0798f3102ea07740d940099e72051479a82e700121cbc8c191932a0a0a9c00d843880130624786818501a602a400b800911f6055a004cf39028a3cd419f8f4905ce06247868185098605240ee8f3101d653f400380091aee1e220a4c18501a6541442341458152005c0a294f902ad051679c80c31a4e34940a881451e8214b429791251b7e121a0a2c161030a034c0c48f0d196a058479c818501a6062478680a923063cec1c9828701ea22fc7998f4324da09bc0a240c381863d04054801702be05640b0818501a60624786927129ba1cba061c0a9002e056468080a9002e057c0ac814902c20cfc0c280d3018606247868d271a4a09d40758f3103463ce41aa835306b20d3c79a8f3d1cde0b9c0ed85fb250d09d60c484d70152005c0ac818522d203d20c2c18508763d220c2c6191e6e06143058f4100de3ce423a8f3505ce0624786953700c2005c13a91ed01163d0c26780d105fa3d3430f85fb1ad1187e23a8f351b06148230cc1851e7211d479a82e703123c34a9b8061011247b413ac1891e1a3ce423a8f3504ea3d1439086131e7e182c7a084510539184e01e94fc84eb06143058f4100de3ce423a8f3505ce0624786953700c2005c26591f701a20bf479b808904ea47b4390861284eb47dc3058f4100de132c00b80d1060653ac79e41859e923ce423a8f3505ce54dc0c48f0d030a186413a8f3d0c163d0403780170972131c25f8f451e9a3d0c181883a8c33182c7a08f49097254b20c2c60b1e8201bc0c48f0d1e7211d479a80a9002e06140ab833f1e9212e426384bf1e8a3d347a1883b05fa3cdc3d991930e5e184e6ce844f1e7d061605b860b1e8206247868f3908ea3cd4a9b80a9002e05840a4815f0a523d1c7a4829d0eea3cec0c281b31e61182e30980b70c15184e23a8f352a0a3ce417381891e1a54dc41f4187830e0562305cf3908ea3cd417381891e1a54dc30585fb29fe20fa305cf3908ea3cd40c48f0d1e96180429088431e91149e03091fe88eb11d418091f688eb01b400b94fb1e8a20ec7a184750a4e3d0223ad4fb1e8a01b400b84748a4f3d24a7d8f4500da3d2c79c81891e1a005c06884cd1e9a17f417587b108773cec21d81e71e591306a8c8f3083133ce40c4848789823d320c4c06900e63d140788017090e132c068953701520c0417e83031e6a3cdc79e94ed1e660a445ef938f012e0cfc1a08f2d0312055a243c0731e8a03c4a8f8f3100d2005c7a0848709823d3426680d106020bf41818f351e6e3cf48f8919d0f364b34a86448781e23d2c03480170c0217f479a8f4d0602483a1f8cdc307a90816102951b067e3ce4a9b80a91e760d541ab834d1e5a54240028140840b05a4a834145850e3ccc39b879d01520fc479e81451e5a0d541c9820503b63cc20a2c72f07e23cf41438f330e6e1e743ac81e5040a0cfc0a2420581a60304102877d2a163cdc07592cd1e610fc61438f3301a60d443be8363aa2e3cda155c0d300ed0a7617395370152005c390919d24e2001c0b090e7067e055a13acf2d03ca3b9a138c18d02b2055c293852b1ca909be2fd90c1259d0816030877d0cd63cdc799808905de00ec8d14147889e3cfc786806100de02a400b8f35033a051c7a191711e9a3ce414b8d9d0e5e464c1378f3d040a3cc4a068f370f660cfc1a087431e590816a9b8061040909be00b806f1e7254dc18192111e6208167a481dd1fb1051e79a91f700de005c0a384e90a71051e786844f1e7e3ce46ce87212a6e0c0c17e8f3d1e6e02247a483811e1a02b42278f3f007a01dc39a87770e5e464c05b80b908aa3d1c0548017098e3d340a394e31e6a0a5c102830305fa3cf479b8ee70f660cfc3a181571e6205840d94205802e01bc2638f4d015a113c79f803d00ee1cd43bb80b708aa3d1c9088f3102ea06ce2d08204828f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340606f8db0924f1af449344098afe1022671cf99052d2d4602b911289ef077c9f94477897e122c2d1847709ee20ca5a7c1f31e092d0e0b58d2a967704cc093878c964b15fc32384e7083e129a4c6c4050a7e263258bc585025a159473345758b4e15d426b846d29a527ce32788aa9397009432593e2859f16148834205964a27cc58b8205059e2cec5a18b4f0a8a272a5a1c2050a7a2cc638690e093e708141678b3b0a7e1504693420593e644145a78b3119c60812598d105169e27cc5a891c710961f643fe8853100e2cc42c382cf167616242d481f916863402583c21907b92bd61d8935693e72c1c4f99105169d27ce1678b3b09b627cc42988071bba169a4f9c2cf15ea27cc36f4d69845a4a0a6b1c5892439272e2aa89ca9a4f349c5a7446b88d6344c2344d278abe272a692c283047934066a18b168acf159c73f4cab8c960fda5a4d1110db52d0e278916d0aee2946089942893e7081431989f2911311249c042cf8e1e2d446928b4f1a0214f46b491c710960b3c5a193911a4e2c1a2b4c281273d0b3e4448b511a0214f46928b4f14fa2d2405c8b511a4a2d3c4448d010a7a29f45a482cf1cd62c1a167cd01195612245a88d25169e2224680853d14fa2d242b48a511ad2471c42887270d06212c3ee8507059e12642c0925b043a0ffc6b14d6996a234945a788891a0214f453e8b490ad218cc2b08b43017239ac2c0925b043a116c6b1d4971a9750c495f4d3da57e0b82693d3f9195534962b38d018b02398a675c6590d8620d2671c6331cd62d0a2b4c581044215a265cc64b23c532d635a92389957158458b4ca7899a01ca4f9c0b9168525e64f98978989b39dc26693ae95eb29441d5802515e9311632493ac97bf24343be83a096ff194c32c8ce0952b33943288ce69523021403080d524a90d7e0fa835f19e929e62e786610c1d28166278543143118de3298637239d20d641a867c9403196411549ff8b0614724f9c5b9218616f24a8cfc51f3e05a478d490d85fe0a1247dd2ff0335217e1e0831d11a5211e0958e2690870ea453c421f843e0f72187c30f108120fe97183d482ef018c03081769063151488a482d82322a52335c0670cd5209e8928326904b05c468b481b883e50823fad4d5237a054c89a47d7866a429a3d9c70f23c51ec632992d88a930de48aa40b78a921fd43fb91830eea10d405b80ad04011ebe26185a1086a28142a440af815e228a3aac0fb0ea91e2625f90c48f0f073c02881cc80a7015c02981d08ea336a445f4725820a4dfa38bc37d04fa0f1c6a547138be2175c9d040b18aba02c2385c08305311a3601882ba8ce718cc850466ba9a213143924645870a329a314ce150be9187e26d867c8c33205c3cf868d0bd5182e2ae94908bef32cc9c48cae8bcb0f049e081070e2515e6999942b1c2a46b44a8452fa96e44ba296d1770be9149e20285e88a23175432244c1878209d2255c44926e9121e2ed844b0c4110e635e8439195511d634385108877112490644398d7a320c2ab86bf19721b045c886bb08920a0431386ab0a610fae12c93768727192c1704363957a136c545434d869a150c2a28c4486b35264a4f401380263d847aa82c11eb50d5e37a83d6869b0d34645434f89ce432a1a6c54118990aae1558a1686834cac1a08f7102e63c421a0c16d02ce3c3a155c2ab28aa2802155c53f13f90a9e4f689f30a7e27e214ec6a10d5e0da213ac70f1c9909be38683d684db11c475a8578845718b42e3910a840b18c45a4401b80da006a0d9d22b1e2d067620e93f4828f19242fb41178d461b3c08b89ff0d9e1a84351819d18f2045c0a386bb040a212c424882903660ebc1d094150536322432992d9216232149b78c16840b161436e86db0a7a14742118633190906ce0a3909b0d761b3c4b08c88833b045c0ce81470d9e2f5418783b1040a04d40d942058b0a1aec350851f283e14f422891150d9a212432787a7224618920e5c1b7074e0b4c0e54117822e1b3c64286a3225e02e4a2941b387522c7a08bc6bb022e212c31986da822f1b3c0ce8117188a1f6440b86bb0d4606cc54f8c7909e208149ca8c17080a144c64492c5047e0cbc19d8b1e840b1f643cf81130256144c58f830d1082179419841db87fe11b455541b38d9e045c62286cf0d761a8c54f8a0f18f24dec7058b1f0226389208bc2bf0d9e0eac08b8bd4833b1b443678b7e83132a441ee418587562bba0afc70b033505261d48bf0828f1b3c64641458c960092075c6eb07ed034e3258dce81871ab434f83668173192412e9256815312e40f487d080e70c0c89e403580d2117c6fe4017893e5102009c01320220b247f54013859a0b147f240098dee074a003c0e51ac5000e00b833f006a3cd40048f2d03123c340098f3102d2000c05c818501a63ce407a82e5000e3cdc7a0877d248e17ec7a18d9129e1005e0048f2d03123c340098f3102d2000c0c280d30152005c79c82e505d23cdc79e927100e61cbc6758f2e80e70e7c0dc4035833a000a009c0031e720ba479e82e51e6e0bac7a682e71e6a02e400995150e5d004e0c28f3900060b9c79a95032a1d001e00182e91e7a0b9479b82eb1e9a0b9c79a94f50f0d000e0c28003000e542c0754007800606240c280f51e6253fc7a081472a1e002479681891e1a05a479c818501a60d8c79c80070006) (ReplayFast.packedGroup 6 0x2f40e84d1ba3d20f6a0fdc2eb03f632e60fe914296a307d429d4b4f826a25ba59dc1f328ed007e00f8f76944b007c98949ff803e3d82058c01f0161263e00f8b50931b007c7754987803e3c124b5c01f1de9254e00f8b3a81e7007c079493f803e2d3a314c01f0c511c9600f87248f1b007c3c64937803e28923fac01f0fe920ee00f883a9257007c76948ff803e254a039c01f00e523de00f92f891eb007c87948ef803e3852476c01f274911e600f847891d3007ca0348df803e503246cc01f126d048e00f81228af3007c2bc48d5803e4a12103c01f040d234600f8fae919b007c46a48bd803e37f245ac01f1d6122be00f8e4a89d3007c27448a5803e42b244cc01f28cd224600f946c9117007c8d64885803e473243fc01f1b6d086e00f821a90e3007c68d40d1803e0342434c01f214500ce00f8032907b007c84b40f5813603d240eccb90e81203e00f80a11d52375c555893703a1105e31984168f471a2c29347a1880a26343428687103a17a23a9d3f9260d1a262a184168c0b028455581d108da50fa20bd3f926950d2e26b925a8193007c3a940c787120f5205ed2c103a501be20b89fe808301041648227011e44ac41e406d803e04c475e406b81fe0562034d0bb02b1007e913801e80570bd47a2402987c2102a013c70f04420f6200fc8df00da01a414b908900da01a41498377047e007c47f8027005224fc733806900da0a4c11f80270f1d00a684488d90a0e0d2c45288ae804f222c84488d90a7a404449f8119270e1e8c3f9916d12d5007e1bb806900da0a4c844802b00d640440148557125600ac273801f2112009c8088139252202f46c980a305b216bc349853d0aae23bc36e884b0f3e205c01585b509ce1c3c844823f252201bc03683db0b5e0ebc34b86b50c4e1a2406388cd11a24d4474b40c7a70e0464442402988b6404429e837709ae032405e87a1018e13b490d801f004e04e401486050b5a07e493c85f11d5209a2344c8e911ea4ec447b4605901a203c3ec884d0dba1a1c36088b510e2503c476406b8f1e0d2a02fc37f0ccd00ae844860500de01a4015922106ee22d4360886910961f6491983890a7a404445e925b00be15b403583ff08c901ae037806b0a1e13bc29d402b8c0a00ac344486b8e4e259433e468980da01a443f886b00da01a4919901111da0a5c0368069071221c408c8293047e097434488f490d748841bb8890805701bc034802b08d10d2e1a580c6805701bc03680690056007c014901110d61194149843104d24dc4069486ba0221814360886910961e7c036806905260a5c11f825d07124e1c1d68899023221aa434c06f00d24f9c36e460580da01a44c7898710d218124c7d08911b201b4034829304ba22be1d688ae8c0b4224910837711fe0e24037806d00d200ac00f80290bc2263c302846908ca0a4c80892290862034c6c691ae931f263c36388d9061a222c81e8dcb1d22207c27787a5270e044c08c893f2022046a844c06d00d20dfc14b488f8dee0f72333c70f0ccd2216445888f26ae221209fc13f03d24582843c4b70869410631890409ccf399c06350418d7e19445a4503d8c6618b44c7439381420e4a452c06f00da01a4234829309ce09744525037a2d613da814c1dd040140462a88561018d1c063808fa29fd704d4a0f86af067122762e3889c9fd3194433e4995843226527e8c0591fa123be36088ee843f0e2410f42fb85f6398a47dcec511f53f9608794809fbf16142924f439e8619f267eccfd153d3f6e017802712de346c9bb4fd98cea19ec81e4fb1a2420b727ccd327163d3e4e37986fb0b713e461d48a6a8b4b32c42c48cc483573f7c2d29088802b531c00a81aa828754cc0a14f77a12e148a7b0d0f71f250aae1a682aa9eb7331466f8cdb233232c27aac50d0f5d02c6058850126b93d36834867920593d2e325834e9e93076469844758fb211d27a3c6db109620a45a482c10c7d0ace35f82b29b6b079c4b24a9182ca2a426bec2cb1b6a35f242cc08710b13d1606a94049e87122c31e4f3f9e7e3f6c2cf942c9e8301a402694569e7f1684a164f3d958a2b4c2b98aca9e773ddc0014f39a10e19dc81b4f3799ca18b466f4f3598ee15046694f33959618b45624f31807203740b780749e5f022417291ec952b2dfc54a4f2d9a7e00f4a534f058c923c148a491ac9e2f10149dd85269e231a8c3568622922b50f435589148e0f1b0c2c487069e1f136c3414f0d8a7e45b2782c5f11c2a09942fc4ef5a2924ed2775c24f04b600ca308c6bf0c213b9e82090290cf2412276dcbb10a7e2eda75ac5431fd10bbe17982ef1fed399e02f922e9cc71a8c34d86a90d5e4aca72ac1092a49393635686a30d521abc8a591212506188a712cb2107522f5a705cbe71bcb0ea45994ddd8d821af45c34ca78d7a320a079c0f3194d29e63618a7881631b3c05845e586421792297c2610a5d01fe1c4807e815f00f40574ddb81b24f426e7c089274d225e375919e8e83178444b42478bc2091a31dc5610c7507860f087409b7f192c9c244878d9e121a6dcc61d2a41061e0f681869387160c4e14da7870a4a5a6d1d47f2949364601b93fa94ff1b3c53f4d8d89a23ae26c1c16711e5230e03688c29aef07c48a24d2b8d3a1a94334862709a6437495d80449a4f0c8487444c5a64a3202183c4c5060d)) (q (ReplayFast.packedGroup 6 0x1ae415091ad1d7a394437a8e4d07ba070c8d342a1a21600c415d901519222a841508bd686770dfc8858443005e1b3c19d8dbd8a02296693e943a932718cc191460b835a182a405c9d51702150c8888b7486470c8c642415f871208540af460ba2460dfc86c833904be44aa103c0831cd615748a8843b0892202c06084cd04f6182c10381a31115087e10a92f50336028c762821f0dee52020a7c993070a0c6c0958083042a053c1ea8e550335048e091802d019114be35683190636222c95e41319b7a44bc297813114b1471e92d845b0f1d46b61bf86b904b23bd47288e4d05b9296620a88b4829f45440a580c10d9e11240d6812f01621e340a792b9256104be12f812e93a72964358440984c61442110c70f044210224e8c9d30a7e15144e851a586024ae2444c53f163d052e367814a88431b3c444414b8892182c0d68411084200cc0a580b0a347194c66c41a3834603fc0d0519f8c660c428cac41d096123a622488e8a32350d4642517d836e00ca8bbc6c10d7e2e728b8c53f189545be627853f191945ae22b93eca2d33ec41495161a3222ada881c6bf2205457e1d683ab040a2b9c5748aed28e22bba4e9c9d30a862dca63ecc7d0b12321a8aac37f1d49452e56383ab17f145161ac862f1e2544f629c90c108cd28de6668545146d430e660854514553fae638853f19992e565ca853f16ed3c4ea6d90c294db0eb41d48a6c9d4b04d47f58339084a104c45a4a3f9e263a92493c92707560ea451f51118d9e1124937510ba216097c1289110a26b14042984847870a211a895c7250a61448e3578530a2272e6c29f8b7ca2170cdc19e813111690cee3678449035a442c3128287090e52e4036833aa22301b445a8338a217121ca5c806d067140f63a7903ca20f0e24385443b8d9e10ea881c6c117054406a498496a1ef06dc46a83d1039929d61d483ad14e943d634785f8a1e709ec41e48fb871223ea865d15f28e523ee2c28555025a08540e988fb03993df693e83ca95ab172c5fd8d9294af0cbc99a492795aa0eb452b474f87520eb4539436f843a009214ac63106b104a614c8351052501fe14a807f0e9e108c4d981290ad20dbc31889269cbf108c72f412984c204a23a7c07f052a18c43a7842313660dbc2c28af30ac21a3a579c52d15e6147272fc5611cbe14b4579c4fd09fe17623a7c07f052a15a62c294c080ff0a547be86310ad201fc3a78b22924f17e452783ab06ee1304579474f80fe0dbc14a45698e9e18c403f82950ad231240b090c5124e1b7442587d9075a48d41ff8aa31367192498545698ad21d3e03f83a9075a18c414a836f13661d3c758868e8e9f0974870436f91561b44140920d09a64aec69592130e9e0dba7a2c1190a860cc22b4c16100fe0a5435a86d10baa0a04455920d1a5649f42698069257615a25ffc649179716043d949b3936609747a247f38a7a1e3a03fd09700fd17d63248dc680ff0a54a5f807f04c209742fa86310bf117d614a807f04ba52fc318868e80ff0a54a5f863100fe4ddc40d85f48bf3293c1d5802515e501fe14a94bf0c6201fc1ac86d307521a3c32485f90af20ffc7a28bcb246a1fcc42991150bca2ffa5e5c6490bf2109c8658bca9e8b19242fc842721962792347c3ad0752009453a45f5967208145828b2f26b62d322ecc26304a600ca198c6dd10961f643cf868f06610dbe2ea86d10d6a4834311844706dd175e08292a68a5b17d42fc86ab1e8904a62fa852d0bae1764094496b8c9225aa865c6492292510c865869f0bc9030606080cf09d90dbe368927d257601a41b750e9a20213b2873c4fb0a9e535a870c08306fa0a6286dc53f182d432e44588ef0be141e61a0900d965241927cdc45305124832183cfc120f241fc80690392042423c7cd8306a1930eb45a650c7a8fa311a862cc490a86284a715d0f51c55430e510853f140542ee20988bca1632b341d58bfe91a7234c59b50ad90320d921a9c20907b104de1b5831506a6056407f8338825304dc09450a38b0a1aac4a9851e8137026c0684717a84e147a222c6bd0b12438a106cb0d0a8627020a8cc8d0a8a286203fc37702a21574041871700fe4a6c10680d1088a4de214ac6330529425e2ab878ea12b0fd42334129825200ca14acf4d05293f6e1d4937b17c13d361bb866694ff0f24255c86924b50a5614a8631198212ac59b8faf11a70ea45f544ab8da20dd418a896f1fb60dcc9bb828110e20d9c1b58a7f22390fae041812d0aca520a14ac2950c6225bc1f5937710e2100c56083ab004a4b1a14ac8d30c623d341bb9095050229fc36893bd1ec2112425586a50d5a177406192bb099a4ce4118807d052a24ac232509591a63892844c127003d40f657883ab1499404635e85892021234e1e0863106ee3ebc66c8cad0d7a16244698a2b0a8a4046396867521c5234e18e88d3191d3ebe1e08377277d3dde69391289ec30a04a4a48a5914a4dda7a6cb4107524b1a7a2c6fd0a3924de28089369e0b3d3482f42118cfa0ba407382109d630e247584ef5862e0dfc728480f8b0e203a4bcc7a728e515f627d857d22fe153c4bc4eeb8142161c0e74ed38e1e48b275ec37f23493ac638791949d2315fc86446058b0e1812733c2a125b1392e43f82da9c2b20f428f4dfd83da05726bed0571ece41846be904e9b6f05a40ec8d3a817b) (q (ReplayFast.packedGroup 6 0x194464d4a89819e3b5a40eca951039297699b8ce694b718b42e38f1694af4f7c36d4a1da14650ba47fc393235e375c069822d00b60fb447f88d5272d25e61d48204929f2d5c5ad8b5d0bae2d52444d3e916e91e8e3d1894e8d07136c30f94c325e61a0c9a282eb03ba451a0a7d16d2542044c0a741098b9244dc08491788e3b25e442442f19bc615bc6e482f10e3904ee09d81108e47222458645e98b9217a450e872294370ec499149c3937e14fc4e2497d8d1643b2497cbb109b62f1a477c133024e23ba468cdd711a2034a469c0b904ba19244be82dc916f296c8b68a5c8e0f2dcc5bb8b7d0e0e2dc244bc6530c124c8ca2c8f950cf9211e5fa87531779207633490688f43194430f4755814a0112394c6a32246110445a471387524e3a084c23f07fe0422370c15d1d8a4c349a4436b81aa0daa2ebc53f0f41172e2c3881c82570394095457da1ce15f22ccc70f0b95145e28b85d68a031c34a2d444b8de2225a17dc39b05f50e1627e89c284df0dec1374035809e00d21b5c043116d0c4e323871283970c940e5420382e61d52098c0e32811001e0ee8006825f431464c412b83ba080a084c6e10b322aaa064c0c906ea032409781090256112c28086cf0aba14c2095c0c9025e0dfc6d3808302560a82064c0c90a7a04c4064853d06fe1b5c3c78ea50555032618980c906d50c4e1bf910b070a455402f837f01621b5c1894373a61a4cc40ad436b8da20c54140837322320d9c1b5812522391a965e1854313b918a615590668c174a0c31241f783ee21a22e8c059086114166d087e910a1054e225913481930c54368837305020dac20181530191102629e85c305550e1622185db005e1b3c1c28dbd275d0e163678c4d22a10c4e2b69066843f17143568deb0bd504c622486cf0c15048ea5a846482130e1445a8122816302c408480830712081c7588130840f097414c413182120e240588131042a020c03f863121ea39ac2048207043e04846918578821302c439485810e1e0424a2386a51969042605881310e52397c084909700fe1c3c36b86d50ba2160410e8e01238e33bc4698505062615e43778bdf108e18a403e8292908f1ad41318847257e0fd45cf48d3816204c439485811cbe08742e88e0123d23b4a2e8c70f19de00842e847298c620424058813100fe43d412e89b3188a108c3be82950526117c22e866908773f6479c41098162234c0848409017239ac09885d1027210ec6c945d1821a10ee6ff925a821b08742c08a891b25042646980b1081202e473581310d6a01fc36b80250212525c8e082530dde04340198327088624dc2b6846708c645ac06092b8821b1bf40588e6b087604340819480887702c473586ef004a175435a892f1ebe108408b8a3f263a10ec1d683a9202229ba21dc5d10409108637e86ef0d6216447f24109816202e401284090baa105408480330bb209ec210823d24fe4b52084c0b107fe04c405c88d3004a264c03f89270d8239ac36b843b0d5e1a8c0868103021241ec37e9257047e390c1558af2887702c40988e6b07fe02e44698025132601fc49386c10baa1ad4497843b24ae1bbc7af8729075a0ea452b8a1a887702c40988e6b0172234c49783ff004a264c03f89270d8208fc21d8af38e520eb41d48a1b9e8a2692394c025132601fc49386c10e524a8458e4993932629141d58ae893270eb47c8443b8baa1ad422486cf275e10ec2818f9b04fe186c95c875f0cf61da2497c0250dae48dc1d583ad22be2be2469c0b1081202e4098807f0846397c2c2911115e6525c012853d047e094c493801f0d82044c36e884b10921e7c84d9387147e08144b083b115d5211ea2485d8884342d493f8624816302c4210880b843a1c3c76983c3078a21a488d44218c66108405890971c4919162b0878e8843017c058c0b100fe18cc3188b93173a19140418389052e09fc2108b808c8b01fc3198631173a202c5d1901117111816041812b1b4e0e14322825f042a211c150c15f0b0e087a058c2a10162020c03f82150712338c14b82ff07a9053e1ff86048163053c31982a10d82020c058838907d608541ea8297075e0f0c13588d3084315748a892b908410cee557896081630a84041814f0c660cec360838907d608541ea870b052e0ebc12d824f04d6373405888d38622432c590414f829e0a8238bc83d125d053e03f814e8c8316142a8918b21721c5c09384131132263401982b1074e070416d439585ca213a150c2a10c6618c48618cc1195a18c4319901119b10a86319839514220a843198993072a1b0478986dd1642212c3ec8c8518f618cc2038c46872b18cc4c98f13072a2884518901114350e56367844900fe0a8431986c113263c4c36e88492136212c41487d9072a19044698c9118a232cc657940f0ca62584277868b0c7e0ebc29d829b23ea0e92648c633080e404463548d38c662cb43199011168d190662d8b3726f6328a1cac6330d823c4c19d88d3072a0ea47ed8bc8872b112436086dd109608145898af1165a20a43fe87d90d823c3427892a102260c3c1ff86050b8a2c0c9d784712152193c1ca8640932744444c986c10dba212484d91110c6639346488e511cab50d464a4e5189e63252726d11119090cee012903c854301fc36b9155067615b4726919f0c660a82726cef500490a8603f833b06fe) (ReplayFast.packedGroup 6 0x48ec0898261047e06cc03f8f37152a37e42958860843f2a5414f41b385f6094412f802b024a03241e3813d04b20f24369813524760ccc0898261047e07840d9821f0d5639442ef421f8d7227fa0d9c53d075e1ae42948e53277219a48f481b321e213a46de41b3843e2a5479e81b310e1087e1c186d91096214440b8727043e1c020f0c669014904f62248f61050218942ed82310cdd032601586d3024a0bec199837f06ce0a241eb86ed01920dfc17d802b0da60ccc1b383d70dda0f540dd8259038607e414090b3051209ac1b4826104a21ae429e85291ca6177c1f7846509ae0e34015923b05f6098409a811304b208fc0f0807f186204f42c541e18cd20c1c54a90751f86409c7b781e1207d0c1e18383838d7a1afc85843078db2212c4288853102e1fb4403821f0b5a1e346608a79198d06ce7188dfe8193094435c88a512564252036c543145100ae17d8259004a0dfc2438373026a049417d825904a201b406483330226098435c83831cfe0aac36a81b308221a341c6890d151247a48068d29014a0fd48f9830703f2070c015839d207241fc7b6908f26b240821cec52f066e0e7487f8852860f0c1c19b9066871b0f5c1fe86ed23e506ce35c837f05f6094413080c904b204d42438373070639fc1558125071a2a248f4900d1a5202943268e2507ba06cc37b92ff039d0e3609a82ab02260f540dd81c30cd20aec1c69035203a3dac8398af310ad0e3615584af0a5e0cdc7ac838c895f408481c8fc103c23db21fec58706ae0f540e184ae87070dfc243813505f60964128806d0192044c130823f0a7a15b4386919b07062dd41eb86a10d3e1aec0fc845f08b20ebc1fe846d116e24bc64a897d067a372c40a87db2362327a497c92f14b922de52d88b7191929768c88e8c94b7331c62d8ca32322362a4bec5a9101a42c440b8dca925f3a342b98c7c916f15cc6528c5d18fa362a243c2fb04b2009424348719dae30f2380c7010f1a20fe32891a28f1b2fd41d58ac28e0319f48998c3709b6331a243c2fb04be0944392806d08820dfc243883f19f214ca243c2fb04be0964128872500da110409a80c904c208fc1bf855b090e21c41d7890d19f23cf4380853b0d3e1e32380c55b152a2a24694846d1eb61c0431683ab17f921c62ad853d0e4a1104089823f07aa07e439e853b0d3e21c48ac84110b1604f454583ab177d21c654a866908da3d6c380862d1c991c068498b8114b9162e2c5870129862034295c8170fb214aa380cc41184a38dc609458b98c230b46628a5b199514ae637852b1b9628ba295cc6f1b9632c4662917318d1121e29e82fb04b2094403681350192044c130823f06fe1c0434f852b090e0ebc2c5478da2b21c1e22f82968b1702c41ce88492136212c3ec88171752162a243c53d01620e74429880710961f6440b82bb0cd21104089823f06ae02ec1ea81f90386121c8ac83ff082217bc28a8deb29863032243c0b1073a214c40388510e4e0fb424384b109ae16b433e8e7319a22fb46648af5172d121e23680b10906033c14284868e030bec128825f0e4a01b4220870119f214ea380c37f26fa0f522c5c70712fa452a243c39d1096214c3ec880728c222dc24383ab0b5a2d6a243c8b7075624bc5b18b5b269e2d62064c2fb04b200948aa837f23521ae417d825f04a20ccc09288710886121c155856d06e61e34064852f1dfa40e4846858b0cee1a84847861b173a1c045c2458b88860fbc2c544878e4a1b3c52c8486996b14bc8324447888e118a638ccb507a9314e79a8a3c8e0f2ea4383497d9b9617ac4be8c708e0f4d5c38390ed22da1a2c2f58cac8e0f1c1c62e932918a5128625083fc98df32dc8b68c6e8eff3c847e681691f4d0cde19b833d0c5a395219ecc7d19350cde19b862d19090cde63e8ccc8633101450442fb86fe0cf419b877f06320a4417d8fb08a5f4a7465042fb8dea0bea18cc37f0efe0a448599155066e1a8c8cd8ef5055615b49bb8eaf0a5e0cf40898ebd06fe1dfc14890b30d720cf419b86a90d461ab418c93771e82466c22194b9173a03241ea81c31ea62a9a77ac37f066e1a8c9bb86b9067a1aa435683191d5e3d0418d86af08820a4477a8285019650ea77ac6a30d5e2964a5c413d9dae11c4559813d19613b5e6398ce114b6336a75ec2ab0ada19a475e82ab0ada19a484890231fe62a54163838c9d7b02c454a8f37253a423a757c37f05310e368818a8f21da0e3454e4e51888214ea726cbfd07562b2a23ec47d005d305e2a28c169c871a8c3578e429c4b07145ee4dff87562fda6f5cb9317d6330c55b8eaf198d36f626a80d085eb0bd417690269b4f1bac769875b973a02923a6c1d703b21d348a9875a805f4e640178484926f3d7c49b803299df3f4c79281691f5503ce1ee80f307ad32d60dd92d099234f041e08365a43e0d9209bc281026d0bee1ab83dd03860bec16d4c7b8b0612ba015cc7b192205b47d08f4f00563ea2648cf6320a600ac8344c7ba00a05b47cf4c4d989a17fc3009058989b3ffc2fe900a87070e0c7414c479fba3cac0b48fb2973f02c48334137862a1b441b383c9062a1b4409b4b9d86063df25c0d1b322f12dde01c803700052dd614b890d07ad2dc684990250c724202586c2e9152120d6329883495f3418c82d8639202510ee21d9091207619e48424af38ca6)))) (q (q (ReplayFast.packedGroup 6 0xb1e438813b005602c436b8579078e0f041e4914f0cd212ac2fc8359246e182c81382c71fe915e609d837704ea009414c80bb06ae01f42f9857925d603fc6bb94808b9b21a42e64871a1c204ea305c1890cb2194430543658da60d9242bd1211cc60af40168962908f1614010813301791ece2c28e7a8eff08141d48c028e4b1c9410245f9804a17e23aac21d0b02470a2fcca3f23ba17e2380c31d0782198c87583648d530c7c69240c3a242510c8a491c901851a367ae804484770f1c1e0823a8cdf214439385f9804a17e2231c3c12391106e1048f8e86374bfc0af413b805602c409d831b0e0219bc20d8ae108c60ea45aa8b5b16c611a6935948688c71d54354441b8c921bac20d443b96c225645b1431b82761c04324843b005602c43bf84630636495c1d4846888c700ac09d80b108761dfc57086df0d521a3442883a907fe1c9ca4b84628d1b1b7c425885110a61f6439388070d520ea45ab88e316aa2d6c472868c8d532b5c3548ada8eff04ec3808649087602c43bf911324ae36845ca885126be1964393867d0b3e0b745cb87a185360aca3bfc13b08761c041c78649005602c436f884b10a2212442987d910521c9c84d88070efe1e8421694592646194c17481e91c1219f416e83bb01ce12e414d92531c9e1c6c473847111e11e865cd8b7d15ca2dbc48289031722101c341477f840a23e45bc88fd16d62eb45c68b9726f61a0a380c13b087600ac012892688771ad42c0870f087619246e391e31eba1dfa21dc21d0e1e04ec01580b108760eb4102895915c910ee531895914cd10be213841511a904ee3d9813b0846051a09dc13b0f6619243808c450476030417e89b30c921b5ca2191690d561a7c22f808308a610ec29882aa82771ecc32486eb0276106e1fb8147083610bc34782b105b904ee38087b3017231143be89b30c920b840468c45053602e405886c10db621243d3884b0fba0afc1ff813b05661e8424b849908e2136c65247a18a42212484d88510e4e249461d8c29181e14fc44b413b8c920b8404e8c4505621bac360802b0d6a08141868579082a510c1488325036e23543558d0b075e072409d8346824304840e6468f8b0a22f4019851921ed17e62fc83a9075a29c43478a770f4229a23d9c0b100561b0438086db10a21c9c3d945f9840a061439487a10bf11ece0128a3f0f660ea41d68a7114ee521c94947b3840a0614a4387288e031fcc2c086b50e0219247ae8dc70f661dfe3ad80448e4b0eb43bf470787562bb2380c629043a1c3c05886c10db2212c3fe87d90b0200ac38083ad043a1c3c2c0872512b22ad4546870715351c965588a9726f63ac44da4701840a1c9438089590e0e2c2a3fac959147d051e2c2814711de4d323edc53f185d1e361d48a6e8eff0ea453b47558b0a530458b94748e53290c1d58ae68e4b256458d4707a91229448b6470192b22cd20c2c18514951aa697e8ae50db24424a43468da46a1a0a234cadb15ae2b7c102846915b119be05c86490d6a26447ae86690ea9193644b82048c53108c2b0852c80db14fc036460b8a8628ea302c5430ea516362028aa0813302649b644b189d212c22c5c3ef154d14ae8d08d7c895f30d4658847119b51036023840c895308bc6bc405380a65202250c54522ad121e5c98b730ea62d9a23ec8770d0627b2234c5cf08d111ae2a189e088d3194423884db12ad118e5b08b5b16aa1e845af443f8162211c5e643fd970a1b1c64c43ef953e15144d5425188c6119c2648250873b31842028c2c871b158c88b4383884614b21bfcc690a8233121bac0330e4a03fc29a43739e763dd21b2c36507450da63bf8b2884cf3fa413393628673171c307431b96562d6a183cbc30a7e2f52182c6c10ea50bee9a2858d0e590aee20e9054853f52f433f425f93f6282c2eb8a2884b34484305423187ea08c473740a3814602f20dcd0671f9a05ac7d340a3814602fc0dc41898312194c99f425181e213b20c4d32d18e9055e5ed83ab154d026e04d8f36827b0d6451a40c9a1d60a5a015c02b06ea032209bca9520d90326302802a813718c43198cd880bf079c7de402b80be0dfc01583390d46466c18d82fb04b225bc12f88b50d5a1aa435791f904a21ae4064809b151204dc4868d291d4a15b41558297027a115c21d413da3d206241e8813d0b0e43a421d413da3d2520405e8bdd0822128209bca890d5a1a8c2218e7681370dfc015896f01920dcc19c86a323360c6c17d825904be22d48fc82511d4a15b41558137013610fc15d866907aa082410c80d1060a0a2483c409b8ada0f5405d820904320aec334809b019e0c14144846b08ce1044060409b8ada026c05180bc826f1ab4351844329724b5473b84cd051211a2064c37f00560ce418d82fb12de097c45a8441019204dc35186af16a103261bf82fb04a2097c015896f067222d418d87290d46110435686af027a0324142844107aa1c1c104821922b211f4068413d819604de0ab92768193110452c93ae805700ac1bf80c9078231c2064c135005648ec064856d055604f403f837f026e098691d881c827b00ac09a80c9247615b4155813c836715b4314409b882213a42318dbb087e026c254413d86fe419a092d0ad07a9032601582fb04be094406487250fe9032629e82fb04a2097c015812501920f1c09e83af026a) (q (ReplayFast.packedGroup 6 0x21443938421128225146318b7d25e6530c787861f0d060c34263813f11e100060d0843b04760a3c000854507d6003c4f789bd0c820ea44ec400f87d63684428872709b6521c9448628800306846d0884b051e08ec42988071092426c42887270fba1af415f865d0002003c05382a70c823072053c3a9014d0a9e00781a1057e368442587dd10a21c9c4298807051e212484d86bd0cba000411d87a7054e0c341d4834912120bec5dd911117650bee6d0884921361af432e935f0cb229f49ab81e91692137c1db9142854f0ea45aa400f83420afc6d0884b0fba21443938853100e0a3c424909b0d7a197400088b911761932000d2f329863c3c6f994870c3e16242c780e305d60c248a187990002003c93d884f08f63752147c23b0b0a3684425881710921af40d0843b051e14f4153831b0bd20beca08431b86360fac32085f886374e4c153c3eb0d510a3e21d8da11092426c428872703420afc1478923124210fa147c43b034208ec14782a705f6190464442a785f64e4a147c43b1b42212484d88510e4e068415f88c51192193211dcda110a21c9c42586d708760a3c11d853d0636151429f847d054e521c503447d8106520c0899107047e186218dcda110961b5c18d8eb5054e302c1c482150e16436c11f8e270226186218dcda110960c1462f82fb9b422144393884b10521af4838423b85f60e3c1478da103420afc21d823b02c20e2410a83d5075e498418d8589014e308c42487a710964fe420b806300ca0d0c475423b871e368442587d9057e0c6c11d80a708fa3042053cda11092426c4288727109620a435e842d28ba378c3d88243112e029c239447d93ee101c611423b9b42212484d86bd0cba214c40388510e4e212c3ee93f9290e24ec11d431b9b4221243d386bd057e1784243830d06923684424909b10a21c9c35e831b0ea6248c21fc89718550c6e49a889718bd0bee14781a108760bec1c4821507ba0f5437a83af24c210fc18d85a11f9910fe6d088510d7a17841d487e9087d105e429880710a21c9c42587dd1be61a0a17dc2fb0636151429f83a913b50bee15f831b1b42214c40388490f4e426c428872710961f7435e85e105f60ea44a7830d069208ec4848897087d08ee20b8f0f1be6187c97994c3047611f218dc6050c150a3e0d082bf11c6368442881a1071208541ee86f511cd08ee175858f1971068621d875504760ebc21d8da124c24284428884910a6131c393909b100e068447d874b0b12163c14783ad135a2a0444f889b0a8a197c7878cb929850a3e2c48f99262a444459741a1847610ec2a48389042a00940b08da110960c6c1d685f30a7a33f40418e270342044c6e6828f0c3117ce1d68da110a6201c42887270d7a17cc1d4889514d2224c34145f395261d4c541431b90e20eac4da831a8a9317cc012831b075a0ea44d28a690d1229aa18dc8710e520eac20b8ae8847708ec2c28549025a155418d87b28a9310ec2a48755804a28fa2a4c43b004a1522354c53d0b0a51d427d86a90a391d2e3a583ad153e504c88883ff23ca2ae23a5cb1f28261aa688883ff154915262a481850a8a1aa449281848d530eb41d489a48a93061435483ad075229bc2a48a688d53061439489270d52290452485891d551aa61d5854915d908ee21d8025047517ce35e86d7246e0eb42f9423b84760e244ba423b887608ec39289910d52268211dc23b075a23ba354c3a910e110ee387821d267a3b4c4ff87551d62160410e8ed30cce1e0c1d7870f0bc2496c8e3878f08c214f42ab874b0dbe3774424909b0f4e202c505829304d628cc4b086a9075251cc21d4a33840a0ea421f4a0b9a5e4afa405cdfb1d7e34746db8db28f071e0c3c281cc8eab202c3aa49ff878a0f0c2554755843a1c3c99e8ed31d6208742c0878f24b613ac230875503e60f2c17f8d4b052527b640b91790efd1e8e3d18c3e93c3444c6a18b86936b2bbc29f8ae89357040c19349a19b42212c40b91790b92214439388291482194c216946b0486526c33e49919b42212c40b83ad040a17248bc86bd0ca63d1a4bec73100f1144e202851287df0fbc4b1c3ad28e924be425885110521c9c7a149258a8a00ac47ec9a111f341f410248f185d6456a3edc7db182923be59f8b1b0bae2c2a2f9c9c31d6a15142f948e78fd20812471c8e3040923964428e4a91c7172401592fd0d521b6c8578653085a212c428867310521c9ca35867d0722089ca4d46a9939e2c6c3448b0a830b29c40c245dd8bba1aa2037c4fd00dd0a861c482a08c8313ec32048d580c636d245bc02b1a1122d63878ad4806b104c01a48a5839e074c08091e890ef486466448719496290c2eb8a448f4733442eb8c748c5317e42a291111465182e1d48bb68c0b3684425830507522f1a182c817060917e66448545142917ce5888605138917be3298f428af315142a4c4db088910862eb87530d822e6a182c4050f4508ee4dc8a67151a2a6c2a18304828f10142f7413ba91647ca051c13b0056051c2ea94970a22495c368944304760094051914f0d52105435a88af0842222a1acc3792735028e37e86f50dde105436885d50d6a152447a88af0a2e1084051907a8477471ca4b41478476108c0a3823b005602c431483830a7a17e2163c6ab11de507a11dc13b06ee0b1c32489b3188a452411d842f0185) (ReplayFast.packedGroup 6 0x49c16a892b046219a49dc846509ae04dc03f906b20ba0cf43bf41378cd214bc09b41e588760a6202ec1110d6e0d841ad8279078216140f2805d107a007c35884130bbd079613c83770c0a0a62088c377052e0ddc1ea923b04fa09a408882ab0ada410c8168f1d1f46037c17481e5028208640dd8fbb083603440e1808709664f247b141419f463c7419f83411f0e3be407c814082230ddc20d860b06ee09f41ab83d5022206ec0e193c110ae0b7a088c60b06ee0f5405d827d04d20a7414c825b0a3e148c2098451131a22bc08881bd0432034425987ad066e3c7c8228fa5205e3e247b281e516191eb682390311e42415c8358f671f4e3e2c17484c303d22a42305c377017609a414e82790c160a623d1cb291f3204646218c4e84d30ddc05d921f07aa07b40ac8021103209e419f829904d2074416987a3066e405c8228fbd1ba23e223d1c33f208e40647c58dd11f7d1e667ff84c3200d1e5e03f90a0818b3c7c8268fcb018a34ea3a9c687128d1d2e2578f5a8e5314f43c782aa800b00148e847258d564c6c41e470b8b1244348b64707931a0b6a190c6d306411c061c980a28d530a6c94746838d6a1a0a260d23b09811a2636c88510e4e099a341c6d124260a042ea88ab1a563dda32fc70108d51936368921325ce0a042ea86ef289d15d61ff85748c53169c74593428c1709a491494228c0b09a497d884688431b4421045f39bae034c1ff846d201d076e31b81db12ad15ce0018f3b059a3dfa2a4c62d1d2e19642b98e93102a205c179909b106e4d0c33e867f0b1e2592260c4c108d512868e986d30e010c86190931084df0f0413744878a3e117c291422d85be0b841168462876b15441da825e88fb0ed435b88b705210ed60998425283d0cf6675833c87670ecc1da896486a70f241a9447b8d561abc7bb442ba6ce144a037c06f117a10ac099852488f318b45a5446b88d6294c1d58af688d70eb4421444b81065312220cb3d255e2c6221fcc41080a31da1ecc6f707b110ee02b826888434f7407f912887df110429b43bd85ba0b8404e883d006a507c0e181c107aa4f048e4434f8cd213521a1c2790637093c14842fb88924de2153c2b124990a3e1e092e480bb027412d807d084a04cc02e425fa17611e209fc0a10b0e3aa409f81ce813f161c04f93208477161c75481cf02024a9c7a541fb836e0e9a0f9c24f04b642244c64121a4623642000c02b0001045e8b88c88818f0284325870f1d220874225834e80db01b4a3d400181620002059c5e7270d00a60db812080030004063863b0002031c20e80b3043208240fc8001018e00a41538853100e212c41493cb1556375c23684c91076350c8d783930536250c4618d8d047e372410293ab0bf24c0c4f68877075226045f240b38002031c20e800100520a9c4258aab08da3aa40898829235e0e4c14d823f1b921864102402980021d040148001043a08540638d4307de0a3ca004029818e000431d8001018e350c000874100020a9c0148725147e00042c38653047500a600087410002031c01485871676107412f4029973a37740fd83ef229e00a406381270266254c392945d047e02cc351811707960bfc11e80330886189208bcddd03f60fbc36c884b0e4a031c0008587005251740598117173a212484d8829229e0ebc0f981cf05f60f3c82e846d093a37247e382c112c22aa217dc7f50e4902ce4a98133024e2e7435b8623016643cc41386b0805300043a0800103f60bec0638507091247946ee83ef0db2212c40b802884bf161c12f81cc83f7031c8f5800080533a5c02485c72206214439387ed10961c94328904105663fa40fd860d05ca039c01483090f3a1f0217dca751645097e96f928c83f720a41d682c125b2081202fc1fb00be3e5a0fdc1df03c63e9209fc101254d031e000813f018e07ec2c382150412192c05082e1235e08fc12d824f054e212c40b9179040a186408981d104be06dc4a184e911a10a9e6d086df0db61b044f0425f902e45e4102861907524cbc5e641fb8002031c0508587039e07ec00080c70142161c32582e107aa0e2495f41fb9b8646ba063c0c7027e009410a825f03f60a3e51f89911342286c493425f804a1c92063c13f004a1c9406383af28f228fa063c13f04be031c0fd425f827e009439280010b0e1b7c11d8653147d08ee4258817239e0ffc4288727105215bc33e846d09ae4bbc25341fb8dae48dc1d681a19386150c2a28b1082931c1c524413fa7220002053c4a108d62f1a007c3892735000621d8001001e029c0a4813f0fb505261f581512222504c1ff91e5146d04fe29e91130d821b6c425847d04be15143448c62814f23bc59f93a30a8a273a007c0010342003c0538b0b07522f043208c20814f003c21d86df10a6201c42487a710a21c9c42587dd0002068415f80a7071e04fc97994c31e1e37cc30f84c703ba0bac071830922861e5c031806512061eb41de8342827f2e6c3608cd1226e0ffca098c8c814f10ec0d08001001e029c36f8853100e2144393884b0fba0afc09f92f329863c3c6f9861f0752131c0ee82eb01c624748a1413f88760684000800f0292029e36f8853100e214439382bf11c2237459f93a325e6530c787861f139e131c0fd400f887600040d082bf11de003c60a8b6f0f4617249fe84f1184d003e36f8853100e))) (q (ReplayFast.packedGroup 6 0x36ec4c786231fc24a0c0208ff680d300647ab807103f205d4802816f1ef6254407f80dd02c2088467c91f5066e032c7ff879900d10536015813880d33ed4028cffb00a23ff402c851902720ccc18b8fe10082398c7fb405187c252ec21a401980e207e40ba9005200e07740b78f7b12a203fc06e806102c201a40fa81f11f6a055419b87991ffe021c7fd8051003208e401983df086a479c8f682e91ff100667ff8ff71ae2053400c92ac82ab07c47da808703ea3fec0658051200e077418e831f115e05541ef82b51fee0bbc1cb8bd30ae240041f98fff0f3245d215ad39d056901a602886ad0d4625440b08e2d1c5e0884034835d063a0c7c1b685291ff607041ef8fff0f323ed4043843523ce05348f68ff705ee4a0c805466580c2077425c8f2f0e4249ca095c7770255124624887451a71197e0338ffe8c9b11647ff462fa4e63c6a305d3d50e7d18168ec8d4c81e303c42f2d0030ae73fe433d90088a57231c80340f181e20a5a13ac1dd200d08867e28f1b12a205bc67a8f7a818f031c110423b9b0e361437f4221843a0284325857f044209d411d41db8b92028425684d703b507868e281e10a01147e0158b128983097405144b58c46189c2698eb889570e4c6b491ae86db22bc1b643678e9a1d72158c6eb26ca44b205fc2b1095602fc7698ccb06ce2ff415791af187232dc672935b19c102fe158836717fa12ac33484b5017e03340da82091da6332c7758c3909da136c26044b5856233847698ce5199612d4236852a813f192c274809f11a113061588ed31996339454a908b0b1232da25acce51996466465b42b186ce2ff425582b1174e0ebc1e183c519ca1b142608cd719c215cc14d931f08da338428f84b5187115ce62284aa8a5712ac65b935b1872147e27480d2898333941588ba70d8a0ebc2558ce116fe258496d8861053620a42b784b5235e30e225ac471196d0a7e4b088650e4e4b6c9e2829f10690d9e1d4836689572b2c1d6836685630d9c15883a917f90ac61bb83c105621b4c01586eb00d6009c09b436780562d2a158c663279e0ac415f85e5063a4f041e086eb06ee0d9c54a86691d4641241eb86f507aa40cc17481bd05c23da4495828901b24144791830924ea3672243c6c70d862eba23ec02b040911ee1f1848f0f121ee404844798a324a9a231c479168910ee35f889d27650dce2b9837286cb03744994269875a09a2147c3c1063a0d94147442d826620f220dc0b12141103e36486e2868b1b141a28aaf221d100e12e8700876718bc9af86590cfa19cc1d99368877b04649a943b18baa1994051436981624c2219dc6c506760d121b0c0b108590d4e5bb8074848b09144e88b7b0a822e62053c3b1014e53641a9435b80da314a1a9ca3d076227a21a7c067011612f48f6434385ce4a0219ec1d3039e04049a343378a52056a17ac07f00010a76297800104fb464464a427982d605b478c41e58e1e1ad40f2427589ce4652134c9cd167a150458c426181621b6a122c9d113ad08c636586e6843312d42458832840f1d648c184c31c6a4a7a029cd2f00a5079632390aa81931334338406b86ee031435a806b00ae199c06441259036028a064c0c906ee48ec0d9807f0ada0aac341881c81930ddc211864d136619a40f2807f20de0a5c81885850cf21474230906080d703141bb828100d60a2440d80a30192199c09240c99036028c91d83771cbe04da035c0c524760ddc03582070192086403f8667036508661bb84c1024b48ec394856d024903261bb820704f2178428384230192079403f8f212032413c01e903101be01dc39887370f6a1e742078ddb07be23b47b341e5a4760ddc32f412586ee0a041304111814610a4a10406b850209f4062923b06ee081c092811100fe06cc387806a82230ddc260923b022104960628279084607940928263107a507a0f2ce5f050248ec1bb8136824b46ec05140c5800a03141e38a7e818b0ddc13a800480d70d4c2554005a4760ddc19f800500d60aac2b680c5268e03fc0808fa31f7641947cc83a90ed503161bb923b00d615b41558f8706ee48ec155856d018904461bb82ab0ada2072062c7a320c901ae002807d06ee01ac2018281115e10842c280c480d70ddc002923b0b0a03140938111024a0f240358c9100fa079415f834304be1184231866923d204dc03f900920d640c47d38fb720c20bd446a41e582220ddc002923b0b0a1adc02b8291047e0314648811308fa1aec1bb846b00fe1b6c835884b1f32186481e411186ee00140408585018a1adc03e827904fa04441e4835b06c20344093825f006608c423091f3069d05061728b6482230a2413c807d24760ddc1ab83d5006a097c1de81bb0386118422c93c1216604dc03f852a818b1adc03e801f04f2015c243401f907a007c22f851e800b0ddca62800480bf09144db400586ee001414b405d8cde1b6a02bc6a108f5001608883c107920f1c91d8377067e09e46e68057055615b48168f1d1f46017402f80051f91017e06f81bb038608647dd8f6301a2021c0ef803709664a8c17582e520d24a0c80a405da05a3e8c0a081e720c9015e08883c11b9a09e491d837700ae348c02e813304be146414c843b045a070409b805f00fe0da406240578d6e04441b0835b04f20f041d7923b06ee0f4402e81e50532015c41e86b107ee) (q (ReplayFast.packedGroup 6 0x479c16541af802a3dec00c852911e63e7a0bed0d1253e401a0a1c0151ef63ed478d80d5003203c47fe8d590406400c80284c9025716d427640cb8196118478d40cb82561cd43bb801904ea032a095c0151e623dea07ed1830f3234fa065cff901c607fa060c8c7224e345a056d4631d0e0862029c4571ffd010601e81ea802b17940208ffd002a3d5c0e18fc503823ed40eb80530b3a00640568f1b007a037494540ad88ae3ffc0208ffd002a3d5c0e18fc503823ed40eb80530b3a00647fc80e304021dd48f3852a808300547ab81c31f8a07047da81d700a6010422780ad015f117478d40ad8b3a006406e82010eea1ddc39080ad24da3f82056cbfb05a63fe47fb87991b9d010600a8f5703863f140e08fb503ae014c2ce80192006039410087750e4218bc00a8f570386014c22f85ba802b014c2ce80151e3601047e280d50032353439a90070eee40a202bc45b2009010610e8052802b015c7fe8053003202b4057900301823f1410b81bb1f6a114c8048fff096e01047cf81df01fa005486a814305c6123462680cb043501060158040818302bc02980571ffa117c0fc85ba815f015c22e8ffc815b036c22e900280af015c06c8ff880af014c2ce8057200a02b47cf80af08c211648018fff096e1242057c59d00323c6c6ac90030b6a3f14057925c815b015c80280530b3a006480380ad1e36356480185b51f8a077430240af8eea1c846a640ad8ac2055202bc7f300a7006402985e501823ff4057817d091212747ab804303023c6c22b81551ffe3e7c056809100ae1cea056c5e5003205f424480af093a3d5c0608ffd0086060478d84571ffe014c0aa8f9f015a035c69f8fc50f9606ec868812a8303353406a8d5082fb179405784c901e213b20bdc7230881053604182aa815f03047fe8053029a055478d803d200200640578f571a9a03542478d50815f0534057900501fe0604029802b180d02be0bd80af1ead05ee029814d02aa030478d8ffd200200641b540af81823ff4029814d02aa3c6c0e18fc5015e401a0b8c2e301a105368008171029a40120b8c0c11ffa179400c846108aa3c6c7ff84bd1e5905367cf900101823ff42f28019029a115c7ff88bf0f8e1f2c8fd90d109ee3ed40dd81c11f8a3d5c02180d7253105367cf9001029a3c6a0adcf1b003201e20a6c0c11ffa00f400c836b1eae070c0e08fc51f6a40dc0f540c18bca006422e844f1e363ffc0a68f9f2182400406088bf1eae1f2c86881c1025505362f290c100a617940a68fc5089e3ffc800845d1e36116c802900727de228a0a6c0ff00b205ec0a6415581fe01340be814c825b3c6c00c8be280d318b43188a2e80a71794096815500d240040ad805300325194506415b9ffa0f8c2838019217207247ab8043091e102c3dd87c323061ce445f8d4d1ffe115c78d415993f228e42388a1e80d301a480280192012158c2a885650162285a034c05309920554283853d08fe0fe429c83df0a3a3ffc00c81c500d10556860845d1e36113c7ff8519200a141c800900707ce00643d780c11f8a070c7ab412b89ee3ed2060d4b11a99014e096805280d33f143d7900680af081c80340539a8600645949006803b13342764019852e15cc8018461200a15cc801845d1ffa00647bd850d00a6401c2ce845720123ffc46387cb0f7a02c42a340198ae6400c00c8fc500a6401c0b0845d1ffa01340dd845709ce00ac7da8fff03c6231c00e87c7268e4e348c680f7217e015c0d740538ae6400c0b0845d00d23dec026845700563ffc00e934701fe401429986e90699007600c8fc503763ed47fe83e100ce014c7ab8043010a097ca0982231032401c7cf88c701fa0072034d0050ae6400c22e8ffd00323f14078811302ce14347cf81ed1fbe01a42c381bf1f6a04ac80080c1107504ae0298f57091e30242b8900680d30584089900502ce3e7c02981d1020e47d414780bc80a715cc80180191f8a070c7bd80530912127425190011ffa0f8c0348f1b08c2115c8028fff097a21ec92287ba80d315cc8018053093a4004252848900323f140de8fb503863dec07d81c71c5a38bc0348bdd200e3fec7fc84bf0ae20ba406f871e80a7014c2b9900301e240247fc84ed099a19dc805405380323f140e181c7037a15cc8018e2d1c5e16dc2d8805305210336291856c81971344800406983c6401a02bc57120010106229845f1032145c971401980823e7c00c8f1b02d64014028c4610bc9010600c8f1b00823dec0b8900508be3ff4803846108b2400c7ff82cb02561f2a020ce2f1c5a058400c8f1b005603fc9a3804103f2401c028845d08be145c80190090b76168c02b91bd19f20f5202bc15b18f20e3403f943319a5014607f816100323c6c01593471c5e504c035815a8083161422c84530a3a504c02b8386803307e40b0807102de05d44a88f7b200a03fc8038019008214a419b8159243e10840668fb51a2636ec7fe900108aa15c423b9002808301c40fc8175200a1e647ff816f1ef6254407f80dd02c200ac23c8ffd007a36a469f401980e207e40ba9005200e07740b78f7b12a203fc06e806102c21abc35186ad00323d5c042803700d20d7418e831f062a3fec23c8ffd00823ffc3cc80cb00a235dc7da405181ba0142065c2e323da479c69f404181fe38b47178529243e3ed423d900107e6) (ReplayFast.packedGroup 6 0x28542c186471cd61a24509417d8a7a02c42a8856502fa21e450a86bd0db2212484d865d109620a440b9179015a1ec4a2c860912c241f426f82270722163c3c9417d8aa2159450841718a7a136c2a88565016202b450a415b80fe1b7c424909b10a21c9c4258829102e17248e791791bc608fc9bb8143075a05c42f7815b145105c643a889713f5056e4288727109620a42f7888d082d050e0a18187139a05f40b889c68287050c29e878f0a7a26fc4e28e7f2411050e0c389cd0162273c4e686bd028626f443686d910a21c9c0ad84170cfa0d2c4e24143830e12244e6817d0286271a0c3d1051381060e2a98b3082fb1b5c000817d139208142e489cf06d208fc9fb417d939e27349d988510e4e212c41482050b920004437886d02fa198415f863f0536198c1d989ba82fb23f44e641718ad227020adc9cf0ca608120a7c70f043a25641024143937a050c73589c90d7e053c36c88510e4e107c32382050b0e099a0a7c14f28ea397c106414f9cd6272435f81430db6212c4148d4303422c9423691b10409050e3188633139239ac4e3412d878a0f6a095c2ab1f0d03f6157809e81f7194c2c3864b03b503c622486cf0a764a9472186a70d5624da072d44d08520b1a065c6b50be9030615783c3074902de10280b1226d02be1d79200815b194c4d340ab842a161c05081cf07120fc48d7407589e2053a02ec6bf14ae183a02bccf308c5014e0c187331bfa042c9b5403f822e327200cc053238a0e2c386803f15261b8c00c869f288e316a029cc6100a2014c0008c5a80a7318401f8a93098200fc6df8a9280a3318462f807f067e24c449a8c631b420d84329885111ae1e5c39381e905d219f425c80e70e36494c1dd83a900562c4200ccc5d18c624c449a86590c5a00fc00c8c6100021e5c9af8f2926d210ec0f4885105ce21aa01fc02b28d1006662e862d0cb21b0c015850116220ebc1d4829f18bd005679f81ab2859004635f848680171afc058805c800f001c7fe803f089e1792003c0151ef6014478d8039003225f400a8f7b00a64014286801900a23c6c003900107c600e40088fc50f6a459c205848f1eae06f40058d1680a700fc22a85e480a3072401fc0111f8a001c80080151ef600647ff84bd007e1794028818308ba3ff423090051fbe143469f89fd0f8e402411891671412345c03f80f70e65014678d80151ef600e400390011ffe0064a59403f9f3e001c8008fff007e22fa020c39f239100fe00a8f7b01f200640be87ca8023401c00890030b4603940039001097e00547bd801900823ffc01f8ffd008e0f8c24580ad09c23c6c3f384590f7e2174802403f80823ffc00890072006168c0ee80151ef611442299005007e3c6a020c011200e400c0ee8007200200641f380511ffa010480290870f961ddc6984051800e40041f390070022400c2d180e5097e122c27087e723ce421a020c011200e400c2d180e503ba006422f812d0eea0802008d00703ba001c80080151ef600640208ffd008e0144008846108aa3c6c7ff80dd00ea1c841a74011a00a001c800808b00823ff480384bf03ba01440088f1b002a3dec28683e30032115c3d78ffe80a302ac0288f1b002a3dec0208ffd008e001c8009007097e006403a872f0e6a460c3de8d3f1ffe115480285a11de10146003900100823ff41f19007002a3dec00c845708c23ffc7aa90048083015c80381dd002a3dec2d080af007f00e40f58cd50e8d004603080dd22820102005c0fb1f69001e0088fc5007e400c0728019200e07742d1820100163ff400380190eea1c84a318f1b0c9a002c7fe81bf0ee900fe0088fc50196001a008c00701e200447ab85e5099212740954011800e0144008808d00163ff400380191e36035401f9007035e434439a9258807f3c6c0058ffd002a00647ff835301fa1cba008c015000e002c7bd80110bca118478d8ffd008e00640c08489028500460058ffd000e00547bd801900223e7c07c900700a602dc7ff8799007d02de22a800680a7001c0088f9f200e079c00a8f7b01f2018c042800b1ffa011c00c80f12006036c02984b91ffe133c512845905c645040ad4053896e00fe94f87610f9e34fa005c00b0bc9004608381868017116c003d0dd200e40147ff80151ef6001c7da80fb007e3d5c00c80c1002e3ff2003d007016e400c01f8f57200a11b400a8f7b0032167c0de8fc503ba014c07282010eea1dc48da87f71b063e7c0f880071ffa127c24084cf0cbe071a003c0e50b3e00640ee82010eea1fdc3ab877108da00547bd80f1104a002c00881c702e2001a05bc03f1eae401c24e84c9200a06f47e2848100a7168400a8f7b00320f7c1f683f31ffa3ffc28680b6807f00fc7e28053200d00fe236803f038a401a01fc03f0393115c2f2403f9ffe401400a8f7b0032179422e8ffd201214340e48f9f0306401c46387c70f96459c3de803f0a963ed403f91f483933ffc00a8f7b200e360c06bd0d3118d014e23681c5200a006406b81dd0b421794100845d0eea3ff48f388c700a5071678d80d5038a40020e3c805230612e42cf90010032133c2688fff201619d4a7b86070cb2421c2a6865b0db616541f4885921f507162f280151ef63c6c01c8019038e01d43979183218207120e3c0151ef600e400c8489093a06047ab41c59ffa231c29c8ffe837f))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c7c3923f136220b452641038f1e39fc97f810304d248fa06cd2ff01b205347c3923f03b504766b58d6d0dfd0416074878f11a639fc06c814d06c632d206cc0d90d9e054a074c5850209036603e80330a064f3205dc035051600ac1448e7f0efa02ec016823504ee036415f82dd05b6311437e83571a4603a40de8b3b0e661e3c1d388e5096644c40b381c920ce045c08e41679f063e047c38f731ee20224172814d03be018c7ef914308ba039c7c2411d9f16419c7d38167037e2f6a06cc2b7006a0a2c06c80010f1e2e7c789811d0645036615b877d006a0a2c01582891cfe03640ce83151f163e0c7c08f7905823cca18ac1c903b63fbc81882c12031036615b877d006a0a2c01582891cfe4bfc06c81c900263d9c818901922760e5206cc3731f063e047bc800314a6036438942b7817609dc145942b06ae348c0f7829586de0f2a05dc77d006a0a2c01582891cfe243414283d701760c04082870f261e0adc0928294856f39fc14a80011e263e1c0e49066852b02fc14a810383b6040a14acfd706b619647f8901b058240ca082c525009e3852081d2371f0d00d6145803507aa0d7c691804d00560a2473f83dd0e1e040c16e82330efa097c9a3810523020aac0ddccb5016206ca081c1bb0512049401a828b00560a241ee870f04d60f541d781030376000417f8295268e3c4c01682b71fad0a56144804d04be08cc7eb83231a864bfc0588012837700d4145802b07ba1c3c73f81c682071c3c73f810314ca294c55e8ad3061a0d142c48ab2820739fc09280010e1e0c545638ab71362293438e8830806b040c026802b051239fc0e18035020a145c09c852d09f613f40dd803304f608cc1d382db052a0c541bd8aa6852b004c02b8333260100d6145802b03861cf408182891cfe00d49a3878f005a0db43be8bdf050a243416d830106fe48dc122835b0026029c14a8f51017e196480f437f85b639fc7a9837f024a20721bfc31508d60dee0008ac1158e46ac539436d8f1e39fc8c087291cfe32d41d88363800209f483242138426328201ac28b0b0a1474209845d05120e0c3d5802b038639fc3c7803504f608cc16d8669090a0db41b1800101624174561436386c62be4567436d80260eb402b4103809a00ac35782350206391c0268103006a04e21b5c8cd07450da678a81751f390d7616c890a86a7149c3458512869f0ea40d543078a06274a165c02b1645083616d9121052505463f9811782a200ac36b817b022e0c4410680a3075a097467e420d9b7e0eb467e41178002054408b85c900561b5c0bd916f075a0da41d48cfd047e080c183415187d60544106853d0f1e00ac29e86d7064651d416583ad04ba162a0a8c1510fe617e20a8c7f30dae0d3c2e480b102a21af46d08653116244dc4258851165220a439380fb1e86305a1a7c58b0056258a106c02b069e431c000820d07521a94375806a869f1b5c0158125041a09741d68844869b0ea4590434b9f5a3c9c0b48fd4839301a4089802b00ae046405880bf039216148c583378c5a324a199c6330c62323a0e4c1c9291e00043188c6480d301a4515832b8c6602fa18bc11908550c56530800114c90bde1bc844a85df0814058917885870b9411390ce835706ac0c3855b13b906ae73f818793ba27a405889e90356212484d88510e4e212c414818713b227ac43989df13ce11c435e865328b2258431e8e4f0cfa19fc0f485d30586137426c8792835727ac6d089e8830f061c4f189eb13d2279c058815b03fe39ac59289e508da4ba20c3c02b13d202c44f581431b42212c40b88490d7a0bbc4ec830513b616144f381ab030e0cac0ff854f0bd10bbe4f480b113d6050c1d689a51b42212c41488170d7a04244f342e380fe1b6a0c3d35b13bd056e35e80b10b3a0b8c01581431b42214442487272136194ca4387050cfa0ea41d784d7030e056c47f89f482b700ac0588da110a21c9c424909b0ca6516433e859f02860ea42ce818700021fa4325815a85c700ac0a180b11b42212484d88510e4e1674329948707521f540c38dbf13e10b2e48a80a2830300dc0c042b581b64332037c58500dd0a7e319867c84eb0de442f4267a2060ff211cd4db06fd08c68be90de844301fc6d04219875207fa108c2050442084459e837b0dca2c7a108c231166e088410c86d7016208443258505167d08c610c80b91672088410c8c4524760a6c1598b3c844308641108b3704622cf405c8c450f422ce2118c21904422cdc622825d1339088658f8001220a2cf203ac7d90ffa01d210cc0250309084659e8b01167e1af4102807f0422194c59f421789f60ed2108c5c90db624bc05b4203a7820f041bb835707aa06f417041ff83fe2fac0fa802b030a234c201838b17dd07fe0ff8bef1cfe156c5ea41ff800207d60fa923b17dd07d603f833f121e24445f68bf106c23684329885111ae4284393821083c71964318936883af01fc02b81c903ae02fa0edc9b714a6046454c41d7823201a20e4c07f291d03d606884e9010203d20e3c02508d507161d689b6834306844db41718aca158c0b88551142d06fe1d4814282fb0ea40be41af86ee3a8403541aba2f20ea44f341a1875a05f20b8c5610aa2159450785650aa205c450c418782860eb401289a482fb00ac0a141718d7a05c4058817d084615442b2853d13de) (q (ReplayFast.packedGroup 6 0x21a2045c02b01164a843f887eb0fc21fec2498d6509ae036c067925b266d036e04592a10fe21f8424984d724b6334c95087f10fc2204a067d2a10fe21f8424984d7201e033c92d8210819f403c95087eb0fe21f8424984d721361fe499d81a524b6393c9e983a905360ebc1d281fe8117022c3f08497011a204c3fc8cbb19522ccc65f86530c7a15bc2e28cb1075a2acc086896a81171fc428792a10d161a1ca0b8cbb00562ccc91a8087197e02144b4886512c2194c1d4863d0e062f9c41781e904ea1f8c5c784970926204c1db80db09b2165a043c0870056050c1d6817d136d021e0d08087011636fc0ac408b8116033c14d91ae819f022c01580a10b0e021c23685c1027e07e451780d309ae017c5138a39143e28f43d892650b55022e0ac80879472017c5138a3d2332287a02fc08b019e017c0898a2f043a160404389f9147228242028141011a073c0d28a1f25c243f4a44414180be021c51789f91412101408989f9143e056488092e080bf28e4517821d0b02021c4fc8d93039a02340d2805f02fa282450f8159028105f60088a16828310146f7948880bf364c0468a39145e172404389f90056050c02f83a9030e091c0ac853d237e22d47ef8318810f00ac0a1808707260712043c1a1010e044c0a080a11b2505060158143069e1bac0a088150ff627e4043811303421c3c51c8581043a364c0e682d9034a287c1fb94891411021e11f870f0056050c0be8187010e050440f87a5043a20849c389d6810f05f40c386eb034200ac2bf870f043a021a0a0c08b145e28e411f89f9258a2824067c1710f1d022e0d0808b0d6a2ffa045c17d0355022603a85f3101a3832043ccab01424afa042c19d010a09840ce86bd010e00ac4704087833a1af436089050752067435f85211f5e067435e891e810b05044258087033a00044c2819d000206fc15f884b010e4bb435a80cf1152212c3ee808b010a25ec6ea8dbf1251021e414808b0112393c321868b0ffa021c045857b12e106fe0ce8001109620a40458089037e393c4c5882901124a3c2908e6b033a028c11f802b105202240458e4f116620a470487dd0f2a022c042808905a219e41d68495117506fe0ef88ac8283212c41481411bc606fc0efc3ad08f906fe42588290282378c3fe8087011622b44b38dc5127a00444aa40c581de03120a0c02b109606fc0ef820510961ff44cd83ad115a08644bd870f028108663fe808701164bc210bc25d0405077e414819d01120acc70489f30a4106fe4c2898b033a022c0448ddf04410506043808b12ce371449e814112a906ee0088018819f022c04280890dd618ac0678d35037e351a067c62b054a1bac05081bd0376010415e8045019e120a0ddc62b22a602246cc8f0b1cb506760ce8567037506fe9cb82b08377265c01588db03760ebc04580890752246c1e0899f12021b1498f41bb9da606760ce81bb12da021c0458089133e38fc40087f91c9e265a0ddc02b0ad606ec0df8e7f0ac6156c49641bf837e39fc2ad88c0837f022c0438dc50ffe1fbc73f84070ab621f20ddce7f0ab625220cec97f12b639fc29e802b1d4e25342a9855f0032220408c8e3a82cf00ac57d41539096205c177411b8056046c1d688f882370afc01282bf147d043e6bd8d670cf23622081c3ab15d503d610c8210802b0c2486b91f0802344440779413030600540008a950cd2350ca2080bf00220ffc15f862d0b8e492481f9083102a1f4c19c860d05ce22fc3e6879d0612039c11540158aa213ec08d81530306504c2118d430e96504c21184250826040c2a884fb0d6e0054298845301ea22f411a822f052503d635884a901ea0a4a00ad413084600ac09384130c820054087829b131a0b72087c10f07522d041598204806b490c17040158c82350ca09842302a602c407791770056155436d884b0f3e049c28d81130cd2104c2a886f502ce265400a81c30e7a082401a82170e0e0ab489888f6821f2fcc1598bf4806b2a241e6888521d20b6c087823f07524e1c5ae4015a826146c09386a30c821bd40b389950d3e108c2aa85511a8603bc8b183db042e0b6416b8cf9151208f42768035002a02ec5104167a582346a0a9c70f028315f48bf9413082615442e68599024e263410b845d04ee0a4a087c14304221514782410580662264a2541038aa203bc3758d430de242e4a208045151213ec9e68d29014903be077824f042d03be08180ef230a085c11b91d6820715446a186d309f61bbc378851d2882011498c83c9078e51bc06840f587ea449430b85de81df0c7c10b40d988a6117c70240bb988e09e41b440a7854e0092029cc57143e1504654404f817600d414580d904fe013c05383d5111e2cec02980f4814f03bc10480d100a713a4223404f81b2013c0818411006a06741458453017609ec73f80a723ea00cc08791810f1e0aac02940a78f1e0a2c73f80d9006a013c081819d08220a24229845d017609ec13f810507ae224401986ed0de6014c0a6824506b61b3c05383070c2a3b9a029ce7f00a614cc0dd410583de0e4c14a4103809e02ec13d827f01b200d414583d5111e104401980e9839a2cec0db83ca81b302ec01a828b00560a2473f827b020a4bfc3c780e902061bf41ab81d11d82036400080a31e2640b47f68f6302824052081c0e90f1e4bfc92b81030002) (ReplayFast.packedGroup 6 0x81e2848efe831b099c37d86f30df234742338e851d7e3b5401e83e1054a08ec1038db3031a0a1c11e87311b2d08f674280df1daa1bec34b86930d6e1ae43138e4129e63c241538e5d1a0e472c19f80f70e8608f2153c4cd25910a9674280df0d6a1adc1438193003a39043eb82bf1b2e03dc39891cb23f6397404782d31a9d081e76a81651d0a037c76f872f040e3c0a14ac6970d263f3a141cd67067e0d541388d6084f31ad435b83ed093610c213bc4cd04e70c04336427185ce09cc6cb42698d662a52133c0f304cb399475186771d3d03ce37980f284c300f401d8e0e84bf0c446494255980a194c60042518cd23a8a127c6b50d660a72123c669152a3a8a122c6b50d6e3c4c08d89a8847b47d470042398a8202262c48088846f162427889ae846b039c04b422f8ca608ba119c4f10b1215d4950422f9056218c3f2422b8172311435480be84430ebc769421996ba2bc45f08bc913c61b049bd4213a2da2c4a0f8c0012079072e015903c82e314e41284111a7fa0f9401e80790e5e05c42e98a2c81d700ac0758b230716010c1d68aa281d702fc0888c8f000203ac7a68c86822302fc0158b23075a100c55140eb817e07c464781cb04262e0c13382cb01d61e9442a826081d70eb455186490b0a044411f825504ca0ea49c3872517b2044c075941f1fc61a3a109c1cb03e2323c05f821315460eb45a78b2283970b2c05f8c490a7e07c464783ad154608641338dbf014608fc1d4833117b2044c08c8a13042a072c4c34219875a2a8c109c1c500fe21443938dbf1836325ca438c9a83e302fc165859d02362a8c000807f06ee326c1d48bd90782325c1ab8504827f039c25c813e83c7196431685c7067e071402e935f03c648643cb885106861fb4393919d23aa4a2425b80e7033907be10e895883bf521c57e40f186ee03c20e2c07f038a054436f41c580fe0b8c35f8da1038a03bc0ef8acd005643220efc1c500fe1b7c29e8da1005603bc50e8a3e838b077c0e2807f0dbe0b8c35f8da105f63faa0efc1c500fe1b7c6d0806c838b01fc3f986de837f1b5c5e88543030d06e60be9076810b02142a441b3810a225a0d6c0850cd504c604281308153021405441ab810a1d9a0d0c0852545067e0428964833b02141c0417d810a1c520b8c0850e21058e042871a82b3021491e4149810a1f4209fc085133104f60428718821702148a140f18baa1ad436880f1021617c437782811a4e483422185d8821717549ec86d101e23e6c1518415027a109c4578ecd00fe175435a84510f16042c2ec40f1827a01fc2ea86b50da203c4a4b92570a22105437788f527b61144229810b11160a0c25a85dc827b17549ec8ea10da2175435a88ab0c3a349c221813d08a6531209ec5d9292d042e08585910682067c043412b8b6616bc6978ee2820f19246df868c81e3103c37a925681d300ac3c040c997ce03160158de4818701f40a440b3965a0ea45f0407d875a1e32031c063197e39fc0318cbf0ab6320a031c06327e202c403e8cb31b7e01f42608cb280fb01f411f800104062fa203ec00100fa212c36f86db0872329c29f80ef18b101f640b91791979018e0158b348083010416482cd1c91010670182c51c0d007e0f688de803b1f5c19a8d1e802b041c0f8818d04e2487c2948e7080130054008800907ba1bb40208015009e013403e883d0e1e1bcc0158043003a14642308459003e3f1c64580011909007e1ea8cf90226010c031801f0cf63f32031d061209602c41d78213194219dc38288610f3e324c59380b31709007e15f867b010a038c7d3905700c6076425b8679228641bc17382e5000e4064486861b073626aa00ec00907ba005403e804d04bd005600483dd0e1e1bdc0158043268e04047758995002a15b4155801d03650056004802b07ba1bdc9a38101132a010477580ff214a03dc3878043002a460400f8081003b0074816408180d2451411c862d017d007633d867720be0074834401f9f9a40c47d390670372038c1ad8b43010e4d7c09e4015810a00ac1ee8009268e03fc026807d057e118400a814120de3f348188fa720c20bac25d80e300c607648a1401581e219a2004c3dd00fa0f543878043002a3e2c7c1801f0012012c06180810cee0c0c7c640c38ada04aa00fc3dd00fa1bdc00f407d849e0a44119930e802b01041ee83d50e1e1bdc3768043002a013c00892a90186072400f827b0635007e03e801e81873f347d38163010e05c4000832320cd013e01580c48083234c622825d042e030a00ac00900960f541ee86f50e1e1bdc376802b00860afc0e680c9039217ec020806b0ada0aac6e1804f205a3f2480a800701c60b9400a40c987ba1bdc0e683d50e1e010c7e690310366038c06491f51f4e07640b1844d25b903261e080c90522448498740c985120c848f44041839a1b3c2248419035a010416e828911d20c84074400980120f72040c0810cf619dc7c28f8d0e9203c40644043827e39fc02191a908c219a40a0c141206619ec83141418cea19dc8154043827e3a0c8cd86a30d3a48ec73f91a90e1a117c82783d702b23d9c021814082b307bc359890b06ba06f416b829105fe4ad20a0d031057e3d9c0a0890d04660a2416d4141800e0b9c427413fa47646a43868ce316ea09dc14b410d810a180425b924a81b7431c64940cf8786))) (q (ReplayFast.packedGroup 6 0x1acc05880bf0d6a026c6dc86591d11026623386fb0d6a1bcc35986b70bf6112413f863504be21a410790c680af007c149801f00aa00f406f805900ee1cdc3e4811100ae17ec6aa86771c463b0c2f380b10c69015e02c867700b2007c359807b00ae09dc711407b8c5a0caa02bc0590d661ad435c80570752016400f86b30d6a0a6403d8055007a037c03b872f23c2044423384cb0d361adc161809905f21df403f835121c20d545fb8081054e0e8c275816d02ea28946c7409984ee398203dc05500b2044423380bb0cee36e47804055822201548608ee10222015468c8e7d003e386401d8d970e5e460c2278ecf017601641f38d011d9217ec13b8f0080ab113c08b805500f6026406e815d1bc101ee00f80d5089e044435a86b701a20e6402a811701be01ec01d8d970ea21cd43bb8e45038637a44518ed080f7037c22786b70d7238443a880391abe4a9c0e181611bb201ec39a87771146386a06ac055022e007c22780d5013203b406a803b1b2e1cc48fd8751012a350204cc01f0131034602a8117003e016422780bb0242122427184a301aa034404cce710132381a068c0d501a203b67088d2d006e1d42068c03b1b2e1cc48fd80931a8234042fd85fd0cda354a02ac117003e0154244849b0946384c73a81011a89015608b801f00b2113c05d81210d6a1adc0b980ed291a01547638e131cea10c401d8d9707be1cbc39a91830eee3b2477484cd09da03442ce821b03aa1d1c6f64173822e007c02c844f0176048406a81731c2639d46a28d03246202520b9c6fb0d6a1adc1f68172822f007c02c844f0176048437d86b50d6e045c68883ed291a126c0b9c2790ba23f4446c81d282431a5c34983010c42048208bc1730222113c08b86fb0de6063407684ed043616f20c6c44f1a1e007c67d8d0519d2182c04a4173889e343c1f38111022e007c67d8d050176016424484a319d2024c39f91e71d924edc69085fb04e5044605d91a5022105960208d371a5a0b04699411188aa02ec02c801f0d6a1a5c34986b30d6e1be435c86990c42026c14c812102220b8416e877d21c204a40eb83551ade221c0e0856d038607da088c01f00b2115405d86930d2e188435a86b3016243ac08841218d661ad437c82f905ba02c4088cf3304d23a2471182c11cc102ee00f829280b3016468e801f08b600f47428d970e5e460c22a8ed508b63afc1f08f03098610d202cc6930d661a6402c84cb09ca14c405d81510a5e3c0a05dcd1d00b21a4c34c84c909ca132c298812101be007c70c8ecf1dc2026601d875080b33bfc68e801f00b202647428e1f08ce3b5406f803b00ee1cbc8c193b721823b9204cc0591a3a044400f844f1d0a387c01e80df00ee1cbc3988759232647eca548e41017639741548db901323c2431c8ee481770bfc70f8e85017603b404a8d4e81773574442893f1b6602ec27b8dd281333a1489e94c90912024c6a74059803e0164227803d1a3a3a1406f80770e621dec39791e10bf6044470f8e8502520a4c3be890d1cba088c160809880b3347400f86fb0de61be47428e1f08ce3b5406f803b0a121d4411d8ee500b209e208bcd190d261acc34c84c909c613946888531022e1562088cd1d02ca04442fd817308aa116c76a8ebf1d0a0f8406f8d030e5e460c21e84c31e0505ce00f8e1e82cb007c70f8d1d031a3b5401d8e851d66037c1748f0303d2059203cc07703d601e406a8de102e6070c6b3418d8222007c68e8eff2482112470f803b1d0a037c03b873123f61bec37986f90a1208ec0c681c307b5063670f8e850d6a1adc37c82e11a9e0b34049858d151d059626181a082bb037c06a81c30a12359a090c6b31cfa3a040a8852e822319a400f8d1d1d0a387c7598f031e12037c01d82e903d2131c0d041018242024a06ac0df01aa34da04cc24b058500f61308d0d009233ea00fc267003e0a1c3498697089e189c359803d017e19a402dce33299d00f6133801f050e1a4c34b805b089e189c13c80b10cd23b547728d1d1d0a390478494ab097a037c97b401f854a099c0c6803d003e026207cc601017d026611f86fb0d6a1acc35b86b906ee0a5414381c900ae044405f811f0fae0074080809901f1047e6ba86011ac104466d186b90d6a1acc02b81c917520cc207cc69b0d6602fc71984cd06d61ad4359862d256d00f600f818d04ce1ad435b84551a3239f475d80df1b3a1cdc3ce803d1afe0a1c00e8e3d057e0b9c184403d9cfa36743989167007a018435a86b30d7207242fd844902ba36bc0b280f9010e050c08f807f05ea142c08889d482bb39f437d82870dc238f419f8270803f0634133853d08ce0a9c00f8d0d19da341435a86b7050e1f5c00e8cff01fe0afc1738cf102d633dc0e193a919d1007e15386b50d6e05b400f82870fae007407f82bf1b363654173823c803f0a9c0ba817302da1ad43598d731aae356c01e8287079a07b46b0815d003e37f419b8282803f07b40ae86b50d361acc35b86b90892020402b8da3017e139c2ff8c311b120ea4202801f07422fda0aec07f294211240ae42a78d6a1acc35b8069010e112417a90c6847b08f43cd872100f636740b68da4847b037c184418d84ce1bec35a86f30d6e1be40c692411a3a3a1401e80df047a08ec1438e4105ce365c39b879d0712465c00e42a58712099a11ec18d08aa) (q (ReplayFast.packedGroup 6 0x1ad434b86930de61acc35b845d08a6189c04080bf0b86070c08f40039abe359c1668002803b0054009801d03f2065401c803d0d6e004c03886b50d7201fc17a803718d628c45a38ba3023205e43b29438807b004c00a801d032a00e4781805700b200f41e68eb280b31adc37d86f30a7a16e403640578d6e004c349869908c2115c77f8531140900e600a801d0c9e00e439686cd016200f60f48013051a0a2c77f8e851c3e390422f846108b20ba403282251d7e3bcc76a804901ce12e409f83e102b245740be83bf250203dc6d9833f0e6500e600a8013003a065432780371b42214439380390a7a0054009801d051a065434986b30d6e1be434c82ab048a528c29882e105ba134c17e887e807314f400986b50d261adc34c8f9309ae115c298829f218d00de29e80130df61ad434986b70d320bd478990c7229a396200ec01500261bec37986b30d6e1be400e80370072118422c81990ada4a94146828b02aa357c6b08d671ab636046bd8d750476038c0ee810c80731adc00986930d661a6402a803902aa14d40a68eff1df601fc127403b832235fa01bc6fb003a1adc00a80130de61acc01b8459033215b4952878307b500de37d8113039a007435b864f0d6a1ae401e8037007639f46fa8efb1dda039c0ee84b91bee0064108811904021dc43bc87b709c210144b98cc702621b3201ec11300261ad434986b70d32115c22e8531040e01fc0008ec5062236bc7228df51df63aec06b92dc80771adc2868eef003100e66bf86fb0d6a1bcc35b86f91e260bd411d4037803e00dc2848d72806f1adc00986930d661a6422985310299007e73e8eed0cf63bfa00ec0130df61bcc2df84610b79005674f8e6501e619ec74a401380260e2402b4013803e00ec5118015002600dc00e803900ee1cdc3ce86b9007a19ec6fd8e4102de0b9ca578142807b1bec35a86970de61acc35b8df11de605bc33b81c9010e0cb403f800108124b4c3668a30803b00dc02b801f0076288c00a86b70d7200f400e8df11af6429c07f8dab03b205a41b2401d8df61ad437986b70df21ae433d8dfb0476429c00e92bf01fe0b4c6d98e5d02d21994781403780ae00ec00a8013003e016471c80611af600dc0e18e1717163522030c061003e016435a86b303923bca030c01f0026016434b86b30d6e0cb410e856d05563bb201bca230d6a1adc00e81c3057e00dc6a44059802a19ec02b801f0076288c00986fb0de61be472080590e5e364403b8d4f0072070c11d405985ce018478184b9015221640a48eb31ba6079c3c28db280af004c14b40558de6003a01bc037122d010611280650d6a1acc35b86b9065e2bec5818143162a2c142868115037206ac58583b926ad00f60098292802b007c73c8d05144600f439a8777002638a402a80150226399402082930d6e1acc04386b902861ad434b823f1d0a01a417a807f065a280c6ee90c7066101060c9817f031e39f46cd8f491bc1005600f8e791a0a004c7148a2300aa005469b803d0e6247ec39086fb0d6a1adc0e888231ab2060415a82bf1cda122473a83ed035253347408041097206747608e68802b007c73c8d05002638a451180150712399200ac0551ace00f439787590e42018400a8d9b09ee4b746e081bd1bc100567328d6700ae00542848e7c80af399402b940a80ab00f439891fb0e5e018473280551ace05bc6f08057879a39a417980a91d01005634b86950f0a005473484b7033a3a0202ac1610d6a1adc35c938d00aa34dc01b8d39012239b424485d080ab058435b86b9180e070c07f8de102d2366a01ec6b50d6e1ae43098e6d1a06364403b92711c0e34dc01c81611ace399400e938d01421742009c013003e00f473c805700aa016416080991cad016600f803b1446004c35a86b3007a3bcc02b80551a061cdc3ce82871cf21adc37c86b900f20b8416e877d02520df40eb8ead1af6164c0e18df080af007c74a803d8076004c01e805700b2023c04cc3770ef9023e0b280930d721ad435986b70cf602641be835503ae023c03440998cf619d47448301050a00b41c486b50d661adc35c81c9180e359a049ce851c3e0b0472e405980ae00f400f803b1446004c37c83770efa0b7403c8e851c3e016472e408f9ace366c0e181691bc101e635a86b301623cca02ccd0305ca1cdc3ce94ac80af004c732867904a100f600982871d3e02c435982468077347401e8d048027015c68e801f0026016402b85fb0df23bcc33c8f090c3a3b542328e9f050e01e2009c05900ae007c009861d1de619e47844013803e023c511827b00b2015c2fd86b50d723bcc76a93e508ca12dc32783ff245236b470f803b1b2e1cbc39891830ef64edc772948d21d6397400982a923720932047c0571a3901e61708e1f291a00ec6cb8ee518fe10da02cce8500af015c682801f1cf203842fd86f90cea3a2430e8e7108ca01641438e072a0200ec3988db123f639d4a468d3705c243ac0b2808e80b3399402bc5fb003e00f433b867b1dee187400f8ecb08ca288c02a803b1a0636c43988edd23f61344a468d49012612243b740559c2e0a1c74a403d803e19ec68a401f803e01640888055007a341414980571aaa19dc6904057803e016401e8d05052619dc13b8d20807b044402c805508ce007c01e80571cfa381c73685e700f21cdc3e482930132) (ReplayFast.packedGroup 6 0x27d420b8a2080130024882802b163a00241d68a9d0716010a00dc3af09ae23fa004c02b005a006c059800900020ddc3338009003600b4015803900fa007a01cc00900020714429880700fe00ac0318039042200f411f839315fe175c587801107d613141fd92f2807b00ac004800102a6071201cc00900020714425881700fe006c01c823f075245e45f240398012000403f801b07260ea40ff8bb50bae2f140088bd28037000c375802d00560024031803d007202c46d0884b102e011c000866307820ddc101831d12ee01ac3698e2b055e0a3c11f825b009e006c09c82ef22f2315440783051845011e004806301623684424909b10a21c9c01e8039057e00b44ae8cad0bee32bca0190a1075e3b4c651827d0022314401dc53f036500e6016802b001200e418e803a807b00b4004803d00123ebc000802d195e02c40238b8880833684424909b10a21c9c0204047857e00240318da11092426c4288727005a2574020c6bd12c20d84a4284f307720edc0cf403d80563ebc01dc001155900e6016800900c602c4012836f1b421c3c4258849104220a484d8001195a20e4657402d8012100c01580090162018c061802506de1c3c0a78959288900260048063007232c40158b330486092411f80e9005a30944b4803b0bce178c03d93f7220e2e3c043830d0d8a32ec3298c810022425c62b8ca900a6022c26d92350d2211bc3f884f5027a1f84393873f09320254340403b81d200e4658802d184a00ec2028c570022320201dc063007232c40168c25197618dc26b84db24b632a2004c00919521c3c01d800f010d00ee0048ca9212e32ec0158b33007232c40168c250076315c1208316807700243228ca88013018c0168c25007232c42ce8cbb09b645ec03d8009042a0102004c0e900c600b46128039196200ac599803d171e32ec26d917b00f60c342ce803b00120f541c48041808244446404041810e00ac5998039196200b46128c5700a60ef2004c3af079e0cec13582970106002201dc0e9005a309401c8cb10d8a0f6c1d78961190221840088817007500f665d802d184a136c0158b33007232c403183a917ce45ec7d7807a80774b1462b40398056000c0748649005a309470586eb197622a465484db04ba4c14115808d105e1f8c24c83ff242900b60168cb11b7e03a2016c0c517ce00b437a80391052018c65d87410b9251ac050829b05bd00e607480a10c960b7c32580a1007201ec0318587053600ec5f382af19761724a35882b101200f401b84b0807b192c05083ff270617b201dc38f0956448431290dd01a6113c5554039819220dc01c80a101d100e601c802d0dea018c2c384ad197500e603184d7290a32ea01bc20926e500b600185cb1c3a32c200fca4902362cb200ec02b168d005607381fd0b59004e07d874080071a6437c86b70d661bcc34986fb0026000c00a853d0106007c22b93e5003a004c00f800308ae4f9404180150d661adc097805b0516099200fc0150a7a1a4c35b8013003e055434c8535002a14f435b801301061acc7c982aa803f00540018509021d007629b850902aa36246ba823b2942007200ac0150006004c35a86970d261acc35b801f1dfe020c0aa8e991afe0a2c31181c8803f004c016828d003d00b6001801308b24f940c586fb0d6a1bcc35986b70df23a7c0e481550239007e009845908be000c016801f1e1100b6001801308b24f94230818b0d6a1acc35b81c902aa043a00fc0131daa3afc70f828b10b6390200ec5fd017d0056009801508c2004c00a86930d3214d422b8eff00063c0476793e50039005600a801f0006004c22c8ed51ce219dc76c4015800610cc95293e5002a3c0477f801d8bfa03aa00ac01308be0054219800327ca4a94009828b00b603aa00ac0031d46367c74d8e951d3e3a3c73282eb03ce039c0d64003802600541468013005a1be4230845f08b200540cc8003003a1bec35a86970d261acc35b86b9024607247428e1f006e076c04992cb059a129c97f8d4e806f004c01686f908c2000c35a86b3002a066434b845f0d26116409181c91d0a0a2c72082e71daa3afc1f080471de612dc0738e1f05ba375c965804109163b92016c0030a123bfc00e8015002600b401c828b006d00e62848002805b000c00984570a1200e473e4003803a00540098003051600b473e8eff006e115c01cc67b1dd900de71e8eff0d2e1a4c3598ecf0c4e03e2016c015000600b40098459006e1adc0aa86b300724a942b640398026118410e86f3223500de00980150516007437d86970d261bcc35986f9047635fc230845908be048c08f80be805b004c0cc803a800714f400986fb0d661adc37c86b900aa00dc1708003067a00b415588450416059446f8f92805b004c35c86b7268e00b49c6804d0a7a1a4c1ba40038df200dc1708055003a005400986fb0d6a1a5c37986b30d6e08ec001884505160cb479940378d66007402a8087002a004c35a86970d6e0a2c01b8039007a012c6af85e701b60cb4334404b8026012c29e86fb0d261bcc35986b70d724e340e19347005a0dd42de82aa807b004c37d86f30d6e1be411d81c302aa37ec0b58db2806f004c37d86930de61acc35b86f90d72117401b823b03864d1c0aa80d9081100e600986b71ae6070c0aa8de702d6369201bc013002a0a2c29e801d0df6)))) (q (q (ReplayFast.packedGroup 6 0x44c9c18618809b00e400081c5109601fc003804d00ca044c02b861880cb161c05081d1006b06d40db80a10c9646bc01a80fc809b001c02980390002071442583a91052205c03f86d7030e013435e810900ca186408c8bcc80cb001c02bc23f0725013601c8001038a212c00383a90dae061c0298829102e01fc5e881bf023211d40848c02809701940338611119d011629f8074807300ac00081c51096205c0038393047e0bba003c04500021784003804d00e63ebc53b4007808a000403f81c510a21c9c02580390cfa001c32991db1f5e015a025c04500020714425881700fe17842fd8e970096013201cc007075200e2039c3a9000d00e60008377008a07144258829102e01fc01c805f14f629dc8bc87b1297a0d8202fc3c1004e128201cc045000200e40ff8faf157100e601580450002136c02f805300723ebc534405f80560714424909b10a21c9c03f90f50eaa3ebc4498a77007629aa02bc3a914f5001e00083770056011452a81e3149e0a047d780071482081400081c510a21c9c425882900fe0cfca4287b1046a0d82022c001075a011401582050ca619445a68faf147d01160158001038a21443939355053e039c42583ad1052205c10282ef1cce5092017c6bd0d82299a00bcbab26b62db2006c6eb0dde1bb43788009001a0e4c16e8017042a0d641ed83dd1512370c24181cd03220ae200bc00d0dde0b748fe82e1072601540f080570522070c378869d0d4e0ddc1e68045002e00bc066817080af1bb437583db231e1d6a006c6ed001e1bb40068289051a0f741eb8b07014a06c4039400d8546015c022875f00be42f4241876909a219e4006405f8de21bac02980a1235e4e5c3eb80bc80af1bc437582bf079a2294143878306ce0b4c3af9217014a48140d392bb0966042a02ac0551b7e160406586490ace015c92b80a3043e041a02bc25d00ab0874387933d0b021c3c10e8eb10056463c0478da700aa031c3338ed30f060e2c3c7925b238e14f42ab84eb09ca4aec466820d0526023417f886924462cec089800900ae024402f8079183e4e2c202807d1f7215c40404091801202c40008ddd0db2212c10c83a90fb2084a02bc0c724b63b4c27584e5043a1c3c8c788cd011e1604758802b1b4e015485e8057041a0b5c95d83af012202c4930800116e23372048ced324b613ac2728667005623343c7855707162f6c1d48b26811f1e3c230925a8103440428a407d99de19dc1a5407980f200ac5a2809100fa331404980870012324c66f80110102023a049cc9304ea2e840048555042a31a42788093004a337c2d28cdb00121d2c2798eeb10c20694a1b409380562d14048d3ff1e9a2e8415f80c70056336c61a8b45061a01e41c78cdf1da60ebc00484af0ca61b1419d8961263e2184431822905da1ff441487a9241618f41a387910d16388478390a880f32fdc1d48078811f16743a54081847231a203ecac50056527203cc02b168901de058807700f22e8c4c48c370d8201f436c884b10a2214c3ec87fd0e4e201c30f8f0f25e6530c41f86550cae0774071911102b2058c635918d0f8a166c8b68603291101f629e853f0a8a31ac03e8a3080f301e4040865301624274045c5890011020629e853f0a8a30340ad807d89f6257a03cc0b108d101de03b83a9003901de03c83ab00ed01e632980b11fcd01de058859d16d2298400884db111202b2037c50700de09bc0778077198a331c058865304fa235a03bcc950e9601c605881511832136c056406f80a631ac329800918d600642c4806f04de31a2037c0b111ad01b62c380a1006e1bac03583a1014e03f2035c64b0afe015a02ac055257d01a641488170b9217bc8e74015a5e6187c78784c705d60052031c54102321c2a001c00317950186001812a80bb000c4e5405b80064d8202cc003216d015e0018dc680ab000c6974053a7d618ec0728583083a015429184ff09de149429e80531a860164004829d017a02840ab8001005a212c42987fd100e32142bb89390b5101560728057026a107402c805300aa016c0f8841d00ae015402d813500b211aa02dc0310b0602840f982e080ab04d402980590c96015202bc41d00b6160c02b806f05760c4c09a8133024e31ec2308455006601640298d4300c20a740018d4300b2014c3b6813b0daa09648d7405780b2192c09a864700ad016e09a805300b2028402d864700a9016e05080590266049c0198135085a014c193841d1a86017402d82c70bb643bc1e781f1026d01760018135014201640e18053083a0f6c376805d0d620b1c030c1f108d5017609a80a100a6350c02c86d51cd607c409a81c680b704d402c8127014210b402983271a86016c1fb805d0a5e0004072827c80bb1db474e828b1a56029202dc00300b2014c6a186ed0d621b54735805480b318ec02c841d028a160c1c2805a80b318ec02c85830c760174093802500c200dc04f4061828a250c16f405d883a05142c1803100b74e8402cc0a10049015e029805583e2071a029c41d28be350c029807f005606ba029c41d28be0e346a1863b00560ddc035852f1d39012e2e781c510a21c9c19f82b30ca23fa4820822700ba039c025404d95922b0c0f18ad08097025c2394047823211d4198403daa4a0f6201cca87075a2c12016d1152131005697994c3002a0774085401f9106) (q (ReplayFast.packedGroup 6 0x540d281cf059e1e1c0468c73007e00cc24a8499046e11b41ff85c504ad00560008009000a0154667800b002a339a00dc0010012001402a8ccf0016339c0118031014e04141d781a5002b32745d2801118e5001e00080050dd6002c19f80ab000e021a005c0011756002c043802b040a00240028ce700aa333c00a801118e6018c11c84db187900560008c9c801700041e0837904ea009c7d78136800f0004004800519ce01ac0298ccf047231ca002c02b00024f5a001cc01005625e2000c007001600042018e5f0049000600586eb000e00ac00d8055002200041e0897700090006003801b0022015415f800100a637741f583230dba21444298727100e284405880031312331c00a8c368007001c00d801100aa000402983eb0646377436e8853100e28444288727057e000c0008cc31306005461940038002001c00d80111bba01541f583230dba212484d88510e4e0afc00081b3000625ca00dc0070c8a001c00588a107d6001c02980010056002400d801f15ba007458181430d82162426d854521c5007e003805300360024015800127860eb44d885791509006e000802b22c1002e000800b0036072a005c01f0042006c0788007005643d4029800a80430084003401f800e007c010c01b1cbe00f200fc01f004215a40034021803e001c092826304a620f400d8ddd000e02c40a886d910a21c9c425879f024a08fc211805300561d54a0f8185124e044c9c381df0409007e01e801b800e100c008801b005600041a6401b80022f5a003c01b0806008400d82bf007200ac000802f1e26001c325858701420e4c69e823f03f202c436f884b10a22124429872721361d8c00f804702ee31ac0d98c66803f00840178001146228840ad8a2c800f0004010802f1e2600b403f81c5003e00b40e28849213600bc425803b105200040108f1300360afc01c8045063a3ebc0208c67000e20e46324045838a214c40388510e4e01fc00081f51772244c00a402d800200840178f13005a212c02280411462288402689f4808b0004010802f1e2631ac00c804d181901063ec8039023245b4004403b875200e2017c0550035008600d8389042a02c40b082bf01063c848188fcd24e60d9406f8737016a497a00dc02f00720eb401086c100720c34058872b0692006c29f80450dae2afc0208aba8037008401c830d0d82011401583ad07521b7442487a7069202c43aa8041003500860588021008a00940e2803907520114015801b075a012401788492136214439380f5112600ea024c04500561d52017c045009d008601c941b0092049411f804500720eb45338a5f005e368429f884b008e0cc44d18113004101160288045009200e41d483ad01621c3c02b804b03de29da02bc70f0d7a049411f82630b0208741ed878f0a7a496c19881131b260734912806080a300e40288057075a22845334057809202c402280390d82049436d823f10961e7c1d6938702323ac44dc4051805628fa022c039283a012402283b104c6094c0158ed3075e106c3278667050e3c4431284430462264a022c1890089012e1bb805e809300e4024909700024f8201ec02b000240f2010c083042a520c1c4819b0aba0a840af80210079012601c8001004a1d3a01cc04b0b0200ac01c8403009228fc375836f03ca028c75892bf2862496a025c02b009200e42018754809300e4201804b0092013e01580251325012e024802b0422002435e853f222a212484d865d10a6201c42587fd0fb200042c48f0d236e4a849799459081900e601580010a3e0074465804b042214fc01c8af1222a212484d88510e4e00ac0588205075606ca01cc0010056084429f911510a6201c42587fd0fb2013458181450071013626d84450011012e000801d009300ac1028653008b088420d40398466002200dc205075a009453b400381623684424909b10a21c9c35e948512c2006c001400780020154663800919ba071442583a90ffa2fe49e0806f034a31aca448045186d000e000807700e10006003800d0002000c2f083eb009d000e0008049038a212c3ec881700fe000c1a984050a4e051c0898685065e25bc05b400380960714425881700fe00e4003804d047e000c8bc82d50cc62ef2026c1c51092426c428872700fe0afc02a82031db62ef448381b31781000e01c807f038a212c40b804900961ff411f9179177a30fc9e081a5000630ac88f8008809700e4024804b038a212c40b807f009a45e49e3823f26ee0ea4585404d838a212c40b807f009a30fc11f8146809700e402481c51096205c03f804b009a08fc1d482ef028e25bc0898371038a212c3ec80091e1a199c615404da6ee25e2025c38f00920714424909b10a21c9c425881700fe001c15f9179047e4ddc02a80f507524fdc29f804b036501260248039009a2ec41d48166809b305435e81c5109a0c741178c1080930024026831d071e071442588290ffa205c03f8007057e014402b894118ea17248e7847122ca0124200829b05e20e9c27c945080af07144288727109601fc0f180691f5e31b2028c1c51096205c03f91790bd63a5c63685c51ec2312a026c02b038a2144393807f000e1b5c02a8051009a2c6ca438204809b0714428872700fe1b5c003805500a20ea45e89487179900e60268007272a001c01c8001038a212c050807f0c96) (ReplayFast.packedGroup 5 0x4440487ef008a006496292e1047e044c19788a7000900060018653002e015c2e4858926b600bc008803909e2000414d8773268202bc01940018b120e941d383af06160c744d786c50001006e00a801700ae069400d8035005a000c2e4826d0ca611c401f90f90375006e00a81a5003600d4001858900024d6c2798861005e1ff400891390071006e00b8057003a006c40087f90062198a00dc01d034a005400d8002803b00740088053005d007618e81b7034a005400b8057003a0f04036401d863a162401c91391002200c3fc88670006009c3d88eb70e11006e2388e3f291206ec01d401580120104010801b002e015c001802b000a00740088015009213c484f87df10121fbc4a592c4808300d401bc587014200dc02e8eeb01820f4427488fe8053470402540178012005c10b89b300520ffc2fd80410006173c6df9149085e222c1d78061053618fc41787f90fc6219484f913f004100a66df8415090a17ec334864909ae097498c9149085e2334486927f09a9006e26d801a80273b4c92d870f0052004c06740298ace0154014403180be000a014c02b008d009e3298020802708240964005800a002402a80130421008e02d898c8027000c9ad80311b7e019401184f10b12015c2e48013004e1b14279877310c20a6c3fe8841061e447c18594190051004e02b935b0062192c8cc846d00262aac07d80a1231212ac227937500f5004e032802300ae4d6c018859d0026022403d9209029605ea032d35b00a600c2030c32503f5017e2e4829b22c9005e05c804a8003000400b4057800201e2028c00104a9013e00081c6809b0004043404b800202fa024c001087d011e000846a808b00041ce404180022a5201fc001286500f60008bda8077000464540398002304a019c00116d900c60008b08805f000460f402d800230b2014c00115ed009e0008ae28047000458c40218002310200fc001180900760008ca0803700046694015800231da007c001177d002e0008bce800f000448c400580022d4a001c001000600040038c3d0012001402a8ccf19ce00ac102800b010e136c0318c7300223272005c00f000208540038c3d19ce001402a9337001600ac00486f70052006c00a81a5003a31cc3d9809d0e2d00760008ccf09b6339c36282050a0e13c489c87ff10061ff44088867101a171438185a70c9e2a5498b803e802b000400a83af000a01546678007187a136c37b82150012339c1d181cd059e1e1c35786a31132044c63983d50e164b5c0cb83ef007d005600082150dee00a400d800500aa333c0038c3d09b60024673933700560814005830d0d8a443c6b188610fba))) (q (ReplayFast.packedGroup 3 0x3c00e84051402012c003804d071208541ea83af007a1b3c010853d01060bdc88391870346008a010c4050116169c3a9921c800f006400083a90016000c02a801d003e07fc03180088007015c00c80010752001c005801f00aa07fc00682bf065201640508587072646bc11f8021009a4afc2a0800300a212ac89083d3010a03ec834804b26060502010c64b01420e2410a80ab045a0f5200cc329003100760ff84db001d0046008803c803700ac00240118056060c0088019808e00560098014802f1624872862907fe00a200ac02500030154004801b006e005400d801700ae000c3298001005a11c42b7803b1056) (q (ReplayFast.packedGroup 2 0x466c3658003008629b2002ce830001000e00080030056159c1c58043148e00940814003a20a0006009802b009e000401580050752004400a802b008e006c00c805500020ea40ff801f0016000c6df864904ba007400380170011001e2a091070099000e00c80010752002c00f805503fe003419480570006) (ReplayFast.packedGroup 0 0x20e2c000804300060dbc00240038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39699 : (runProg 6 (evenMask 217) (s39699,get4 s39699 0) p39699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h69 h78 h84 h88 h96 h100 h109 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R Z7591 u28 28),(R u1 Z3 1)⟩,⟨(R Z780 u14 14),Z4861,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1718,(R Z5582 u117 117),Z1718,Z1718⟩,⟨Z2623,Z6352,Z2623,Z2623⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4023,(R (R Z7840 u111 111) u116 116),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z952 84),(R Z5260 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z5794 u43 43) u109 109),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z6522 u88 88) u111 111),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4363,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),Z5366,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z5980,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,Z6698,Z3231,Z3231⟩⟩,⟨⟨Z576,Z4675,Z576,Z576⟩,⟨(R u96 Z1432 96),(R Z5475 u43 43),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6158 u111 111),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3500,(R Z7108 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7682 u111 111),(R u65 Z21 65)⟩,⟨(R u96 Z803 96),Z4883,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1751 100),(R (R Z5724 u43 43) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2660 u116 116),(R Z6396 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u78 Z293 78),Z4225,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1032,(R Z5279 u43 43),Z1032,Z1032⟩,⟨Z1960,(R (R Z5816 u43 43) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2956 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4525,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1277 121),(R Z5384 u43 43),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,Z6026,Z2186,Z2186⟩,⟨Z3326,(R (R Z6846 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z597,Z4768,Z597,Z597⟩,⟨(R Z1495 u94 94),Z5497,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2461,(R Z6196 u28 28),Z2461,Z2461⟩,⟨Z3568,(R Z7250 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R Z7736 u28 28),(R u1 Z41 1)⟩,⟨Z871,Z5194,Z871,Z871⟩,⟨(R u100 Z1793 100),(R Z5752 u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6442 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4279 u43 43),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5298,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5838,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z6624 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,(R Z4585 u127 127),Z514,Z514⟩,⟨Z1358,Z5403,Z1358,Z1358⟩,⟨Z2255,Z6074,Z2255,Z2255⟩,⟨Z3376,Z6894,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z683 78),(R Z4790 u43 43),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1580 96),(R Z5541 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2505 u111 111),(R Z6250 u88 88),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3639,(R Z7392 u111 111),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R (R Z7761 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),Z5216,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1862 100),Z5772,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2836,Z6490,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z341 7),(R Z4311 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5323 u117 117),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2052 u36 36),(R Z5864 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3118 u116 116),Z6658,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z546,(R Z4631 u109 109),Z546,Z546⟩,⟨Z1385,(R Z5427 u117 117),Z1385,Z1385⟩,⟨(R u100 Z2279 100),Z6118,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3430,(R (R Z6990 u88 88) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),Z4819,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5560 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6306 u88 88),Z2560,Z2560⟩,⟨Z3675,(R Z7491 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R (R Z7595 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R u96 (R u78 Z787 78) 96),Z4866,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1732,(R Z5709 u109 109),Z1732,Z1732⟩,⟨Z2631,(R Z6360 u88 88),Z2631,Z2631⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4034 u117 117),(R (R Z7846 u111 111) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z5264 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,(R (R Z5798 u43 43) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z6530 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4379,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5371,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2140,(R Z5992 u28 28),Z2140,Z2140⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6710 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z580,(R Z4689 u127 127),Z580,Z580⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5482 u109 109),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2404,Z6166,Z2404,Z2404⟩,⟨Z3506,(R (R Z7134 u28 28) u111 111),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R (R Z7688 u28 28) u88 88),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z4888 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5733,Z1755,Z1755⟩,⟨(R Z2664 u116 116),(R Z6406 u88 88),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4237 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,(R (R Z5284 u43 43) u127 127),Z1046,Z1046⟩,⟨Z1972,(R Z5821 u109 109),Z1972,Z1972⟩,⟨(R u121 Z2960 121),Z6576,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z476,(R Z4539 u117 117),Z476,Z476⟩,⟨Z1288,(R (R Z5389 u43 43) u127 127),Z1288,Z1288⟩,⟨Z2224,Z6036,Z2224,Z2224⟩,⟨Z3337,(R Z6878 u111 111),Z3337,Z3337⟩⟩,⟨⟨Z615,Z4774,Z615,Z615⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5502 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6212,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3575,(R Z7256 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z7740 u28 28),(R u1 Z45 1)⟩,⟨Z884,(R Z5200 u109 109),Z884,Z884⟩,⟨(R u100 Z1799 100),(R Z5756 u43 43),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2816 126),(R Z6450 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4287,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R Z5303 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R Z5843 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),Z6632,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z522,(R (R Z4591 u43 43) u109 109),Z522,Z522⟩,⟨(R Z1365 u28 28),(R Z5408 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6082,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3384,(R Z6898 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z696 78),Z4794,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1585 96),Z5545,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2512 57),Z6264,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7449 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3939 u43 43),(R Z7765 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z5224,Z915,Z915⟩,⟨(R (R u100 Z1869 100) u116 116),Z5777,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6498 u88 88),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4326,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z5330,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2069 100),Z5954,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3123 u116 116),Z6670,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z551,(R Z4641 u109 109),Z551,Z551⟩,⟨Z1390,Z5458,Z1390,Z1390⟩,⟨(R u100 Z2286 100),(R Z6128 u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3443,(R Z7000 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),Z4824,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R (R Z5565 u109 109) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6322,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3696,(R Z7518 u88 88),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R (R Z7641 u88 88) u116 116),(R u1 Z12 1)⟩,⟨(R u96 Z794 96),(R Z4870 u43 43),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1739 100),(R Z5713 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2637,Z6374,Z2637,Z2637⟩⟩,⟨⟨(R Z269 u14 14),Z4194,(R Z7851 u116 116),(R Z269 u14 14)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5269 u109 109),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1937,(R (R Z5803 u43 43) u117 117),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6544 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,Z4395,Z436,Z436⟩,⟨(R u57 Z1250 57),Z5375,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6006,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3317,(R Z6754 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z586,Z4703,Z586,Z586⟩,⟨(R u30 Z1449 30),(R (R Z5487 u109 109) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2415,Z6176,Z2415,Z2415⟩,⟨Z3522,Z7158,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R (R (R Z7695 u28 28) u88 88) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4893 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5738,Z1763,Z1763⟩,⟨(R u56 Z2671 56),Z6416,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4249 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1054,(R (R Z5288 u109 109) u117 117),Z1054,Z1054⟩,⟨Z1976,(R Z5826 u109 109),Z1976,Z1976⟩,⟨(R u121 Z2964 121),(R Z6592 u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z483 78),Z4561,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5393 u109 109) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2236 u111 111),Z6052,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3352,Z6886,Z3352,Z3352⟩⟩,⟨⟨(R Z623 u14 14),Z4778,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1566,Z5532,Z1566,Z1566⟩,⟨Z2495,(R Z6224 u111 111),Z2495,Z2495⟩,⟨Z3609,(R Z7287 u111 111),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R Z7747 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),(R Z5204 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1846 100),(R Z5762 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u56 Z2826 56),Z6464,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4294,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1099 u54 54),(R (R Z5309 u117 117) u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5849 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z6642 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z529,(R Z4603 u43 43),Z529,Z529⟩,⟨Z1372,(R (R Z5414 u117 117) u127 127),Z1372,Z1372⟩,⟨(R u100 Z2270 100),(R Z6096 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3390,Z6950,Z3390,Z3390⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4803,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1642 96),(R Z5550 u127 127),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 Z2524 57),(R Z6284 u111 111),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3661,(R Z7465 u111 111),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z3990,(R Z7780 u116 116),Z141⟩,⟨(R Z941 u20 20),Z5228,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1879,(R Z5782 u127 127),Z1879,Z1879⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6506 u88 88),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4337 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5334,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z6680 u111 111),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z559,(R (R Z4647 u109 109) u127 127),Z559,Z559⟩,⟨(R u96 Z1421 96),(R Z5465 u109 109),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2310,Z6136,Z2310,Z2310⟩,⟨Z3469,(R Z7043 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),(R Z4851 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5571 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),Z6330,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3712,(R Z7530 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R (R Z7650 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R u96 (R u78 Z798 78) 96),(R (R Z4875 u43 43) u127 127),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1744,(R Z5719 u43 43),Z1744,Z1744⟩,⟨Z2656,Z6386,Z2656,Z2656⟩⟩,⟨⟨(R u78 Z287 78),Z4214,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5275,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5809 u43 43),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z6554 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z456,Z4413,Z456,Z456⟩,⟨(R u121 Z1270 121),Z5380,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z6014,Z2177,Z2177⟩,⟨Z3321,(R Z6791 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z592,(R (R Z4718 u117 117) u127 127),Z592,Z592⟩,⟨Z1464,Z5492,Z1464,Z1464⟩,⟨Z2425,Z6188,Z2425,Z2425⟩,⟨Z3546,(R Z7192 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R (R Z7727 u88 88) u111 111),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z4899 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5745,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2735,Z6430,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),Z4269,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5293,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5831 u109 109) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6608,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z490,Z4571,Z490,Z490⟩,⟨(R Z1337 u94 94),Z5398,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2240 u111 111),(R Z6060 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3359,(R Z6890 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z4783 u127 127),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1572,Z5536,Z1572,Z1572⟩,⟨(R Z2501 u111 111),Z6236,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3620,(R Z7345 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R Z7753 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),Z5211,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1853 100),(R (R Z5767 u109 109) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2830 56),Z6476,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4306,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,(R Z5319 u109 109),Z1121,Z1121⟩,⟨(R u56 Z2033 56),(R Z5856 u127 127),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6650,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4618 u43 43) u127 127),Z541,Z541⟩,⟨Z1377,(R Z5423 u109 109),Z1377,Z1377⟩,⟨Z2274,Z6104,Z2274,Z2274⟩,⟨Z3422,Z6978,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),Z4815,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5554 u43 43),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u121 Z2542 121),Z6294,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,(R Z7476 u111 111),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4013 u43 43),(R Z7827 u111 111),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z945 84),Z5233,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1894,(R (R Z5789 u43 43) u109 109),Z1894,Z1894⟩,⟨(R u56 Z2888 56),(R Z6514 u88 88),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4353 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5339 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2102 57),Z5972,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3204 126),Z6688,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4655,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u96 Z1426 96),(R Z5469 u117 117),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6148,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3475,(R Z7085 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z758,Z4857,Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5576 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),(R Z6340 u111 111),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3729,(R (R Z7578 u28 28) u88 88),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R Z7592 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z782 u14 14) u32 32),Z4862,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1720,(R (R Z5583 u117 117) u127 127),Z1720,Z1720⟩,⟨Z2626,Z6354,Z2626,Z2626⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4025,(R Z7842 u116 116),(R u100 (R u84 Z187 84) 100)⟩,⟨Z958,Z5261,Z958,Z958⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z5795 u43 43) u109 109) u127 127),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z6524 u88 88) u111 111),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4365 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),Z5367,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z5984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6702 u111 111) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z577,(R Z4677 u117 117),Z577,Z577⟩,⟨(R u96 Z1433 96),(R Z5476 u43 43),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2391 126),(R Z6160 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R (R Z7118 u28 28) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3789,(R Z7683 u116 116),(R u65 Z22 65)⟩,⟨Z811,Z4884,Z811,Z811⟩,⟨(R u100 Z1752 100),(R (R Z5728 u109 109) u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2661 u116 116),Z6398,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z4226,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1034,(R Z5280 u43 43),Z1034,Z1034⟩,⟨Z1963,(R Z5817 u109 109),Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z6566 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z469,Z4527,Z469,Z469⟩,⟨(R u121 Z1279 121),(R Z5385 u43 43),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z6028,Z2187,Z2187⟩,⟨Z3327,(R Z6847 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z598,Z4769,Z598,Z598⟩,⟨(R Z1496 u94 94),(R Z5498 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2463,Z6200,Z2463,Z2463⟩,⟨Z3569,(R Z7253 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R Z7737 u28 28),(R u1 Z42 1)⟩,⟨Z873,Z5197,Z873,Z873⟩,⟨(R u100 Z1794 100),(R (R Z5753 u43 43) u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6444 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4282 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1078 30),(R Z5299 u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1995 7),(R Z5839 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6626,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4586 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1362 u28 28),(R Z5404 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2258,Z6076,Z2258,Z2258⟩,⟨Z3378,Z6895,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z689 78),(R Z4791 u109 109),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1581 96),(R Z5542 u43 43),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2506,(R Z6252 u88 88),Z2506,Z2506⟩,⟨Z3641,(R Z7397 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R Z7762 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z5218 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5773 u127 127),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2839,Z6492,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),Z4313,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5325,Z1129,Z1129⟩,⟨(R u100 Z2057 100),(R (R Z5865 u117 117) u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z3119 u116 116),(R Z6664 u111 111),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z547,(R (R Z4633 u109 109) u117 117),Z547,Z547⟩,⟨Z1387,(R Z5430 u127 127),Z1387,Z1387⟩,⟨(R u100 Z2282 100),Z6120,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3437,(R Z6997 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),Z4820,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5561 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2564,(R Z6308 u88 88),Z2564,Z2564⟩,⟨Z3677,Z7508,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R Z7596 u28 28),(R u1 Z9 1)⟩,⟨(R u78 Z788 78),(R Z4867 u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1734 u36 36),Z5710,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2632,(R Z6364 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4042,(R Z7847 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),Z5266,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,(R Z5800 u43 43),Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z6532 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4386 u43 43),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5372 u127 127),Z1235,Z1235⟩,⟨Z2145,Z5996,Z2145,Z2145⟩,⟨(R u126 Z3302 126),(R Z6712 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z581,(R Z4691 u127 127),Z581,Z581⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5483 u109 109),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2405,Z6168,Z2405,Z2405⟩,⟨Z3517,(R (R Z7135 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R (R Z7692 u28 28) u88 88),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z4889,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z5734 u117 117),Z1756,Z1756⟩,⟨Z2665,(R Z6408 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),(R Z4238 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1049,(R Z5285 u109 109),Z1049,Z1049⟩,⟨Z1973,(R (R Z5822 u109 109) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2961 121),Z6580,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4554 u43 43),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u30 Z1293 30),(R Z5390 u109 109),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2225,Z6044,Z2225,Z2225⟩,⟨Z3339,(R Z6879 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z618,(R Z4775 u43 43),Z618,Z618⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5504 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6214,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3579,(R Z7270 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R Z7743 u28 28),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),Z5201,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1805,(R (R Z5757 u43 43) u117 117),Z1805,Z1805⟩,⟨(R u126 Z2818 126),(R Z6452 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4289,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1087 30),Z5305,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2010 71),Z5845,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3047 121),Z6634,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z523,(R Z4594 u43 43),Z523,Z523⟩,⟨(R Z1366 u28 28),Z5410,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6084,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3385,(R Z6899 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4795 u117 117),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1605 u127 127),Z5546,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2515 57),Z6268,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,(R (R Z7450 u28 28) u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3982,(R (R (R Z7766 u28 28) u111 111) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,Z5225,Z917,Z917⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5778 u127 127),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6500 u88 88),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4329,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5331 u43 43),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2074 100),Z5956,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6672,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z553,(R Z4642 u109 109),Z553,Z553⟩,⟨Z1391,(R Z5460 u117 117),Z1391,Z1391⟩,⟨(R u100 Z2288 100),(R Z6130 u28 28),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3445,Z7005,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),(R Z4825 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6324,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3707,(R (R Z7520 u88 88) u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R Z7647 u28 28),(R u1 Z13 1)⟩,⟨(R u78 Z795 78),(R Z4871 u43 43),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u100 Z1740 100),Z5715,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2651,Z6378,Z2651,Z2651⟩⟩,⟨⟨Z270,Z4197,(R (R Z7852 u111 111) u116 116),Z270⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5270,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5805 u43 43),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z6548 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,Z4397,Z440,Z440⟩,⟨(R u57 Z1251 57),Z5376,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6008,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3318,(R Z6761 u111 111),Z3318,Z3318⟩⟩,⟨⟨Z588,(R Z4707 u127 127),Z588,Z588⟩,⟨(R u30 Z1450 30),Z5488,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2417,Z6180,Z2417,Z2417⟩,⟨Z3524,(R Z7160 u111 111),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R Z7696 u28 28) u88 88),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),(R Z4894 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5739 u117 117),Z1765,Z1765⟩,⟨(R u56 Z2677 56),Z6422,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4251 u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1060,(R Z5290 u109 109),Z1060,Z1060⟩,⟨Z1977,(R (R Z5827 u109 109) u127 127),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6594 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4562,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1322,(R Z5395 u109 109),Z1322,Z1322⟩,⟨(R Z2237 u111 111),Z6054,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3353,Z6887,Z3353,Z3353⟩⟩,⟨⟨Z625,Z4779,Z625,Z625⟩,⟨Z1568,(R Z5533 u43 43),Z1568,Z1568⟩,⟨Z2497,(R Z6226 u116 116),Z2497,Z2497⟩,⟨Z3610,(R Z7288 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R Z7750 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z5206,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1848 100),(R Z5763 u109 109),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u56 Z2827 56),Z6468,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z334,Z4295,Z334,Z334⟩,⟨Z1108,(R Z5312 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z5852 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),(R Z6644 u111 111),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,(R (R Z4606 u43 43) u117 117),Z535,Z535⟩,⟨Z1373,(R Z5417 u127 127),Z1373,Z1373⟩,⟨Z2271,Z6098,Z2271,Z2271⟩,⟨Z3412,Z6955,Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4806,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1651 96),(R (R Z5551 u43 43) u109 109),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u57 Z2525 57),(R Z6286 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3663,(R Z7466 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3993,Z7793,(R Z162 u20 20)⟩,⟨(R Z942 u20 20),Z5229,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1885,(R Z5784 u117 117),Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6508 u88 88),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4342,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),Z5335,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),Z5964,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),(R Z6682 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z561,Z4649,Z561,Z561⟩,⟨(R u84 Z1422 84),Z5466,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2313,Z6138,Z2313,Z2313⟩,⟨Z3470,(R Z7058 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),Z4852,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5572,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),Z6332,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3713,(R Z7562 u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R Z7651 u28 28),(R u1 Z17 1)⟩,⟨(R u78 Z799 78),(R Z4877 u109 109),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1746,(R Z5720 u43 43),Z1746,Z1746⟩,⟨Z2657,(R Z6390 u111 111),Z2657,Z2657⟩⟩,⟨⟨(R u78 Z288 78),(R Z4221 u109 109),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1023,(R Z5276 u127 127),Z1023,Z1023⟩,⟨Z1951,(R (R Z5810 u43 43) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2953 121),(R (R Z6558 u28 28) u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z460,Z4415,Z460,Z460⟩,⟨(R u121 Z1271 121),(R Z5381 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,(R Z6020 u111 111),Z2180,Z2180⟩,⟨Z3322,(R Z6808 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z593,(R (R Z4719 u117 117) u127 127),Z593,Z593⟩,⟨Z1484,(R Z5493 u127 127),Z1484,Z1484⟩,⟨(R Z2427 u43 43),(R Z6190 u88 88),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3547,(R Z7199 u111 111),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R (R Z7728 u88 88) u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R (R Z4900 u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5746 u127 127),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2738,Z6432,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z317 7),Z4271,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5294 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z6614,Z3018,Z3018⟩⟩,⟨⟨Z493,(R Z4573 u117 117),Z493,Z493⟩,⟨(R Z1339 u94 94),(R Z5399 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2241 u111 111),(R Z6064 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3372,(R Z6891 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z679 78),Z4785,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1574 u32 32),Z5537,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2502 u111 111),Z6240,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3632,(R Z7358 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7754 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z5212,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1855 100),Z5768,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2832 56),(R Z6484 u111 111),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4307,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5320,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u56 Z2044 56),(R Z5858 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6652,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z543,(R Z4623 u109 109),Z543,Z543⟩,⟨Z1378,Z5424,Z1378,Z1378⟩,⟨(R u100 Z2276 100),Z6110,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3425,(R Z6980 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),Z4816,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z5557 u43 43),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u121 Z2547 121),Z6296,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R Z7481 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4014 u43 43),Z7833,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z947 84),(R Z5234 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,(R (R Z5790 u43 43) u109 109),Z1897,Z1897⟩,⟨(R u56 Z2897 56),(R Z6516 u88 88),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4354 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z5363,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),Z5974,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),(R Z6690 u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z573,(R Z4659 u117 117),Z573,Z573⟩,⟨(R u96 Z1427 96),Z5471,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6150,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,(R Z7097 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z765,(R Z4858 u127 127),Z765,Z765⟩,⟨(R u65 Z1704 65),(R Z5577 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z6342 u116 116),Z2613,Z2613⟩,⟨Z3733,(R Z7588 u28 28),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R Z7593 u28 28),(R u1 Z5 1)⟩,⟨(R Z783 u32 32),Z4863,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1729,(R Z5586 u127 127),Z1729,Z1729⟩,⟨Z2629,Z6356,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4030,(R Z7844 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5262,Z969,Z969⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5796 u43 43),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2939 57),(R (R Z6526 u88 88) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4367 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1177 u88 88),Z5368,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2131 u109 109),(R Z5986 u88 88),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6704 u111 111) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z578,(R Z4679 u117 117),Z578,Z578⟩,⟨(R u84 Z1434 84),(R Z5479 u43 43),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6162 u116 116),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3503,(R Z7132 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3799,(R (R Z7685 u111 111) u116 116),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4885 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1753 100),(R Z5730 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2662 u116 116),Z6400,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4227,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1038,(R (R Z5281 u43 43) u117 117),Z1038,Z1038⟩,⟨Z1966,(R Z5818 u109 109),Z1966,Z1966⟩,⟨(R u121 Z2958 121),(R Z6568 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4533,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1280 121),(R (R Z5386 u43 43) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,Z6030,Z2188,Z2188⟩,⟨Z3328,(R Z6861 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z599,Z4770,Z599,Z599⟩,⟨(R Z1497 u94 94),(R Z5499 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,Z6202,Z2472,Z2472⟩,⟨Z3570,(R (R Z7254 u28 28) u111 111),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R (R Z7738 u28 28) u111 111),(R u1 Z43 1)⟩,⟨Z882,Z5198,Z882,Z882⟩,⟨(R u100 Z1796 100),(R Z5754 u43 43),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2745 u61 61),Z6446,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4285,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z5301,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5841,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z6628,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4587 u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1363 u28 28),Z5406,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,Z6078,Z2261,Z2261⟩,⟨Z3380,Z6896,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z691 78),Z4792,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1582 96),(R Z5543 u109 109),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2507,(R Z6256 u28 28),Z2507,Z2507⟩,⟨Z3642,(R Z7413 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R (R Z7763 u28 28) u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z5220,Z909,Z909⟩,⟨(R (R u100 Z1867 100) u116 116),Z5774,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2842,(R (R Z6494 u28 28) u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z343 7),Z4315,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5326 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2061 100),(R Z5868 u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3120,(R Z6666 u116 116),Z3120,Z3120⟩⟩,⟨⟨Z548,(R (R Z4634 u109 109) u117 117),Z548,Z548⟩,⟨Z1388,(R Z5456 u109 109),Z1388,Z1388⟩,⟨(R u100 Z2283 100),Z6124,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3439,(R (R Z6998 u28 28) u111 111),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z722 7),Z4821,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1669 1),(R (R Z5562 u109 109) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2570,Z6316,Z2570,Z2570⟩,⟨Z3690,(R Z7510 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3759,(R Z7627 u111 111),(R u1 Z10 1)⟩,⟨(R u96 Z790 96),(R (R Z4868 u43 43) u109 109),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1735 u36 36),Z5711,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2634,Z6368,Z2634,Z2634⟩⟩,⟨⟨Z247,(R Z4045 u127 127),(R (R Z7849 u111 111) u116 116),Z247⟩,⟨(R u84 Z1010 84),(R Z5267 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,(R (R Z5801 u43 43) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z6536 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4390 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5373 u43 43),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z5998,Z2151,Z2151⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6713,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z582,(R Z4695 u117 117),Z582,Z582⟩,⟨(R u96 Z1439 96),(R (R Z5484 u109 109) u117 117),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2409,Z6172,Z2409,Z2409⟩,⟨Z3519,(R Z7136 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R (R Z7693 u28 28) u88 88),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4890 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,⟨(R u56 Z2667 56),(R Z6410 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1050,(R Z5286 u109 109),Z1050,Z1050⟩,⟨Z1974,(R Z5823 u109 109),Z1974,Z1974⟩,⟨(R u121 Z2962 121),Z6582,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4555 u43 43),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u30 Z1294 30),(R Z5391 u109 109),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2230,Z6046,Z2230,Z2230⟩,⟨Z3341,Z6884,Z3341,Z3341⟩⟩,⟨⟨(R Z620 u14 14),(R Z4776 u109 109),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5505 u117 117) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6216,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3606,Z7271,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R (R Z7745 u28 28) u111 111),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),Z5202,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1817,(R Z5759 u43 43),Z1817,Z1817⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6456 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4290,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R Z5306 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z5846 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),Z6636,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z525,(R Z4595 u43 43),Z525,Z525⟩,⟨Z1369,(R Z5411 u127 127),Z1369,Z1369⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6092 u111 111),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3386,Z6900,Z3386,Z3386⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4797,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1638 96),(R Z5547 u117 117),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2516 57),Z6272,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,(R (R Z7451 u28 28) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3985,(R (R Z7767 u28 28) u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),(R Z5226 u43 43),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R Z5779 u117 117),Z1871,Z1871⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6502 u88 88),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4330,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z5332 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),Z5958,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3195 126),Z6674,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z555,(R Z4643 u109 109),Z555,Z555⟩,⟨Z1392,Z5462,Z1392,Z1392⟩,⟨Z2291,(R Z6132 u28 28),Z2291,Z2291⟩,⟨Z3446,(R Z7031 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),Z4849,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5568 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6326,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3708,(R Z7527 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R Z7648 u28 28),(R u1 Z14 1)⟩,⟨(R u96 (R u78 Z796 78) 96),(R (R Z4872 u43 43) u117 117),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u100 Z1741 100),(R Z5716 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2652,Z6380,Z2652,Z2652⟩⟩,⟨⟨(R Z271 u14 14),Z4199,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5271,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5806 u43 43) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),(R Z6550 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z444,Z4403,Z444,Z444⟩,⟨(R u121 Z1265 121),Z5377,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6010,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3319,(R Z6762 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z589,(R Z4714 u117 117),Z589,Z589⟩,⟨(R u30 Z1455 30),Z5489,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2422 u43 43),Z6182,(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3528,(R Z7167 u111 111),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3826,(R Z7701 u88 88),Z35⟩,⟨(R u65 Z851 65),Z4896,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5741,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6424,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z314 7),Z4254,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u69 69),(R (R Z5291 u109 109) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1981 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6596 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z485 78),Z4563,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1328,(R (R Z5396 u109 109) u127 127),Z1328,Z1328⟩,⟨(R Z2238 u111 111),Z6056,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3355,Z6888,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z628 78),(R Z4780 u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1569,(R Z5534 u109 109),Z1569,Z1569⟩,⟨Z2498,(R Z6228 u116 116),Z2498,Z2498⟩,⟨Z3611,(R Z7322 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R (R Z7751 u28 28) u111 111),(R u65 Z68 65)⟩,⟨Z897,(R Z5207 u127 127),Z897,Z897⟩,⟨(R u100 Z1849 100),(R (R Z5764 u109 109) u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 Z2828 56),Z6472,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4297 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1109,Z5313,Z1109,Z1109⟩,⟨(R Z2024 u111 111),(R Z5853 u117 117),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z3069 u127 127),(R Z6646 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z538,(R (R Z4607 u43 43) u117 117),Z538,Z538⟩,⟨Z1375,Z5420,Z1375,Z1375⟩,⟨Z2272,Z6100,Z2272,Z2272⟩,⟨Z3413,(R Z6957 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z705,Z4807,Z705,Z705⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R Z5552 u43 43),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R u121 Z2535 121),(R Z6288 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,Z7467,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4005,(R Z7796 u116 116),(R Z163 u36 36)⟩,⟨Z943,Z5230,Z943,Z943⟩,⟨Z1888,(R (R Z5785 u117 117) u127 127),Z1888,Z1888⟩,⟨(R u56 Z2884 56),(R Z6510 u88 88),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z386 u88 88),Z4346,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u7 Z1148 7),(R Z5336 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),Z5968,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3201 126),(R Z6684 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z564,Z4650,Z564,Z564⟩,⟨Z1423,Z5467,Z1423,Z1423⟩,⟨(R (R Z2316 u46 46) u61 61),Z6142,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3471,Z7083,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),Z4853,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z5573 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),Z6334,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3725,(R Z7566 u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z7656,(R u1 Z18 1)⟩,⟨(R u96 (R u78 Z800 78) 96),(R (R Z4879 u109 109) u117 117),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u100 Z1749 100),(R (R Z5721 u43 43) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2658,(R Z6392 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R u78 Z290 78),(R Z4222 u109 109),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1025,(R (R Z5277 u43 43) u109 109),Z1025,Z1025⟩,⟨Z1954,(R (R Z5812 u43 43) u117 117),Z1954,Z1954⟩,⟨(R u121 Z2954 121),(R (R Z6560 u28 28) u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4417 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1274 121),(R (R Z5382 u43 43) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2183,(R Z6022 u116 116),Z2183,Z2183⟩,⟨Z3323,(R Z6844 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z594,(R Z4730 u127 127),Z594,Z594⟩,⟨Z1485,Z5494,Z1485,Z1485⟩,⟨Z2454,(R Z6192 u88 88),Z2454,Z2454⟩,⟨Z3550,(R Z7200 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z7729 u88 88),(R u1 Z39 1)⟩,⟨Z859,(R Z4903 u127 127),Z859,Z859⟩,⟨(R Z1791 u43 43),(R Z5748 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6434,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4274,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5296,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1990 7),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z6620 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z496,(R Z4575 u117 117),Z496,Z496⟩,⟨(R Z1340 u94 94),Z5401,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2242,Z6068,Z2242,Z2242⟩,⟨Z3373,Z6892,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z680 78),Z4788,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1577 u32 32),(R Z5538 u117 117),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2503 u111 111),Z6244,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3633,(R (R Z7359 u28 28) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3880,(R (R Z7757 u28 28) u116 116),Z87⟩,⟨(R u84 Z903 84),(R Z5214 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1857 100),Z5769,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2833 56),(R Z6486 u116 116),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4309 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5321,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u56 Z2046 56),(R (R Z5859 u117 117) u127 127),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6654,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z544,(R Z4625 u109 109),Z544,Z544⟩,⟨Z1379,Z5425,Z1379,Z1379⟩,⟨(R u100 Z2277 100),Z6112,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3427,(R Z6983 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z4817 u43 43),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R (R Z5558 u43 43) u127 127),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R u121 Z2548 121),Z6300,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,(R Z7484 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4015 u43 43),(R Z7834 u111 111),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z948 84),Z5258,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1898,(R (R Z5791 u43 43) u109 109),Z1898,Z1898⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6518 u88 88),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4355 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5364 u43 43),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z5976,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z6692 u111 111),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z574,Z4666,Z574,Z574⟩,⟨(R u84 Z1428 84),(R Z5472 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2386 126),Z6152,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3491,(R Z7104 u111 111),Z3491,Z3491⟩⟩,⟨⟨Z776,(R Z4859 u43 43),Z776,Z776⟩,⟨Z1706,Z5579,Z1706,Z1706⟩,⟨Z2619,(R Z6344 u116 116),Z2619,Z2619⟩,⟨Z3735,(R Z7589 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R (R Z7594 u28 28) u111 111),(R u1 Z6 1)⟩,⟨(R u78 Z785 78),(R Z4864 u117 117),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1730,(R Z5708 u43 43),Z1730,Z1730⟩,⟨Z2630,(R Z6358 u88 88),Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4031,Z7845,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z5263,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z5797 u43 43),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2940 57),(R (R Z6528 u88 88) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4377,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1198 56),(R Z5369 u117 117),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2136,(R Z5988 u88 88),Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6708 u111 111),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z579,Z4686,Z579,Z579⟩,⟨(R u84 Z1435 84),(R (R Z5480 u43 43) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6164 u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3505,(R Z7133 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R Z7687 u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4887,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1754 100),(R (R Z5731 u109 109) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2663 u116 116),Z6404,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4235,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1044,(R Z5283 u43 43),Z1044,Z1044⟩,⟨Z1971,(R (R Z5819 u109 109) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2959 121),Z6572,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4535,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1282,(R Z5388 u43 43),Z1282,Z1282⟩,⟨Z2219,Z6032,Z2219,Z2219⟩,⟨Z3335,Z6862,Z3335,Z3335⟩⟩,⟨⟨Z612,Z4773,Z612,Z612⟩,⟨(R Z1498 u94 94),Z5501,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6208,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3572,(R (R Z7255 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R (R Z7739 u28 28) u116 116),(R u1 Z44 1)⟩,⟨Z883,(R Z5199 u43 43),Z883,Z883⟩,⟨(R u100 Z1797 100),(R Z5755 u43 43),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2815 126),Z6448,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4286,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1081 30),(R Z5302 u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1997 7),(R Z5842 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6630,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4590 u43 43) u109 109),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1364 u28 28),(R Z5407 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6080,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3382,Z6897,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z693 78),Z4793,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1584 96),Z5544,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2509 57),Z6260,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R Z7434 u28 28) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R (R Z7764 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,(R Z5221 u127 127),Z910,Z910⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5775 u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2851,(R (R Z6496 u28 28) u88 88),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z344 7),Z4325,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5329,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2067 100),(R (R Z5871 u117 117) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z3121 u116 116),(R Z6668 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z550,(R (R Z4635 u109 109) u117 117),Z550,Z550⟩,⟨Z1389,Z5457,Z1389,Z1389⟩,⟨(R u100 Z2285 100),(R Z6126 u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3441,(R (R Z6999 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R Z4822 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5564 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6318,Z2576,Z2576⟩,⟨Z3691,(R Z7513 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R Z7639 u88 88),(R u1 Z11 1)⟩,⟨Z791,(R Z4869 u43 43),Z791,Z791⟩,⟨(R Z1736 u36 36),Z5712,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2635,Z6370,Z2635,Z2635⟩⟩,⟨⟨(R Z268 u14 14),(R Z4046 u127 127),(R Z7850 u111 111),(R Z268 u14 14)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5268 u43 43),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1931,(R Z5802 u43 43),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z6538 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4393,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5374 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6002,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z6738 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z584,Z4702,Z584,Z584⟩,⟨Z1447,(R Z5486 u109 109),Z1447,Z1447⟩,⟨Z2411,Z6174,Z2411,Z2411⟩,⟨Z3521,(R Z7155 u111 111),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R (R (R Z7694 u28 28) u88 88) u111 111),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4892,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R Z5737 u127 127),Z1758,Z1758⟩,⟨Z2668,(R Z6412 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z309 7),Z4246,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1051,(R Z5287 u109 109),Z1051,Z1051⟩,⟨Z1975,(R (R Z5824 u109 109) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2963 121),Z6584,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z480,(R Z4558 u109 109),Z480,Z480⟩,⟨(R u30 Z1305 30),(R Z5392 u109 109),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2235,Z6048,Z2235,Z2235⟩,⟨Z3351,Z6885,Z3351,Z3351⟩⟩,⟨⟨(R Z621 u14 14),Z4777,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1553,(R Z5508 u127 127),Z1553,Z1553⟩,⟨Z2491,Z6218,Z2491,Z2491⟩,⟨Z3608,(R Z7275 u111 111),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R (R Z7746 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z891 84),Z5203,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1845 100),(R (R Z5760 u43 43) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2825,Z6460,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4293,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1090 30),(R Z5308 u117 117),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2016 71),(R Z5848 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),Z6638,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z526,(R Z4602 u43 43),Z526,Z526⟩,⟨Z1370,(R Z5413 u117 117),Z1370,Z1370⟩,⟨Z2269,(R Z6094 u116 116),Z2269,Z2269⟩,⟨Z3388,(R Z6907 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4798 u127 127),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1639 96),Z5549,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u57 Z2518 57),Z6276,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z7464,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3987,(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),(R Z5227 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1877,Z5781,Z1877,Z1877⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6504 u88 88),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4334 u43 43),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z5333,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨(R u126 Z3197 126),(R Z6678 u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z557,(R (R Z4646 u109 109) u127 127),Z557,Z557⟩,⟨Z1393,(R Z5463 u127 127),Z1393,Z1393⟩,⟨Z2306,Z6134,Z2306,Z2306⟩,⟨Z3447,(R Z7036 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),(R Z4850 u43 43),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z5570,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6328,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3710,(R (R Z7529 u28 28) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R (R Z7649 u28 28) u111 111),(R u1 Z15 1)⟩,⟨(R u78 Z797 78),(R Z4874 u43 43),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1743,(R Z5718 u43 43),Z1743,Z1743⟩,⟨Z2655,Z6382,Z2655,Z2655⟩⟩,⟨⟨(R Z272 u14 14),Z4213,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5273 u117 117),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5807 u43 43) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6552 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z450,(R Z4406 u117 117),Z450,Z450⟩,⟨(R u121 Z1268 121),(R Z5378 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z6012,Z2171,Z2171⟩,⟨Z3320,(R Z6783 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z591,(R Z4715 u117 117),Z591,Z591⟩,⟨Z1461,(R Z5490 u117 117),Z1461,Z1461⟩,⟨(R Z2423 u43 43),Z6184,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3545,(R Z7178 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R Z7723 u88 88),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z4897 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),(R Z5742 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2731,Z6428,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z315 7),Z4258,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5292,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1984 7),(R Z5830 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6600,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z486,Z4570,Z486,Z486⟩,⟨(R Z1336 u94 94),Z5397,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2239,(R Z6058 u88 88),Z2239,Z2239⟩,⟨Z3357,Z6889,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z631 78),Z4782,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1571,Z5535,Z1571,Z1571⟩,⟨Z2500,Z6232,Z2500,Z2500⟩,⟨Z3613,(R Z7341 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R (R Z7752 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z899,Z5208,Z899,Z899⟩,⟨(R u100 Z1851 100),(R Z5766 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 Z2829 56),Z6474,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4299 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,Z5316,Z1112,Z1112⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨Z3071,(R Z6648 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z540,(R Z4614 u43 43),Z540,Z540⟩,⟨Z1376,Z5421,Z1376,Z1376⟩,⟨(R u100 Z2273 100),Z6102,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3415,(R Z6961 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),Z4811,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),(R Z5553 u43 43),(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u121 Z2541 121),Z6292,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,Z7475,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4011,(R Z7812 u111 111),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z944 84),(R Z5231 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1893,(R Z5788 u127 127),Z1893,Z1893⟩,⟨(R u56 Z2885 56),(R Z6512 u88 88),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z387,Z4350,Z387,Z387⟩,⟨(R u7 Z1149 7),Z5338,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),Z5970,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3202 126),Z6686,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z571 u28 28),Z4654,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5468,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6144,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3472,(R Z7084 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R Z754 u111 111),(R Z4855 u117 117),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1701 65),Z5575,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z6338 u111 111),Z2611,Z2611⟩,⟨Z3727,(R Z7568 u28 28),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,Z7659,(R u65 Z19 65)⟩,⟨(R u96 Z801 96),(R Z4881 u109 109),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1750 100),(R Z5723 u43 43),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2659,(R Z6394 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z291 78),(R Z4223 u109 109),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1027,(R Z5278 u43 43),Z1027,Z1027⟩,⟨Z1957,(R (R (R Z5813 u43 43) u117 117) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4419 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5383 u43 43),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2185,(R Z6024 u116 116),Z2185,Z2185⟩,⟨Z3324,(R (R Z6845 u28 28) u111 111),Z3324,Z3324⟩⟩,⟨⟨Z596,(R Z4731 u127 127),Z596,Z596⟩,⟨Z1487,(R Z5495 u117 117),Z1487,Z1487⟩,⟨Z2459,(R Z6194 u28 28),Z2459,Z2459⟩,⟨Z3564,(R Z7217 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R (R Z7732 u88 88) u116 116),(R u1 Z40 1)⟩,⟨Z864,Z5193,Z864,Z864⟩,⟨(R u100 Z1792 100),(R (R Z5749 u117 117) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6440 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4278 u43 43),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5297 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R (R Z5837 u109 109) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6622 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,Z4582,Z499,Z499⟩,⟨Z1341,(R Z5402 u127 127),Z1341,Z1341⟩,⟨Z2254,Z6072,Z2254,Z2254⟩,⟨Z3375,Z6893,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z682 78),Z4789,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1579,Z5540,Z1579,Z1579⟩,⟨(R Z2504 u111 111),Z6248,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3635,(R (R Z7360 u28 28) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R Z7759 u28 28),Z88⟩,⟨(R u84 Z904 84),Z5215,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1859 100),(R Z5770 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u56 Z2834 56),(R Z6488 u116 116),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4310 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5322,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u56 Z2050 56),(R Z5862 u127 127),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6656,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z545,(R Z4630 u109 109),Z545,Z545⟩,⟨Z1384,Z5426,Z1384,Z1384⟩,⟨Z2278,Z6114,Z2278,Z2278⟩,⟨Z3428,(R Z6988 u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4818 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5559 u109 109),Z1659,Z1659⟩,⟨(R Z2556 u117 117),Z6304,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3674,(R (R Z7486 u111 111) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4022,(R Z7837 u111 111),(R u100 Z185 100)⟩,⟨(R u84 Z950 84),(R Z5259 u43 43),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R (R Z5792 u43 43) u109 109) u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6520 u88 88),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4362,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R Z5365 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z5978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6694 u116 116),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z575,Z4667,Z575,Z575⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5474 u43 43),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 Z2388 126),Z6154,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R Z7107 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4860 u109 109),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1712,(R Z5580 u127 127),Z1712,Z1712⟩,⟨Z2620,Z6348,Z2620,Z2620⟩,⟨Z3737,(R Z7590 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39699 ok39699)
