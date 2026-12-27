import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s27877 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17046683659) (lf 90117) (lf 90117)) (node (lf 4228243495) (lf 9371981922920320254016) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 828750302432985110) (lf 14430134467) (lf 14430134467)) (lf 3227907)) (node (node (lf 2214731789) (lf 15033171996) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 126459138850916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 999900283755282474) (lf 53332690034767) (lf 53332690034767)) (lf 3522871)) (node (node (lf 10477894764999764770828) (lf 9371783757939645825076) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557105825) (lf 1103475378334548006) (lf 106115557105825) (lf 106115557105825)) (lf 61029942616135) (lf 3482023)) (node (node (lf 12282290339) (lf 9371900852629469298742) (lf 12282290339) (lf 12282290339)) (node (lf 1712325) (lf 855785093397463048) (lf 1712325) (lf 1712325)) (lf 1108019663920054450) (lf 954863182198259723))) (node (node (node (lf 106663500726404) (lf 1116991671687872540) (lf 106663500726404) (lf 106663500726404)) (node (lf 3959873587) (lf 126457528238156) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1044936278955327514) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 12013707411) (lf 7084369473998944649260) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 1103490769484300296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17114587355) (lf 8560289153779092930622) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 1318945) (lf 9371900851529957670964) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1103496269726875696) (lf 13624713411) (lf 13624713411)) (lf 9076870068535266394310) (lf 3416479)) (node (node (lf 11879620745) (lf 9372062982216054931510) (lf 11879620745) (lf 11879620745)) (node (lf 119860459299010) (lf 7453151215494289850380) (lf 119860459299010) (lf 119860459299010)) (lf 17114800375) (lf 1116994970222805003))) (node (node (node (lf 11074117765) (lf 1026922976333217820) (lf 11074117765) (lf 11074117765)) (node (lf 169328347742228) (lf 139652204838996) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843415) (lf 882806692772347936) (lf 1843415) (lf 1843415)) (lf 3490073)) (node (node (lf 116560313360530) (lf 9150503889449974857772) (lf 116560313360530) (lf 116560313360530)) (node (lf 864795044787683500) (lf 1103478675661520916) (lf 864795044787683500) (lf 864795044787683500)) (lf 17248821457) (lf 3342673)) (node (node (lf 12013838499) (lf 8486529193584326639668) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 1103496271203270726) (lf 13758931139) (lf 13758931139)) (lf 2040041) (lf 119852807454731)) (node (node (lf 10994466657705893576714) (lf 117660227125306) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 936861435992506508) (lf 8191075021639542636556) (lf 936861435992506508) (lf 936861435992506508)) (lf 2105589) (lf 1117004865827602443))) (node (node (node (lf 614411) (lf 1026937269984591900) (lf 614411) (lf 614411)) (node (lf 11437260579116744491030) (lf 8412724223781565628506) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610379350171) (lf 7453250307880231714852) (lf 122610379350171) (lf 122610379350171)) (lf 3195179)) (node (node (lf 153933775536136) (lf 6863008549512073887796) (lf 153933775536136) (lf 153933775536136)) (node (lf 12819325111) (lf 1103472079396962336) (lf 12819325111) (lf 12819325111)) (lf 1859747) (lf 3318163)) (node (node (lf 12148121765) (lf 7527136373262611120182) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 8559955857719852957704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17047609574) (lf 11543085067)) (node (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513262256791076880) (lf 828750302298767380) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 140204310388927) (lf 14630469639)))) (node (node (node (node (lf 155659) (lf 954857684640038940) (lf 155659) (lf 155659)) (node (lf 35737416622125) (lf 8265096220299510841420) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 8191075027137100775446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326211)) (node (node (lf 3288473609) (lf 15301640220) (lf 3288473609) (lf 3288473609)) (node (lf 106115288719541) (lf 139653412798566) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909938767) (lf 1044939579503476798) (lf 52232909938767) (lf 52232909938767)) (lf 3506491)) (node (node (lf 1279039888305586188) (lf 8265006135112823734324) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7121298999747529801888) (lf 1103490771497566246) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 56631493189671) (lf 3506547)) (node (node (lf 126456052375714) (lf 9371909859828724056118) (lf 126456052375714) (lf 126456052375714)) (node (lf 1908945) (lf 8191246156226359771144) (lf 1908945) (lf 1908945)) (lf 2007221) (lf 1026920777309929483))) (node (node (node (lf 2483101701) (lf 954863182198259740) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 117661971955796) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 828753601639006240) (lf 14967038163) (lf 14967038163)) (lf 3326221)) (node (node (lf 12013756563) (lf 9371765739143089799212) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 1103509461182251016) (lf 105015911211163) (lf 105015911211163)) (lf 53332689952801) (lf 3342661)) (node (node (lf 53330676293661) (lf 8486466143189543338036) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 134702926594110) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266164902) (lf 3441023)) (node (node (lf 12416589961) (lf 8412580091001303466042) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 8781316788803793485836) (lf 44535388921869) (lf 44535388921869)) (lf 17114783959) (lf 963875879145439243))) (node (node (node (lf 13221798021) (lf 918839882200645660) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 9150566962934502342742) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950549) (lf 1044936279357980704) (lf 16711950549) (lf 16711950549)) (lf 3375389)) (node (node (lf 5838921751) (lf 9371909854331165917228) (lf 5838921751) (lf 5838921751)) (node (lf 69823350956091) (lf 1103490770289606676) (lf 69823350956091) (lf 69823350956091)) (lf 9445746397716005126304) (lf 3490133)) (node (node (lf 15235113123) (lf 126455917625396) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 1103503968053215306) (lf 125907840311491) (lf 125907840311491)) (lf 15973761226) (lf 136347495137291)) (node (node (lf 102266125508770) (lf 119859250413626) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465227) (lf 8560145011103226118156) (lf 5436465227) (lf 5436465227)) (lf 2007229) (lf 1026937269984591883))) (node (node (node (lf 81000834017446539126980612) (lf 981902372551442460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503480342) (lf 9371972930014716657754) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999920078253801626) (lf 8191237164420267802660) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569)) (node (node (lf 10404368996933625331722) (lf 8264961099116549947444) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1581121) (lf 1103490771094913056) (lf 1581121) (lf 1581121)) (lf 7047258149) (lf 3490145)) (node (node (lf 15369412773) (lf 8412580088802280210486) (lf 15369412773) (lf 15369412773)) (node (lf 12027736546106338197510) (lf 7305586267904576503816) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 679987) (lf 864790088797028363)) (node (node (lf 103915728511117) (lf 9150548936441364922432) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 7453205263087864905748) (lf 1728595) (lf 1728595)) (lf 1153061708849987774) (lf 1026943867054456843)))) (node (node (node (node (lf 548899) (lf 837768490630152220) (lf 548899) (lf 548899)) (node (lf 1369129474381430800) (lf 117661435084876) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1531270608053633044) (lf 855785094336987158) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3547567)) (node (node (lf 5436219409) (lf 17046683676) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184567) (lf 1103463281693196296) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357382577635406) (lf 1044943977549987910) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3277119)) (node (node (lf 1826977) (lf 9371810779537410097204) (lf 1826977) (lf 1826977)) (node (lf 9445602264933327044768) (lf 1103509463195516966) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 128108608413863) (lf 3408249)) (node (node (lf 15637733541) (lf 8486529194683838267446) (lf 15637733541) (lf 15637733541)) (node (lf 1663051) (lf 6051198665889813790732) (lf 1663051) (lf 1663051)) (lf 8121147479) (lf 864793387331960843))) (node (node (node (lf 2483200005) (lf 1116992771199516700) (lf 2483200005) (lf 2483200005)) (node (lf 12550824099) (lf 8412724220483030745172) (lf 12550824099) (lf 12550824099)) (node (lf 14967038103) (lf 8560036935707285307424) (lf 14967038103) (lf 14967038103)) (lf 3260687)) (node (node (lf 3557007381) (lf 9150422824656682041388) (lf 3557007381) (lf 3557007381)) (node (lf 846779546229620890) (lf 1103478675124649996) (lf 846779546229620890) (lf 846779546229620890)) (lf 123710025212065) (lf 3260743)) (node (node (lf 15033958561) (lf 8265123228703135580212) (lf 15033958561) (lf 15033958561)) (node (lf 8338874188302428700867) (lf 134704134553680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 197919140266084) (lf 98959536390151)) (node (node (lf 828759099600830600) (lf 9371810782835944980538) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388872717) (lf 828747003226963980) (lf 44535388872717) (lf 44535388872717)) (lf 16577650871) (lf 12885426187))) (node (node (node (lf 319495) (lf 12885426204) (lf 319495) (lf 319495)) (node (lf 9002857885867424759972) (lf 125358687682646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 8191237162221244547104) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 117659959222418) (lf 123156845821996) (lf 117659959222418) (lf 117659959222418)) (node (lf 11732417495893935570990) (lf 1103512760522489876) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 15504023779) (lf 3424599)) (node (node (lf 55528894341157) (lf 7084387493895012302902) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931077) (lf 1103509466953613406) (lf 13758931077) (lf 13758931077)) (lf 827469) (lf 837764092583575563)) (node (node (lf 3288703019) (lf 125356808634426) (lf 3288703019) (lf 3288703019)) (node (lf 5302214727) (lf 8559964871516177481748) (lf 5302214727) (lf 5302214727)) (lf 69826438225983) (lf 981902372551442443))) (node (node (node (lf 13691363460) (lf 1117010363385823260) (lf 13691363460) (lf 13691363460)) (node (lf 105015777091735) (lf 9372063002007264231514) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 882806693175001126) (lf 14832853205) (lf 14832853205)) (lf 3375413)) (node (node (lf 14698373275) (lf 9371765743541136310324) (lf 14698373275) (lf 14698373275)) (node (lf 1441187619047604256) (lf 1103475378200330276) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 128108474425509) (lf 3359079)) (node (node (lf 125905692565637) (lf 9371810780636921724982) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 828750301493461000) (lf 15503777987) (lf 15503777987)) (lf 2007251) (lf 981883680853491723)) (node (node (lf 846771849111306380) (lf 9150566950839874437184) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5704933395) (lf 828753600833699860) (lf 5704933395) (lf 5704933395)) (lf 17249067201) (lf 15301640199)))) (node (node (node (node (lf 1597573) (lf 981883680853491740) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 6051252716781923729434) (lf 14832803989) (lf 14832803989)) (lf 3227913)) (node (node (lf 5570207763) (lf 8043591158634331406380) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 1103478674856214536) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 1071978769453793374) (lf 140202833862871) (lf 140202833862871)) (lf 3408193)) (node (node (lf 1564823) (lf 8265096207105371308084) (lf 1564823) (lf 1564823)) (node (lf 5033730115) (lf 1103509463463952426) (lf 5033730115) (lf 5033730115)) (lf 135805726941383) (lf 3506553)) (node (node (lf 12416508041) (lf 126456051843126) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 828743704692031500) (lf 120410282221763) (lf 120410282221763)) (lf 8523800631) (lf 981886979388424203))) (node (node (node (lf 10000343173) (lf 954865381221548060) (lf 10000343173) (lf 10000343173)) (node (lf 29140480991253) (lf 9150611997831264501844) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 7231916398394055458848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227927)) (node (node (lf 117110136283283) (lf 9371810775139363586092) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107373) (lf 1103464382010146836) (lf 12685107373) (lf 12685107373)) (lf 123710025113761) (lf 3195211)) (node (node (lf 3422871587) (lf 8412724202890844700724) (lf 3422871587) (lf 3422871587)) (node (lf 11953868503918561476612) (lf 1103496270666399806) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16712016103) (lf 105557411463179)) (node (node (lf 1044936280432230536) (lf 8412670162993851039802) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 112713566560397) (lf 6051252709085342334988) (lf 112713566560397) (lf 112713566560397)) (lf 206716307161192) (lf 1008918473160097803))) (node (node (node (lf 1122437) (lf 1117004865827602460) (lf 1122437) (lf 1122437)) (node (lf 9002857885867424645268) (lf 9371981935014948159574) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224209946) (lf 8191291205416773091360) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211559)) (node (node (lf 2214764553) (lf 126455380754476) (lf 2214764553) (lf 2214764553)) (node (lf 140200686117051) (lf 1103490770423824406) (lf 140200686117051) (lf 140200686117051)) (lf 1892579) (lf 3440987)) (node (node (lf 12148056227) (lf 8412553067204515938358) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 6493920521460625080328) (lf 125908377247941) (lf 125908377247941)) (lf 69826438291535) (lf 981879282806915083)) (node (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 7453178241490100633620) (lf 7449862223) (lf 7449862223)) (lf 141304358953199) (lf 1117010363385823243))) (node (node (node (lf 647185) (lf 14630469660) (lf 647185) (lf 647185)) (node (lf 105015642841239) (lf 126458870415456) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804045) (lf 999900283486847014) (lf 14832804045) (lf 14832804045)) (lf 3522869)) (node (node (lf 18143888236557) (lf 8264979113515059462196) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744825) (lf 1103490771363348516) (lf 141300197744825) (lf 141300197744825)) (lf 1099004218327990436) (lf 3309929)) (node (node (lf 10847144907794593103878) (lf 8265096208204882935862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712327) (lf 7674566185375712411656) (lf 1712327) (lf 1712327)) (lf 2023603) (lf 1116991671687872523)) (node (node (lf 4228259887) (lf 9371954901322555981888) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 855785094202769428) (lf 14698586323) (lf 14698586323)) (lf 1157564758855778496) (lf 15435874311))))) (node (node (node (node (node (lf 286725) (lf 1144050653250650123) (lf 286725) (lf 286725)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 7010483406417541988374) (lf 14430134419) (lf 14430134419)) (lf 3252619)) (node (node (lf 3288473613) (lf 1117015860944044060) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 136354743648356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 1044936280029069354) (lf 69825498701915) (lf 69825498701915)) (lf 3359035)) (node (node (lf 1279039888305635348) (lf 7527136372163099492404) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115288670369) (lf 1103478676869480486) (lf 106115288670369) (lf 106115288670369)) (lf 61029942616103) (lf 3359091)) (node (node (lf 15503515811) (lf 8412679167994082541622) (lf 15503515811) (lf 15503515811)) (node (lf 15638077637) (lf 999900281473581064) (lf 15638077637) (lf 15638077637)) (lf 2040053) (lf 963870381587218443))) (node (node (node (lf 1089541) (lf 1144013269854748700) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 136353133035596) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672326) (lf 828752502127362080) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244301)) (node (node (lf 14161191059) (lf 8412535047308448284716) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814563866) (lf 1103492968507588616) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17114587351) (lf 8191291226307494019142) (lf 17114587351) (lf 17114587351)) (lf 3178821)) (node (node (lf 4362346525) (lf 8043744285419708792884) (lf 4362346525) (lf 4362346525)) (node (lf 14161584323) (lf 1103503966308384816) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266394278) (lf 3359103)) (node (node (lf 15637815461) (lf 7527136375461634375738) (lf 15637815461) (lf 15637815461)) (node (lf 1679437) (lf 7674512144379207122956) (lf 1679437) (lf 1679437)) (lf 16712130791) (lf 1144016568389681163))) (node (node (node (lf 13221601413) (lf 12482723868) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740181) (lf 9372062998708729348180) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950551) (lf 891813892027105312) (lf 16711950551) (lf 16711950551)) (lf 3522841)) (node (node (lf 954862087049461892) (lf 9371864818334892130348) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 134702523645972) (lf 1564735) (lf 1564735)) (lf 15101206689) (lf 3375445)) (node (node (lf 15235063971) (lf 125356405981236) (lf 15235063971) (lf 15235063971)) (node (lf 14295802051) (lf 1103503967784779846) (lf 14295802051) (lf 14295802051)) (lf 16040878251) (lf 123151744991243)) (node (node (lf 11611234467) (lf 9150548933142830039098) (lf 11611234467) (lf 11611234467)) (node (lf 990906280989769868) (lf 6272631652368769122316) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105565) (lf 1144026463994478603))) (node (node (node (lf 1155085) (lf 14227767324) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 123159932829786) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 855785095276511268) (lf 122610245066955) (lf 122610245066955)) (lf 3244331)) (node (node (lf 1269787) (lf 7084369478396991160372) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 1103473178908606496) (lf 140200551866551) (lf 140200551866551)) (lf 1876069) (lf 3375457)) (node (node (lf 11611185285) (lf 7822284278442500816950) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 6493929528659879837704) (lf 1630279) (lf 1630279)) (lf 974931) (lf 1116987273641295883)) (node (node (lf 103915460059301) (lf 9150539929242110165056) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513262256791060496) (lf 7010483405318030360596) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 140203773386943) (lf 14630469643)))) (node (node (node (node (lf 286731) (lf 1026915279751708700) (lf 286731) (lf 286731)) (node (lf 35737416605713) (lf 116561923440716) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 8560009908611962896406) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 5435957257) (lf 1117018059967332380) (lf 5435957257) (lf 5435957257)) (node (lf 12416639157) (lf 9372063008604333998182) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 999906881764573252) (lf 69825364451415) (lf 69825364451415)) (lf 3522875)) (node (node (lf 1319067) (lf 8412580087702768582708) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595545776) (lf 1103492970520854566) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 61029808136231) (lf 3539315)) (node (node (lf 11879637157) (lf 119858981978166) (lf 11879637157) (lf 11879637157)) (node (lf 1712265) (lf 5534689831825006821388) (lf 1712265) (lf 1712265)) (lf 2023543) (lf 12214255623))) (node (node (node (lf 4630585349) (lf 1008906378532012060) (lf 4630585349) (lf 4630585349)) (node (lf 12550856883) (lf 9150548947436481200212) (lf 12550856883) (lf 12550856883)) (node (lf 14430134471) (lf 7231871362397781671968) (lf 14430134471) (lf 14430134471)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 7084387488397454164012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 1103512759717183496) (lf 855787295844221098) (lf 855787295844221098)) (lf 193520556818512) (lf 3162439)) (node (node (lf 4362346513) (lf 117659824472116) (lf 4362346513) (lf 4362346513)) (node (lf 15235342531) (lf 134703329247300) (lf 15235342531) (lf 15235342531)) (lf 9076870067985174806694) (lf 3506559)) (node (node (lf 15637881009) (lf 8486367067296275890234) (lf 15637881009) (lf 15637881009)) (node (lf 42336231399437) (lf 6051225687487578062860) (lf 42336231399437) (lf 42336231399437)) (lf 17114783927) (lf 981890277923356683))) (node (node (node (lf 7231862348606289805445) (lf 954868679756480540) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103916265447573) (lf 8412724221582542372950) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040021) (lf 7305766425083811184672) (lf 2040021) (lf 2040021)) (lf 3391773)) (node (node (lf 10256777044238822162438) (lf 8412697176895033917484) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823350956087) (lf 1103496267847827476) (lf 69823350956087) (lf 69823350956087)) (lf 1859683) (lf 3539285)) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 1103509465611436106) (lf 125908377182403) (lf 125908377182403)) (lf 15973761194) (lf 139646432673803)) (node (node (lf 1417261) (lf 9150566947541339553850) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 6493929535256949604372) (lf 5436465223) (lf 5436465223)) (lf 1810621) (lf 14227767307))) (node (node (node (lf 81000834017453136398098442) (lf 1008923970718318620) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101717107957927) (lf 126458467762266) (lf 101717107957927) (lf 101717107957927)) (node (lf 990912328639266970) (lf 828755801064947750) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337)) (node (node (lf 10404369013426366930954) (lf 8412535051706494795828) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 35738356162593) (lf 1103496268653133856) (lf 35738356162593) (lf 35738356162593)) (lf 57731139018789) (lf 3514795)) (node (node (lf 15369281669) (lf 8486367065097252634678) (lf 15369281669) (lf 15369281669)) (node (lf 12027736550504384708614) (lf 7674521149379438624776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1666396739890462770) (lf 918833285130780683)) (node (node (lf 846773498580123812) (lf 9371909865326282195008) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839167571) (lf 7674566191972782178324) (lf 5839167571) (lf 5839167571)) (lf 1148553160883421374) (lf 15033171979)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790088797028380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381414416) (lf 8412697194487219961932) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1531270608053633044) (lf 999900282413105174) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3383707)) (node (node (lf 1204243) (lf 1144050653250650140) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 1103472077786349576) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195735) (lf 1071965575314260038) (lf 123710025195735) (lf 123710025195735)) (lf 3309887)) (node (node (lf 1269911) (lf 7896125296833490157620) (lf 1269911) (lf 1269911)) (node (lf 9445602263833815416992) (lf 1103512761730449446) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 131407143526599) (lf 3424633)) (node (node (lf 12416589991) (lf 125356540198966) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 6124985642184786214924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121147447) (lf 918836583665713163))) (node (node (node (lf 4630683653) (lf 1144014369366392860) (lf 4630683653) (lf 4630683653)) (node (lf 12550824083) (lf 123159530176596) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 8560054950105794822176) (lf 16577650887) (lf 16577650887)) (lf 3293455)) (node (node (lf 5704491029) (lf 9371783753541599313964) (lf 5704491029) (lf 5704491029)) (node (lf 855786745484361882) (lf 134702523580428) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101321425) (lf 3293511)) (node (node (lf 2617548835) (lf 8412697181293080428596) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 134705074077790) (lf 1613893) (lf 1613893)) (lf 197920146923622) (lf 98959536390155)) (node (node (lf 1044936280432230564) (lf 8412634134196832010298) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436448781) (lf 7305604284502109274124) (lf 5436448781) (lf 5436448781)) (lf 9372063017957162926262) (lf 1144019866924613643))) (node (node (node (lf 581639) (lf 1116998268757737500) (lf 581639) (lf 581639)) (node (lf 9002857885867424759956) (lf 9150611998930776129622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 8191246169420499304480) (lf 52232909840411) (lf 52232909840411)) (lf 3178789)) (node (node (lf 2214780949) (lf 125355869110316) (lf 2214780949) (lf 2214780949)) (node (lf 11732696719070832541742) (lf 1103473178237517846) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 1876195) (lf 3490135)) (node (node (lf 55528894275589) (lf 7822257256844736544822) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369674949) (lf 1103512766159634536) (lf 15369674949) (lf 15369674949)) (lf 827437) (lf 918828887084204043)) (node (node (lf 24741897609229) (lf 9371972912422530613306) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 5903651739295679725588) (lf 6375989323) (lf 6375989323)) (lf 1720444884563640414) (lf 1008923970718318603))) (node (node (node (lf 112161729912964) (lf 1144031961552699420) (lf 112161729912964) (lf 112161729912964)) (node (lf 101717107859607) (lf 125359358771296) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 891813892429758502) (lf 14832853197) (lf 14832853197)) (lf 3391797)) (node (node (lf 120409073868947) (lf 7084387492795500675124) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926222913568) (lf 1103478676735262756) (lf 175926222913568) (lf 175926222913568)) (lf 1099005867797004484) (lf 3457383)) (node (node (lf 8412526040113556504708) (lf 8412634131997808754742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 7010483398720960593928) (lf 15503909063) (lf 15503909063)) (lf 2007219) (lf 1026919677798285323)) (node (node (lf 846773498580074636) (lf 8412724209487914467392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107619411) (lf 7231871355800711905300) (lf 6107619411) (lf 6107619411)) (lf 17249018081) (lf 15301640203)))) (node (node (node (node (lf 1335443) (lf 1008905279020367900) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 14295802005) (lf 828750302701420570) (lf 14295802005) (lf 14295802005)) (lf 3293449)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (node (lf 1116998273120780468) (lf 134702523547656) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17114603743) (lf 1071984267011932264) (lf 17114603743) (lf 17114603743)) (lf 3440961)) (node (node (lf 1826967) (lf 8412670159695316156468) (lf 1826967) (lf 1826967)) (node (lf 5033746499) (lf 134702523875376) (lf 5033746499) (lf 5033746499)) (lf 135805726941351) (lf 3539321)) (node (node (lf 15637880999) (lf 9371981917422762115126) (lf 15637880999) (lf 15637880999)) (node (lf 13758980291) (lf 7010429357724455305228) (lf 13758980291) (lf 13758980291)) (lf 7986798679) (lf 1026922976333217803))) (node (node (node (lf 11074084997) (lf 963872580610506780) (lf 11074084997) (lf 11074084997)) (node (lf 169328347856932) (lf 9371972926716181774420) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101255893) (lf 7674638256163890004000) (lf 15101255893) (lf 15101255893)) (lf 3277079)) (node (node (lf 117110136283269) (lf 8043699245025388494892) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559221) (lf 1103469879568367636) (lf 12953559221) (lf 12953559221)) (lf 15101305041) (lf 3178833)) (node (node (lf 6644097059) (lf 123157382692916) (lf 6644097059) (lf 6644097059)) (node (lf 11953940561512599404548) (lf 1103509464806129726) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1908967) (lf 112155286536203)) (node (node (lf 1044936280432214152) (lf 116560715481146) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724033677) (lf 6125039685380314759180) (lf 114912724033677) (lf 114912724033677)) (lf 25233924214) (lf 1026932871938015243))) (node (node (node (lf 106507) (lf 1144026463994478620) (lf 106507) (lf 106507)) (node (lf 1499191) (lf 136353804124246) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 8560289137286418513952) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227943)) (node (node (lf 153933775552532) (lf 136350985551916) (lf 153933775552532) (lf 153933775552532)) (node (lf 12953575607) (lf 1103496267982045206) (lf 12953575607) (lf 12953575607)) (lf 15504007363) (lf 3490139)) (node (node (lf 15369281699) (lf 8486340043499488362550) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 828743704423596040) (lf 117111747289221) (lf 117111747289221)) (lf 69826438291503) (lf 1008900880973791243)) (node (node (lf 3288702989) (lf 139650460008506) (lf 3288702989) (lf 3288702989)) (node (lf 1712209) (lf 6051252713483388846100) (lf 1712209) (lf 1712209)) (lf 141304358953183) (lf 1144031961552699403))) (node (node (node (lf 647215) (lf 1117012562409111580) (lf 647215) (lf 647215)) (node (lf 105015642742935) (lf 136354475212896) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008927827197329612) (lf 1044936279760633894) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3359031)) (node (node (lf 15944730714125) (lf 8412553066105004310580) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 1103496268921569316) (lf 106115691323553) (lf 106115691323553)) (lf 1099005867796758692) (lf 3342697)) (node (node (lf 10847144912192639614982) (lf 8412670160794827784246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638077639) (lf 8191075019440519381000) (lf 15638077639) (lf 15638077639)) (lf 1859795) (lf 1144013269854748683)) (node (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 999900282278887444) (lf 14295916739) (lf 14295916739)) (lf 3162371) (lf 15435874315))))) (node (node (node (node (node (lf 548869) (lf 810742494416699420) (lf 548869) (lf 548869)) (node (lf 7449600047) (lf 139650862661696) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 7305631311597431685142) (lf 14698569923) (lf 14698569923)) (lf 3293443)) (node (node (lf 5435957261) (lf 1144037459110920220) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 139653278580836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001999) (lf 1044936280431722544) (lf 53332690001999) (lf 53332690001999)) (lf 3391803)) (node (node (lf 1279039888305635340) (lf 7822284277342989189172) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197695665) (lf 134702523793446) (lf 141300197695665) (lf 141300197695665)) (lf 57731273252903) (lf 3391859)) (node (node (lf 15503646887) (lf 8486466144289054965814) (lf 15503646887) (lf 15503646887)) (node (lf 1908933) (lf 1044936277747367944) (lf 1908933) (lf 1908933)) (lf 2007269) (lf 981884780365135883))) (node (node (node (lf 872488965) (lf 837769590141796380) (lf 872488965) (lf 872488965)) (node (lf 12550840499) (lf 139651667968076) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672278) (lf 7305649331493499338784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260685)) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 1103496267042521096) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621479638) (lf 8781587036667273412678) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3195205)) (node (node (lf 6509830173) (lf 8265105214304626065460) (lf 6509830173) (lf 6509830173)) (node (lf 15235326147) (lf 1103509463866605616) (lf 15235326147) (lf 15235326147)) (lf 8781695141208057757862) (lf 3383707)) (node (node (lf 12416491657) (lf 7822284280641524072506) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 8191020978444014092300) (lf 44535388921925) (lf 44535388921925)) (lf 16712130743) (lf 918839882200645643))) (node (node (node (lf 11074183301) (lf 1116994970222805020) (lf 11074183301) (lf 11074183301)) (node (lf 103915996995749) (lf 8412697199984778100822) (lf 103915996995749) (lf 103915996995749)) (node (lf 2040023) (lf 936849888300892192) (lf 2040023) (lf 2040023)) (lf 3195163)) (node (node (lf 116560313360516) (lf 116559775957036) (lf 116560313360516) (lf 116560313360516)) (node (lf 35738356244535) (lf 1103486372243030036) (lf 35738356244535) (lf 35738356244535)) (lf 17248821409) (lf 3391829)) (node (node (lf 11476983971) (lf 9150611980239078457396) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 1103509465343000646) (lf 15369543875) (lf 15369543875)) (lf 16040681643) (lf 125351036682251)) (node (node (lf 12550774955) (lf 9371909862027747311674) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 828753600296828940) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105533) (lf 963886874261880843))) (node (node (node (lf 80999653353768227677749252) (lf 1117009263874179100) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544503578646) (lf 9150593986731289870426) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867210) (lf 1044936279626416164) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309867)) (node (node (lf 50031738724379) (lf 7822239241346715402292) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 134702523744288) (lf 17114325175) (lf 17114325175)) (lf 6778806341) (lf 3408225)) (node (node (lf 15369347237) (lf 7896071254737473241142) (lf 15369347237) (lf 15369347237)) (node (lf 56630687948871) (lf 828744803935240200) (lf 56630687948871) (lf 56630687948871)) (lf 974899) (lf 819754091852234763)) (node (node (lf 95119232770189) (lf 9371900858127027437632) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 7231844334202947633172) (lf 15101206733) (lf 15101206733)) (lf 1153061708850118878) (lf 1117012562409111563)))) (node (node (node (node (lf 548875) (lf 11543085084) (lf 548875) (lf 548875)) (node (lf 11215908654132681342992) (lf 9150539935839179931724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681647172) (lf 828753600967917590) (lf 186922681647172) (lf 186922681647172)) (lf 3449251)) (node (node (lf 3288604689) (lf 15435874332) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297269) (lf 139654620758136) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364418639) (lf 1044942878038360132) (lf 69825364418639) (lf 69825364418639)) (lf 3211583)) (node (node (lf 1319063) (lf 105565196386356) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 1103496269055787046) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 108203214782563847118798886) (lf 3252619)) (node (node (lf 12416508069) (lf 8412724203990356328502) (lf 12416508069) (lf 12416508069)) (node (lf 1908873) (lf 5682263784414951669772) (lf 1908873) (lf 1908873)) (lf 8523817079) (lf 12214255627))) (node (node (node (lf 2483134469) (lf 1026920777309929500) (lf 2483134469) (lf 2483134469)) (node (lf 12282388643) (lf 119860995244116) (lf 12282388643) (lf 12282388643)) (node (lf 14430134423) (lf 7305658338692754096160) (lf 14430134423) (lf 14430134423)) (lf 3211535)) (node (node (lf 1220629) (lf 8412553061706957799468) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 1103472078054785036) (lf 855787295844221082) (lf 855787295844221082)) (lf 193520556818464) (lf 3211591)) (node (node (lf 6510092321) (lf 9150548929844295155764) (lf 6510092321) (lf 6510092321)) (node (lf 14161633475) (lf 134703463465030) (lf 14161633475) (lf 14161633475)) (lf 1908841) (lf 3539327)) (node (node (lf 15637815433) (lf 105565599039546) (lf 15637815433) (lf 15637815433)) (node (lf 5167996941) (lf 6125012663782550487052) (lf 5167996941) (lf 5167996941)) (lf 16577781975) (lf 1008911876090232843))) (node (node (node (lf 73735) (lf 963875879145439260) (lf 73735) (lf 73735)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 2040033) (lf 8191210140623480274976) (lf 2040033) (lf 2040033)) (lf 3440925)) (node (node (lf 12282159251) (lf 119858310889516) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 1103503964429336596) (lf 69823216705591) (lf 69823216705591)) (lf 6913040483) (lf 3359063)) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 1103509466014089296) (lf 14295867589) (lf 14295867589)) (lf 15973564586) (lf 810742494416699403)) (node (node (lf 26941055131685) (lf 123157785346106) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 828744804740546580) (lf 6376005711) (lf 6376005711)) (lf 140753864720572) (lf 1117009263874179083))) (node (node (node (lf 112711552835717) (lf 1026938369496236060) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 136354072559706) (lf 101717107957911) (lf 101717107957911)) (node (lf 999919527894007962) (lf 828759099599880230) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309873)) (node (node (lf 12550627475) (lf 100067638165556) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 1103509462792863776) (lf 175926223028272) (lf 175926223028272)) (lf 6778560549) (lf 3539297)) (node (node (lf 99517413499013) (lf 105565330604086) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504854511622) (lf 8559964864919107715080) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2023669) (lf 954862082686615563)) (node (node (lf 792728653582860428) (lf 8412697187890150195264) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 8191075026037589147668) (lf 6107603027) (lf 6107603027)) (lf 17249067257) (lf 1117015860944044043)))) (node (node (node (node (lf 1204357) (lf 918833285130780700) (lf 1204357) (lf 1204357)) (node (lf 12953460909) (lf 119860458373196) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 1044936278686892054) (lf 186922681532436) (lf 186922681532436)) (lf 3178761)) (node (node (lf 1543675923) (lf 7822230229749414133804) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 1103473177297993736) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 1044949475108126800) (lf 140202833862875) (lf 140202833862875)) (lf 3350935)) (node (node (lf 1564827) (lf 112162266251316) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 1103478677137915946) (lf 1597507) (lf 1597507)) (lf 131407143526567) (lf 3449251)) (node (node (lf 11879637129) (lf 9150611981338590085174) (lf 11879637129) (lf 11879637129)) (node (lf 12175202411205714526218) (lf 6272559594774731063308) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8523800679) (lf 954865381221548043))) (node (node (node (lf 4630814725) (lf 864793387331960860) (lf 4630814725) (lf 4630814725)) (node (lf 6863008549520194945170) (lf 9371954912317672259668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 828759099197227040) (lf 14430036119) (lf 14430036119)) (lf 3326223)) (node (node (lf 5704687637) (lf 105564659515436) (lf 5704687637) (lf 5704687637)) (node (lf 12953559227) (lf 1103490769752735756) (lf 12953559227) (lf 12953559227)) (lf 17248821471) (lf 3342663)) (node (node (lf 2885984291) (lf 119858847760436) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 134705745166440) (lf 55531042086981) (lf 55531042086981)) (lf 15638257893) (lf 100059182235659)) (node (node (lf 1044931881714614408) (lf 112162668904506) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5167947789) (lf 7453178237092054122508) (lf 5167947789) (lf 5167947789)) (lf 2039929) (lf 954875276826345483))) (node (node (node (lf 1122313) (lf 1144019866924613660) (lf 1122313) (lf 1122313)) (node (lf 9002839869819446395028) (lf 9371972927815693402198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224275530) (lf 8560181050895361425440) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227941)) (node (node (lf 1543675913) (lf 9150611975841031946284) (lf 1543675913) (lf 1543675913)) (node (lf 106115691405495) (lf 1103478675795738646) (lf 106115691405495) (lf 106115691405495)) (lf 15369789635) (lf 3359067)) (node (node (lf 10773348923200854310916) (lf 7896044233139708969014) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295801989) (lf 5460866824533992112136) (lf 14295801989) (lf 14295801989)) (lf 630829) (lf 954857684640038923)) (node (node (lf 3020251173) (lf 126456320278586) (lf 3020251173) (lf 3020251173)) (node (lf 6375989319) (lf 6051225691885624573972) (lf 6375989319) (lf 6375989319)) (lf 1720444884563640382) (lf 1026938369496236043))) (node (node (node (lf 13691617421) (lf 1008926169741606940) (lf 13691617421) (lf 13691617421)) (node (lf 135802102669479) (lf 9150612004428334268512) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 909828290939273254) (lf 15101305045) (lf 15101305045)) (lf 3424565)) (node (node (lf 119859250946194) (lf 7822257255745224917044) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115691421873) (lf 134702523777060) (lf 106115691421873) (lf 106115691421873)) (lf 1099005867797004452) (lf 3178857)) (node (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 126458200121538) (lf 7231844327605877866504) (lf 126458200121538) (lf 126458200121538)) (lf 2023651) (lf 12080021511)) (node (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 828755799856988180) (lf 6107586627) (lf 6107586627)) (lf 17249018049) (lf 1117018059967332363)))) (node (node (node (node (lf 1597587) (lf 1026919677798285340) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 9150611993433217990732) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 8191075029336124031002) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 10134659219) (lf 9150395803058917769260) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1103486371437723656) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612375) (lf 8560172060188781084734) (lf 140202699612375) (lf 140202699612375)) (lf 3506497)) (node (node (lf 1827007) (lf 116560312827956) (lf 1827007) (lf 1827007)) (node (lf 5570617411) (lf 1103489672657010736) (lf 5570617411) (lf 5570617411)) (lf 131407143297191) (lf 3187075)) (node (node (lf 15637733513) (lf 136351656640566) (lf 15637733513) (lf 15637733513)) (node (lf 14698520779) (lf 7231790286609372577804) (lf 14698520779) (lf 14698520779)) (lf 7986798647) (lf 12482723847))) (node (node (node (lf 13221568645) (lf 981886979388424220) (lf 13221568645) (lf 13221568645)) (node (lf 169328347856916) (lf 126458065109076) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761493) (lf 8191147090228696973344) (lf 1761493) (lf 1761493)) (lf 3408153)) (node (node (lf 98966046916740) (lf 8265060173910305767468) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559213) (lf 1103472078591655956) (lf 12953559213) (lf 12953559213)) (lf 15101304993) (lf 3211601)) (node (node (lf 11208532131) (lf 9150593965840568942644) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 1103490773510832196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16712016101) (lf 116553869918219)) (node (node (lf 1400875) (lf 9150539925943575281722) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 828750301761896460) (lf 121510062301325) (lf 121510062301325)) (lf 25233924200) (lf 13690830855))) (node (node (node (lf 221195) (lf 981901273039798300) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 139652339056726) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287405265141786) (lf 8781695102167609573408) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260711)) (node (node (lf 153933104447496) (lf 139649520484396) (lf 153933104447496) (lf 153933104447496)) (node (lf 140200686117047) (lf 1103509462121775126) (lf 140200686117047) (lf 140200686117047)) (lf 15504007331) (lf 3539291)) (node (node (lf 99517413499043) (lf 102266795671606) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311429) (lf 7231790284410349322248) (lf 125907840311429) (lf 125907840311429)) (lf 13503584176538181550126) (lf 1026915279751708683)) (node (node (lf 3020201997) (lf 9372062984415078187066) (lf 3020201997) (lf 3020201997)) (node (lf 12396644407632502292496) (lf 6125039689778361270292) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 141304358953151) (lf 1008926169741606923))) (node (node (node (lf 9961593105863934033926) (lf 1144034160575987740) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 7010591510958326464662) (lf 139653010145376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1071957877524906022) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 18143888187405) (lf 102266661453876) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744817) (lf 1103509463061299236) (lf 141300197744817) (lf 141300197744817)) (lf 1892455) (lf 3285391)) (node (node (lf 10847144912193109417990) (lf 116560447045686) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1908935) (lf 8560009900915381501960) (lf 1908935) (lf 1908935)) (lf 1859763) (lf 837769590141796363)) (node (node (lf 3154468903) (lf 9371972915721065496640) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1044936278552674324) (lf 14295916691) (lf 14295916691)) (lf 3187075) (lf 16643981319))))) (node (node (node (node (node (lf 286727) (lf 918828887084204060) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 9372062987713613070400) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7674566193072293806102) (lf 14698569875) (lf 14698569875)) (lf 3318163)) (node (node (lf 2214731785) (lf 1035953265466703900) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 136354877866086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 999903583229689918) (lf 69825498701911) (lf 69825498701911)) (lf 3440955)) (node (node (lf 1279038238836817932) (lf 8043645206227906461748) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197630113) (lf 1103486373450989606) (lf 141300197630113) (lf 141300197630113)) (lf 61029808365607) (lf 3424627)) (node (node (lf 127005875298467) (lf 117659958689846) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613961) (lf 8560145008904202862600) (lf 1613961) (lf 1613961)) (lf 2007253) (lf 1008906378532012043))) (node (node (node (lf 1409359877) (lf 864791188308672540) (lf 1409359877) (lf 1409359877)) (node (lf 12148170915) (lf 8412679184486756958292) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 8191093047033168429088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293453)) (node (node (lf 14161207443) (lf 9150404810258172526636) (lf 14161207443) (lf 14161207443)) (node (lf 11584834533905444192282) (lf 1103503963624030216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843297) (lf 8781650087062056714310) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 35736342732817) (lf 8412679166894570913844) (lf 35736342732817) (lf 35736342732817)) (node (lf 13624729795) (lf 1103512762401538096) (lf 13624729795) (lf 13624729795)) (lf 9076843046387410583718) (lf 3408255)) (node (node (lf 15637880997) (lf 7896071256936496496698) (lf 15637880997) (lf 15637880997)) (node (lf 5436448843) (lf 8559955859918876213260) (lf 5436448843) (lf 5436448843)) (lf 17114783975) (lf 954868679756480523))) (node (node (node (lf 13221666949) (lf 1144016568389681180) (lf 13221666949) (lf 13221666949)) (node (lf 103915996995733) (lf 119861129461846) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843413) (lf 999900283084193824) (lf 1843413) (lf 1843413)) (lf 3277083)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (node (lf 35738356244527) (lf 1103489670777962516) (lf 35738356244527) (lf 35738356244527)) (lf 141302345375905) (lf 3424597)) (node (node (lf 12013887651) (lf 9371972909123995729972) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 1103512763877933126) (lf 117111747289283) (lf 117111747289283)) (lf 15235375275) (lf 229387)) (node (node (lf 12550758563) (lf 8412697184591615311930) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989720716) (lf 1044936278015803404) (lf 990906280989720716) (lf 990906280989720716)) (lf 2007261) (lf 981901273039798283))) (node (node (node (lf 81000833945388945089052676) (lf 1144030862041055260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512780695877238806) (lf 125358956118106) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 8560145024297365651492) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801)) (node (node (lf 10404224881745549475850) (lf 7896026217641687826484) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1144019871287689398) (lf 1103489671583268896) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7047258181) (lf 3440993)) (node (node (lf 12148056197) (lf 8265006136212335362102) (lf 12148056197) (lf 12148056197)) (node (lf 12027664488512300269574) (lf 7231799291609604079624) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 811059) (lf 837768490630152203)) (node (node (lf 97318390243469) (lf 117660629778496) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034097868) (lf 7305631310497920057364) (lf 15034097868) (lf 15034097868)) (lf 1153061708850118846) (lf 1144034160575987723)))) (node (node (node (node (lf 286739) (lf 819754091852234780) (lf 286739) (lf 286739)) (node (lf 1369121227842879504) (lf 9371900864724097204300) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922681647124) (lf 7231871356900223533078) (lf 186922681647124) (lf 186922681647124)) (lf 3514795)) (node (node (lf 5436088337) (lf 16643981340) (lf 5436088337) (lf 5436088337)) (node (lf 12953526455) (lf 1103458883646619656) (lf 12953526455) (lf 12953526455)) (node (lf 12913288357932669026382) (lf 999907981276201030) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3244351)) (node (node (lf 1564833) (lf 9150449850652492824628) (lf 1564833) (lf 1564833)) (node (lf 9445602264933595480224) (lf 1103503965637296166) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 108203214755541699262988326) (lf 3375481)) (node (node (lf 11208532105) (lf 123157516910646) (lf 11208532105) (lf 11208532105)) (node (lf 1044949476048404616) (lf 5903624713299868942348) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 8121147495) (lf 1116992771199516683))) (node (node (node (lf 4630618117) (lf 12214255644) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 9150566961834990714964) (lf 12282388627) (lf 12282388627)) (node (lf 14967038151) (lf 8191102054232423186464) (lf 14967038151) (lf 14967038151)) (lf 3244303)) (node (node (lf 1946329093) (lf 102266124582956) (lf 1946329093) (lf 1946329093)) (node (lf 855787295844155546) (lf 1103475376589717516) (lf 855787295844155546) (lf 855787295844155546)) (lf 193520556703776) (lf 3227975)) (node (node (lf 15101075617) (lf 9371909858729212428340) (lf 15101075617) (lf 15101075617)) (node (lf 15235375299) (lf 134703731900490) (lf 15235375299) (lf 15235375299)) (lf 66527500755045) (lf 94560953008139)) (node (node (lf 15637880969) (lf 9150449853951027707962) (lf 15637880969) (lf 15637880969)) (node (lf 5436448837) (lf 6272586616372495335436) (lf 5436448837) (lf 5436448837)) (lf 16577781943) (lf 1026926274868150283))) (node (node (node (lf 188423) (lf 1026926274868150300) (lf 188423) (lf 188423)) (node (lf 103915996881045) (lf 9150593984532266614870) (lf 103915996881045) (lf 103915996881045)) (node (lf 136354475983060) (lf 8560145022098342395936) (lf 136354475983060) (lf 136354475983060)) (lf 3490077)) (node (node (lf 14429905047) (lf 8412724198492798189612) (lf 14429905047) (lf 14429905047)) (node (lf 69823216672815) (lf 1103509461987557396) (lf 69823216672815) (lf 69823216672815)) (lf 6778806339) (lf 3408215)) (node (node (lf 55528894275619) (lf 9372062981116543303732) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369609413) (lf 1103512764549021776) (lf 15369609413) (lf 15369609413)) (lf 15168258218) (lf 819749693805658123)) (node (node (lf 26941055131661) (lf 9150593969139103825978) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 7674521155976508391444) (lf 7449747535) (lf 7449747535)) (lf 2089087) (lf 1144030862041055243))) (node (node (node (lf 11543879812) (lf 14362001436) (lf 11543879812) (lf 11543879812)) (node (lf 105015777091751) (lf 139652607492186) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 855785095410728998) (lf 15101305051) (lf 15101305051)) (lf 3326257)) (node (node (lf 14698111123) (lf 9150404814656219037748) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028256) (lf 1103473179177041956) (lf 175926223028256) (lf 175926223028256)) (lf 13134550210374361710628) (lf 3391845)) (node (node (lf 125906229502117) (lf 9150449851752004452406) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036163) (lf 6125039683181291503624) (lf 14430036163) (lf 14430036163)) (lf 2007267) (lf 963869282075574283)) (node (node (lf 846773498580123788) (lf 119859653066816) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5704933443) (lf 8560009907512451268628) (lf 5704933443) (lf 5704933443)) (lf 17249067233) (lf 1144037459110920203)))) (node (node (node (node (lf 1335429) (lf 963869282075574300) (lf 1335429) (lf 1335429)) (node (lf 12886352044) (lf 8412724216084984234060) (lf 12886352044) (lf 12886352044)) (node (lf 14295916693) (lf 8191246163922941165590) (lf 14295916693) (lf 14295916693)) (lf 3211529)) (node (node (lf 1812111379) (lf 7896017206044386557996) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 1103475376321282056) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 1044957171689521246) (lf 15101321435) (lf 15101321435)) (lf 3375425)) (node (node (lf 1826971) (lf 8043735278220454035508) (lf 1826971) (lf 1826971)) (node (lf 4765294659) (lf 134702523826218) (lf 4765294659) (lf 4765294659)) (lf 127008828350631) (lf 3473785)) (node (node (lf 15637815463) (lf 9371972910223507357750) (lf 15637815463) (lf 15637815463)) (node (lf 12175256455500754599946) (lf 6493920523659648335884) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8523800663) (lf 963872580610506763))) (node (node (node (lf 9463472261) (lf 918836583665713180) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 125358553464916) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 7010555469509138186272) (lf 16577650839) (lf 16577650839)) (lf 3162391)) (node (node (lf 46732801187861) (lf 9150449846254446313516) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107381) (lf 1103509461450686476) (lf 12685107381) (lf 12685107381)) (lf 15101321377) (lf 3162443)) (node (node (lf 2886000675) (lf 9371927873127721943092) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128261) (lf 134706147819630) (lf 46734412128261) (lf 46734412128261)) (lf 15638257893) (lf 102258473926667)) (node (node (lf 1044936279761125512) (lf 9150503897146556252218) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912724082829) (lf 8781343810401557757964) (lf 114912724082829) (lf 114912724082829)) (lf 206716307161192) (lf 981896874993221643))) (node (node (node (lf 1188959098322862084) (lf 13690830876) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9002857884217955877012) (lf 126458199326806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275482) (lf 8191264183819008819232) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162407)) (node (node (lf 2214780937) (lf 9371972904725949218860) (lf 2214780937) (lf 2214780937)) (node (lf 12953575611) (lf 134702523662358) (lf 12953575611) (lf 12953575611)) (lf 15369789603) (lf 3391835)) (node (node (lf 11611185315) (lf 8264979114614571089974) (lf 11611185315) (lf 11611185315)) (node (lf 15369543813) (lf 5903624711100845686792) (lf 15369543813) (lf 15369543813)) (lf 1957999) (lf 963864884028997643)) (node (node (lf 26941055082509) (lf 9371981919621785370682) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 828747003763834900) (lf 7449731143) (lf 7449731143)) (lf 1720444884563509310) (lf 14362001419))) (node (node (node (lf 112161729912964) (lf 1026940568519524380) (lf 112161729912964) (lf 112161729912964)) (node (lf 135802102669463) (lf 9371972933313251541088) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 936849888703545382) (lf 15101305037) (lf 15101305037)) (lf 3506485)) (node (node (lf 18143888236565) (lf 8043618184630142189620) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 1103489671851704356) (lf 106115691389089) (lf 106115691389089)) (lf 9003056068993060733092) (lf 3228009)) (node (node (lf 10846928735012479320070) (lf 9150503894947532996662) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630405) (lf 7305631303900850290696) (lf 1630405) (lf 1630405)) (lf 2023635) (lf 12080021515)) (node (node (lf 3288719399) (lf 9150593972437638709312) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 7453250299084138692628) (lf 14430150867) (lf 14430150867)) (lf 17248821441) (lf 1144039658134208523)))) (node (node (node (node (lf 1597603) (lf 12080021532) (lf 1597603) (lf 1597603)) (node (lf 3557187619) (lf 9371972922318135263308) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 828753601236353050) (lf 1761367) (lf 1761367)) (lf 3178765)) (node (node (lf 10403094675) (lf 6863008545114027376684) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 1103489669972656136) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070935) (lf 8560226103384309628990) (lf 14967070935) (lf 14967070935)) (lf 3522881)) (node (node (lf 999903581619568790) (lf 9150539922645040398388) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13356277955) (lf 1103490772168654896) (lf 13356277955) (lf 13356277955)) (lf 135805189808295) (lf 3219847)) (node (node (lf 12416589989) (lf 139650191573046) (lf 12416589989) (lf 12416589989)) (node (lf 14698504387) (lf 7305577262904345001996) (lf 14698504387) (lf 14698504387)) (lf 7986667575) (lf 12482723851))) (node (node (node (lf 10000375941) (lf 1008908577555300380) (lf 10000375941) (lf 10000375941)) (node (lf 1387137825643986964) (lf 136353669906516) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711868629) (lf 855785095008075808) (lf 16711868629) (lf 16711868629)) (lf 3424537)) (node (node (lf 116558232961156) (lf 112161729380396) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685058221) (lf 1103473178103300116) (lf 12685058221) (lf 12685058221)) (lf 123709890896033) (lf 3244369)) (node (node (lf 11476967587) (lf 9371954894725486215220) (lf 11476967587) (lf 11476967587)) (node (lf 11953940565911115702276) (lf 1103509465208782916) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1908965) (lf 117653515763723)) (node (node (lf 90067113590792198824411146) (lf 9371900854828492554298) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989769924) (lf 7305631306099873546252) (lf 990906280989769924) (lf 990906280989769924)) (lf 9445854497302812360888) (lf 13690830859))) (node (node (node (lf 352267) (lf 1008922871206674460) (lf 352267) (lf 352267)) (node (lf 65425170161687) (lf 9372062999808240975958) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610379350219) (lf 828753601907441700) (lf 122610379350219) (lf 122610379350219)) (lf 3309863)) (node (node (lf 153933775552520) (lf 9372062976718496792620) (lf 153933775552520) (lf 153933775552520)) (node (lf 17114341567) (lf 134702523695130) (lf 17114341567) (lf 17114341567)) (lf 1859779) (lf 3277151)) (node (node (lf 125905692565667) (lf 9150422830154240180278) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 7674512142180183867400) (lf 125908377182341) (lf 125908377182341)) (lf 17114718439) (lf 11543085063)) (node (node (lf 97318390292645) (lf 112163071557696) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513254010252525584) (lf 6272613642368306118676) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 140204310388959) (lf 1026940568519524363))) (node (node (node (lf 1140957193) (lf 1026943867054456860) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 9372063005305799114848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 8560289140584953397286) (lf 53332690034775) (lf 53332690034775)) (lf 3424567)) (node (node (lf 10477894764999764770828) (lf 9150422829054728552500) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557171377) (lf 1103512761596231716) (lf 106115557171377) (lf 106115557171377)) (lf 57731273482311) (lf 3309935)) (node (node (lf 88859811120685952352403462) (lf 9150539923744552026166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630345) (lf 828753600028393480) (lf 1630345) (lf 1630345)) (lf 1728691) (lf 918834384642424843)) (node (node (lf 4228243499) (lf 126456722931776) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 1071957876316946452) (lf 14698602707) (lf 14698602707)) (lf 3195139) (lf 16643981323))))))
set_option maxRecDepth 524288 in
private def p27877 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb6029836c81d70174075417b80a205ea0bfc05102fd05f6028817c8197013c065439380c20e4a033c05b00cd01ae02d806a872f01841cb46f78e2a1c1a368c7150da119fe38a867e8c7f1c5431f464b8e42192a300c70d0c011bae38686f68cab1c3432a46b78e3a36c22fdc71d0bf51a8638e86b68d3f1a8434f468b8d421a2a33cc6a10cf1194635086508c871a8432146e98dd61ba236dc6eb0db51b4e37586d28d931bac364464f8dd6193a379c7010de5182639286088de31c9437846958d2a1bea360c6950d811aa634a86a88dc31b8437f46f98dc21be236fc6fd0dbd17fe38f85fe8d4b1c7c352456b8e1615aa381c7090ad51826381856a8027182400946018c02004a2ffc5ff002517ee2fd80129b8701446e14cef8b0633ba670c04519c113d62c284f484ab162412a42578b12095a27dc58509f513de2c284f689f3161427c441d8b0e1072129c58904a509662c4825884a3162412845bf8b0616fa667c589199d35762f785cc8d27137c01046918bf21732106c1f9011a0bac10644898916122434882d28d1f17a42ba854e86231b8434942d18402014416883111ab9197e2e185cb0615196e100829d1aba0b4c188c65b0e1a1a3a184c3110b8a0c22302c0130c0a197a6e6c01d06c1372e00f83608c6313ac540417980a205e203ec63100f9372635780689b8f209416588349b8b1aac30a462d80fa1ae43164d6b9ad601f26e1c1fd1ab91ae638f86b88c57013403e862b0e3a185402b80031abd370602e809b04ba18e26dfc02500d136f61e4804d06360da26ddc04d06d136e635d83de8c6b18d403e4db780fa18ac38e861500ad36d625484c69b67186435f4603809a180a6d8c62b00f9357e6af81788d231a4403e47058e421c142b542d1853a0b426d7c6190cd536b617582109b5712a41f04d6b9ad605f2348c6310dfa1a426d4c11904fd1a9e38686a68d6b1a5435a46af8d5e01f26d3c62d00f9359e14e807d1ace039a263c07d07c2131c3154da59b320bca0dfc29d037d368e1f9847f08ad368623f8a769b3f0b241764d9d8e4e1a1639086848ccb1b0434a86288c4f199437086269b37079c6bb4d998e261a6a302c6e10c09365e1b984389b2b0fb46a9460f8c1e1b226c9ccf1095936462c685b89a4b1c9c36bc7210dad1a0e69286828e271c5438946338c6601f26c7c6d30dd61caa362c7210d89363610e823c8d2f0bb434b86829b17350411d4d898b2e121c2eb4d87843a08ea6c2c6790d42360e38d8cb69aff19e4350871b0b75351611082cd05411c8e39287231a89359610e8d7e8cc3070403e8d650cc13606386865a8c331c3430c4639809e01f431c80ca9aff08ec68c82a09afb1c943414d7b847635e66a085b89adf19846b7820e9a87350c2dc46218e3e18826accd59041d35de020806e9adb196438f86609ad735b432d46af8c561c7430f46578106075c107460b806e01ba303c6b500fa182c31a45fd8cae197c2fe86070c2a1acc6b5462f8c5e01f2301c07d0c5618bc2fe86030c2a1abc6b5cd6b00ad35d638686ae9ae7197c37086b29ae318846b7c71f0cd118e631c8d6d8e1a18ba336c6070cd935ae00283688c6f1c7431b46478dfa191a6b1cd630cad35a638e86568c8b1c7c32246ab8e3a1aaa6b3c6451acb1c7c316463b8c761bf432e4d638e3a18526b0c6070cbd357e32f807d0c0e18ca6aec13702ed356e1068d5980fa199c38e862a9aaf00fc0374cc1997a16da340c58d1981184630886809aab08f468ccd190d05354e20786c90b76183e30787189aa3184c6944d4f8b1a3514309c6130e45353609284ac9a970a842b484569a9303940814d478d9208743078677047935162c685d69a1334243414d43847a350638886738e4219ca69dc5891a751836389860d0d360bb2366c6cd0c27184c38785ba9a7f081c1764d3d87d6103a69dc22304a534e6056823c9a6f15a411e4d358b1a16ea0a1c143004134ce09484ac9a6304b425646978c261a5a697c4ad07d61b9c696c6c7081d34ae1f684569a5316642eb4d27825a0bba692c6130d2e0bba691c6970cf71c9433d4d218d8a1c843724d1f82520bba68ec3f308ad19d633a82ef0c1a1a6a68dc7231a331c943384d17843608f268ac4730b99344e06482648e0f1c1c2b54d118c9a1b1e38a86c68dab1b5439286488c83183c3204d0f8d86343639286d49a171b54684c7250e1d341e072880a9a0b183433f82649a07108c680c6c319ff1c943664cfd8c9a33ee38a867499f3167c064842499ef11cc1ce83be99eb16dc679c4ab19e31c4c38a86e689e716142794cef8bda16fa676c5990596098a675c3eb0819078e09f81e3039133a616c82ac99cb170c2e5847519c9339e2e185cb08ee33960988ce3821e0c2a670c249014202f266fc327074133762c482950576094266dc09d0179336650d8a230a5e288266bc2b9056133562f88cd3857a1732668c6fd0c75333e15b822504a1050e0a081430b0110260518408999b027405f4ccb88ee0f1a45bc8b7057226ba263c71d0d7512fe26384bf0b9933262c4816909f5331e0a281c88ddf1c843774cc588ee1732661c51d195933062dc8cbf8baa32f63878cbb8e4a1c8a65cc5910b7532de2c985ba996b0fec1fe8020996716ec658c565047532be11082c5053d32b60a28188995711fc654c3f308a9) (q (ReplayFast.packedGroup 6 0x3b9e77385bc9e7f19d46c64e158022000c70a4cef8b4233ba79ec6150d560d9a6d7c5a505223bda5b5cdaf041d2d960698b648c7718ec06b80d9179918ee5f080d51801032e0bf863b01952d7e5b580d316bd3cee20c85cc9e73035c6234f378d3e1cb279ac67304792f3e06b80d9179d3cce11e8cfb0dcd3cc615a830e9e5f16842a08cee9d0705bc74182509a030fac7968d0119f13cb605a8d3c9e5715142a385209e5307dc38a45fd8bfa05e2691cd2305dd3c9e15c82ac9e4b080c0bc471f87ba1c7c35f4f2387723c8619083a09e3f16ac2f34f1d8136032a78dc32f0b013c661af804509f1377e72185bc8bc711042f7858f0b22162c52b85e3148e125478d45e38b1e164452b8593130e3c6416182e313823c7423e85e309b215942b18dde9e3b17bc2c58f1b8abe17926efce0d0a960e440de8ddf053d3c662c8858b0b1e295c2f7855f0bcd3a4e15a8e929e2b3c5478bc0b1016a218278ac81d0166246a789c4570dab1b540824f11856a1732787c5a70bc93c362c785b69e170fdc784c5b10b013c1e2fb8cd29da3158c2b28ed09d9716ac16e8eca9e0b0a6477b41e383c637b2781c39d07893bbe2688eee9e0308a405c82569dff120c22a4efd868a0d5c0104dcd802a373277dc2cb05dd3be62d18ef78bea16fa77ac16104b1358e6b180569de7320c5e381cf19093bc60598d3c9ddf14d42794eed857609426eec5f51bb93bae2fa85410b7d1c0e38186c908193ba65f08bd701f22e62773c7110ce63632772c0b51dc735fc11e4ee1843602c411e4d858162361411e4edf97b603e45c84edd859a1a0276dc7110ce6361a76cc5931b293b5e1f6840e9a27167c6894ed58cee1b2469e4ed387da02d4768c40f1d9f08f4766c6790d953b2e2f885e89c2f0f4470b4ec78b263b1a764c6850cf9341668287289d873b0c1324ec784ca3b162dd8ec38c221c6a735c5891cd53b0624184569d7f183c20746f78dee1ca2747c2bd1d1d3af62e583129d7716a42f44eb98ce607741204147828e05242c04eb788fe3ad636b86e509593ace02881330bf53ac623980c49d5f07840394ead83be3aae09f81c89d5323742a98a849d4f154c46d47238e461c3a752ccad03693a8e7218cb684d3349422b426184c215941344ea188a60e4a74fc04501853a7628e81889d3717cc2e646258c8e189403340e78136039a6d9cdb307bd025604a809b17193a6602480209d2f0f5c28083689d2b33ec34d4e9385aa08ac1554d51859a3542748c4ad0dd21caa747c21506253a360b082509d1711d42e64e898b1a3652062c3ff08cd0306062801501813a1e1a784f29d0b0fac0838d11081d0a3614682809d0715f427c4e81890612b222ec48b08b939fe1f586c5081939f61fc841c9cf70b241514e798aae174a73bc359083939d62d884389ce716c41404e71890e12b2737c2bb02d20962736c21b05960992735c2bb0b9939a611182549ccf0d6427c4e658d0e33ec6c64e63838a335a730c47d08cd397e36386869cbb134c2a44e5b88e60e742324e59895e33c42dd4e57843208f272ac4d70041394e24184589ca301740308e231c9f0fb4696cd2d0db1393609684ae9c93392411e4e4b89ae13540104e498aca16ea723c3f908c9391615c85cc9c8736641774e418e2632da71fc64f1c7b02dc0834e3b85860bba71ccd7d0c9138de0e2854a9c6b134c27a4e33838a0aaa718c21d054938be10a830a9c5b017402d8e2b82520412714cda31c4a1b62713c0b3081d389638985ba9c470fb422d4e218b5217aa70fc0510d6635d46b0862f001605e270ec47308d5386e02180709c330a741694e17863638561b48dc500ad384e31b861e9c2300ac707c08900ad383626c8548897f00dc03841e9839a36ea0f3c3071aae00fc0f481e7026237d42c384be8d27138434945198052015a289c5130a3216026dac3cd1b69382e2c485cc860f0c041818d57007e079c0388df508f2161c183432986560ca42c04d6780be07fc6b34d639ac605e2183c30706021732704c6f70db21152703c3ed08a9381621a80d09c07358c0bb4e018aea16fa6b9cd7302f537fe111825085ff0bfc2e64dfd8b5217bc24c85e89bf7134c2794df9842a182a6fbc4790b9935ae09a81c11ad605526fac0bf018a02841284df38ac213642a74df1862e0d9a6f7c17900220da26f6c4d30a9d35ce6b9836c9bd713642934de98bc615826f3c21d053d37966c38d19053d378e1d880669bc3185402b4ddf8d121b6c22a4ddd8b0617326edc421019536e635b8db89bb3006c0b94dd7888a0a6a6eac54f09a613840b94dd3863e0dd26e8c5890b060a6a6e7c5051b930c5c1b44dc18b5217926b7c1f51add36fe00d80a504a605ca369c6d30e0536ee0fa81351adf35bc0e04db18d3e0bba192c325064616026d5c08903ea00a40e6813503821c7c3314d6b8caa198a6afc71f0cd50a166b0861b00ad09f613e857905091c960be87219ae60da238fc61900ad1c7602d8dc88e2b01446af470d80a235aa385c09107bd17f602985fc8cb7014432d41bf80be06fa384c08b07b91c1e1e68daa8e0307e46d646ff8402370237ec3cb1b751bee02d8dbe80af013402b40e780ba039a0bbc05102ed01a602d80688383017c0e040e980ba03a21b5c05306d50da6029836880cb016c032439580c20e521b3c05306cd) (ReplayFast.packedGroup 6 0x41f4655436f88020dbc19844f782d213da861cd0d08ad43061618fa899f30fcc23f8cf8a17f06342934f058a7a3c12825c0b5209542f605a8240a1771c5c379850ca1730f6c23e84aaa16f02d476b50ab8b5a42aa85ac1830a4d42ce1b99024a163115c857c47d0bd142b62d790ab86e6149a854c12d05e5429e2d4908e99e733cc2dd4ec187da3b02852c16b09f5428e1a7908ca143086c2c98262a13f42541554d01890e340249bc58d0b26163c4cd492fa13e24dc23f892ea13f121c2418922a13b0c340cf830ea1370f9c1c75099a12a0ab284bc3f7202d42561188233004140a6814908ea1270b64186509182d613da847c5f105b217a2846c53f09e5135e2c2823109ae1602845c56308b534e61f485691a7142262458f429a7334e420e45398a7216fa77cc5391df1421e11582e30559421611582e30555420e34c82f2a103182c1c7507f890e3532367c6730d9d41f636886d89a833504120507b824a040a7cecf9d0205402e241900a9fb302c40918fd8a0f316bc26e8580a0ef32ac4384a4f8916120c5274f0b84563c2a7e4c1291f91292e2458a4aa0eb15f415550739b2616ea7c7c21b01623e3c083507189ae056c27a506f8b5a1602836c1291df541ae23883f9009241a6022841c8c1b18342dc506799e63642832c3eb1491405680a85b6a073061481c5063816a3f92830c1291fb1232645480c91191417e2b6856f0a4141767678414a0b71be43595059890e174a82bc5a5052209fa378c6f10e1d415610d859d0c11395627d84f506ba395269fc2c31a7d3f7e1f58fdf1a2d414e2d79030a0a3054480fd01f196d413e67d86c71fc208fa826c0630211412e7678f2ca093038c081504781924116365864301b5410e14985be80ef010403b5041843608ea6eec2b51bb940fe0a88240a07b038c715503b856a08ac16a82aca07316bc7c35037816e3f9281ac04100e140be10d902ea067081c0f54f0d8a5e3c32818c1850a4d3f967688fe49fb30b2c7ec42f18ca21a7c09482b919ae0aac07182c31c560bc4031820703dd40be0a6823aa05b15d4279502b880e03cc23350298af233a2813c2e30b5617a269bcd37082534be2438d2ea04b16b42904db19b621cb27c6cf8d0bd1408e66b9021822a0aaa80fc21b1b15407671e901b9c723e4280cc0b71ca13a1605b8e84a02f16a42c050158e221b5c65550139b1a08f410d89589f7f0af47df50119faa16ea807c64b021135066a085bc9f2b008405e8f94a01b04944274cf1895a33c42db500b890e2912804c1231ffd401e147827ca00b0af46ee5003813e02f2800c2c51d453ea62f68fa89fff0b2c7514ffd88f20d3405e841c9ff7007400c80c29ff3086c11f4e9b8b063a6a7fbc401004136966d285ba9feb02d46ca4ff38b320b2c2ea4ff18be217926cecd9d1bcd3fbe68c8de69fdb0b246c88d091bcd3fae6c68d411b2114ae2d3852a865f0cbc19084f29fd30d3c7774fdb89a23f6a7f3c11305013f962dd8fe38e223e7e33986c51f3d3f862b4840e9fbf3b342074fdd829a0ccc27c4fdb8a6e14827ecc6751a2d3f5e1f284c89fa704a40844e4f9c9e3f4a7d6c2151f593f5629487109fa70fb477f4fd1804208cc7e7c4030b01343e1f68e231a1e10327e6c4830e453f2e0488db89f930bcc6cc85b88dc734343714fc7816636526a9c3eb1aa53f1667885bc9f8738c468c8d869f830b244e04fbf842a07ca7dec53709e9354e2c88d529f7704a47514fb986ba05c427c4bff97f22ffc2e88bfa9f6f223c05b8a3e95a32b3456285d115a13ed667d8d169f67059427c4fb182ca13ea7d7c16509e93eb60b281f29eb73d6c20a4fab87120de42924fa98b4217a27d3c12914053e965768b5109522d327d1c2cd1a8a36766ce85d49f430484161830e9f3f34dc2074f9d8e2619327cdc58d0b2623c238fc08b0e3d35462cc8d509b7f02746df4e1983fe3862385c3cf0e153d7e0168f5e9e0711cc7814f0b8b0e3c2a6f1c0851bc511761f9845c837f07fc0df4707811e1c1a380c08d0e010e4e1e483929f330b2c6944e6f852a39ba37dc07f0df533a615a8ce89f2f01040b94f95864210723cdcf910f353e4e28585fc9f23017402f8e309f1f33f411e4f8d8af20aaa7c5c60f19713e262a08f049f0f08ac13f4cef8a7233ba7c2c57d0a4d3e0e11282b705590dae18b836a9c2b073410645fd9c2a17f27c0c2c502522f8a7bfc49d01893df62f785e89517166c2c8859715153dee099820102ed3de601c8ccc9eef0fe42334f7589ba0082660c58d1982174a1c9c319074a0e4a19dc03509d60cea741c2bf1d053dce26f839b0a913dc609e81889edf07140f544c783f202442634f6d808601ba792c50b1e491956311865502a93dae23c841c9ed315c42b684389ecf0fb42064f6587d21032309c6130ba5196632c81769ec718342de44c183561302366c5770afe0a1a260c19f09e9108e2c886cd084512ee25d84c09ec315ec20e44c1898217327afc1d700d10bfe18282fe9ebb04cc0bb4f5b8d9619e41204f59825212ba7abc1370e291c8e3918d909eab075c6ac4f538b263d466bc8d169e9f35fc6c64f4d834e3d2e26984f8827704ec09c86089e9316dc304870e8a5319cc12045258a5215d42924f478b7a3d163078cea9cef0fdc23c8e769e8716342e94f41873a1522794c1331e51))) (q (q (ReplayFast.packedGroup 6 0x5e28f7caa9034e2a6a8f6ca730aa228628f5c3b906c10eee1dd8e1aa3d306240d851e78b26390a8f2c5830b0e28fa8f1c5850b0e478651b852f1479477e2d78286a3bb13642a551db8222042c81451d989b2157c2a55033858a32bc17681bd2065379610e8de4a3af442401051d58be20af416e8e2ea3a738748e8c11708c9473e26c91cd86e6157c8e5c53b204947262af8520a087169482151c78b52128c2f4512f822e44ba8e2c5a70abe148a5b4c04d16d1087e10f823c96d3013c0298b689877022c0438c3aa2ab161c8aa4f4389063d0a67ac59108fe33d201bc03700e5340e67583eb1a0546e61668221053d46de0e28117055d445e88b91b72371470e04f80a308cd37fe1458dfea22f03f48dc4a018aee445a4d5c1f70a0a0032392c50504021c924b5ca0113560b344b54f9387ae3e4a8e0c07f00ad1a5e65782c50d2d46fe1478185036546f62f891bb85be17a279bcf371df53f064f38fc114b937ae6f58560a3732ef407b8bb0a36f03ec60d4655805a075c32a8f5ea36b006c05e4147828e07228d9c31b07a20da25e5c22105412d8e44d8d8d115d2d665e58b6316b12ebe02f805d175d05260a4854ca3631aa431451af8072336a8d6c0390185387e1938374801b387c1b4800d00221c52426c12d024a21324fcd1ad13f2049442a51ad825a048c44251ab87b20f3c255455d87b215728d4c04f00a2099a8d3c46f092a119a8d2c09d01a1468e05a8f34a34333f46a4519f81122dac02b4f8b9f1633aa8cec4e9203d372e0248dcb02e5466e0a6901ea3330f241ef5197809205ca8cac5a10bda19ec67f826522e61092700c29702d2465412885c51c0213d28cac57d09e9464e15b8256a323044c21c46f78dee175a8c7c479078d4636246807ca3170b6c18451838576460a8c4c2151edd3ef62698fbca30f0e7c2325185851234ea8c1c2891bfd356e04883cd1ab5449e0249126a3030edc1f350c188fa43041774f459e8a34d2682c5991a0a34a26dbc04d1b6d45fe048820f07be45f6360866e829307240a485489797036406b8bcaa2f714fc71a51798a7e134c7d7517789a6152a7bbc4711eed42be85784aca2eb3b546c65173858642ba6c9cd93197145c626c8e36a2df165c6828d88a2db0b148af472187ae04cc390516b872215228b4c5b5089d459e1ce8e1ca2cb0d3420e516381ca368a8b0c0b71a2d457e10e82a0a2bb086c8a1515b81c635125bec0d501a62df2759c21d0c1137860148eb31bc145661c2841ca2af14ec293515588e21732762c21b1d8a099a75fcebf0b6d454e11082c504c544a62c38581082e095a719c2b91c65438671b81c520e9181609986051ef53eb615e8faca12717c484950838a7643827b7c2b91edd3d7e0418f5e96b711bc5ad4f25856e44a2390c50b0e423c9275cc1db1d72420a89fc5ef08de44fa767cf2d043a3b3a8a8c0b11b193a3615f8e8ca29f13cc8388efca29b02dc6c6514b857e17328a4cd49228f33f46c64e439c8616e28a2c21d228702c47714e8b8bde3a2a8a0c3ed0166103c6888d48a27f12542645093856a424a74ace9522454246117822d09a2438477e9091223944f62418d28a2770a040c68286a2730d64279513789aa0d2c2794b6381b2034c5b151358afa15d414051338302052a28dc51b0b0144962d7852696cb011c0614a49949e29245324a8ba24a281a52cca8b14b109de13b858096b7124c062463b8c762dc45b28b5aa26307341764fcf8b5a3f3a897c11d0559227e16582c9113d44b616288f0a25701242794de3805e378a894c22504a5449e1908020865b0cb41d04da99b520a0a33ac675047539b62cc8e6ca24b277416289a0a2470b241774f0984463c22832d0eb20ca28ba761c58d1d8634d288dc5af223a1602887d10f223544862d88fcea23f089c1148020a23b08b488e4437886e10b42c0511d845e008265fc58d197d184e2c686129e732e0c79c8c12a23726bc166896e9493121c52444038b62100c1178580a23311f466051178afe09fa88ac2c905962552886cff3221a1752889cb8117f2036461f51118b6616024d2c9a5059a258a887c2cb221b0b244af510b819e39d2884c0a101461602697c0b51a5d441e117827e9fdf361c1648feea20b3b6c6c84a598b1e2962881c8e3059a23ca880c58d0b22297287fc58d0b26267a87ec52f129143ee49b85b6a1f30fb41f58a46a1ef17dc73550f5a1c60942879c2cb05d943c646d8151129543be79b85d49b630b2c6d88ff2a0fb1ae435e45d387e641f2134c59709160fcc13485d2a1db0e4422d50eb87da0fcc51548bb8aa222ea461c551118543a61c281b4a1cf16b42c08f7589b63dd285ac4dd216943961a3841c9b1f165c0648f991b1e1092871c15902ce0082870c5af030a136c1b885268ccb19941ee461f8d42187a86fc09103f6356283ec59f20f9430e8618670a0fb032483e50dd87e641f683e84568d9f08f43678424a1b7165c1f9848b04d2175a86cc21b016a08f2748ce910bad37660228dd89d6b3ad465550d78906121c52350d59a4e3a5674a823ca1a719cc31e4f2f852e3cba83ed07d084943460968e3a944f25ec0648a26a19f11fc2564ecf816a3b3a769c21b1da541160648d3d025a411265fccbf0b7538a62c88e28a19b18b41ca50cb814e0342864c401202d431e29f84f6a18b) (ReplayFast.packedGroup 6 0x153a359cf03068e008427081c70ccf0e742a7465d82da02ec12b46038b8617f603783c48ba315f42ba827e8a3f05947de451b879a1ada28bc0c10c75145615d9184891f0edc03a4397844a464a1b6c02b1ac50a168fa8029050909de0fb83cb0a0a275c35f8d751b0237ba0bec3cb1b9105ee707800302ed032e28b851f0b01025635c8396801b145428d400b8bca15d42a44009845e029c13b4001801a2e8c00083cd174a00244cd8b54801300240654001801a2e8c000808b011e1742000c009173e00041bf8b548003000404a8603172500060048b9f012a2e4c1be8377174e2e74000802b175236dc02f806102fa2e52004c095172600245c58119173608040068ba3021a2e3c047800b16aa0f2c2fe850b175200345d18009171604345c7808f0796044c5c6805d012a2e4c02881191736080435b86bb02362e94254800b16aa0f741d1807d0dbe13f42b085cf091e11442298ba11b6e3c840158b9c801700345d183cb00122e2c0898b8d00ba02545c98051021a2e3c0478119173608043178d7502f500260068ba3079602545c9805100162e3c047800908422e9408e811717362e34100805d0c5e35d406b8b5502f70e341c38ba71b9e2e72004c00d1746002c5c7808f079602545c9805100122e6c08a8b8d00ba19740bd862f1aea0db20bdc095172607dc5cb800b171e035c0bd465d80162e3c06b8b55012a19745c94009801a2e8c0058b8f0796023c06b8b55012a2e4c10080090cbb14147ab400b801a2e8c1e580951726002c0858111021e2d545c68ba51736022c21086fe82f727f45aa400d801a0e2c5aa401184ba3dea006c00d07122e9a006c095172605ec0068087171e04345c58111174a043c5cd8dad04ba14142108725002235ca006c17b012a2e4c1bc8b9f0a0a0034301c20112d50006101800082ff13642a2852282f7266c0bd8ba482fb15145d04095812a2e3c0bf810b0222043c5aa8b8d174a2e6c02e8b99032606345cb8b91011207e4014817d0c0505ee1ea8dac812b02540bd460397460de45cf83d51b6d025606b8b8b173209cc0c68b910052044c5c6805d03262e5c08c8b9b03f2046c5d280951752021c6af8e15172a32b466184fd173e0f5430145d1971e05fc5aa455d811605f61e68db6812b3a6404a8ba702fa2e3c086810b0222043c5c58b8d174a2e6c82d8b99172606ac8cc865c82fb3a6404a8ba7173205f40cd8b9282fb3a6404a8ba701ae2e2c043804d02322e6c1028113171a017431986e102362e942e8855d0a1605f232ec6ff084205f61be8b9e812b199c5c982030a061acc5c580d7171e042c088810f171a02545d28b9b00ba09740be870d0cba022c6688ba31bb636b61bc8b9e8d67080c0868b8f010e0002333c04d00aa416c88b86b317162e6c089810d171a2e3c02e80870d6e2e643338dac9d330f5c1e78e99173d416e82d810f171e035c0bdc17b16a9416e0bd8b55245601745c6810b20b548ae5aa8b9b040a035c5cc8b8f032606340888b9717222e94044802907b236da8ccc089172d36b60c98dad172d445e5aa820512d72e6c359c10f02322e3c06b8b8a8d630654184417f801605ee0cc8b988017002c065c37f173d002e005810d1715003e048919880172e4c4b58ba70a0a0e1c5ce831702222e941ea83690d6635843588cd1001609740878b9a801705ec0078dda8013013c12e80090c5e18e46c0800f02fd0026004800b0195416e06b8b8e9f2713f41b64e9986f22e8a192c3251d313d5e4b58ba69dd300a46b1c08b00ad274e4e9836893fb06a45cc49d781220f820bcc50502f1274e82d85309353017c7ab462b84063e4a000c503000218aa4cdc111171e035c08d8b8a800300040058d6292d706bc5cc495b9cca457a461c2511a76011405f48b98aa6230a454d1171dd1227e44f88a90aa622aa459c96b13ae0b144cd48ab932e27f416289d29153154c450c8a112d20b344d448a185960b244ac443392d60b2c164895a885710cc2158580913f227c45088ab059a22e244fc89f11520b1445952299ee206ea545d10f1515278e65b899691830ae48114895879a36e2429c9e310a602dc48748098aa22302402c895101202d44024895816202cc44a4e97862e3a5a913cb53168a142c588522580920d828f5c0430b0a161c19091eaa3330e948cc462b840618aa584cb090a0614145a34b0996261404584522383fe36e2910c0b50166208a90fc14d1edd34b61f68d2d08a9255e16482cb12ad26fe4c089bf058a27924e2c9c513120b144f54e6b9cd6030290ec1291a91486e1fb906ea43306140dc521782d23ef2713c3ed1c4d342665b8d09195d3cde79b8f98a42b00946e291c09dbf15e42be85209d2b30fc06b8c10983303545fc4bdb843a3a525eacedf17a92ee65dc8c1901f62f6a909c1990a4d3e162bc8f849c5f0af471751c98b4e13648e4521189b21602236c3ff08d9483e2a090429ec3007c00e82349ccf11e41ac8f611ccd483620291d2a4170ae40f09209822a0ac2903c43d1499481601080f32131335e00e81c5046637b466b80f30741480e0e282b9240301c40f851ff857e05840f550ef859243bc89151fd83c2182a8fdc5830b0e16247dbcfb7129540c62b7856d06e640c28fcd0fd128547de0458089164147d6099817a9af3164c6bc9040a3e7071474951f183ee)) (q (ReplayFast.packedGroup 6 0x300c5b9869d186e1ba483c84ae90a70b140968be29023072c15e82b9057e10f412f82e7102224444718813120a0b34429890f088603040988909016604945f14853857e0af440888e31222072c15c843d04be212e2cc82cd0b96353c2dd847d0e220314342915a90730a6c0598bf89023072c15e82b9057e10f412f83ff0b9620440e582bd05720afc21e825f043a20e44b7882712c6110c05b8967024a212c23e8f330959212e15e925b229e258241cc1cb057a0ae415f843d04be212c4298443140e443c41c48538b960afc21e80c1057a0ae42188131088a214a4a8d1472471212e15f843d03960af415c825f08fa0af44258a04916f134c29e8fae909708741668d290e4e19cc425823c90a70b9c14d8a07221e311241cc2bd087a0afc429896f043a172c06280e31aaa2f2a408c811104e40dc4b148118b2616ec7a787110e1e27943428cbb059a35147308d2884bf172c218825f136225442cc88f3106a086c8a18445116d097e173825f1072240440888f911ea2384165812913bb030409880b317c520e606088391bae277241fc12d024620fa4eec13105ce2f845fc89f9025a255a12fc2e708860a6c12f88e112a6257c41c8fe484bf097c4808811201223fa12fc0c1043620e45e68bf904be0b2c90d89dc907302c405a8838a4c726ec42180b711f9415e162822120ae3e627dacfb50c9926e64dc9161108149862d481150bd131165fc8c3f01a630420ffc20103fe31aa611cc4118862dc46118c45062e00d474c4fa794f63e9c447525f81ee448a92dd17924b54976486894d0592353a92dc43d0aa20afc22288ab9112250c51b9037150510c621881130189228645088aaa4b315445424e6181c63982914c2c922bd486e77189009e7b3cf423540a9815203d2906c2cd1a5126262c9858d131129c65248a70a3cb04b492a50598b2e41628f1c587243540c629d903087330e6490651b7857246da312c4770c4947161e58df08cbb0afc32e50e588f243928e0c28f23a9437e26c91c4a11b134c8465099a3c6479261dc089187541f601291c094b316d452c4e4788e2391a5d7c05b175d380629e8e00a0f30f3c86f4e178112385a6dfc0151b7d3c262c48f0894b3163452c4f55845a41e2710c2b521311c2691481b8828701140a143a582363884068439387a60e94254839320fa1c2217ec0831ea90bd617a82fd0b99495e23b83e5069e0efa5b9c0d5187e06a45b94fc59f8a353292ad12324a7366469a5251858a491a927c67f04c549361618d12a4970a3c8c9524981922e628c9c5f12325061e0c3814aa48f08846894ba58a7e2e92922c4771ab9490e2d5908704560b8c7f35241869e3ec629f8fb0a47f11dc722523d858a2f2c07b8ea29aa702cc6a9523b824632e46cc9122a47302dc081523794de03944484e959d2a2e024f2c9e5016e2152005c4a1001611a423281150aee17aa005c5c3001548d625091bca467157c70642358b560b9413f40a5814a08d28e9c39d23a6101c05f8047007e3c0a918c5610a91198602f8660a45f0a2c060522d8192099a915c12501923722903c1c7029508fe10e823ea3eb14f46d751d19852303406b8b7ea36304c431d5199890635328c9cf450bd1461616c8f45211d22c616688b097370b0c5cd470584421c128b2c49d229f0ffc72d514b87960f7a890c02f067246c403351178cce434e2bd9166a14b1634808505b809e013406f50579a0a1c9c39686730d3e36340699122a0473b6c69a40e980a603a27fbc5d10a453afe1f585911d7d212e05880b5109515ae266859b0ad53e561fc839d23a53dee26986671e963c0c02081e500dd332629f8cc89eaf0d3c27d4d7b8a5e163c6bd4f458be204441864d4b8e4e1a1436b8d4a9e7b474407a4f23802e006c05f4ec3849a3a7a75ac5f71e213a861e98ea09d33358c1e58f3c9d27028c7fb4e4b857237be0e290229b9f00fc0384dc98162036c8698d169b5b162488f858092cb44544b24d73a21e26826afc5550aa2232a371c4ad0dc6115268dc54f1e4607c253fca4914fd334629d81ba8c4b15b47834607803e0722074ce9707ae181a040c02f010203e431280e89987071415c81f097530a3c1404ba7858a048c8f34ba5a29e41c47258efd21492e8e8208d1b1fe52e8615f911f04ad2e7e1ad8f6a973b0aec8c1804523092e6e0de829e972f048c6ef4b9397262e5a5ccc5bd01b6190438c4b978b1a29ba5cac2bf02c237fa5c9c5e314c52e4600e80190179245e05980b51035217642e80b3016a207a42ec8630162247240cc81910ba02c448b4819816602d440c4b8f88fe3ad25c6c88f0162252a5aac3e51995275e50a855114cd1ac623f8a5c828b0514358809f13ae36bc08b80f502163b2c11582b51e7239cc18685f7089e2d545c5ca6321ae29ba5aacb5514ba11fc53e4b558916120c90346b184fa042c358414596aa275c6d7827d13fa44d40858b8d230a0c342e085c3171603d41158e931ce605142278f9506aa10725c6c5c90b960ad407a8b8b803a08bc89083a122ca113a5aac5f7022e042c18685cb056a132407a801d07ca0e824ebc10b13ad27f62bb857f0501275e13e8197061126a62fa8daf20ae065c185499b83fa26a24b5c4730e4b16248a5470d838e3bf46fd46ff811a3562370c2cd04421aee0648ec28d730ccc7a246b7838a) (ReplayFast.packedGroup 6 0x70c0a5425f830206da081c1c309c2052a003c445000e223c220800704be11140818655057220d44e780b112c6299241ac00704be1114536883501ca111400382b913b120d632a8835016e040c094800704be111415c92390c9a33ec3638ed7229a272a41ac103000e097c2228655057210f451789bd0bf702c42fd4103800e110415e8103088a27da081c25f057a001c081844513e1040e00382bd1406040c21f82bd13c1040e0e582bd05720afc32a82a1083e2fbc76b86cb0d8a190c3728ed30205198609a8660820742dc36586510cf202d46c68241020620d2415cecd1dad1cc609291408cab111432a4683920e204c07288f28cab001c15f894a8bf7451c90e45639a2e346442943ad858a1a0c42942a1816a2462003c43d0ac630dc00383ad1b1a19dc32782a104be195490e85fa8cab30dc2b18fe510c517ee7f28a2c875b158c61b82bd1fca10f44f042a18542110415e89f48543158c003821d186e097c15083ad01ca19521d6c563186e001c6c686770d9217ec220825f10ea10f442f83ed08260ccc7d842a18ac630dc0038d8d0ce235f4686821d08821714150885324520b0c39883ad1056221421e85b10bd2217c23e8d2a8e63158c61b8007043a097c32acb931dc50eb62b18c37000e36343388d7d043a0a8416192290cee193c68685fb088217140838063087a19541d68e2308b2243c51a4657872237b232ac563186e001c6c686711afa087415082c32452343422085c5087a1954504873107da16a485846558b960d3c6fd83c50a5a0e448458d428bf7158c003821d186e110412f82bd0b8a17ec4f9887f14c203946c686711a1a35f4150885324520b0c4c68a770b6217a423e845707da10f451845fb88820af44fa8563000e30dc2208d8d0cf21c6c7868a790ac630dc0038d8d0ce235f4220825f110217ec0728a628bf708748b69229131e17ec53e44ad821207e41d9cf5f1ae2195a003c2b90882001c4e64103824a038406d8103021212bc04580291e3a0ecc42d4007857a0ae44d6825f057211042b18c370b8a001c41e883f12c20b0c2568ee3047a162c2c686771806211a256c565043616ec41287190b621ba42568e8108fa17a442340078ac630dc094800701070bcc6d286990aca3cd2003c12912c20b0c15c85c50106001c80882410b16163433b86e91a6611f42f489da800f04a44b081f909d223d42dd8565047a19dc32786e9021238b469984af079a0ecc17e80070ca923d638887190c9619cc3748109043e1c4e25783b30ca9020e094896103f20ae40e585bd1a821c4438c864b0dd2042469984af005a020c1e683b30f3a1c7234dc5e90dd218fe23e8d328ac7302c15f82bd0882097c15c85c50ac623e447988f7107e18fc34d86e705de353474082c308fa3aec480463f85720afc2b1825f11ee30dc3638ed7087a23d22b1c441057e24ec6058c370ac60afc12f89348ac704940728d490c9a192432887130c7e34346be86ed0b76416c0708d4d095e158c2b2808b0902116c15082a500c20e9c9114d47858a04b47514c45862e3a6261bc2bf087a2172605c2bf103d2e6e3728699025a302c693465386e647222fdc5c50abe3c7c5cd91dc82ab17ec3298154981745cc2564c038dd242ba5f7c835016223ca5edc8510162243209bc1fd026e07025e6c2c504423a8c0698ec696e70e442a64b5b82460bba507c2ef1b323642490d22110ce02c449049e5936a15444e849dd8aa2277a4a8c0e5016e25424bcc0e5218636324b7c06d06a22d52470c8e1104a02dc4a94855904e371a425c15702c60082413c84b10aa0b344134967816202cc47a49639b1a048c8d0496185de1a6434d86730e26392248ccd471dad243e23e8eba92130b2c16488e0920b44b448048f191e63514471412787b207ec0938d5891d302c4411485b9c2601a2429c2c51795212e16482c5106520e65f78b7d1815208e0918bda84bf127c12f481187120efa398c85b206e283a12fc3ff0b96097c06281131cea16c421e925b057e1714408837d0b7e396c398481184be172c21e925b057e204240dc939103a04a4485481187fe1194149839d0e63245442e8a0b1fca288a12fc5cb0b8a097c24e92611efd097e21e82bf05720af40e5825f10221cc440d82c5059220cc4df80b71fca11146b9481b857a0ae415f843d05ce172c218881b0242208c221829b01823112411c81b057a27e440d87311022072c15e82b9057e10f412f85cb025a0874411905708fa0314071916d0d0e33ec33f823d01a639b2411c1231055206e0e582bd05720afc21e825f0e62087440883ff0b960bbc34c869d0ce61a14374823d22be038c5ad846708fa12b440d80b7110a415c415481b946a415c4bc47319022072c15e82b9057e10f412f82e70e6223c440782c9103623a4094880f13ba239240dc80f11ca110c06088388e6320440e582bd05720afc21e825f058a1cc4751884b0246208a398c81103960af415c82bf087a097c17387311242208c4a78443018248840988f81127d1cc640881cb057a0ae415f843d04be0b1417380c10e62110c4108839123d1cc615f843d018220440e582bd0572097c16282e702621cc448c881b0246245c5f14731857e10f4060881103960af415c825f05ce172c21888530e6202cc222891e8e63214c2cc82c50e661cc4096912321de)))) (q (q (q (ReplayFast.packedGroup 6 0x354c4694f2781720082532c1850b5e088c1458283023209fa4b0cd95146d234e2238a368e27044c143432989b2446a144c5af090e184c6a7855705863fda13fc1850b5e09fc883852d2106447402c9219036e212c10b421f859232fa041c08314e5082616a828f2071020e44482090456020c540858f043e0adc1458b951e4a0ca4144903b013e299446143299112234c79280ad13f604a46d285bb0e22076c807421f841222240418a810b1e08ac4a1821f051e27ec09480b11b4a16ec4b0901103b21c4416188d30c964124793421f9112250c104821f056a40ec7e580e3150a02c40928f9d1a69087e10488890106250c8738a810b1e27ec0948131016236942dd8be112c2404438c841b03f207643208c4110aa0382041c08312860a2c1944083830a08ac7ca828f13f604a4058808312c20b0c8ef80c701b618f4321864b0ce61bb4084821f0e2609027cad03905860b5417189fb150a494c68f4f0989b2217a194cccf02ce2e5415b8589045614b42d78185050636fc87a8f750652449250dc1850b5e23de1118da8912b088c28a91bf013a0a0a42fc185215908261048a1b20e629cc7ca8a851112163447b8a6510be11e444a4a65950a460c5ce851502b202e465a86931a6a3c2438c8a650dd2353247bc88913a2136447b9145128523de2d788890b0e088c5ce851523c6160447b9188a37f438c8c1507384122e548395187909646fa839c9d1150a22244a1858d2289286e1049073230e29cc5428a3711a6439c69a85150aaa1c4438c80ad14361b14374840f1dae10541f48a6723430ccc48c5073841229cc7cac88913a227ec542812924a92256444885f087a3e548c4420994e6082444a907290bf16d44e8894311a608742aa885ea0e716d4296921b234233642aa88d2912b2e5429689d11112250c10e8f351502163c8a1420984120a24873420994e614b48c3921b11a615543f987f113f6222454088d30252163c8398da50b76082410587190dd22254257521ba1be483666391d8a34311e421e8f95111246264e88a511cea299a8c3cb9521cf16d445550e185724382837ce9320dd100620090e6a30b027c05f46038736180a8b8c14d2311352e166913d090603946a54f6d87da3db28adc2cd197635f48ad8d28a2df03248b7515b88fa456c5e5516d9e6e0eb423e915b81c63dda8a3c2cd01ca44ce2748d64a26311d47834d51816e350a4cdc2cd044216344808cb720021c44387871b1aa21a1433d869f07b246e41318d9f011a266a896c4770e490a36171828d221f044c7c14dc98246372287bc1171d9539d60728e288dab1b5422d416d840e3dba0aec2bf083a39d41fe83fb02da057401050ef8b4e157c2f550db8be20bec46a50c383ea31aa85dc11509363df2367c59f0d9d348e162812d1a46491a85ccf2304ad42de24a8e98a1630b647c182950216424a146c2250b420b8c14650af8d2638da845c1291c4b433c37385911c4941d624a8e5a9e7f048c0588f3ea0af214c65780e3037a445a7e5c5ab1f95410e2d391bc8ac703942b150298586457a72fc0e51c4e397c5e55009837a152a7e5c2dd24953e061f685b70e221b147b6c70509ca3d9a7a2c52d1e6b061486f428985760a22799c3a10a913c7e8e48cdf24653c660e290750d6d3bd61af8f1908391ace359835b1e050aa677182a922cd3b8e1ce86670a9a13646f44edb88e60e7408a84689da710148c380209d9b05a471a4ec78abe45c275dc15921c6137c2034e9981e240a2313c55f1e1d06fe01681d3026a019431381be86730c5c19c4721862e1c8273ec47721ed39d66b982569cc332ec9064e498712132270cc5871d151b3e064821b0d9d1c7e1e6871e9c2711c473e4dd7829a45ea6e3cd690c2a383a6ccc451074135ee17783cd012207e46ac85551b7135ce2bf841c9ae304b46c94d5582d245ea6a0c21b209534ae1629131195d34661a7908c997b133485d4c5d86a6423262ac3db19ed30de7a0857b1cb530c61fc8e5a98330d347b54c15838e0ac25eac2b523092ee6469855514352eae0e4854a92630b7c8c94885828e153a33fc67f22a5135e2c284d71fa121d66248c1501ae2e1207ec0fd17a921ae43a886b09162212497c5710ae602aa07ecbb901fa03dc5d54925925e24944984c0b8b8217241894bb593de27d423f89e69127016c0308bb488c71604196c463065921ee449887b091621c2503c0e521b527c615c82aa93d327a4503848b13e126262c88988980732d420e468d9c320a74346864501d5101e2c08405880e10140104bef879e0f825dfcc5d18aa142c6184b938a7a410a5c0cb8d13b2280c4a5882315192dae13a858094cb29cc52884871509292e27081c30a9528d6656854a943b30645c04a09857207140f749f7857e3bd24e7c0f3080e02aa0bcc13302f124fe1c68bfc8e3f00a438f485581122dac708482790aa209c4234925927e122c49249cb949629da48cccf72172396a487cedb0b6d241e2c38df6920332dc65e8ff291f300e48eb40c581de127c062403d807a0d8213dc27b031123de1fc8407017d23d61e78fca91ab04442f4485f917e24545118a1b144205446bd485b810e01fc5df42899d960b741448f44907f15e42be852287870f0c7b683be9013202450e855511a920262a98808907b154c2a888be906b070c27091328cab) (ReplayFast.packedGroup 6 0x435e13f8252a0ff046408d8f7c9d073bc4690907e9717293453e848b17151ac686b86b1171533361288253008a33320b7ce8302de4a2694482588a73168c14b85388de31bc42dc52a591120394533525f869a384a914d22924be3632951ce1f077d49c607282d29edb1b147b64d5184363542268c4d124e14a861f99054a53f01b41a8804aa53b05bc15f8e8304a20d141ab911ea537186c3368212a533048c80652978696447a94ac5771ef94a4e0fc8d5aa523266c4ea528d995a06c27abc53f02d23d5a826c123209949260569248a3bf21b4427925110814036428812d110127ce9468123201a27ca762c5931d892e7e2bf8b9e89ef14fc27b485f8a76217a5f7c09117dd3c662bc91de9cab0ae478c439988e60e6250fc5ef143d135626a8e549127017444950e587f643924d4c291135118160288604a3a711cc8e948c38446230a47ac1fb11e94a3e2c9915c82f707dc0bd4e6b8b8a39aa848c53b2121285e29b8a16a51b213c096887ea51702c44165289808e37d2943c4bb078d4a160918efaa5070cc42bb8526a4ff15fc121927ea3bf15fc8ef91a69b17169c6c54c4f93f2313a8f2c57f07fa0fec871825492af26fc4d282cb12ae47944a94dad86820d446d642fd80b60bf2940cb9702460b2c9248a5ca1930b245cb4d8b9eea362a26dc4db219149fe8728b9ea4fb09fc8718258973f089c13f8b9f223d484e29d9213071d49ee14a82bb0afe0ff41fd90f4a4f3059410a81baa4ef060c10b81b2a4eb275429789d0a4e7218c69e886ea4e3169c203526f950a14bc54444f78afa089c1148efd09ed49b64fd852f13fd49ae528852f14ad49a62c98d7aa09b16ec6d28711040e192c82681f2a4cf08841524ea5897e3a92932ca730a5e29e219ec88d0a5e2222009c0130d520cf2930c083132614bc4cc5191a4c225f2836c80d116a237483688d0a093412487e446d86e616b48c8846ca1f343e42065261a06e20ba92dc5910b26260a92ac5910b26261a929c21b12b9492e041897ca48f07dc8cf523985ce04c408f500b817a00841a18c02886714bc21949cba016272a6e0c4a31b8126462c9858f1321488e6c3904112b122ce37c8530886710cc459508186ee10e24c2c58f13091a0e34188f093d7387c84049cf8466273a4d8c3550686447a4b8c97113d6491c4d850b9844e42e24c2c5910b26261281cd03903d5488605b905ca093412451e51df892a477a90ec5e321fd478e91b89daa3bf04547be4a1789a244e2467ca17119d46262c685d4a30f3d9c49a512588de3cf270ec40501de387276ac0b71da93ffe23787249dcb264c81989d08dff32dc38d869f12020f647ff86ff21e50c962c9821b1dc90c8e1f9842281070c942d580830b0a14b42698e351bf63ebc838816b064600741178581080e029c89d82e3039237b41a783a08647134c2c28322925316442c78928a2370e846f65101a21202fa856c0a7050141ce0dd826f0369087e47e894d043e2432192c325010614b483950a58a5a37ea839c3531bf51ae62aa8914864b020c2968dfb09a63ebc19288c5069e15545054325810614b42698faf1bf60c9485280830a5a37ec2698faf069e41cc35c8dfaa14b23741a78555144941ce463855514210c961928082a09340dc44643258b62161429684d31c6a37ec2018faf20e20c8e4899127064a0c8c1158884922705ac0ad8020880716142698402912f08ec4898555112d40e681a81ee9cab0d2427944fb89f60d2472a4a1f8b560b9424d85e891af235c2aa8a1ea01f0fac7594d7b8b761c6c34f87190dd204b46a684af1af6369250bc555142d3fde23785cc9f97018c0f749cb939629827a2c10d04f93c9e1c0841c9e130fe42388f3d013e11aa6c5ccb50b0135c6223841d087a11c42524d538b0e0fe42c04bdb86aa012a44ac587196a446a208c4650b8e160213fc0bb1e4d054e10e814d1b15020e13f808302a614bc208843d14791046297906317b509fe2968f0902a7020c297827f17b6020c13f852f02a6295c2088447147909fe041827f1e8a054c223827f112a06142d78d5304460a2c6d44a65813e03d213fc89502a6020c7ce827e912b06142d78a65051e21bc6b8881f210622526b8c0831ae2054a532ca6510dd3e762f1910094cb054c0418d7114ca207a6b8c411088e218a208c3eb016a164465c87110d8a10448084153810614bc0a98a570b2235c413f8bda9ae3020c297815311192f6e87e8b950513154c46c427f81623f2a0a9c0831ae216bc0c29083051229342c88153051e082444a89cd228a24ea0a9c59113ea32e409187190e363694320869f05de0b0c0fc827f051624ec058901101c2054c0a8919e8513020c6b8828917b63d164958b950aa6231a5edc52d016213a48528f3514b90a266b89083030a020c2d7852d0b222f6c14782091e8a22540928289129a121c74885530586226c8838215230d0a262c891450512276a5edcd71010614b45ed8f9d0516286a7cec1251b26121c79a894c97b7164411b8f9d17b63f2e27490109f3b16440948cb91b4a364c38c871b090a1ba434f84af1a3e07e42a9855122fd354e6a9891c9ae314b40c28f9d1ae20a3c440828910dd35c67ce888110de21442438d70882313ac2084f9d8a5a3cd44484f958aa62032469c55311b9020e46984410105234e52880831112)) (q (ReplayFast.packedGroup 6 0x10cc5454a6993e6272c52a8a69171e29da348c69104a61064062844b0bf2382a348c9b10d220584124857f02d23dac5dc46918b12096420c844b088e0314348509d8192296a84dc169044a3e0e7468bb89eeb228479ec55112ea289416689b49e1311dc74d4edf8aa225d25c5c3471715337675681b8990f2eac5dc4bd58d62321a5d5c225223e181c6d04603868e180c4834b9d89be4ad252fc01d08e20e7c79e49318226046415642bb842e47a214ac4190d21031606282950576297c8588bd502b224c42ba816117562e725eac0c5052a0aec66e85791261297e0628bd51e5e297c2274bab8bc22eaa52fca5f02c20aec06285f102d23a464838bb89cdf0e7c7844bd5852a0aec06285a914be2f548c9811502b210f40b081c902d23e0c88b8dffa58e203445788c511a21cc44664da18afa2dcc88f4cd186e214ec76f44f79b4229a2062c29509ee27dc0628e6f19a12e762fb812f21390c2e185818b04f913de06284f702c22e72668ce7d17712e7673e911089ef03142c48cdd0af215f4223910100b22e7410a84f6973b0aec6ff829519a22e7227bc295018a333c2c48cdd0afa089c2238579220201640e492ad25660a540628cdd09ee14ec0db8e910a3a4772748c38f10bf0f945dc40c585760a5406282531e4a297c0b08167223e05640e4885f0ac24aba42fc57d06e214ec5308b73031e217c95d4a618afa15e48ab485f8642426a28acf4506110a0e26c885e818b031453085150506113c6d7c5411b5d298605c80c514be106c20c8a611f052dce1cd854e94c3059c0b082bb0b12173430191be8507297c0b480c50b620a5412482bb087a3334141818502c205642b081c9015a3e0c8e98b729463272c748432b94ee28c453089cb1a590c4e960844e818b03141958f75089e0a5415d85f5062549ee26c92ba9eeb03147ba844b0b6602e415d8a5f02b20a5493e927b0492162426f85809eeb02e415d8a5f02b20a5493e837124f60d0c0b38f75066205a40b0839b17713bb651b8ed714cd03160628a5f02ce10f405f809f1dd9258649b8ea90d021c8c2ab847d087215d42a483911c9e154c4b08a66a507288c2a88a82a3070cd451f511182d22ee27c1ca5f02d205845dc4f1b9df22ee2062c2bb06560a5452f8159087a059c0b08169049233340624ef98b86182c1c58387078d10be67b8bb8818b3a4c18985c3017e02b46ab80c51d5610bc77c8f710b5a0dcc21c8111023a0c2277cc1b907160e1c538c3c7177110be29d856116e50cae2178a7106560a5478d8ef906e93c6e52f842f06560a5415d815902ce435c2274ef7a3a62ee2217ca71085e297c19590e3013e29c477683730ac20aec0ac829502ce435c0b480ad02c23bdc7588bb9907a2ee277bcead16e72dcc9654a7194be0cac871809f1dda29c253fc6b11e7129c614a8a5f03460aec0ac81670656435c538844f1dee15d477c8eea94e329fc2ba8a5f0346062c19590e314e2027c7758eed85ae3e0a775cead256536fe4478a3f14da27643988a7a94ff297c0d1818b052a058415d81690656438c6df80a314e205640b390d7013e10e453f811d1f05365e46d8c118aa62a0a53fc561015a3ab42a68391093e4b2a538c5ad1bd61492195ca5f02ce007405f843d089649ec2c4824914e20dc4195911094e3007405f83430316068c0d0838f14e216cc78d84df066129c600e8f75259e4a0a52fc29505763bb42bc8931256230447758d969493292453f8a7108fe297a6cbc2950366162415d82591dda15e42be82272306365c47c80590afe37d40c489b106e207ac79583309dd70e346cb4c11852a3bb42bc8eeb25620aec12c91831b2e016427b8ccf0c160c4c6fa8c110b8626c41c583c7101220f495e52b1852a3bb415d857912620a5477685791b2e0aec12c82150b1215f411388f92562333c95ac1c925654ac61b892b49b2f0a547769183044e365c0dd81b10a760622957c229255d365e14a8ccf1dda089c10a81c90af23bac2be92b121b6365c95952c5971e29b26cbc2951dda15e477592b10222043429d92c5089e15e42bf8d96a5630a547768579057624c495892cd089e4b1614a9183258a3bb411382290afa15fc15d927d13620dc41c78331259f0e6c1f352cd852a4ac48c192c5199e3bb41138215039213dc2be82bb04b202b421e837325120e3c1f391d30a9e0e44965d2c71c9f237446888c51c9e2332963c553111229cc4e88a370e62299a958c215052a0aec12c853b258e4ac405d844ea5630a547768579057624c414a8eed042a14ec667822704524ac2963cccf1dda089c0e4857d0af215fc15d92c7061a046408e92c986fa10e2963c5f12565304615d8259087a37d250eca1d18214b1677681b7044e0622961d27f04ad2f4607c81be907320e406c80d717a14b0626c84009f9f16b426c842b0a4d10067e7840100414afe790923096db2df45b652bd93a22a144c986e114a14aee755854ea57340ec16a811304f94aa69548f38a1af447c86b52b788f20f12958c1c925614ad60d681951f09324e95a85030a0a324a95acc730a0231f2959c5610a95443e08c910ea5631584957c6930a954ab60239100973b3bb411391e88a2b14545ce918520754aae00e8019017d338e6fa82588627338c18952a994b629b42458a8c97172e7c87a46b18d622e2a953c57d0661) (ReplayFast.packedGroup 6 0x3b62a988d0807b00f406280ed0b8a172c12982bb070e0afc15b8d550626093c44f87088627287401e825314e225aa01ec2bb018a03b41298387057e0adc2c49217007a093c0ac8167048a49ec9608c86807b485c26c80ed0576111c29d8253018a0adc15f8589062609542bf8579110a36b4190803d17a90c4e26c853b057e0adc0628589048e011c61f42bb84a603b415f82b70b8a0c4c29c85410b7e15d41c382ba86270c4c6aa8a1d04a60e1c5e4844e862703b41898a1d04a6093c538cf23070a0e1c4ab431381da28742c48a7102b2059c122831294e303b41298a1d242e29c426c82bf04aa15fc2bc8dad177129c626c8589048e011c7918c4e943b094c07682bf069a0d4c5dc425384a603b42e285410b7e15d415f853919920adc2e58a71057715842a58cc719ba06da129c2bb01da332415f8c63018a03b415b82bf199230f412985cb049e227c15d85c50e13287408d8709021a3922129cc3d12d603b415d8cc9057e324c01f825299272ee40378b54987b03b415f8cc9057630f4631c60b04a530f607682bb18c6332415f82b7018a110461e927b190f227c6438a1d85ce2872643c5cb0b8a044c068811b003a029c233810d1fae0e82631c4d90a760afc15b80c50b12091c1278447187a016461fc0bf042e321c051800d03650aee07685cb057629a422780ed1992172c15d8a69057e29c45e4c0c501da0adc15f889f05ce172c50e84311bfd25ae07682bf056e2f2215dc0ed049e25ac0628cc9056e0afc2e58c631e4630fc05f8059057530fe04e8c3f14e3182c1c58a70990f085c2a58cc70365318e1238589087a02ec05c84170b661a4c2c0496b81da25ac2e5858918c605640b3824518060c4a631c0ed12d6031466482bf04aa30f402c8c86987b14ec5ea496b81da0afc12780c50a76091c26c92770b1225ac61e8059189f41bc2274c3d8a7642c25eac217037525ae07682bf049e031429d9277056e10f413f8e6f12d52f265e4825486bf0d7c94b4bc98afa089c95a4a779ae60952534d1e5083927162498ed2934f15fc95349659792327c1d88c9c8c0f181c5b9472992ca27122eac5990baa493c394496592ca0b3488a89a694bf15445114a31897e4a324dfd24b13761a5c4f049a5a3c228fa4b0c9bf134a0b24165895292af06240db48a18392153a348c5f91d21096652f927c81db1a440768259044a333c792893102ce4614156912f044a3a342268ccf02ce3c9405f8957021e355c0b488a117722d541c384412551255e237902a914311044c48f25015a333c0b482251d1a228476d88a91193299c51b8fc7111122a62a988c5119a3a2446e48a1a136333a12cc0ed04b227dc348816119c601640628441234a0b9c25e88a11d2912f626284bd0e4922860768259018a27dc34881612512338c01f8b55253a3dd212cc25902d2031434880ed113e0b9c0b48589177211dc2e68ef9098a22a2195d26f1519096634882510afa4a248638ce304b200fc076825396aa2ee2076c95701da22840b3816902c21a4412982251e4a24c48c2912f055a03142a08709042e0b0c7928d5706563b6c5dc432b888a02b44b085750b1629dc4f9813124620e44534832b187a30245e08a3103b6232253bc55324620e4472749619e3616fa129c0ed088a22840b3816902c203142c482e714ee094c2bf85790afa447c44f8885073e258253bc0ed11421a44062816902c20b9c222889f1dee25862528bd492af03b42a084451142059c06281310d22168c2c484d92202094c114911f01a20dc431d818f1f0922a674a8ccd0492444a076c8a102ce05a40b081590d2203144ab88a9044a3c9449880ad017e03b489780a3055a0b0c53b81890e121584227837f12c2365c6318c93150129de45482251142059c34881590b120c4a454c8a102c203144ab81691152313c173889f191229dc7538c63926e14bc19e926d0ff629e43fc8d7a989f22840c789570d221624227837f14c23f3a454c0c512ae22840b088a90e13085c38448a99142058406282e702ce05640988691089e313c31d811300de22a48894c4f8b12092496049579142059c0b4816102b21a4429d8957044a3c9449880ad017e03b489780a3055a0b0c296837d089e25866cb8bb91d6225824abc95704a615f495a495780de0e141c480ad17720f041c891d3259522a609888a9104d2286062869104b2094466790b92512338c2be90c700b2382c45081b70312255c22291a512d6474c17381311eea3a524b5d1a514ca129491c4957818a17e48638ccf089e0dcc8e5838f0aae0f9c39284731b7e0b9c4ab8a7712d613a4631496b82621a046274957904e255c87f8fc7222122862a0853b0a5a1a44671825121724a2470580590afa431c062813112d6333c17388a11d2925ae12882590d22338c01f90b92512382c66780c70a8203142fc857d218e14ec29682191142455c4b581f1037a3cf49415157818a1a4466782510afa4a2486390b919c6382c296853b0a8222842b080c70432152c0de8dbf1e7b24dc87d87110e1e1a1433d829f1e7929de173813114ed3cf6132895c914317e441388a11516255c49b90fb0e221b14713911112d63cf2888ca630fc61f846bd89ee9c1701647058059216306ec06282169c17031429d82ba987f04c4173889f1d291a46223869094ef27cc61f44339142))) (q (q (ReplayFast.packedGroup 6 0x10cc5dc8d4f01ea32fa14fc937053e02ac14a89d124c22f34936429f926e16e4388829f0aa6229446688c51eda22ba14fc937146e264c4e889fb14ce2f346ca42958aa614bc46c42619772227c391868101eb11f42ab8c36809720e402540ab934a3654535852f14cd012e05580c5007a0adc14b804a8157031401e82b7001a0a5c2c480ab01ea0a546cb82611d510a561cb816702b200f415b822512620a5c2c4846f139e3aec4e285b284c324dc2dd89370e361a7c4648f950aa622d494288a481eb365c2fc8261126e16ec38d869f01ea154c83688a481eb24dc46440ab81ea0034791818901562ee401e824d056e03142c484770b9a085c77c81b48157162415b803d052e03142fc80ad001a365c49b85bb04c202aa07ac225056e003401e8297018a16240d3819b072e03d478080bb0d26481c65a8581087a16ca07ac397056e162407a8bb91aae0e145aa4263808e00fc5aa42619a2a2ee207acbb90bf234546cb80ad0a5a24dc2dc80ab8e221b14054c8a91dd9012e2238690801b003406280ab02c20afc41c825705ce15fc114804b087a26c422380d11c2635c409880a9023d012e055853b02c2003415f82570af208a410c857f018a20e426c803d052e16241318557052a113c25d804b02ea064c0cc851d23fe0e3c0de8545066636b489283b504c20c4c65f91e2809702ac01e8297052a058400682bf04ae08a413185570a76089c062883909b229841b8837f004206d402582071eea03d4941429584c602ac29d8161001a0afc12b85790afe031426c803d052e0dcc22085270bf2064c0cc8725143a47fc2a2829508f6127c23642959b5a0ef41c74263815614ec0b0800d057e095c2bc8229044e08642bf80c51072136401e829723ba42cc2918e0d19a206f422781750332008402583a1092e11bc23380e31eea098694189890b761c4438786850d8a19ec153826312aa254c778882480970afc12b85790afe36b4036804a81eb262414f40ab801a02ac5dc803d052e03142c4834d08f210f42238e13083a17e409884a507fa37dc06882b705ce03d408f424b89b2152c663852281572ee41258557018a02ac01e8297001a098444f8d97197e23742a992bc84c3136429d85ad06e642d429388a1031a06641308351071e0edc02542618b122eac960424b8156136429d80c50a96331c292837f042e3aac0da40ab81562ee2065d209055502ae01e858909b20894006839702ce056420082b7052e113c44284770156092c08a80cb055502ae01e82970b121364112800d072e059c0ac8401089e0adc23b85cd098a443c0c681a50a76148c7a08e0d1ee615dc2c5839121c602ac0718d9704a623242a984e7118a343c466424b8562032e2a283c2801b00f40068295052e0934121824b019612fc0d482ba819703142c4834d08f2032c1df83c7073609843054295807a00340d4824d052a12fc15dca1d17710a56006838b001a0e1c2c4803d09b2003402c91010b5a06640d4853b052e0a548ff837f089e149423b8545077d0a560378b55089d09864b5827e801b1624062803d052e092c130800c81970f942fc8df6801b00f40658297001a092c2c484bb089d032e06280cb007a090c26c85890b5a16041ff842d085211045329238801b00f400680c504960a5c2c48261888e0a52006c0c501960b9c01e84d9052e16249558261008e4ab41b080bf230a16b404e800d089e12f415d912c876b25843948f8b15150036065803d0b12136495685ad0b1615dc79182970486093429d80c5001a06d410381c90a96155c44f8d97053f16ec387871b0cf61a7c65f82ed12e1098601e92ab052e031406582e70496090c12680ad0a7616241c78373089e46942538261097a10bc289846f1fee12d48e180bf007e28740f88207037a047c071871f250626242dd87110c961a1436289bf082a103c69e856909ce1ca42df829f020e0ed44d9471f85ce1c7c4b087291d7e2a2a38fcc9f18ce2e1c4b2871f1941144e2048cdf0a2510be25e8cf7225a299415dc4b5023d098601e82970a760e3c1b9844f049616245dc8d570575032e01e8243049a032c2178261068609fa217c4d9108d09860658047066620e401e824b0486093405684d90a76031414b85891e464ab48c2906f0b160ab410b82c3036a05d42178d970b761c4438786c50cf610549258261144e154c462442f9b2e16f438886c5082a218c4be928113c1032e01e824b0a7616244fc80cb09760e3a065c9f91072217c1b8853b13f2110441c8447085e00f4121824d018a162420480cb14e3085c0da49f9907200f41258243049a14ec14b80c50b1217e45388217036a060c5b089f91bee0f9a4fcc24b048624c45b483db015a13642c4844f0b5a40942c0855707d20ffc5b68d97179227e487f8e5914f92f2669a87110d8a103c4be82cb13c12db60568d97197e2db43e78e510fcd2db665f90ff14fa22446bd8a0496c313642c4837106e63a74065827f08123d045dc4a7189b216241c7837106e6113c20b827f0196481a0aec47502b9287615f81f292d713640c18654910b162415b84ba801b1364663800d0a95211e0c1920690730894725470982c2365a289c5131c191aee8ef882c8b7f0a7c41d88470d762092189c9d9111e267451f8e5f14d90aee23b928684a720e45b68b6081df03bc055424f94e6) (ReplayFast.packedGroup 6 0x4c420085bb0e221c6c342869f093e10bc129927524da40cc930449f893e0aec0de84288a2714b425e82bb8b7a183c15d44bd893a10c6964842f823210c42e191c68577100446489d7057615447b38a0a81fb05740548161057e095c11483b5172a00342da842f077a06a4227857d1e3203f424fd2010a9e00641d040fd83c203f2217c15d0b6a113c06280a9172a0afc0b083b50a5a095c0ae8219072e003478c89850b7a1c4438786c50cf610bc15dc8c913ae13942a882bb141510be87c8a2913c225f492889ba885b10048f688c921522772214d27524da1a5c93040fd81a226142bc85ef1e3242ec2148253067a03f427488c88853043c46a415d818a02a45ca842902ba04c40b082bf04ae08a41da843d130a03442168207035206ac129833d24da048c6d2442d8152058415f82570afe10a420e85c30af22e5400691ff085a15142f3811d0bc910b60548161057e095c21483bd06fa2e5406291ff195a07cc25f815d087a08a40688e13076a072c4d38ba1004610b44c285bb0e321ba44eb91ed085e0494806442f895e433c1d78a10885b04c42168b59187110b6098842d248e2fcc60780d3185510b65ae8b7501a62d9a214c0a902c20afc4d88256877b02a45ca82bf02c207cc75291fe876b45e4054cd550151098e2ef8f3284ab22e446b41598d26181c0104147822a047423340ed8aa6201a054c0a9085e03b47928ccf02b20ed2076c0c5028e03b40548083087a098425d826304aa2a12131cf9511a62e5c91d8fc084ab27448648888828f10bc0548bb908f2051c1a68a68828f02a40768223085e162405d80b90b561a4c2c08da9030232d2054c26301da020c2178bb90b7a1c443628147056e3c9446180ad0146027c8b380a8828f098c07680830b7a1c443628bb9085e12ec0a38dff08ee0ef40b38e69015a02a20a3c2230b12474c1ce825502b222842bd857522ce396c08981472269098e21780ed0852020c5dc84bb0b7a1c442168dff08ee0ef40b382631cd110b65dc85b508da45942274429856e490a1decbb90d8a1b5c1de8a3714ce4a9421443bd8dae1b142a983bd118a2334214ce231ece0e4419985fc877b3e542a980e51199051e0a38ee281db0ef4006824b01d9074629d852281db0314076800d03a210ec21441d1977211b413084bb080216ec388871b0d0a1a7c21689931a120b1442982ed03a2341c465442d8aa623144668f6d114903b6006849f0b4e03142af84d901da4834291852d0b7a1c44342854b037a098425d842d195e264a24fc0c501da127a25dc9d10aa622ba24fc4bb080216ec388871b04c21a14216869f14e6127c4c944bb84c210b44e8449f858a32bc80082ed02520744405437393e60dcc130442f885e2ee2219c3f70b12090c05c80bb093d10be1458433085d127e3499016886700342c482b7248a03b2217c433051603142174433818a0a2c219800d0876092c214c985085209842dd870f0cf61aec4e881232002264a125c5a70abe14ec1254433851603141de800d086610a45dc846d093d12d62c98fc6893f178c464442984c23e542a98123085111b624a90751db64a52219c0c505160ef4217c42f04c227445398d47132510be062828b077a0984216c55306e610a64579001114910062c7859313310ef62c4800d056e03b49228bb886e327844b68ed913dd03b60768371199e059c11282b705860ab479282ab038e46141dacbb906c30adc05d860304fd03b611282b706e20b0c1568113018a04c40068361076a03b41cb81a5034e0c4c129852f24c20cf493287fb0ff249a2076c225056e0b0c15680e3015a3e54076855320f62294720864c876b264c3f88a7311121fcc93443ad8bb23dca1b9cf95025203b21b8c0c506c20dc42a988a51f2a3eec076437193e63a8c4c94361818a0982189c1a7031a437a15dc3ed1e910ac623e8e46853f15442a988bc8257357c50940f58d26354a025c34d231d00366aa80c5007a0a5c2c480f5001a365c15f84470bf237dc941400d81ea012c006803d052e03140958161057e0a7c19589db140a267c5d38890853f072c158831305760d842978f0d0d02283c388871b0ab2156c14f86850d3e0bb4819808d0f161e346ac436193a2264c444812322da4a941d6431392da26b4370843d13cd0ac644689d5133227fc091916d075a0394535429f8246210a095c00d01ea012c0628ea90256098415d829f0a5e1a0439185530ab61d7c45287610dfd0a7e21e92bc84c322d42a989fa82570a2454040f580960034062803d052e03d40958a87151a2a2c2ca81cb15061ff43ff8a03133a28fc4ec84cd14be098433e86990e4e454c17782ed221a080c04685591ab10986342870523722f2c1f681bd01c6445c536412b81ea0afc0b0803d052e012c00680c5126e04ac19585b90e221c6c342869f13b62814819899e8257003449b80f500960afc0b080c504c20a7c095852f056216ea095c2bb0b721c4438d86850d3e04aa15dc2c905962572095c2bf02c2072c34085590ab60aec8198d9f22461e2c3c6812b1ab10aee340855b0e46072c4ae879f0f3a1bfa158c71b0d3e1c443428ee4853f49b44b689ad13c227ec2dc8edd059a0884266870f0aae1c8c30489dd08fa0fb461b89ee84c327544cc899b13fd03d601e82971b2e00f414b804b001a0314754829f04c2)) (q (ReplayFast.packedGroup 6 0x333c0b38225056e02ac12b88c3199a4614098818f0146459c2528a7e807b051c14b8e0102c22e540b7822704b200f46ff42598896051a113c44d028d05be797814682c3051c797800c828f05bc11280ab044e051c0b08cc31cc60e5c0369184844f02ac0b782b7044a0d3412c8def044d09661cb90e51ed60ff48714227856e08941b080cb838e032a0b7c16f001a2e540a3416f84b2051c2c482bf015649140b7843d1d1a089c4fb8161172a338c944806d007207c44ab838907820f1c2a2827e82df03145ca816e84ff170c6e04259815609648b28589028e0afc0559245001636fc12c8147057e02ac0b0836e84b303142c48147057e02ac922828b02df002c1284147828e002c6cb41479eae02ae0b7822501560d2c667403d807a088c2d2920f0b8617142258ccd118634ec14080a3028d095e47b803c82df02ac0b7803d172a0dc2114c181256905be055858904520dc45ca81611d1a27dc2bf857d044e05bc21e849d0b524aac47c843112ad05be1b88229087a05bc13f84430bda11ec392416f815605ba123d183144505be15f816e84530e94114824922f6002c7979282848b45ec5dc422984520e941228f191e5e113a122c0ab13ee0e9411381c91772332488d83211bd908a61d28229044e15fc055825704b211c415f8245048e29dc1af8bb884af0e942c482570bda0ed41238f3a876b02ac12b8e0113ee2ee212bc3a504ae09241d6d17b04fd095e00583a5044e02ac4fb81c91012095c88d43a581563a341b8cd5517710d2e0b48f8286832f3c5af40ab868205840558297001638d49414341852e002c40480ab1d990aee2e585c51c9109fe005928281570a5c005928322f202aa12bc34b199109464ec8a03133a296c6918a7a84870e1470940fd8a96153426f83a0817f045408b85e881570a5c005853f101102a62aa8a22801716242da80a9172a058415f800d0016157c26c80bf04a202ac9228f73173e14ec859844e815702a415f8161017e09442bf8b95001a002c2af80fd01563c7a05fc0a9172a0034005855f149613642d382bf02c2162405f8f7301fa437c0c981f300da475c5d040fd8a76002a05fc0a9172a003400581610a76437c78f80bf0326287205fc55f149613642d38589017e090c01f8406817f157c15f82570afe02ae25090ef1e1e04542e18466801702a415f816101560944113857d0af227dc0058b950b1202fc07e8957007223e46d08df507360d1c0f092b681fb02a400582bf02c202ac12882290af215fc2c48b95001a49142da80fd19c64a2403681f1089e0e241be84a3078210e42a28119074903f600580a9057e058405582510452089c23c927d17160e6c40840bf815603f41c6827e8157162406280a9172a003415f800b248a02fc15d816106de0eb40d4813122ca128c1a082430156005403681f119860ed41b884010b750ed608c84370a860e921b8c2070e361a7c53280ad06e20b0c08f40ab8b1203140548b95001a0ed415f800b248a02fc15d816106de0eb40d485b5026245942518341255602b410390b90042461404e811f058602ac2de871b0d3e0dc6176837086834a7c1a043ad81520afc0b090b9172a00342d4800b03e647fc0368cad036a0d047498f7909460dfc21c436f88664b0a15dc58901522e5400682bf001649142da844f01522e5400682bf00160584780927f0cba1a4c1b781930caa0aea1b7c0a900162e5493f865d001a05848ff81c3057502fe2c480a9172a003415f800b248a05840d581f323fe01b40e182bb22d216a41a080bf1d26027425192c886830afc12b8ba10afa0e6c1a0836e85770afc4838f0124fe1a4c01083ad225102ae20080aa84ff02a45ca8161036632b48ff40fd81522e540b0928d23fd002e06280a9172a058400683b5001627dc07e827f057e094411382070afa15e410c857f199e10f4671803912ae12f424f427f818a09fc0548b9502c20afc00589f71b9e07c40de82510452089c2be85790432333c1da85890576255c01c88f9017e39bc4d889850b761c4434283bd067a49d415280e513ad0ef60988c8d189210bc63242bb84fe16d422780fd035a0ed4062827f0152002c4fb8b9502c20afc1288229044e15fc66780bb04b2435c4d883e7130a14b42db87110dae04c44eb91ed06fa269c1c88cab109a308a13fc58901522e5415f800d1d16058400582511e3227dc1138219076a338c01c89570a5a0aea07ec00b01522e5415f816103e628c48ff400b8152058407e800b02bb480c01f8cc28017057413f80a9057e058485c80fd04860ed40628b95001a162420c8429077a081c6e781f1085a0ffc80b85470a86002a216c4010b761c6c34f842c885316a4200852d035607cc01f80bf1d260274964847d093a23248f689dd025a33c220cc27f02ba45a213fc44101522e544c28589018a0afc00685ef1fee057407e80ad076a058420c83bd040e373c0f881bd085209fa20cc0c5076a05740548b95130a162415f800d0bde3fdc07e80ad02c214b413fc5bd0e221b147769273209a27720aec0c50b1202a415f8b95001a3a2c09880fd02c202ec90081c304fe39bc5328f010d26090c65a8581086646940ae84190e4910be27689f282bb176c2ee811e81fb05740548161057e095c2be8579043215fc1cb83b5172a003406280fd0882144c1de82070352) (ReplayFast.packedGroup 6 0x26ea144c82f11da0eb44be404386c2010c26c85e707f20e5a021c3611b221c3c65d858d0b9e0a5c2bd84cb09be13848b38e5b08fa175c16183970c0e3644387915b08e61c4433984e30aa60a2425d889b20aa0ad407992050d66010c69c43978c0e364438886730aa60e5c44d46078aa62292301ced71d8203dc74045bf86c211dc2df8f07093e39f40e58215018221745618acf1582066c0d781a7157e2a4455e8029248d179e7a08e5b0aae44622eecd910e221a1476e91b90aae40222dfc3611cfa14966c8827f84fe1c421b0c4e306c112f6243886886c3002c1b085fc88630874929441387223bfa103c2310b7d02ae0058413015600f48bd843113f608ac041917b17723dbc1038e32886345ec05584310826020c3018889097a16442dc87110ce645444e844bd815645ec5284413801645ec05584130bfa4a3c4c944858e221c6c33986850d3e48a2218c00b087a02ac8bd90e6882702ac8bd888885fb001c16040ed866a104a055c00b097a02ac8bd843081571544076860310ae154401e917b13be02ac4f291ed0bf6275a055c0ab0aa212f4041917b13ca10f48f687bd142204a42c88cb91b263f24388890f1bbe11f4242864b058e3ddc17e903c81db03b425e855122f610c48bd80ab10ae17f404185dd0b721c4433985248bbb178c5124525a2a22792076c4bd22f603b4218c15d177103b62a884bd01da02ac0418d910e361a7c38886850ce600f42188903134602c47f540ed8aa602ac041803d0a4a057407644bd801602ac041917b097a17f22edce331a7e3dba276c0b7048213b469b45259b221c6c34f87110ce6212441b88151b3e448c7f68d87011a36ea28fc53b1e6909162288cde815702ac005803d0aa219f450c89df12ea245442b8129206e282c10d883d09d2057433a82c5136905b66c98ea308fa0b0c87740ab801615440558655122902ae2a8816d00163b7c2c985b90e221c6c33986850d3e02ac0b38524815745ec0558bb882db45ec2da855119b2002c0b685dd0b721c4433985e708c505b68bd85b50aa233640058edf08c6487442b8d51141502ae01e8edf13be43cc0b68430807b45ec28f85db0a3e09142d386070be2002c8bd85fd1772128c91982151ede157c2c3803d07423d8405545dba3822ee2122c51f0bb6470412245dba2f6181c4c8800b0b761c4433985da8c4f189c49c46078c0e147c12291c106c315441b08ede8cfb181c2de87110ce615442f3465d8106264a313c87f1dc2263228fc6270a3e45ec542451f848a0854313800b22f617f47b7851e8cab46744ba46278a4a1634313917b0aa22ee442b82151ede45144f246278016118a307c8dd20a2267a303c00b0c0745ec2fec4631285179e4ba8ee110ad09fe339855304fd177621d89848bb722244a18ee1132516fe270920689bb005470e40cd845e03320c3c4dd030d16ce2c390968b5b172c73545a589be2dca2d1c08f1b69156687b903a85530aa476d453982163dda295c1c5236e3e32292c5511449147e2c689e5228a22220aec1c524060adc0ae80191c26136c289c57d1181136e1d086b6897b154442b83ad1415128e4449037146d127e2c391308937272424180c488f70b0c2ab90e088c7154448a412b8256154c45d42078586081c7b1443984561c4c156443781aa3012219c55722d510c64da89152452215a217c181240d0cb62a4832d0bd5061e1168186885b046c13e442b893a3b2a214c11b1eed106616e85ab2325102600583b4880329bc7b38a40878327247b389ba877b461c48e43b58d72226a1d6c0b71da23f8c2db43a5893a429a1cbc8c522c220321b8cd431ea208744ae436f9a2e08f47f0897c86c34a3c42b435f85b20ad42f884d321261304187434b81ca24d2189c2b9038a346a15bd2030086330a0fec1fd1ad50a5e1ce9230851b28542aa88cc85171c44362840d028d095e1c8825684ff226c4068ee11149096671882a5044223b212bc5571cb909462968e348197032c45740cd8b5603320a5c581029632d2113c55f22ed033617280cd050d08962d5816f850e046c2f441379b8635b409b40a38b3e028a0b4c5a70abe3c3c08e85e6828f282c2aa88c4819715544da40c5939a3f1442140bb914a15544ba403d807a335205cc551141502a62a889b481471b4c67c403d88be3fc2006c0a911b5002e01e80a3044a002c1458168801700f4006800b052e33ba005c00d001603140518225056e162401e84db0b4e13642af910921ea10ac295819b2049002e00588390145002e6aa800b007a003405c84d90abe3d0440440b9818a00f400685a7014608942c480b92556102490840b98b1200f405182b7044a003406280bb0172032c6c540c581460e5c0068f25062600f2051c0c5014600f42d6828b028d0316006803d239e028e01e80a3052e14e42d185ed028e0032051c0a3007a031450d800c82d316bc0b040c5807a169c05180c5028f088c0b040c5828e002c0628250828f051c01e85af0446028c0b0c1851b51051e0a3803d001a17bc896800b242e365a0a3c03d0016051c0b041678bde126c3134161807a092c00641478a3e4a0a051c0c500160a2c128800b014605a438440a380160eb4145800d0bde44b40518d968157169c26c862708c648ca051cfbd007b051c2228259018a051c0b0803d051a089c2d282971e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x15840a482150cbe462c08689fd226a152495f83a1172210720a4c56102920e8400f8b9c8853044429c4361845a0d82200c2151b2d0f8e2bf8da88783044c21443558a7606142d7805906aa36a40db857f20d10eb61158e32858b16ac162439984560b8c719436182ae20d212fc53b2431090e709824306aa0d0c1c3825f00410d460228172869708ac2174323825e462a178c025233d0b161718f86856308b40c08da8852b05cc09f8dd485130e6c010427f87fe24620f4ced71245070e7b9854b038e0082021c00b00860d840e181e904fe466c1b8427f83d2070c828928f101907a602183610aa6049c44d41c380860d842a988a5024f0ae40e283711bde16941a84043838607a42c981270a5a0d84021827f0512476491984d921be47248e681bd073a059c0ba8363052a0ac41628caf1d92454a162c9c91382422c4e642b19a12210a14ac9e713de2ed419142898a5e138c936833d0696275213fc1c303d2164c093804306c20a2414a84d905620bc41cc82c504fe48dc89943999fb2276a178c4d91e82155c178834b858a3cfa178c90113b50ac64d68a05228e0b344f78f410cce155c0de8d9c852b010c0f481270a5e138c9369291151107a609381e911d90a260e1812703d2010c448884310a209fe297899a83d3138c1b081e9105e49844ae855f09b247347a08167130e262c73a898e83d3010c417896d133e23a44ae41c3824e14b40218361103e23b42c981c321fa243447e81e921be1a1c0ba867e8387010c093852f11da243447e899b1299049e1b08289024e070c6bc814d06e2164c13f85b88513070c1448295024d0a2609381c30b26010c2dc85531af21c440a786850b2621444218caf058a479c306808d1add049e0e18593008616e438d812706c20a2440f82b10aa6243444d81c506e216941a5893b05e20d46119884a8697154c44d82b9126a38647e3891c8563154c154889a8513010c0e18361103e164c2dc87110d0a07a648688fd20ae0d2c42941c391da049c0e180430aa620bc4b688a51d8e266478687110e3619cc34f81e88387049c476882f12ba010c4b683610386262c144921d0bf6263a144c82f086202c46a141c3905e11b48b2839d131e495481b812912fa0ac4678412780860d840e1828906a2049c6bc814d06e2234a093c04303860a241a88593008616e4387867b043646a42a9871b0d3e32ec1b08d79029a0dc47ca88b50ec2049a1b8c2b9038a3dbc66185a500da4254905909e86a3207c4a685930b721c6c34f870f19760e5c0e5890d0eee1dd4093cf9921e63fcc0938efa8513267c02181c311da20bc4b68d910e221c6c339869f0c0e07a6058823d048208640a685da8387070c14481e9052b164c2dc87110ce63b820f4c0430b2616e438d869f0e221a146bc882710a20bbc176808d108607a4657428983860a24417895d133e12146c84289808625b20e1c04306c23e6c2dc87110d0a23b40e1828911fa214c1a5881e8387244447988f10386177407190d28513415c47e42139986176c036909483871a0c48840438016010c29684e30386164c87f92550ca649820e1c04306c20a5415e81c30be2241c0b4837083870d8414a81c30b0e11e41a68213038a1694144857f0af208cc84a841d00da050c661421386c2010c14a82130386096421e84a50d620d441cc8a6f23c629f47148a5c87330d3423c84d90c26139c2748557191631a42a581e5078e06347d543518a5e43f4544899914d627548a3888c83870d84021829506e2070c1a881c505121694119909500da212c66143518b761c4427384e90d8a10041de90230781070e26c8351073a0e6433381c309ba00821b8c52f2091084e15e81cb05d20e8c25384770bee127c1f285cd01822174565821515820244109917d07c50a5602183710be205a414a437186e2183c4a64371808634d4388855309d219cc44d90411149010e00583710b0e10cc1b0847919aa010c4a683ad0bae267a1d6c04308660dc42c3836108f233544a6889121fe10c48a143718866149415e83ad0be20b641b8859323210dc642e8370875b16fc02183ad0baf45c46bc45bf8086290487f8891016e0dc21d6c833075a2602292c433057a16fc2f8852505b30b6429545258b7e17c429282bd06c22474476893b11fa164c2dc87110e321b147b686e9126a459468a892b0ae2468467545bf80862532292c36108ee3c1c2b9828906c2010c4a6846d123a23b490e88fd1f0224d2219c433072e010c469855306c217c42c384791e223e542188d851149126e2fb82b508ee17342b6857308f733a408b908e88670e5c2a988c5075a20321cbc55311350d4603683511e050dbe7a184331dfd0aa61ce86b71caa15ec154428985ae38ca021c00b008509661ce83f91c8e045c8b3404384b2010c2df8d910e1e32ec38886850a4a0af41448d79029a08547b781eb037a46e424d89cc8513207c49a893b1a963d0c89e847b11f9096602185bf131620bc4c784831f89031640f8935123a180c49d40438b7e0d846c8870f19761c44342858d073a010c14483f91c8e459c23e80e30bae3304161855721c215340de825901890a26021828906c20e746c887110d8a19cc1cb857b0d6e177447e926306dd0e5e6c8870f19761c44342858d22ce396c071847d1a8a175c66082c30aae438442188fd206e) (q (ReplayFast.packedGroup 6 0x107c6398687008f307c63c866518e2011c20d80c3223e0c54190836718ea1ab422980948ccb0c5c90a83668c8f187483e44898afa15e402a812101b22fc48e88b05007e12248d2843d2201122601f809d0cc903ae14e805d09120a7402e80eb0d1a191c8c64665844602f232bc3b10cca378a30fc37f18e5183608d91d08bb72b3c2e644fb81061c8a1aed02b1ef6134c33381c706ba3b4a26ac4d5122613ea2e8c1250d0514e60588ee1024a14e22e5c1bd0cae116a2cacf1500863eda28accad256513de2ce85951341019e18c83ab1d42187c03344ed88362d92218c58f197a3c32217c017236910b604180428853267420cc04313250f06005860d02c10b56005844102c101de115828f00160b541e090071ce601da1e0c11320750c4e72e8cdf1fb50ade26981c51e960c4c33382b686ab086c16590d4868704b46974323829a38d2186c0b51f3e2e6a185c6c50ce613b2180c0b1024a452217dc0a50b01050645888a6814b050405242dd80a601841e8862e85b707dc7ae42d9a01a049494c89f4836f06dc4e58a54853f0a7c46742d1827e002c0b942bb857217c416c425f9cc615f435b424389a63fa4918422f89a607147dc82098b4a425446041ed8e221c3c36b8cbb06dd00de0488d591b72072c1d18036836f272c27b419d8be644b20cbcbeb16f2035460341818a8e07b20b0c28f028a01dc95c853f032e111c0ce8161010606dc0608180836f0a3c63d825b037206dc5c28ead1906370c6b4861520fa366c5e3419da48219fa0b0c28f02c1065e62e819682930b742168eca80ef051403b819d031e38d203bc14500ee31740604077828a0a3c29f9279029208240418bfd051e47d429f8083089e17dc402860f22f6062c1858eab00ee3bca104c28f02c2065e8fa844e829331740a2c14501820b6c0a4418190ba24fa0a4c197051e060495c8145007a287c2fb8daf05d238bc0a481ad10ba09f40898a0115862ff410481c91eaa046c195856117fd065e01e814503020b6c14782e904fa044c0a4819710ba082612d8bf117f22f5c1688bf4832f0a3c13e92b91d5a06dc186811b06020aea0c0c145007a03041478181032a0c8a0c0c2db051e06040418149032e21745fe4181851e061450f8daf1f6e05240cb8bfd065604bc2b0851702362ffa0a4c28f06450516223803d9b5e113c01e8059051e05142d5841905ba0ac42e5900b041208bc04e8280828b00f402c828f028a420c0c2911d0b7d05162c3803d1b5e0a3c0a28209029206548d782f504f905260a4828f05b614520a4c03d05b60a3c1848059030232d40ce8daf028a044408584672076052404186b1192d05161478479028a08540d0869284130164077818107c610c20a2cce5085103be1c38c02807b00f414785ab05ba3b2c2168daf01de436c0cb811b0d2e47046cb40ef851e0b747658111061100f66d7828f007a16bc0c2820904be14ec1588215036e07240b9844f06aa41ac6d4847914c220fc66f8df2807b36bc227828f01de4ae41a183e3007a0b6c056828f257208546d7827d0ba204341e0811b0ac2051477581b6828b14b41be81451492249477384ba828b2e0c6238c791932323c043862a807b0b6c6d7828f04fa0f040868149085e068c8ac8479007903be6d7844f051e03bc81d82d5056a176c0898575051e0b5481d80f1028a48c2077c0ef0686062c0cb8215198e0b6c10a8d571b5e0a3c35c824307821aca121c28f029229940418c8918922e146418c65178e30840438bd081df36bc227828f01de40ec089903b021618ea077c343051e03bc17d81190c7503be1a18215198e062c0cb8daf051e1ae421783c104860fe411780ee885f0a3c0a4808318922e1406c8bfc82930a3c21781488d730a3c08686b38ac244d42a543e38aee0f8a34bc08310e910a62e18ebc86870b6c14783091e8a36bc227828f0d6644d44fe865f061236bc17486b90396042c21483430d2e06ec35d81e525651aee359828f05d236bc184865f13fa072c085842906862e441ba8b690ac2044489a8549074210bc1d1834d010632346448c85170a324464b8bc7005e02240fc83d50e391a5e056828f061210a42c381211b5e14b40c88fbf00c6373c01f8ffd2212162c21785bd0e22192c08488810d6233c2217c28f085e2a0a1a1cf27083a45641a1834d0d2d1ae614786b3226a0c24085903b04511ace147810d06111a5e2528e1b07421584449869701064a0a34bcc85170a325464b8c9b03f601346ad469381562022348c01b002a05ca343cc7307aa31e2186c5f7025e0c3225ec48309791a0e7408d211dad19fe7d68e1b1f6119f685685808cab11fc62946538be62e4a307cfe90c1d05860b0853f1b5e183c006430ba0760b5415a81130615183e1f29257069e27ac665460da11a45ec2018345122505862d7909102c1181e26992b28c070ccc6fd45fb9cf239722f3cd4d111d17762698f408bb708ac7f382ac8baf0d241ae911c8b7f16bc6d4453999fa0422292ceb71b45139e071902889bb03948af423f89ba08fc0a681f303d6018c0de81091c72379a26ec6710cee35f43278de7021206f47e5448584560b5415a89a888672e448724431870e1072217c42f05b63a9c10a918b0242043489a9231072229ec9628a5a885f0b6c23c800b0b5e0614500910706aa3ff20a4c2db0016) (ReplayFast.packedGroup 6 0x1f44a18043010616f438c86e9103e02bc49a8397000e241c8cc8069129901f61ac90a509a63d2c7bd893500fa24ec2de87190dd203ac069892a81d7207c73b8ce1233216cc4a640d38e321ba41ac8f7b126a207c09290ce80fb0d647bd89351e96429440f84790b0e10ec03e892b1f3a17dc78883f30b72173447e871103c6039436b90ec80fb243403e894d08763e7449583590b721c3c65d87110dae3dec49a848b07e6422412b8454815f0fe440f84790b0e0e5c02182a91cb623f423e80af092a3c1c92e40af81063f1449d407d903e048c03e893b015e10ec49585770aea16ac476804312860d6489c8f6b0a5a4922057c07d127610ec49585e3103e01a41d187750eee16ec6d287110e361b5c34f82ef058607e42f4847d092a24d41f98ca908ae108c1e8831b01ca241c47e82b91136082c866407d903e04a40698e251b2624d423e8c3080d30e8c3ba87770b9e17bc2f8893b121a03e4075825b010616f438887190e36192c374869f103e04a46998ddf095e0bcc23e81f9079a0244319807d1b4e0c4436f862105a601a423f8c31126901a609484911a9203940578e2b03b601a207dc5bd196e020c47640f98bde24742f8890d1276170c2e7881f01f203ec4958cb91f161c6419986e918aa3d6207dc5cf0b8617c42f7893b22ca03e6486881f02521dd43bb893501f2096c04185bd1bbe1c4438c871b0c961b14374869f077a3d6469982f306660f6c1e6809103f20f1c3198063062249c408240f9926a207c48e84b511d903ae2f880431286134c476890d0bde24ec2e18359103e3dec09489351c4a400449588fd07ee16a477a843309ad034e21e892a81a304a46ef85bd05861a6c38c40c3807e400a04ac58f0de2143200fc01f003205ca042d1f912950206171843880cf044c08d90cb08cd01962c784f6802b00541198e6300dd011e22380648077092474f40138c2e1a9419c400f808e2f1401d8b7f002631dc0078c290222043463c8c0d06f20e04639868718e21084332404780762dfc026801318ee0eec638800f1852042c088810f021a307c63c8c6f181a017406a8bf103ce373c63683a3076e02240fc8c7506320f4c3168ea08077019c009c00f1852004c01d804716fe12fc305847719ce085409840478076004c0078c29021e04340238c0d0262035432f830717e100ee01d80478026003c614810f021a09f402384bf0c1611342239241001616540608bf0808f003c614810d181a004c5bf80d5098a2fc46e78d57225a111c060403b807631cc0298013001e30a4098810b0222043c1748c1f18f231bc02e80470c1637e40e5929318d9011e01d8c73001e30a40868c0d022231e4210810b183e01740878c6f02620f2c0298013160a2dfc04580d517e2373c6ab83070746335463688f503f231f431785611aea3e4a01dc37f0026003c614803b17e2355c0e58b7f06ee31c4015808b009a044463c83cd0216043c60f8c6f00ba011c63681f91ab1011e0f081ff0ab900ee0078c2916fe03540234013802631c401d8c0d070e2dfc06a8bf10836019201dc00f021a30a2012c09d09d9004e5e2801316fe0ec4042800f185200946d9836c80731aa43234013978a004c01d8c5f071a00e463d4047821a3032009c38d18f6004c5e281a118be00e61d880390d4e0cec18b861e80730ec401780850c460774034401380162f140078c2918da06cc009810b183d004e1d88085001e30a400983df004b0f340888c7880270ec401780850d7e1af435386211bc601a407d81cb039e2fc463580c105a2102c271833e801f00945bf8047181a034c5f8837f070e00e41c58c7318e231dc18b83cb0016023c8018c1f0136004c5e280f90762195c6f180950102034425486291a5a31b4360800e8027011c60680d317e200945bf8039070e31c41c58c7706fe31cc18b800b2006307c04d805d071a0f2c027801301a2030c30540d1804a2dfc1c38c71071631dc1bf8c73062e023c1c68c7b0796068462f833b0d4e1afc1ef401398f60e8c03981cb01860684757801318be31ac19a8337026a0552061cc6d036600dc0f290c2802706847578c5f18d600d42758135002502561d89120808f044c0234067871631da023c02516fe011c08d837f18e6014c1c58c770796023c1c38c71183e2fc404b80f718f212a432b8bc500ce0464637406780ba131c6b38c6d23fa31aa023c11b004a2dfc005809d235a31e47bb809d004a2dfc00591ad015a031c21e80d108960e342238c7b0716020c06e8c77149218f425482350ce6395c49e40258242015406c91d117e202743068c79004a011c21a8e05022616fc60f8dd31c3e31c463a837908a60e4c63b404780aa04843068c7901b22fc48e8809d010e31cc0238c1f00ca102c20d8f7718e200ac18b800b017a2e4401f8bc501f2019c8908c7507460e82032c00b0181011e02a812102264742012c0550242183463c80d917e2474404e80870afe15e42be8489178a009404a825b04f208ac116822318de13b463880c318e61a1c0238113183d011e0128c79010e03e40338c7501c631bc0128c79009a011c0328c6b03fe03aa032c05b039215140e58c7d00ca081435740c3813a2c1421a8113183e03e40338c75064e387c0a181d118be15140df8c6a812b12245e280550242183406c8bf123a2027408991a51c0a))) (q (q (ReplayFast.packedGroup 6 0x3fc32686c71de211243ca449180ba017c73d86890c9e1ffc24884c50eee3ffc3f544c58ffe017402d87470fd638f422487ca897f1d142a8873a896b03ac02e805f0e6e39ec39c419d8ffe03ac3c887a50f5a3e440ce8768892317cc3f5448b859601740308e531a4a44f2244c0b506a901ce1db8072890b142c5d9445f8fee15443e142a78aa21eda148c5510f7d07fe429876481d703ac22687fe8203017402d872f1d0a1d5a075c10101d607fc14881250e910a46005810101d607fc3f2877900b60a4440187490a720c043c785590f410a4602e80611ca61b5c3728e8083ff002c153845f091207fc2258445052107fe36e868b1f22018422584450f2a1f1424281ff0f011226225876c88bf394412b80b30e650a9e15384450fa10d667328f90854f1dc402e82a70f323e44344864f062a1d02153c771090a1e149158740852301740308e2319561f12080c0eb0fda1f7422287d307e60174030800b08b624ec36e868b1f22273424281010f0e1684847847d0ba504063f7848500161e1c49d81010fa610fc5198257816a3942080c05d0916174a075c0eb0ffe095c005848505220a9c22281010e961ccc39f8d010e69040602e805b024a02cc080864d0d8e34f43b785390f050a9e02e805b12761e1c7c787428523095c15a85f505224554519429184ae002c24282b50bea455402d876d0f0214e439e425790021fac3cf82570f1a002c14887cb087e0582148c05d00b61ddc7c886891c7e1d1a12bc05d00be088416682a70d161cb46c484450fad03ae02e805b00161224075877904ae1e847c886890c9e1d2471e81070f9a02b470982910b0e11c466a87628523154c3fa855506b21f0212bc5f100160ad41d287d90e921de402e805b22aa3a143e640eb801603ac3bb414980161dda075c5a10016017403082570396124425a84bf098a03040a48485211e3774075846108be2f620a4c00b00be1df44b382910292331c5fa44c58b0617c4005843f08e23c440b0877c897f095c248805d081d12d6248849580b614e2248c5a10aa63c143a242578e8e017412b8471200a37743a8840fa0360c5212bc05d00b6103c08382570c99103e05b87ca84af1b1c67d8d17047a15a4207878104ae1d52244c00b00ba016c3f6893b0e8612243ad82571f1e1e1a244c00b12761d0c2d084890922017402d8a33016e38f4827864c8923002c49d805d00be11c46ee8fc3139912260a88f050fd111b63d587b3008e1eb221cce55022a097a1ddce291956038c1c8825e86830eec49d41978682065a21bc29b026231247d3804313e509ae0da826b037510d67db8be08847280c53d8fd3111d106e2ca8415958617321d0c41f10d6121c1d043f7a456350451943d38aa2264a075c0eb105202d440743d18572421c08b9026877b002c19643bb9b1a27321d0c47f10f90e7e93080c924d50e4e005808501620cf4447436d9b0e27321aec8a30086229a14dc00b05350d3e2968e868697159419fc0830b710cee4158d16866f02cc2e843358b224052050c4e1069500ee050803a865b02bc4a543279702223a190c5770659098e2ba8262863716142684319816e0fb4072897922e6256a18ac0b120f50c468b785691b1d0c1e37b872709ca39fa16dc0291b8e0b6a17fc0830b790b7e0418d9085a704a4721427f9412068c661427d89a61adc893822f19ad09e62d08f8884af0a448ea424985c20eb2121c2190b0106fe06282b6825f40bc8bd4067951a0b245014047889a287c005812f053606fc89f804708de0e2c22080670c7508d604280b5010628fa116c46f1d3506fe24a810b021e4a548d3412f825e06fa111c34f199506fe116913f08da06fc1c0908c837f111c11182df092a3b2c8de8577234e044c8218fa9227e42dc4048dfd0bde0c3c02185ad00160e2c1c481bf04a6197494791f8845b44fc24a846f237a002c2bb856d234e044c223838b05fe145a111c46f0bde0af42e6856d2469087e1a6908c84173ae408441ffa18a33e20f6c0b11105079e071825e83c7375c80f41dd9e060fe470980c322cd076e03b804283a30d147e841bf903a21b44208ecf10c106ce06c843682e744ac27a415585ae3cc209ac5cd0ae60aaa07dd1a521963daa07cc00b11d903ae05980b111c903460b282b6815f01f448e80af126a03ec38886c510ba3b5a062c4d30d6e057c0b88cd7073e0082057c0c500d202bc8bd4069818a161403e891d08e6134c1ce80eb01f201a48b28cd51ef63c4449592bb01a103e61ce8243018903ae06285dd0aae11cc07c894d043e03ac30940f980fa031448e9165125632e438886c519d60ccc7bd40eb88fa0d72068c33304a23d1a062c0c5125601f448e8cb90e221b1442e8d3c818b0314220893a818b03ac06889430aa2245402189491e1a1c6437487110dae1b142a9889b018a47044a640c580fa2474062833310ba1052068c94312923c3438c86e90e221b5c362807d0aa2245425385b501a225342fc85531136001c0628333077a0a5c2b78d14818b01f4253827f0189034648690fd0aa2245402185b100d2034440f40eb92860a0c02140d387da07b2057c165076901f603e83b5015e45e44a140af88c601f603e8447127501f603e8943008602bc49a80830b7a1c4438c86d70dd203ac069892a81d7207c8679163025223f403b890c81a7) (ReplayFast.packedGroup 6 0x155c8c4845e852303ac148814d01550a4633982b70dae08ec2b4829107a30174030845b0fbd0ade15b8359829a08ec10c8e4a85531dac71e873a80d30aa4005810100d203aa164c7cb00160174325805b0eee38f43a34243815603aa0b8c6d70d0a04bc02e805f0ee603fc2c284d302e2057c12484050ece39ec3bd82a50b56090a151c00b0ec904be07582a30f1a164c09785ba854703ac17f812f8f621c44342812f05450406342864b00ba016c7c88100857f1e248208772854f1e6c3b942578dae1a1402e806101fe0a9c7c88256854f1b5c34287951f2203fa151c0eb0b6a1fcc0ed879f1f220ef2097c00b0e2219cc1e08777025e1e3212bce230f3103fe02e806101fd08b6342805d00be08b43b292670ecd08b63428f910ce604bc3be4107838a181a080ce3d0e6d03fe3b68e230ee103f621e814481d703ac3d880fd01fe0404005874c820303fc3a380fd0ffe03ac02d823702021d6c0948131016214e43a7829300ba016c5de8c1b01862f82080c0ff01fa1ffc224844302021d5207fc00b0eee1d1c091810700ba016c05880ff0c9a193c67d869d04821fac0cec1d92151041e0a487470ffe017402d81230162154c07f864d19f63b843c686530fe503f63ff8061020e03f400585ed04ae08b421f819d0e821d0c399873f19561b6436e8cfb0d163e4439b82b907a2241c39a9041029a05720cec1070fc603ac12b87ff045a10fc02e805b033a1eb43d4847f07e60494789419d81fa095c3ff822d087e0174030805b054606743e942a380ba018471681290c92193c686869d21821162116c2570016041c075805d00c2016c11687710ed21ccc49d84c707da04a436a422d84ae1ffc07e85ed0b42002c08380eb00be08b409880c105461f1c51987a7025202c41808bdf038a1e52151d0190fba0c343d5422d820e08b43a042578ffe11243ff805d00c2095c326864919f634346be82a31c46116c1f984430f890a8e3ff80fd0016041c3a087710f8e3e4405b87991a2e0ae43c282932485095e005810700ba016c15182570e821dc471e87c6854703ac02e805b0e721da471e87a684af017402d82c900161ccc116c2570e7903f608380eb00ba018402d80fd0fce1d2c3d9822d08a21f3a116c7ff01fa1d2c07587b3020e1f9c02e806100b610fc3ed819d87e60a8a07ec22d020e1ffc02e806101fa06743ee82a714660afc3248d0d08ba10fc3e942bf845a067407e80eb0f5a017402d82c8854f1f7407587ad00ba018402d8450833b1ffc45b80fd020e03ac0ce87ab0fbe0a9c15f82b90ee223a43cc42a7820e1ffc78482a6833b1ffc2f980fd045a160c02e806100b606741ac840f0aa21f5400385cd08ea1f24228c3ed0545103e075849086b303ac248805d00c20fcc02d82a382461b520cec7ff01d6017403082a30f4a3c2415c8007033a1ea434486db08b90a8e02e805b05461b7432882c982460412151c05d00c2388c22e82a3000e1f5a151c7ff0be6160c2e68f0908ea1ed207ec2c90db60a8c07e42c98ffe041c3a0805d00c2388c22e873d087e1cfa07ec735045a1d0c0758739020e1ffc344872b096a3fcc15c81c50aae3c2407e42a3820e1d0416486db05450b2602e80611c46117439e843d0e7d0a8e3448249096908b608380eb00ba018411687390e961d04729848b0dba1cd434f868b096a08ac8688e32845b03ac08387ff00ba018402d822d0fce1ecc09486d507da0fcc3e7843f0fb508b6005805d00c208b471686491a1a394c08387e2845b041c075805d00c21da43d58e530dba194418a41078592041c25f81070ffe03ac00580470e661da4228893a820f0a8c3ff80eb00ba016c1ac840f045a17b40838791057245543d38e3d016e3ed2083c359020e1ffc11684519c5a04a4328864f0dda1a7417782c308a1041e116840f06b2017402d84610cee193c268810688c3134468b422d881e0d641648495045a1fba207c2c9081e2002116c2a305921e8c15c822d0ffd103e15187ff0b06011c2f68461139a1e1c15c840f1c8911863ff85ed0b420d64151858301d611842388e450f2238b43258b9a88c31ffc2f685a1054603ac2308791061a1e52230c7ff0bda160c15c8e45081e1e321acc2a305921ffc3a587370bda0ae48aa8358881f421c230902686b303ac39c82c90e96011c3a187ff0bda1684186873c85470b2420782a30e96002c3998f910d0a011c3a187ff0bda16845cd42a385921ffc151846d06b211243f743598016011c49d835909a3011c00580b1127511b6151805d00b611b4005804712764074519446d8592017402d87cf08da1a243278e3d097d11b61648f91097d0a8e164840f0ffe017402f8e2d0c9235f47c882a3058611b2263c00b0ed911b623684bf80161dea236ce2d0ca21bb4228c63f1f51103e22880eb00ba11b439c800b081e1da2164c0eb05921ec2248c5510f5d0b26248805d00be0b2471686491afa39ec25f87bf0aa21e7c0df87f2898b15443c444bf80ba017c24882c91c5a19246be8e7b05521e7a164c2c9055206fc25f42c989221cdc25a86850d320b2469344918ffe160c075805d00b6124439c87ad0be611bc72287250f221da47c886890c9e38f422487a689231ffc24882b9055206fc11687b90aa21fa2248c7ff00ba016c2488737139a17cc23784430e4a1e5c3b381230162)) (q (ReplayFast.packedGroup 6 0xf4c2c383fb028a16ec23c870f19a633fc05784bb049e45144168cf910d90fee00580a50b9e08b41e8843d07a7010c4c885b507a6269419e92750e6229ca1e9c0430b6a16542db87110ce61b148098ed712350f4615d800b03b601dc15a85b50be202bc5dc890708520c9451b43a58a7642aa1d0c11b17510bee0058145815605341d040a585f602942da85f10016051415e91c122aa16520a2c00b074a0bec056849d014a16d40a2859524be2ee217dc3a5093a11f417d80a5008e002c0a2804324b616ec38887190ce61ba41a090131a9a20721d2c5f12376002c05285771cb602ac0a68ecb00860e862fe901f06db0f4c4b942fb89423a62065c0cb076902968bd8c5d008e16d4227842b074a12741ff84d305f616a42c2800b09e61604052908085f716a42c2800b09e20bec964435b9712305c06b8c5286b30e8443584bd10e50d4e2cd900e86970bfc87d42ef86da24ea0b7c5ab05ca05ba176c12501ca1492159cff31f320f64165821b0d3e19e430882ed05de4104676808d05650a4604883cd05210c6e90d823306350d1e2cf80c923290cfe10d8d170d9e19c423e867b249a3df2153c565047624a2065cd870195016e1538658806f016c01b40e980b603a2198c05b0a350c1e02d85a285bf016c30242c980b636da15fc05b1bc10ade02d90788567016c79442a980b636e2153c05b0bfd0a8e02d86348523016c319428d80b6180213ec05b0e2909d602d863884d7016c6ac425793d2048c43d424d9afa343407285cb1c61090e34591b884730b34110859907d6121c1838d88845f3b548b0422d94de057e0af8a6d089a16847c48a630bda1684005893513de112c1868a2c842740dc516415f82be002c49a8213043328b481b88788427002c49a89c9043a10f45238591228621e20afc21302be49041098a670732010a109c2071a32057e0af828c840f23342a98a6682bf275c1cc917b02be0534005827d214a24d46bc898a83ff14fc2d5822b05c644ec0ff8113056507fe2c285430b02029c38641d38a7e134c84692bb1d0e3c820e1c553126506fe30183231eb5061e05a8f9e82e305c41ec83cd194905c665183cf194d05260a481d303ae2c520a4caf1039e2bca097cec30b0e050a07ec30f01f904062e085c9061e374207fcec3049a376207ec445053503d684e842881df016407740f3801603f2075cfb701061652062c0c50bea043c71740c58bea3a3a04ad01f017501a60dd826b16d501862cc8fa280bf03040988fa70869017648380c080b703ac02d871105fe1e3402d8711196e03aa02dc00b00b605340c3805d01d60dc4055405d8d0a04bc02e805f00c207fc3b3406180be025434280eb1f2232dc3be405f80b605340e180950d0a03ac19f859100be3e443ca843d0f2d017e3b6843d0edd016e04a80eb00be01840c3867300d2016c3b2877f056e131202dc67300b601a40628061030e02540758593208216e429680430ee6134c0df913709b503163b690410f0101860308069030e19cc075822f01e501a60c380950ce603ac1cc82df067e32c43bd4061812a03ac02fc05f0d0a19cc097805d0291016e0c3805b00d2031202dc05b00c2017436b8e230816061c339825701fe0e648208784818b031408080c5012a19cc07580f500bf017c19f40c580b6070c0c386730732031407a405b8386061c325805d00b6081c1098171018a08642a887731c7a1d1210cc05d00b60aa20b8c2130d0a05c415385510ed63e443c94171838605940c3410189c6070c2058187020205c4116421380d2061a103c06100ba1b5c711840b012a19cc07580ff0fce410416f87848387102c0c3824306e201a412b41878016070c0c387610eee05443f941878386061c2a987f28387025433980eb22f605340058cb30eed061e04a867301d61d34820823b06961d3a0a4c14910a63e4415141498ece41043be405f8d0a19cc02e805f0aca0a9411d876681eb03ac079c043057d02560a480950d0a3e443cf409585921b5c339805d00c203cc04a818703860534120823b015a15a470980f50aaa116c3db40f580ba018407a41c3812a090a0c3c09501e60b240e1917b030e154c2a8875283870ccc0a681c306a6061a0e1c0eb0ce608ec2b390410dde154c27780830e9d061e3ae85550f750256164834d059219cc04a814d048202b4872823b0ad211e4079841d1c260ff44898186812b0b2423c80f30ce602541ad8f4b1a72070c1ce81878dae01740308186838711e4339835b1a721b5c02e8061256e00fc709818787a2154c07ac45b0eb102561648479012a0fec1cd84df068e0cc41bc83be812b0b2423c80f301ea02540e38187069a300a0c3c09500de071c010809f0b0e04bc17480eb0b6a017402d8893176215142a3829b176e22548848f0b0ff609d470f84851759025610d8567030e01bc5d7809f004245ec04a820701d5061e10d856708f203ac733818703860ee46018095040f010c3c441c380c2017c630823917ed061e02d805f178608e4000409581d6020c00d820709c2061c0e181750ff6155c04a40f5859219cc11e80ad1cce03d465a80a101d6010c3f940f5859219cc11e80ad183103ce097871b0d3e19cc0e280f30b4a0d6410940f38ce60b2407582b705721c3c65d829122aa02ac0a6906b047608647318e3301e60b0c07a90af0bb2) (ReplayFast.packedGroup 6 0xb601680a10882161c51e804305fe161c004856f151229e42a880d314420a5c53540a1805a1614540402d805a16242c2858724c2478419291f8805b00b42b7858700124acc050854516a6029c588850b168a0de45a6854516a6080c2c2858f166a16e438780a91326006c28385850b0e16244a18a3720aa06a41f783f11552022c15f40a9969a096c05440cb8266380c28c40a9966a006c0d48f5d155235a401486151ac5029e0c98b348143161c004856f246100b62c380090a5e00b42b08b52805b15bc2c38009256602842c3852f166a154c01688c4814315442978b350ade161c00492b3014200b60f081df156e00b457e40a18ade163c2c380090b0616241968553117e0a5c7fa88cc805b00b429781a903262aa4588807f040604cc02b86151ad205dc12d804280372bf40cf8b348013002c00d80a10732029c1cb80a90142006c1cc8009206e0d7a054c0a70142006c1cc8f94814f16d4004800b09460cb2050c009080902566bc836c80370294004813f02ce002c00d85b50142025419e9037134902560508043132216e402187110ce6404c207871b0d3e1c3c33d8685012a2784131897a8143010c47d88eb103640044854095808640dc7f2840f244620b40b9884e80370024005801b0156053417f80a90e21006e0528009027e059c005801b146627841d182ff0e361a7c38886730c961c3c04180af147a28dc43189bb0b1e133468f81291b0e3f2475981f907660fa408280e301ca459c516401b801602bc42e8fe48013028c005858509a6006c17f87110d8a025400480a1014e13e419985d707a1029e005813f00360bfc388800901420254269816b0d8a19cc0a6815b02ca05644508403073a0a9c42e8168814319cc06580aa8013134c00d858501460b8c1158581001202ac0ff83208013028c2c284d3003608ac2c083e905c6025417f87110d8a028416282870012103426a83331e990286051858509a616041f4809500360bfc38886c5081a0ccc7a5819109e50256269816b003616140518095029a02ac27a84f90bae0d242c0819d05c6028401080a70cfa066c366419d803645e40ce409580360bfc38886730b6a002c125832c8037002c269801b0a5a09447d7814d2146025200dc00b003616f4388867309a645ec85180cba2f2032a0b9c03103f9006e0b9801b174905ce2da800b09a6028c2c2813f03a237b429f8e3502e613cc197814d06663f4484a89850b02101c1f4911b0b761c44362840d069e0f4a0e8c13f03a226140e284d30b0a028c29f84f31d0e1c3419982330b020fa414541d189a6028c29f858502e60744279413f814604fc204416b82d645ea09fc2270abe3ef47f48eef0a6a04fc18983571dfa059418d440f93722382204c51f080b002c02190e687f708c460a428b851616ea1dac00b012b02541da43d19eca16020cec00b014a059c17f871b0d3e1c443398a3313c202bc46289bb033a361a1afc8c50aa628da0f6c29b1669011e023815e81970534065416783da0d7c17f87110016059c05790e71f2a154c18588c486bf010c0f683458016439a0f6cd1903da059c20441ed801602ac0a681ed05fe1c44339824b90ba09020f6c16707f602aa0b3ca1f22f2002c2da816703da092c4d2906323f1092e021800b1322011c125891b103a3f1c499424b801616d42ca8f5283db45e420c40a386be07b412580a283fb342469581fd22a5028e1a280a283db0f4405185ab0b1610140f68043015605346bf9222880b0f445dc43fb829a02521e8c0a30b5645ec0a681650129028e2d085ab133a028c6a083d084cf33fc33d821b254203241338509084d0f462d085a914b5028e2d08a3f07a2051c05185a10aea0d3c00585ab1bae0f4e1968d7912f90f468bc80a3801616842d480a3008e0f4448f85ab12fe28bc51c85a7150e133451592a10ce23b8443243d18b56010c51b4263a47a2182051c0a304c616ac0218a37014616ac131835f0b1616ec388867322f60534820897c84c716ac05180430b520d4413183eb07a245ec8cd898687a316a41f58a5086a3002c057426384c6028c1a2c00b0b4216ac02188aa84c7028c2d5858b0b761c4481b8575105e19cc362840d1fba4102051c0a306a21684131928283db15d42bc81ec84c7098c2d08575001a0e147d742638b4215d47d9800c814716842d48a5b0b4216ac4ce85a10146297c2d08a3f0b9e08b42d08a830b420d7c1e8847f0436028c2d490650b4e2a1c2d5858b0a7e42348388333068a06243818d0304c6142427f8c7e87a3168453d40a38aea428c2d085a920ca0d7c2d38a870b5629ec4ce8a5b150629b410d84cd01450d7e2d083bc86a315d42bb8f410bbe396a0f6ce330bc238da0f4c5791c95074e0f6893a817f3e5c1a88000814b02fc8bc81e9017e02940e9917a849715d485141e9817e476c1af41699a7a40440f440bf817e470416a82ff0e2219cc1e8800b02d210f401e4169815e12ec42e8d8c815319cc0a285fd1b0e02a20a2c0ab029a19cc2fe8d8713a102fe02183d1014a051405f855f02d102fe0058145008617c412582bd093e292c06082fb1ee618944b79245017e41fc4978020849705141e88043014a092c0b4c00b0b9e08b42da84470b2a28dc76b86cb0d9219e438c901323f216f20a2c5f102d2010c052800b07a2173c11685f11322)))) (q (q (q (ReplayFast.packedGroup 6 0x1d60148e0f233e186c0a888b280e706142c18589004a2a94196809109fa05d42c2858700e6002487f80430a62264c54286eb0b7619ac387871b197619ec15990a103f20842039c01b0b0a17242c185890a662a0c37a86ab1536063454980cf21e20ddc0f98aa123d646cc55140358ade161c00480830a290096012852d01aa006c2c2856f0ada15cc2e485c10b06161c2c4857106f20e0401a815b01fa045c03984fd00ea07cc0f591c90a8a10440a0810507ca110426180a1061e02ac6e78257014d028600d85c901aa00940f98119014104d62758ae0819f2a4c2758a9e814314b42c285830b0e16246e780eb019e028203ac37902b603f408b807309fa03541c08035004a14b42e3856f0ada15cc2b881351e564724208814100ea0f141f3815b026a331c07e811700e6009429680d5003617042618155037606146e8407586f204141f28074820b14b42c18571020a020c8858a48820b006c2e485c10b0604140dd8f6905360464086830e8283006c5538b431646385c5a4413582b603f408b80730aae03540bb8df3026a123c0a44135804a171c2e485c10282020c46e8cbf02e60b0c09a41738b0a160c65f804306ba0b3445641418b0605d42b985c90b12237c44e8185114e086c2ea82c3055605020a4c01b02922ac455681cd155d01ce012852d01aa006c2b7856d0b9217042c185870ac206ec00485e904de32b40c481eb0a9e005c46d807302922ac40b98aac822f0354012837902b614b42b6856f0a42006c2c1858501fa17042f2832b0b0e16242a58cad20e608d40608ad081fb0de40ad80250a5a035400d84b301fa06ec296856d0ade148408b826f1469045e2b785730b9205e408b854a82f3006c2b785c903e646042a440fd8966160c2c380fd089d05de2c185870b0a00246cb415b804a14b406a815a81fb04742e08111238e158400d85c90b82009429680d503760a0c07e402581aa006c012837907020e2401a8b3f15522c945a28e0f0c2a1aac0bb841f06d637c427e83d507ae2d446f48b5282ef0e2455480d5070200d400d8b251c1e185435580250b06161c0bb84b3089d05de1bc8389168a0e0459f831716a20f541b3842102322b72012c02507122aa20accaa90113066c54d4025804a13f400d856f0ada05dc1bc83810712149c5a28b3f164a0c5c04485190c2a186c355866d06d20f545a8811102b22bb20bbc0d507122bf2012c5c10ada00942f480d50ac20e2400d8aa9164a2bf459d8b5116a6022401481f907b20b220b9ca8f1b562aba0b5ca9f15422a4c3908a9482d3006c58e8b1f15e61c84581415b803606d2012c0d50036009401a838915522c9457e8b3b011207e40ad84b907ce0e8c02b86170c3218847af8ab723022d2c1bc82dd1689056e00d8389164a2aa406a8afd0112009401a8aed00ae186c33681b502b3006c5928b3b0ae6172470a820d1632072c08bccc7022e0ab201ac0a9153e00d454940258706044401241339612489a06cd01f0109035606a852d026615bc2b68379217e04cc06a837902b6160c2c38589031a0364041815881b304cc2c180d5031a16241bc815b029a161c06c415b8a5a16142c1815b0725036606c8159950e030409fcac90a0a2afa06cc5890b0a160c04283930b0e002449b901081ab171c2e485c1027e05640b385db01aa2b7408680d915d9059e2c385890181056e2b7856d217d05660d38132827f04cc0d38aa8826704cc1c08b2a826704cc00d8b1b15362cdc09f8b351c2218543558e9706f22cb209fca9b02660644007837b00362c6c0448b370c562cb2099c01b02660e240dc41338b0a15bc2c4813d02663e5c0f2854f2302130c09f4133827a06441bc801b0266151458d8a9b15662c5c0e781f510a904ce099818909fa006c58d8a9b165a2cbc0158e1682670ccc2e383c50b0a160c0c28b3515662cbc1d58cd8815300ac0148af6803702a400d81ab02b1006e054801b035606b454d401b80aa161c2c480c10152006c2c1815b0266113a0adc1ab0c7504ce2e385c10266046c2644133871202a600d85c70b0a17042c185870b1204cc0548193033e06a40ad80c101d62af455f8abb152200a404380d700ae028430a8119089e35a4562820102f2046c56483790991056e2e385c90b82161c2c48aed1552036406085da815304cc054813f95362b942e385c90b82161c2c480d9027d02a659a856f0ada0654007837f165a14142938583150e020c0544133826605662b68573021e043414080a8827f030420a41338326160c181829b0ada15cc086810f050d00962e385c90b8216245548aed01b2035c2ed802515b904162c2858301a7292402181b681971ad4151402d8402032a00dc02d0036064c054401b803615bc1d240cf9522035c55d40a98b8e16142e485c10b06161c2c480c10835029e0758aba814316142c185870b122b740758ab8805b40c400dc01b035a06ac0d1841f15ea2a6c0148389070a0df45968b31188a2caa00dc5850b0600b420080a10ac215bc053801b166a06a45548193162211042c18b530a92080c0f6825b0152032c8c0807f156d029e050802d014e37442c18a870ade158459b85030a2a003a053c583088200b42c3858900be064c2c1802d014216242b68573019e0a1c1708326814311042c18587005a15b42e08589147e0cb453d830d1405) (ReplayFast.packedGroup 6 0x280c4f082ff016a3f5202ec5850b9217042c3858915c2069c576808323f62aec7fd80ff0396017442a922515cd01ee2c18589065a07dc0268587060e0bac03d800909f6418c520407b8b06048c44740758b062bac57d80d7034e2b6c5a6827101062ce41758a0280e7006c8fb8b0d15c601d403980570c3619b43808b071ba209c406b8ad280eb2b8c00d85c90b820c3c03980570c3a1b04383811d161d007e00d8025009247dc01480050b0a160c03a801f05d20a3c17b842900f62c1c0fc82110cd6186402b8073804e01ca03dc1f7042219ac30c8057004e059c562825d021a2ae2039c5870b1201ca00fc1210036009402491f70052001400f81b50a5a14ec044809b00ae491c8cf861d161a01ec0fd81f50d820f7c5898b010a8a0e9c585409b870a02a2044c09b0112160c2c4832d0b0a161c004834b0aa61c4438d8a3713f62a14339869f1df60b6c85e409b83b22bba00fc075034e001400f8b110b0e16246e8808323f601ce0608abe803f01d400d8025009247dc01481f7003e083c33586191b0201cc0bd401f805201d40908583009200942c2801f182207dc2c285870012020c053842d0a0627ec5428db11325007e2c2858903961a4400f8583065a069c2e3856d0b9217042c385710aa628dc09780b50bb502262c18585182101d60248029000a003c2c18589065a171c2c285c90b82161c0b38415004e491c2a98f16809301240b38a9080e7096c6e840498052001454a81f700a20094552809100920f34154855504d501262c385830b120cb48fd800900ea2a6c02480050b0a01cc309839315520df40d3816a80eb02d452040738b0e47ec00480050b0a15bc2b6853b0a462aa42ab861300d710b45424049805201cc0248075151e02240028a9503ee009455280910b0a161c10786690c4201ac0ab809b07460ea46e691271545026e2e4801b00ea00945528029012201cc54780490112001454a81f7041e19a4310866f0d8201ac0f7917f0e160f245558545154501ae2c18589065a16142c38dcb118a236c1d1903700d502262c281cb039e0b4454b407580e647bc03a8025154a47ac55183c900e600a40028a9503ee02442c2858722fe083c1d1866b244a35d418f8aa10a0a46ca03ad1eb00e601242c2858903960a52039c005003643a2014c16700362b042c3858910b9001600280250b0a160c2c4802900e62d340428035014201d40a88a8280eb006c01280050b0a160c0148073169a01d40c685c90b0e162404d81eb195a08d40608aca80eb00940148b3080e7066c5984029803600142b985c90b1201d4044819b0052072c0398cad198e41cc13982ad017e2c9457e81d7156e030c0858252817f16142c185870b1200d411a85850b06161c2c48a8321e2030455e40738396066c2c2858300e600d46cb407380362c9457e81cd163100a6044819b00ea006c03980050b0a160c2c38589017e32b48398029006a08d4067922f1579033e2c2858309d22a0a014c01b004a47dc0268b2515fa2cec01481f9056e2d4c2a28b4b07920b2205fc0890336006c00285c900ea07ac04d8b25163201cc6d58afc8137160c01a88da811301d400d802500e647dc0dd852d00362c6c57a808903b2161c00485190c3a1b04014801b163616148cf807b03f607e41ef868124b1022657a801b1636146430e86c1005216142c18589065a2a0c0a8919f00f615441ef407580e60014012801b031a01d458d818d03222cd401a813d003647dc05f81cb019e4704044809b03ca2ca455981f905e1033e0e585890b0a160c042814d0ade0cac95981c5037a07944ec8ab31fde4a6c83e40bf8b06161454185c70b0e16248cb8f9716560f1c123409b837a16242c18585010a0534161809b05c637944ec409b837a160c501858515061624042814d06563fbc4ec81c51d4d02260c68191166a160c01a8a87213216242c28085027a05342b78b1703ea0224161827b15ae4acc2c185851506133412d85c70b92173c84289d91b0e359433880e3013634341a98a5b04ea3dfc1e483cd1c0e08b2044cb170ada15cc2e48583055644ec59489d9053a044c56f4075800a3dc2039c073031a2a6a039c00501122aa401a85830b0a006c54c8025154a2a0c3fe8589010a02442e48a93019e43c40a881f303d647ac6568aa320e60f2454e81f904d5001600281590a76006c01280bf00e6001427e85c9169a03f45a9851d168a0e3c59a818d00e902fe0398005017e0354288851d16a603f607e8afd031a2cd207ec02903f607648cf40d5804a02fc0c18073000a13f42c285890a762d1482f838f232e2bf40148e0f0c2a1aac8d98b4b0a8a36ac58c40bf800a056203ac1f315fa47ac0148e0f169637146de4073800a006c29d8b24800b01cc00d8005031a2c6a039c01b000a2a640128b2109fa2bcc774861b0df20352002c07309fa009403a81fb017e063406a801b23ee13f437a86950d56187402b8519000a028457f86fd0a3a2be205fc07503f613f40398025030a2cc407e8b370dea1a5428e86ab0c3a2cb46b180050df901d627e8073004a160c0c181850b120cb400d91f70a5a161403a80a1014e06ec07e86eb0d2a19ac30e820f1ac641f40e58027017d03f627e8531008614ca053c01b23ee160c05380d58a6610b429840a78dd619ac10882e90535028657d818d1661)) (q (ReplayFast.packedGroup 6 0x2dc4621803780720ce201ac03f01863882014c4730035009e69a89e2803f02d40df401b8036111c0138219003d009e00d844d14d9006e013800b126a272400d89ef10f223a4116402794c6002c49a822d004e21e4014801b006a14f44f7821b02520b2c1918674806b009c43c801b006a3f644f64035806a009c10d887902520b2c33a855313ae05341b888cc806b006c4f74027804e262a014c00b10f2009c4c58a6d251e02ba013c02714da057c222800b126a21e4058801b026227bc53181290d6212945f6844b0181009e0af8027040e000c00d85b50bf2009c43c800b1c8a275c05784790425009e005893514de006c43c821314c60bfc38c86e913de134c0948f0b1ce2291a00dc01b0052298a012c003247d006e01a84a7003629b405286b1004a006c5368083014a29bc66084fb040a00dc01381cb05fe1c6437487110d0a16340058935139221e43f0821d1fd644148338cf1235603dc0478661054900de03b8024804f009403b8027001600dc4668035004a006c53682ff0e321ba43888685014a29bc0418553138e21dc522821d1fd6441473880f703aa0a9201bc1c3113100d601b843d006900de00d835114d900d600d821914d900a616a8024804f0f04012c01b004a29b40218a66804b006c536801f03c6262a00fc00b1269006e225844d088a08b42e784a50016206406082990d622fea008c0ab029a0bfc3878cbb0e221b5c339824904aa0a7c095836f0ad20fcc44b40058016096c0028043109e4a3c4854009838e08c481083fa800b0044004843d04b60014008801f004a16d4004801b069a009c7a980ad088e0e3414d80fb2361009e0088009001601f200dc25b000a004401285b500360022012c00b09fa16d4042928f0679007e055814d0016001400f8d790bf9007e0a684fd0b6a0362002c25b008600145428005003e002421e92330722096c004800b0086111c012881d10fe21b465c901f0e22053436b80ab19560e7411640258016164c012915d124d00960058025251e24ea012c12902d9007e12d80430016250494788868037111c21b401184b6010c54280058016096c02185b511123f641964003804a00140018011034a006a008c01100060dfc82f85c70b0a17242e085830b0e2cd41c98f790829006e001837f070e004400f801b16a5007e008800306fe417c1c385850b06161c1c981991ef204cc55e8631158d006e0018b45167e2bf40cc87211621001600280110006007c012905f07160e1c01384a7088212dc01b8049003600a401a8ae68037006c2c2858315aa2c7c1cf8501150d00a6024800300522b5c56c8adb033209dc56940298b0616141c9839f00522a1c2808b3c806f004400d8b5315ba2c945a68b45009e07ec5f7809107961b041514027804a007c001800507160e1c2c18587089e107c088801120be16142c185870b12009c1c98049006e030456340498022000c00d8b27169e2cdc5a38091079606644d58b12806f000c00d8037163606640d28168806f160c2c28393005200d60018aeb15d22b941e583170a02069409a89d2805307ec2c38589011a03a40608ac8804f004400d8b5315ba2c945a68b45167e07ec1e7804f0122032c8e2401f86fe000a002c005003e004400d8003070e0dfc59e8b1f168e2b645a0817103f6013c04882a9076200dc55a401f86c63da42c18587089e000c1c380250b82171c264801f06c6004482f8f690ada17042f280030b0606640998a8714ae29642dd87190c8200d456e842116a1007e008801b166e2cc459a8b2b163607ec04880e88023007c00891fa803f00940b38003003e066400885c70ade15b42e485c10b06176c1c5837f070e484c09f8a868023009c09080490022161c004800300aa16142c48083085a28ec4a38997016a03843218d828023000c00f8027035e00a45a88011021e2cea024c01f004e155c3098cbf0092004600181a5003606bc0cc8b2515fa2c441c581f900a22d341488d610022043456e4049803e34d438c8641004e00d600183870006048402a85850ade15b42c1838b06fe484c1c980e080530444013c5870012155c2c4802708fa00a401a8cc1124100d6013801f0036020c08e81008053009c23e85570006161c2c4838d0c2603042e085870012171c2c285c900d6176a013c0030716059c01380030036171c2e485c10b06161c2c4837f071a113c7b480c700522b0455d8acd15962b242ed84a904ee020c49d8ec5131d00a62c285830b0e16240758fa5122e28ca013c0030b8e17041c584c8803f000c00d85830b0e2c6c00f838b06fe0e1c5988b2d16560244227841f238a35d435f83af229500961c68002803f000c00f838d1669007e00d8b1b000a2cc404884a7000616142c1837f070e2cb459583cb04ee0f8400786bf031e35d457a817d09d613f401a8a82800b0e2c001c01b004a01240148005003e000c0d881b9029a14ec007801b18162cc402681f715ca0c1c599802705d6047459440278b12160c1968587140627844ff80b50b1e4042001c01f0b061624196801b004a01248fb8029000a16142e485c10b0e01cc0fb805d05d20a3c187821108520b0c335821b0c32360428c80570006009c8f88ff90b3a19c433d826501ae030455d405d805200940028049003e01cc0fb85830b120cb42c38dd104b60b6c03a805d00f6) (ReplayFast.packedGroup 6 0x20c5cb812300960bca02cc043000a25a202bc2d721c101561f9905904d21c9c07186d70826097a029c1230162082a028c0b3208e3bc2027c0b712b501361618b9680970bac256404988ee00ca022c94d133e29746a08a408007000c669403f8006491201ec00305e900e60018eb4806f000c6ae403580063912019c0031e0d00b60018f108057000c662402780061732000c44b0001005e2cf922c8003087c0058001005a010c00b843d005602940138005251623aa015c001087a111c016804324b60964005801b069a11e406985bb0e2219cc36b802a805f099c338402d887a111c00b8259003627644478a7b05da296a013c043000a496c4ac8f4f11d5005e2238259087a005c2528001004e2924016829b1f4e04c4623402d8016000c21e821f004e096400b8a4908f20ad42198f11069a006c016830505f200bc7b580351412365a017c3e90afe0ab407184570dae1b94009402d80020d3421e80fb04b2292425280f51825009e00b800100860d3412c843d211a262400d8479036e009c38886730dae002c015c62719e60f6c1df839108aa32a42b48927228621b2011ccb91a160eea00bc2590036000421e8447002e02940218023248210e4002865d0722263419a8982804700042238017014a0d3421e80fb053604c4011860b1aae18ea011c001008602941a6804b071237ec21b80050cb9005e011800b069a000421e908d002d008e223800b00020d3423c8023083a15dc2bf847b05363e9c0988b8d17c1008e753837119c2392a00bc945132a29d4529922b1115004e2f38a7a8003000417f87190dd21c443398083069a002c21e801307b60f940ee8161002e006c1b082490046002c1a6847906820bbc056814d180603bc0368bda804733d442684ae802f002c21e81610002004c1f283db18ba0bfc38c86e9049e3934130401380260d3423c804b077e0e6c016802b19ee006c1c8806300020bfc38886730c96020c005843d088e058400b83610492300c0568341066a295c426858f021220ec7a78816802f004c037804a802710f41a68479077e0e6c025802d00560dd462e80010896002c20583a3002e008c02c803f088e01b41c7841d007a0dcc0988217005e066c5b88c35188631040098e0e805f15ec10b857706e611e41df839119ee00bc2a5803305ca072411285c5010100ce00183e905fe1c4436b80830bf2173416082e10d9a031c5cc801b015e11540588358805f0bfc38c864120b604c41f4801b0dd21c4436b80830ac20b940b786cd0b8a031c089908701be30ec02b861504c212ec12784551bbe0b1c19884ae805b15fc88e803f1ed500ae001800b087a11e41a6853b02c216bc0c283bf02fe13641cd804b0b020ff4015814b00b201b4538402b909635da000c00b069a111c0ee802d089610f412d802f000200cc543800b02c23e9c098802b1492317420b8d9707322994172803704e6047a01bc0030b56002c21985e90bd61714066811f1ffa050c136803f0b02150c0f8402d800600bc00080490896002c21e834d02c21294019843306ea3e9c54380ad18ba105c6088d97073200b40cd8193031a0e3c03483db006e4adc03184230c9a194467d86ed095e0d0201bd181030100b621e800b08f20d340b0813104b6102c1d180390046011401f804b078a0e2408e803716ee30b46128c4b10b600b201bc04d16de30ac01b8bba809b141409b8bbf0a8a30ca01cc0390949012621e84a5001601640cc8039819a02f2015c00b00560dfc1c6819918a6316c2828c2e80570d346288479087a102c1d18b7b005600e4061803f183a336c024835b18120c5c19c86a30d5218dc350861d1e3a358c1b28c59072a0edc62b403998a200ac1d183c51782387c83e801318a500ce001800b000210bc219843d02c2112c12d84fd09b216bc28f8185112a23e422384a51492011401f8fa702622dec6178c27178201fc14240018036002c21e8479069a05842258447083a04c47d383e900020df41bc80491e6a0efc2528a4907222fb437181d28003112c017803308f20d3420e857b001610f40b084471f4e04c400d804d00022ddc5f381b303a600e408d8654809b14ec829403388f20d3420e857f071606940cc80ef0096040c305400188962a1c23c834d083a15dc1f4800b087a05842238fa7005e04c400d8c5d081600040e98039171e11fc2cd90cf07221b9c1df86d107120e4c5be842480030e8c5f28033062e0e8c5ab802b06721a8c35486a10c3a41f402b8d63000201e40cb8395076e2fa2019c01b04b6031c13882730226046c0198bed17ba2f4c5f184531492293c5f485eb0cb615145ef4033862e014c0e9803306721a8c350803908fe166c1b290dd189a30bc1ca80970402016c28481391c1100e649680b110e100be00d800b087a11e41a681610896102c1d1802f088e10747d381310aee0f8c6208be1056206140e9803301de012431d8c4302360ce462386a3090211fc3558df0805f000c00d844b001610f423c834d02c210cc20583a3015a111c20b8fa7026231040178063018600fc88e80bd0652024c04e8049188600e402a838b077e038400a83910c7a192c33986d7021241dc1a04049869a11e421e8379254500e65b8802b1802096c19c86a30c6e376c79c84a5023a16ac140402f869a310420583a300962ef41c58379005e))) (q (q (ReplayFast.packedGroup 6 0x2ec052904b1a2602e450b80b2807b00f4052405d81ea11dc2fb8027056a01d433b86c908760174713800e80bb034c078403d80ca19ec04f904b1a2602e401e80d300f100060188039237a0004051403d87e6099a01cc0390007000c017c44d0121000e005844d065a00bc07a85f700ba000c6c68d17007a00948f98094807b012403e400380160cb415e80f50bee19c433b8d7d0c9e000c02480c7016e00f4068807c80bb0b54226800b065a03d402e86711a2e016202ec44d005e002c19680f50bee01bc02e80c7000501be120921f00e901766be82bd0cee193c01e807b01a202f201ec4dd1f423522018c44d00160cb42268031005a00f4147847d01ea17dc02c805d0126345c3388d0d093e000c04b80c707da381c4bc84570722079c03e405d889a00bc018803d051e016410d82bd08fa03d42fb849f0006031c258830f0586345c338867700de19ec36484991a260174053406f8ce219dc65d86c900ba34a403f405d87da03b405f4031889a0034016c44d007a0a3c02c805d089a11f4005806f093200b4018809d0b3e032486e80e50936023a016c4770bee00b407a80f30112023405040f3804602361f986ce811303d44bc8447015101be005844d007a0a3c23e80f500de0224196405d807a0a3c065804708fa002c22680f500de0164046805d011e027411082cd01e5023602c808980ea19c40408e6100f500f6017844d0bee00f423b811d1c5e0c2409084b900de0f0c1de80d301ea02448a4807a80eb027c11e403d889a00342fb8e8f0962000a017c44d042a0034220844d005e085405985370c1d00be017821500731134006402f889a00e402380bb001603d423b806f007a37f403a80310046013450f859b07e63634017801c80eb00e423b803d1bfa1134052803908ee00f4037800b089a011c07a85f700ea023c50f80e5011a088407b86c31a7a000404440f7811e0fcc6868d7d1a3a116c152847d072206f43474075808e0fcc05d859b00de03d407b8a1f00ea00bc68b40f7808e0fcc05d80f51b1a087433886790ad609340024039842a113407b80fb001a14b423b8215007241c40e4860681f703dc62e80f7001603d426980c1098214fc5fe40f7889a085405940f58016111c42e40f381923412078c0c300d503be24382cb062103ae00080b681d33b7c1b640df81c6006a03cc07900d50366061805b0037119c00d40d788d2006a06ac46b0035034e1ce801a819f03c400d40cd892e006a065c4930035031e237801a81870ffc00d40bfa2f2001205cc07f010a0b34039409f843a086c03a405b893a006a010c0b9065a00d46c6807a802b40d40ae40098572002403683b90042016c04f8014817b1544002c0051505004e002801280bf001402f4067800a019a05dc005150d02e600290f0801b001400640b7800a4a0a059c0051b2d02be0028fa6815b00147db40ab800a2a2a054c00521d5029e0028a2a814b001452d40a1800a270a04ec0051259026e00289ae813300145014097800a283204ac00512ed024e002885881230014447408f800a23fa046c00511dd0226002891e810b00144bf4083800a29ea040c005151901fe0028a4280fb00144db407b800a276203ac00512bd01ce00289bc80bb00144a74059800a2672026c005108900c6002882080470014438401d800a20c2008c00510c9003e51f800580ea01ec5dc800b001e01ec05581650022001417f81450e21001602e807b0156059400280728023007403e81c505720174018807b0156059421e8005001e170c2388011210a14ac02c925b131a20b432e82c305a5004601184df00ba01ec0558165001e01f4018843d000a002c00889928047006c02e807b01560594007807d038a0ae4018843d000a058c0a6800b213e0b0c32e85fd23da02540118fcd0732295200ec07d038a0ae402e803100f616d40558165000a058c0ab800b001e009c80585f9003a421484f8059105a1974026407d888e00c203cc3f9003501d662e803080bb00c403c807500b901ee000803080f30f0403c8075006245ec0a68001076901e603a805d006101d601880750002003c8bc82fa80eb00c421e800b02c100c60189179001e0d12039c00f06d900c6018807900ea01cc17f87110d8a19cc018835100f6053411d8569081a0ccc846407ba2f600c203ac075006101e68bd814d203e0d4203acd19017501ce0188d19028d00c61af8031016a0d42037c4770071012e23e8043a29e006a007c55100de003c02584e313be03cc021400f801e0d4402580430156054c17f400f801e012c4da400f885a012c0078043075a0b0c5cb885680df01bc025800b20c6118a037c04b0171016e23c8c02809700041a8823710ba0d4402182ff0e2214a43398d8d0746003c01888631376012c8f989e080633f941a8400f8aa6016c05288dd0b1a1d7c2da800b065a010c14782ff0e2e1bcc38886850ce61c3c04182d503b623444578b631b0e00c42a8814f117e003c0ba8cc7030a08a446c84cb0afa15d4218850f1d66155c2ad8099063a1534146839d0cc6006c0e084831f9a320416183a0801f00c412d800f026e38c46f380e3012e0b0c16f8a01099e459c75983f5003501ae232801a80d33ddc00d405d80022ee202dc00b09c6010c17f87110ce615441cb8f9504c202c4120804b85fe1c6c34f87110c96) (ReplayFast.packedGroup 6 0xf6c25580308037006c01c805c802300540018011004a00cc1aa8a33004228a2019c015000600445204025802a345c338867b019239b46e488668023345c33b86c91e5a001c0018023007e122452e4003802a015402c8023003a001c022803b0022000c68b8673173600945194003802a086c028804f1e5a0fac0014011803a00cc011801d0022263a01dc015008a001c011801d001624ec02f803b11ce2394096805b1a79017e005802312760114003805e80970494025405b8d961b1434f86e51a6211f471d805a80bf005448e892b208a0102022c01500162172001c0030d85004600a801d0016016402a88ed061a25f2000c25b0b9e04b40088000806b38dc0e285128027064c009402d833e004a012c03f131d007600e80128013004c2a984e30016007445288ed01d200944c780330b9e20bc058882312ba0024016833712f900a60748025131e00cc2e7882f0162208c4ae8009006a25f419b8028804b00cc02b802512ba23a4417403f9a822932006c001008a00340198987068625f2006c03f0aa2003201fc04d01de2842009c02300160054009402d81a610e2007c02d120a00fa000c001001d0036000800c80070d1c001405d8002098202dcfa9000501662f6800280af17cc00140558b42000a028c00113cd013e00089e0809b00044ef404b8002204a024c00105cd011e00089fa80830004486403f8002244201dc00111c500de0008968806700044b64031800227d2017c001140900b60008909220500ae00081308047113400140218886000a00ec2930005004e000885d002500460088f368003000c14c8000803737ec5dc4001800611140118001003a005400d8a33145225f491588628037000c22280230002006c0158021131e267c74189868043000c01580c5002a0074222800104360fdc91088c70666154c010402b8006007405a8445004620bc7ef886e8043008c00e80211112264c1178a50804f150400140239b5e000a010c0031e0a14f4816401d8006001c0058015089a24ec495891d103e04940288daf11d9006e13c8002802b112c0014013801604c416c80c117c1003e495890d129a03bc476400d946e29444fd894306862a12003c4450007000c62e80ea800b0fac2cb8608800700bc00980031a32001400780b3000e0164006807b003a0292006c0770029001e052808107d6001c01480d3001a00cc00d807b04420084706854d017606f4121856a8043155c03080e3019a035a006c0d3005202040528083047201ec35b8e550af60474035400784b602040038083047201ec00a80550aae015a003c08108ee00cc00d80ab00f6281c048400380160cb4006800b065a34640598007004201640118477000600ac00d809900f602440568563004d008e040800b065a34640598021010600b400a821500462822016cd190166008402c800b065a00b410a807b059a001c04880ad024a08fa016c099012202b483040219a32008403b800f016601ec024808300160cb4048914d0cee193c18083150052030c02e40218016026468c80b3001e0014196809106161a645ad8091000e0b0c1d6807b00ce00fc01080af12a1009e0618091001e003403385f9009e032c06f402380c600c200ec00f00160cb40569174803700542f780248027002c006832c802311f42418042801b004c00080130bde00bc00880250019004600580ad0026011c00e80a3002200bc005801b01420bf401f401b805e11dc02385ef00160c6401182fd006d004603989e112c60042009c01b0026009c00780a30166020c15d830d0131006e0098027001617c402f829b073202ca009c00f016a0074051802f00f6363400d86770be21ba405280af002602448a0804a803702d40178d8d0ce235f405282a10052016c00d80d8804f00bc920800c8043016c021401d883e113c2f7802f08ee00741f284c9005a002c06080ad0bde00bc23b801d07ca132423e8021001e00bc0238d2d0722495c05940218bde00bc23b83e5099211f420f8047015200d4048897900e6026c091802717d50076090802f08ee17bc00580ad096e00ec7678f2d0d96190c328867901b6032400e81090482018c0208021000900760269027003901061f282228077107c02380a90bde028c008914900e6409c19f8084804f129c1d18ecf1e5a34b436186cb07220f2468686430ca219e492b8d1d01b60384002808b207e0f7435e86450c42039c37d81088037139c2f44019818e033400d4015802a071415c80191ede40e40208208803300540138d9b06e202da00ac015001207146618a09021e230408c81a1033e00ec31d4015838a0ae487089f1055e00540e289f1046208cc72a82b9055e033c00c806d0511006603880191b3100260e282b91c9615f42a78065055e00240e2857d0a9600566618a0903161584093857d038a153c00a80ce80cb0714725857d0a96153c08a811d0ac201a40048cc31412062c093801584fe09147c24009802a0e6c0044027877a08dc1248081065a0ae40e29241020e477401380990aae05345d1805880bb038c06980d4807b00a406983be801b02cc68c800c8073010c069847d0bf500c602c80830a720242017c0b722f20032013cf4b1c3607c2000c00b089a0cb401c82d508ee17dc01382b5005e000c226803101ea01d404f86710cf60164000805d007a)) (q (ReplayFast.packedGroup 3 0x8c00180051276226c4a680410aaa245400e800101f1001600a8017009e0044002801d0012007c01b4017800a006c00b801d131d005e02b8017000e0044002801d130e00848bc8028804322944178ef11a22014a00bc005002d006e0028017000e00440028343003a261a00bc015003a25f2008c005000600744cf40058022000c01780150022013c002867121b1001600a85990022013c10d867b19fe006c0108051000a0324689801707d6468c21282cf0276109c31e848d0a12036c06e808704f9006e00a8cbb0b320044027821b030e0cec825905d0dca0144199801b1f6200940268551008d0096021803d08fa) (ReplayFast.packedGroup 2 0x9c005801510ba00140058003003a0004024800f0046005449d80c100562f8c096804a80030054000800322f2002c00e80050012004c0168e4b06e200d40f4857f0afa1adc6f58245019e006449d80070019002600081c50572049c81c40018016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27877 : (runProg 6 (evenMask 217) (s27877,get4 s27877 0) p27877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h78 h79 h84 h100 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27877 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4727 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1146 7),Z5646,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R Z7192 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3321⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1390,(R (R Z5854 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2403,(R Z7649 u28 28),Z2403,Z2403⟩,Z3579⟩,⟨⟨(R Z674 u46 46),Z5339,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1646,Z6402,Z1646,Z1646⟩,Z2619,Z3830⟩,⟨⟨(R u84 Z945 84),Z5472,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6839 u28 28),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R (R u121 Z2964 121) u125 125),Z4331⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4950 u78 78),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1248 57),(R (R Z5744 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z7360 u28 28),Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u65 Z421 65),Z5209,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6002,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u79 Z2443 79),Z7794,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3620⟩,⟨⟨Z758,Z5381,Z758,Z758⟩,⟨(R u65 Z1692 65),Z6514,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2660,Z3875⟩,⟨⟨(R u84 Z1008 84),Z5508,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6895,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z3045 121),Z4415⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4973 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5787 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7445 u28 28),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3437⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z5266,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R Z1547 u78 78),Z6126,(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u108 Z2497 108),Z3696⟩,⟨⟨(R u65 Z845 65),Z5403,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1739 100),Z6634,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u100 (R u84 Z2712 84) 100),(R Z4091 u78 78)⟩,⟨⟨(R Z1046 u53 53),(R (R Z5556 u56 56) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1973 u118 118),Z6943,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 Z3200 126),Z4547⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5015 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1362 u28 28),Z5817,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2325,Z7506,Z2325,Z2325⟩,Z3519⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z5313,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u79 Z1591 79),Z6294,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u121 (R u117 Z2551 117) 121),Z3756⟩,⟨⟨(R u84 Z901 84),Z5432,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1763,Z6746,Z1763,Z1763⟩,(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z1105,(R (R Z5614 u56 56) u120 120),Z1105,Z1105⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z7072 u28 28),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,Z3255,(R (R Z4637 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4927 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1184,Z5710,Z1184,Z1184⟩,⟨Z2131,Z7199,Z2131,Z2131⟩,Z3327⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1421,(R (R Z5867 u56 56) u120 120),Z1421,Z1421⟩,⟨Z2412,(R Z7739 u28 28),Z2412,Z2412⟩,Z3595⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5345,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1653,Z6422,Z1653,Z1653⟩,Z2629,Z3840⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5480,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6866,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u126 (R u121 Z2998 121) 126),Z4347⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4956 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1271 121),(R (R Z5758 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2216 108),(R Z7413 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3380⟩,⟨⟨(R u65 Z430 65),Z5221,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,Z6022,Z1487,Z1487⟩,Z2463,Z3641⟩,⟨⟨Z774,Z5385,Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z6534 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2664,Z3883⟩,⟨⟨(R u84 Z1013 84),Z5515,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,Z6900,Z1928,Z1928⟩,(R u121 Z3056 121),Z4435⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4980 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,Z5794,Z1322,Z1322⟩,⟨(R u108 Z2280 108),(R Z7451 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3451⟩,⟨⟨(R u12 Z503 12),Z5284,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1557,Z6142,Z1557,Z1557⟩,Z2504,Z3713⟩,⟨⟨(R u65 Z856 65),(R (R Z5409 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z6662,Z1744,Z1744⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4115 u78 78)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5563 u56 56) u120 120),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1981 7),Z7007,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3206 126),Z4567⟩⟩,⟨⟨⟨Z270,(R Z5021 u78 78),Z270,Z270⟩,⟨(R Z1366 u28 28),Z5827,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2345 u125 125),Z7543,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩,⟨⟨(R Z621 u15 15),Z5320,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1606,Z6322,Z1606,Z1606⟩,(R u54 Z2573 54),Z3762⟩,⟨⟨(R u84 Z905 84),Z5437,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1788 u36 36),Z6757,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2947 57),Z4263⟩,⟨⟨Z1116,Z5623,Z1116,Z1116⟩,⟨Z2083,Z7076,Z2083,Z2083⟩,(R Z3260 u125 125),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4938 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5722 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7248 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3339⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1427,Z5958,Z1427,Z1427⟩,⟨(R Z2427 u15 15),(R Z7752 u28 28),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3610⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5351,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1657,Z6442,Z1657,Z1657⟩,Z2649,Z3859⟩,⟨⟨(R u84 Z1000 84),Z5494,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1871,Z6887,Z1871,Z1871⟩,(R u57 Z3021 57),Z4371⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4964 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1279 121),Z5768,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2222 108),Z7421,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3386⟩,⟨⟨(R u12 Z452 12),Z5233,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1498 u125 125),Z6058,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2484,Z3647⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),Z5390,(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨Z1706,(R Z6550 u28 28),Z1706,Z1706⟩,(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z4057 u78 78)⟩,⟨⟨(R u84 Z1017 84),Z5520,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1937,(R Z6922 u28 28),Z1937,Z1937⟩,(R u121 Z3060 121),(R (R Z4459 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1336,(R (R Z5804 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2295,Z7465,Z2295,Z2295⟩,Z3458⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5295 u56 56) u120 120),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1574 u15 15),Z6166,(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R u121 Z2535 121),Z3719⟩,⟨⟨Z882,Z5418,Z882,Z882⟩,⟨(R u100 Z1751 100),Z6702,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u62 (R u54 Z2789 54) 62),Z4199⟩,⟨⟨(R u54 Z1080 54),(R (R Z5574 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1990 7),Z7051,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3231,Z4591⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z5027 u78 78),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1373,Z5837,Z1373,Z1373⟩,⟨(R u126 Z2380 126),(R Z7589 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3563⟩,⟨⟨(R u79 Z641 79),Z5326,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6354,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2590,Z3784⟩,⟨⟨Z909,Z5442,Z909,Z909⟩,⟨(R u100 Z1794 100),(R Z6783 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2952 121),Z4283⟩,⟨⟨(R Z1127 u118 118),Z5630,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2093 57),(R Z7097 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3294 126),(R (R Z4681 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4944 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,(R (R Z5735 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u108 Z2175 108),Z7293,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3353⟩,⟨⟨(R u1 Z396 1),Z5200,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1438 84),Z5986,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2433,(R Z7767 u28 28),Z2433,Z2433⟩,Z3615⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5375,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u1 Z1666 1),Z6486,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2656,Z3863⟩,⟨⟨(R u84 Z1004 84),(R (R Z5500 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,(R Z6891 u28 28),Z1902,Z1902⟩,(R u57 Z3031 57),Z4391⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4969 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1296,Z5777,Z1296,Z1296⟩,⟨Z2241,Z7436,Z2241,Z2241⟩,Z3425⟩,⟨⟨Z476,Z5246,Z476,Z476⟩,⟨(R u126 Z1535 126),Z6102,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2489,Z3663⟩,⟨⟨(R u1 Z825 1),Z5397,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1734 u36 36),Z6582,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u84 Z2701 84),(R Z4071 u78 78)⟩,⟨⟨(R u84 Z1021 84),Z5545,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1957,Z6932,Z1957,Z1957⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4527⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5010 u78 78),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1340,Z5810,Z1340,Z1340⟩,⟨(R (R Z2319 u46 46) u61 61),Z7480,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R u12 Z557 12),(R (R Z5304 u56 56) u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1583,Z6206,Z1583,Z1583⟩,(R u121 (R u117 Z2544 117) 121),Z3737⟩,⟨⟨(R u84 Z892 84),Z5425,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,Z6737,Z1755,Z1755⟩,Z2842,Z4223⟩,⟨⟨(R u54 Z1089 54),(R (R Z5584 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1997 7),Z7062,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3242,Z4615⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1379,(R (R Z5844 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u126 Z2391 126),(R Z7594 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3570⟩,⟨⟨Z654,Z5333,Z654,Z654⟩,⟨Z1639,Z6374,Z1639,Z1639⟩,(R Z2611 u118 118),Z3799⟩,⟨⟨(R Z940 u20 20),Z5466,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6788,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u121 Z2957 121),Z4307⟩,⟨⟨(R u7 Z1137 7),Z5637,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z7128 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3315 u120 120),(R (R Z4697 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4731,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1148 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z7193,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3322⟩,⟨⟨(R u7 Z337 7),(R Z5040 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R (R Z5860 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2404,(R Z7650 u28 28),Z2404,Z2404⟩,Z3589⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5341,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1649,Z6406,Z1649,Z1649⟩,Z2620,Z3833⟩,⟨⟨(R u84 Z947 84),Z5475,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1856 100),(R Z6845 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u126 (R u121 Z2992 121) 126),Z4335⟩⟩,⟨⟨⟨Z35,(R Z4951 u78 78),Z35,Z35⟩,⟨(R u121 Z1265 121),(R (R Z5750 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2210 u44 44),(R Z7401 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3375⟩,⟨⟨(R u65 Z422 65),Z5216,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6006,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u79 Z2446 79),Z7824,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3632⟩,⟨⟨(R u12 Z770 12),Z5382,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1694 65),Z6522,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2661,Z3880⟩,⟨⟨(R u84 Z1009 84),Z5510,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1924,Z6896,Z1924,Z1924⟩,(R u121 Z3046 121),Z4419⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,Z5788,Z1317,Z1317⟩,⟨(R u108 Z2274 108),(R Z7446 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3439⟩,⟨⟨(R Z490 u76 76),Z5267,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1553,(R Z6130 u28 28),Z1553,Z1553⟩,(R u108 Z2498 108),Z3707⟩,⟨⟨(R u65 Z847 65),(R (R Z5405 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1740 100),Z6642,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u117 Z2758 117),(R Z4095 u78 78)⟩,⟨⟨(R u117 Z1056 117),Z5557,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u118 118),Z6947,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3202 126),Z4551⟩⟩,⟨⟨⟨Z247,(R (R (R Z5018 u56 56) u78 78) u120 120),Z247,Z247⟩,⟨(R Z1363 u28 28),(R (R Z5820 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z7522 u28 28),Z2332,Z2332⟩,Z3521⟩,⟨⟨Z599,Z5314,Z599,Z599⟩,⟨Z1592,Z6298,Z1592,Z1592⟩,Z2560,Z3758⟩,⟨⟨(R u84 Z902 84),Z5433,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z6753,Z1765,Z1765⟩,(R u57 Z2940 57),Z4247⟩,⟨⟨Z1107,Z5615,Z1107,Z1107⟩,⟨(R (R Z2056 u36 36) u56 56),Z7073,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,Z3257,(R (R Z4639 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4931 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1196,(R (R Z5714 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2136,Z7200,Z2136,Z2136⟩,Z3328⟩,⟨⟨(R u7 Z341 7),(R Z5045 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1422 84),Z5868,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2413,(R Z7745 u28 28),Z2413,Z2413⟩,Z3596⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5346,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1654,Z6426,Z1654,Z1654⟩,Z2632,Z3841⟩,⟨⟨(R u84 Z997 84),(R (R Z5485 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6884,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z3018,(R (R Z4357 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4959 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1274 121),Z5759,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2217 108),Z7415,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3382⟩,⟨⟨Z436,Z5222,Z436,Z436⟩,⟨(R Z1495 u125 125),Z6026,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3642⟩,⟨⟨(R u12 Z775 12),(R (R Z5387 u56 56) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1701 65),(R Z6538 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2665,Z3885⟩,⟨⟨(R u84 Z1014 84),Z5516,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1931,Z6918,Z1931,Z1931⟩,(R u121 Z3057 121),Z4439⟩⟩,⟨⟨⟨Z87,(R Z4981 u78 78),Z87,Z87⟩,⟨Z1326,Z5796,Z1326,Z1326⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7454,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3452⟩,⟨⟨(R Z519 u15 15),Z5286,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1560,Z6150,Z1560,Z1560⟩,Z2507,Z3715⟩,⟨⟨Z859,(R (R Z5415 u56 56) u120 120),Z859,Z859⟩,⟨Z1746,Z6666,Z1746,Z1746⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4119 u78 78)⟩,⟨⟨Z1076,Z5564,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z7042,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3209 126),(R (R Z4579 u56 56) u120 120)⟩⟩,⟨⟨⟨Z271,(R Z5022 u78 78),Z271,Z271⟩,⟨Z1369,(R (R Z5829 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2346 u125 125),(R Z7568 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩,⟨⟨(R Z623 u15 15),Z5321,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1614,Z6330,Z1614,Z1614⟩,Z2576,Z3763⟩,⟨⟨(R u84 Z906 84),Z5438,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1789 u36 36),Z6759,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4271⟩,⟨⟨(R Z1124 u118 118),Z5624,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2086 57),Z7077,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3263 u125 125),(R (R Z4663 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4939 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5726,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7254 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3341⟩,⟨⟨Z387,(R Z5056 u78 78),Z387,Z387⟩,⟨(R u84 Z1429 84),Z5974,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2428,(R Z7753 u28 28),Z2428,Z2428⟩,Z3611⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5364,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1658,Z6446,Z1658,Z1658⟩,Z2651,Z3860⟩,⟨⟨(R u84 Z1001 84),(R (R Z5496 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,Z6888,Z1893,Z1893⟩,(R u57 Z3022 57),Z4379⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4965 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1280 121),(R (R Z5771 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2223 108),Z7432,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3388⟩,⟨⟨(R u12 Z453 12),Z5234,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1499 u125 125),(R Z6062 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u108 Z2485 108),Z3649⟩,⟨⟨(R u1 Z814 1),Z5391,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z6558 u28 28),Z1712,Z1712⟩,(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z4059 u78 78)⟩,⟨⟨(R u84 Z1018 84),Z5536,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u54 Z1940 54),Z6925,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3069,Z4467⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4989 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1337,Z5805,Z1337,Z1337⟩,⟨Z2310,Z7471,Z2310,Z2310⟩,Z3488⟩,⟨⟨(R u12 Z547 12),(R (R Z5300 u56 56) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1579 u15 15),Z6182,(R Z1579 u15 15),(R Z1579 u15 15)⟩,(R u121 (R u117 Z2538 117) 121),Z3722⟩,⟨⟨Z884,Z5421,Z884,Z884⟩,⟨(R u100 Z1752 100),Z6710,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u62 (R u54 Z2790 54) 62),Z4211⟩,⟨⟨Z1082,Z5576,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z7053,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3232 u61 61) u64 64),Z4595⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5028 u78 78),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1375,(R (R Z5840 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u126 Z2382 126),(R Z7590 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3564⟩,⟨⟨Z644,Z5327,Z644,Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6358,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2607 u118 118),Z3789⟩,⟨⟨Z915,Z5458,Z915,Z915⟩,⟨(R u100 Z1799 100),Z6784,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2953 121),Z4291⟩,⟨⟨(R Z1128 u118 118),Z5632,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2095 57),Z7099,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3302 126),(R (R Z4683 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4945 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),(R (R Z5740 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2177 108),(R Z7297 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3357⟩,⟨⟨(R u1 Z398 1),(R (R Z5205 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1443 u76 76),(R Z5990 u28 28),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u79 Z2437 79),(R Z7768 u28 28),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3616⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5376,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u1 Z1672 1),(R Z6494 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2657,Z3864⟩,⟨⟨(R u84 Z1005 84),Z5502,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u117 Z1903 117),Z6892,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3032 57),Z4399⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4970 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5778,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2269 108),Z7439,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3427⟩,⟨⟨Z486,Z5260,Z486,Z486⟩,⟨(R u126 Z1539 126),Z6110,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u108 Z2491 108),Z3689⟩,⟨⟨(R u1 Z827 1),(R (R Z5400 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1735 u36 36),Z6594,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u100 (R u84 Z2702 84) 100),(R Z4079 u78 78)⟩,⟨⟨(R u84 Z1022 84),(R (R Z5548 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1963,Z6933,Z1963,Z1963⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5011 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1341,(R (R Z5814 u56 56) u120 120),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z7486,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z5310 u56 56) u120 120),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u79 Z1585 79),Z6214,(R u79 Z1585 79),(R u79 Z1585 79)⟩,(R u121 Z2547 121),Z3739⟩,⟨⟨(R u84 Z894 84),Z5426,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,(R Z6738 u28 28),Z1756,Z1756⟩,Z2843,Z4227⟩,⟨⟨(R u54 Z1092 54),(R (R Z5585 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2030,Z7068,Z2030,Z2030⟩,Z3243,Z4619⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5034 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1384,(R (R Z5850 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2396 u78 78),(R Z7595 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3572⟩,⟨⟨Z657,Z5334,Z657,Z657⟩,⟨Z1640,Z6382,Z1640,Z1640⟩,(R Z2612 u118 118),Z3800⟩,⟨⟨(R Z941 u20 20),Z5467,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1850 100),Z6790,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u121 Z2961 121),Z4311⟩,⟨⟨(R u7 Z1139 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z7134 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317,(R (R Z4699 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4921 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1149 7),(R (R Z5651 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z7195,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3325⟩,⟨⟨(R u7 Z338 7),(R Z5041 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,(R (R Z5861 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2406,(R Z7695 u28 28),Z2406,Z2406⟩,Z3591⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5342,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1650,(R Z6410 u28 28),Z1650,Z1650⟩,Z2623,Z3835⟩,⟨⟨(R u84 Z952 84),Z5476,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6846 u28 28),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u126 (R u121 Z2996 121) 126),Z4339⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4952 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1268 121),(R (R Z5751 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u44 44),Z7404,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3376⟩,⟨⟨(R u65 Z427 65),(R (R Z5219 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6010,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2448 u103 103),Z7826,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3633⟩,⟨⟨(R u12 Z771 12),Z5383,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1695 65),Z6526,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2662,Z3881⟩,⟨⟨(R u84 Z1010 84),Z5511,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,Z6898,Z1925,Z1925⟩,(R u121 Z3048 121),Z4427⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4977 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1319,Z5790,Z1319,Z1319⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7448 u28 28),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3443⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z5274 u56 56) u120 120),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1554,Z6134,Z1554,Z1554⟩,(R u108 Z2499 108),Z3708⟩,⟨⟨(R u65 Z849 65),Z5406,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1741 100),Z6646,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u117 Z2761 117),(R Z4099 u78 78)⟩,⟨⟨(R u117 Z1058 117),Z5558,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u118 118),(R Z6961 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3203 126),Z4555⟩⟩,⟨⟨⟨Z268,(R Z5019 u78 78),Z268,Z268⟩,⟨(R Z1364 u28 28),Z5821,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u125 125),(R Z7529 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3524⟩,⟨⟨Z609,Z5317,Z609,Z609⟩,⟨(R u79 Z1598 79),(R Z6310 u28 28),(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u54 Z2566 54),Z3759⟩,⟨⟨(R u84 Z903 84),Z5434,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1782,(R Z6754 u28 28),Z1782,Z1782⟩,(R u57 Z2941 57),Z4255⟩,⟨⟨Z1108,Z5616,Z1108,Z1108⟩,⟨(R u100 Z2067 100),Z7074,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z3258 u125 125),Z4643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1203 u20 20),Z5715,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7217 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3333⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1424,(R (R Z5872 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2418,(R Z7746 u28 28),Z2418,Z2418⟩,Z3608⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5349 u56 56) u120 120),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1655,Z6430,Z1655,Z1655⟩,Z2635,Z3854⟩,⟨⟨(R u84 Z998 84),Z5488,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6885,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u57 Z3019 57),(R (R Z4359 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4960 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1276 121),(R (R Z5765 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2219 108),Z7416,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3384⟩,⟨⟨Z440,Z5229,Z440,Z440⟩,⟨(R Z1496 u125 125),Z6046,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3644⟩,⟨⟨(R u12 Z777 12),Z5388,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1703 65),(R Z6542 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2666,Z3886⟩,⟨⟨(R u84 Z1015 84),(R (R Z5518 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u54 Z1934 54),Z6919,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u121 Z3058 121),Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4982 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1328,(R (R Z5799 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7458,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3454⟩,⟨⟨(R u79 Z531 79),(R (R Z5289 u56 56) u120 120),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1566,Z6158,Z1566,Z1566⟩,(R u57 Z2509 57),Z3716⟩,⟨⟨Z864,(R (R Z5416 u56 56) u120 120),Z864,Z864⟩,⟨(R u100 Z1749 100),Z6682,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4191⟩,⟨⟨Z1077,(R (R Z5569 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z7043 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4583⟩⟩,⟨⟨⟨Z292,(R Z5023 u78 78),Z292,Z292⟩,⟨Z1370,(R (R Z5835 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2347 u125 125),(R Z7578 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3550⟩,⟨⟨(R u79 Z637 79),(R (R Z5324 u56 56) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6342,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u54 Z2579 54),Z3764⟩,⟨⟨Z907,(R (R Z5440 u56 56) u120 120),Z907,Z907⟩,⟨(R Z1790 u36 36),Z6762,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2949 121),Z4275⟩,⟨⟨(R Z1125 u118 118),Z5626,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2089 57),Z7079,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3291 126),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4941 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1219 84),(R (R Z5729 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7255 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3351⟩,⟨⟨(R u1 Z389 1),Z5198,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1431 84),Z5978,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2430,(R Z7761 u28 28),Z2430,Z2430⟩,Z3613⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5370 u56 56) u120 120),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1659,Z6450,Z1659,Z1659⟩,Z2652,Z3861⟩,⟨⟨(R u84 Z1002 84),Z5497,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1894 u53 53),Z6889,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z3029 57),Z4383⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4966 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1282,Z5773,Z1282,Z1282⟩,⟨(R u108 Z2224 108),(R Z7434 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3390⟩,⟨⟨(R u12 Z456 12),(R (R Z5244 u56 56) u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u126 Z1530 126),Z6074,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u108 Z2486 108),Z3651⟩,⟨⟨(R u1 Z817 1),(R (R Z5394 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z6562 u28 28),Z1729,Z1729⟩,(R u100 Z2695 100),(R Z4063 u78 78)⟩,⟨⟨(R u84 Z1019 84),(R (R Z5539 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u54 Z1943 54),Z6926,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3071,Z4515⟩⟩,⟨⟨⟨Z141,(R Z4990 u78 78),Z141,Z141⟩,⟨Z1338,Z5806,Z1338,Z1338⟩,⟨(R (R Z2316 u46 46) u61 61),Z7472,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3491⟩,⟨⟨(R u12 Z548 12),Z5301,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1580,Z6190,Z1580,Z1580⟩,(R u121 Z2541 121),Z3733⟩,⟨⟨(R Z887 u20 20),Z5422,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1753 100),Z6713,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u62 (R u54 Z2792 54) 62),Z4215⟩,⟨⟨(R u54 Z1083 54),(R (R Z5578 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1995 7),Z7054,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3233 u61 61) u64 64),Z4599⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z5029 u78 78),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1376,Z5841,Z1376,Z1376⟩,⟨(R u126 Z2386 126),(R Z7591 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3566⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5330,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1634,(R Z6362 u28 28),Z1634,Z1634⟩,(R Z2608 u118 118),Z3793⟩,⟨⟨Z917,(R (R Z5461 u56 56) u120 120),Z917,Z917⟩,⟨(R (R Z1817 u67 67) u103 103),Z6785,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z2955 121),(R (R Z4301 u56 56) u120 120)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5635 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R Z7108 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3303 126),Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4946 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),Z5741,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z7304,Z2187,Z2187⟩,Z3359⟩,⟨⟨(R u65 Z415 65),Z5206,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5994,Z1461,Z1461⟩,⟨Z2439,Z7774,Z2439,Z2439⟩,Z3618⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5379 u56 56) u120 120),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u1 Z1674 1),Z6502,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2658,Z3866⟩,⟨⟨(R u84 Z1006 84),(R (R Z5506 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u117 Z1905 117),Z6893,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3033 57),(R (R Z4409 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4971 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5780 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z7441,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3433⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z5261,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u126 Z1541 126),Z6114,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u108 Z2493 108),Z3690⟩,⟨⟨(R u65 Z840 65),Z5401,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u36 36),Z6602,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u84 Z2707 84),(R Z4083 u78 78)⟩,⟨⟨Z1023,Z5549,Z1023,Z1023⟩,⟨Z1965,(R Z6936 u28 28),Z1965,Z1965⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4541 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5013 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,(R (R Z5815 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2321 u61 61),Z7488,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3503⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R (R Z5311 u56 56) u120 120),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1586,Z6226,Z1586,Z1586⟩,(R u121 Z2548 121),Z3741⟩,⟨⟨Z895,(R (R Z5428 u56 56) u120 120),Z895,Z895⟩,⟨Z1757,Z6740,Z1757,Z1757⟩,(R Z2851 u53 53),Z4231⟩,⟨⟨(R u54 Z1095 54),Z5586,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z2052 u36 36),Z7069,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3244,Z4623⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5035 u78 78),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1388,(R (R Z5851 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2401,(R Z7596 u28 28),Z2401,Z2401⟩,Z3574⟩,⟨⟨Z663,(R (R Z5337 u56 56) u120 120),Z663,Z663⟩,⟨Z1641,Z6394,Z1641,Z1641⟩,Z2613,Z3823⟩,⟨⟨(R Z942 u20 20),(R (R Z5470 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6791,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u121 Z2962 121),Z4315⟩,⟨⟨(R u7 Z1141 7),Z5642,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z7135 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318,(R (R Z4721 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4926 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1182,Z5652,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z7197,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326⟩,⟨⟨(R u7 Z339 7),(R Z5042 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,(R (R Z5866 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2407,(R Z7738 u28 28),Z2407,Z2407⟩,Z3593⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5344,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1652,Z6414,Z1652,Z1652⟩,Z2626,Z3837⟩,⟨⟨Z958,(R (R Z5478 u56 56) u120 120),Z958,Z958⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6854,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u126 (R u121 Z2997 121) 126),Z4343⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4953 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),Z5755,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2213 u44 44),Z7408,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3378⟩,⟨⟨(R u65 Z428 65),Z5220,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1473 u61 61),Z6018,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2454,Z7831,Z2454,Z2454⟩,Z3635⟩,⟨⟨Z772,Z5384,Z772,Z772⟩,⟨(R u65 Z1698 65),Z6530,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2663,Z3882⟩,⟨⟨(R u84 Z1011 84),Z5512,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u54 Z1927 54),Z6899,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u121 Z3055 121),Z4431⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4978 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1320,(R (R Z5793 u56 56) u120 120),Z1320,Z1320⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z7450 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3446⟩,⟨⟨Z493,(R (R Z5282 u56 56) u120 120),Z493,Z493⟩,⟨Z1555,Z6138,Z1555,Z1555⟩,Z2500,Z3710⟩,⟨⟨(R u65 Z854 65),Z5407,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z6650,Z1743,Z1743⟩,(R u117 Z2764 117),(R (R (R Z4111 u56 56) u78 78) u120 120)⟩,⟨⟨(R u117 Z1067 117),Z5560,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1976 u118 118),(R Z6999 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3205 126),Z4559⟩⟩,⟨⟨⟨Z269,(R Z5020 u78 78),Z269,Z269⟩,⟨(R Z1365 u28 28),(R (R Z5825 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),Z7537,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩,⟨⟨(R Z620 u15 15),Z5318,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1601 u87 87),Z6318,(R Z1601 u87 87),(R Z1601 u87 87)⟩,(R u54 Z2572 54),Z3760⟩,⟨⟨(R u84 Z904 84),Z5436,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1787 u36 36),Z6756,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2946 57),Z4259⟩,⟨⟨Z1114,(R (R Z5622 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7075,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R Z3259 u125 125),Z4647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4937 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5716,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7219,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3337⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1425 84),Z5954,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2425 u15 15),(R Z7751 u28 28),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3609⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5350,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1656,Z6438,Z1656,Z1656⟩,Z2637,Z3858⟩,⟨⟨(R u84 Z999 84),(R (R Z5491 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1867 100),Z6886,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u57 Z3020 57),Z4363⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1277 121),Z5766,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2220 108),Z7420,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3385⟩,⟨⟨(R u12 Z451 12),(R (R Z5232 u56 56) u120 120),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R Z1497 u125 125),Z6054,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3645⟩,⟨⟨(R u79 Z794 79),Z5389,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u65 Z1704 65),(R Z6546 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2668,(R Z4055 u78 78)⟩,⟨⟨(R u84 Z1016 84),Z5519,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u54 Z1936 54),Z6920,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u121 Z3059 121),Z4447⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4985 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1331,Z5800,Z1331,Z1331⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7459,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3456⟩,⟨⟨(R u79 Z538 79),Z5292,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1571,Z6162,Z1571,Z1571⟩,(R u57 Z2515 57),Z3718⟩,⟨⟨Z873,Z5417,Z873,Z873⟩,⟨(R u100 Z1750 100),Z6686,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4195⟩,⟨⟨Z1079,Z5570,Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z7048,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3211,Z4587⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z5026 u56 56) u78 78) u120 120),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1372,(R (R Z5836 u56 56) u120 120),Z1372,Z1372⟩,⟨(R u126 Z2377 126),(R Z7588 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3551⟩,⟨⟨(R u79 Z638 79),Z5325,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6350,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2584 u58 58),Z3776⟩,⟨⟨Z908,Z5441,Z908,Z908⟩,⟨(R u100 Z1793 100),Z6780,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2951 121),Z4279⟩,⟨⟨(R Z1126 u118 118),(R (R Z5629 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2091 57),Z7080,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3293 126),Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4943 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),Z5732,(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R u108 Z2166 108),Z7275,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3352⟩,⟨⟨(R u1 Z392 1),Z5199,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1435 84),Z5982,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u79 Z2431 79),(R Z7766 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3614⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5374,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u1 Z1663 1),(R Z6454 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2655,Z3862⟩,⟨⟨(R u84 Z1003 84),Z5498,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1897 u53 53),Z6890,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z3030 57),Z4387⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4968 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1288,(R (R Z5776 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u108 Z2225 108),Z7435,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3422⟩,⟨⟨Z459,Z5245,Z459,Z459⟩,⟨(R u126 Z1533 126),Z6094,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u108 Z2487 108),Z3661⟩,⟨⟨(R u1 Z823 1),Z5396,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1730,(R Z6566 u28 28),Z1730,Z1730⟩,(R u84 Z2696 84),(R Z4067 u78 78)⟩,⟨⟨(R u84 Z1020 84),Z5540,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1954,Z6931,Z1954,Z1954⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4523⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5009 u56 56) u78 78) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1339,(R (R Z5808 u56 56) u120 120),Z1339,Z1339⟩,⟨(R (R Z2318 u46 46) u61 61),Z7476,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R u12 Z551 12),Z5302,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u79 Z1582 79),(R Z6194 u28 28),(R u79 Z1582 79),(R u79 Z1582 79)⟩,(R u121 Z2542 121),Z3735⟩,⟨⟨(R u84 Z891 84),Z5424,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1754 100),Z6733,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2825,Z4219⟩,⟨⟨Z1088,Z5580,Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z7058 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4611 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z5030 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1377,Z5842,Z1377,Z1377⟩,⟨(R u126 Z2388 126),(R Z7592 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569⟩,⟨⟨Z653,Z5332,Z653,Z653⟩,⟨Z1638,Z6370,Z1638,Z1638⟩,Z2610,Z3795⟩,⟨⟨(R Z938 u20 20),Z5462,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6786,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u121 Z2956 121),(R (R Z4303 u56 56) u120 120)⟩,⟨⟨(R u7 Z1135 7),Z5636,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z7112,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3306 126),Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1244 57),Z5742,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R Z7322 u28 28),Z2189,Z2189⟩,Z3372⟩,⟨⟨(R u65 Z418 65),Z5208,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5998,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u79 Z2440 79),Z7789,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3619⟩,⟨⟨(R u79 Z754 79),Z5380,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1689 65),Z6506,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2659,Z3868⟩,⟨⟨(R u84 Z1007 84),(R (R Z5507 u56 56) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1914 117),Z6894,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3034 57),(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4972 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5786 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2271 108),(R Z7444 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3434⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z5265 u56 56) u120 120),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u126 Z1544 126),Z6118,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2495,Z3691⟩,⟨⟨(R u65 Z843 65),Z5402,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u36 36),Z6622,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u100 (R u84 Z2708 84) 100),(R Z4087 u78 78)⟩,⟨⟨Z1044,Z5550,Z1044,Z1044⟩,⟨(R Z1971 u118 118),Z6939,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3119,(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5014 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1360,Z5816,Z1360,Z1360⟩,⟨Z2323,(R Z7491 u28 28),Z2323,Z2323⟩,Z3505⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z5312,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u79 Z1589 79),(R Z6254 u28 28),(R u79 Z1589 79),(R u79 Z1589 79)⟩,(R u121 (R u117 Z2550 117) 121),Z3754⟩,⟨⟨Z897,Z5429,Z897,Z897⟩,⟨Z1758,Z6743,Z1758,Z1758⟩,(R u117 Z2862 117),(R (R Z4241 u56 56) u120 120)⟩,⟨⟨Z1103,(R (R Z5605 u56 56) u120 120),Z1103,Z1103⟩,⟨(R (R Z2053 u36 36) u56 56),Z7070,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3254,Z4627⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5036 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,Z5852,Z1389,Z1389⟩,⟨Z2402,Z7630,Z2402,Z2402⟩,Z3575⟩,⟨⟨(R Z673 u30 30),Z5338,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1643,Z6398,Z1643,Z1643⟩,Z2616,Z3824⟩,⟨⟨Z943,Z5471,Z943,Z943⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6808 u28 28),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u121 Z2963 121),Z4327⟩,⟨⟨(R u7 Z1143 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R Z7136 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319,(R (R Z4723 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27877 ok27877)
