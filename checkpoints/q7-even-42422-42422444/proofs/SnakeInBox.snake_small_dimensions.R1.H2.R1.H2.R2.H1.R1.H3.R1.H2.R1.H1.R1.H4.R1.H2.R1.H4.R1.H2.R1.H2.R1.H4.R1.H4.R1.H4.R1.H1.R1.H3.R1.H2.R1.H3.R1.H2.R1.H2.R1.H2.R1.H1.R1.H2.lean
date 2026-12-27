import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s42201 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954848892238331932) (lf 7010555458514021908492) (lf 155653)) (node (lf 55528894341157) (lf 6862999537914772619308) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 112156226453576) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324303) (lf 1103489671851704356) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9664798852) (lf 963870385144250422) (lf 8191093041535610290198) (lf 9664798852)) (node (lf 130304007577765) (lf 1035922479141044268) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065200842) (lf 1026932873683042380) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16712130745) (lf 134702925660222) (lf 16712130745) (lf 16712130745))) (node (node (lf 14027202705) (lf 1035944471588290644) (lf 8781397866791225835556) (lf 14027202705)) (node (lf 101716973625493) (lf 963869283418030132) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621101206) (lf 1026943867457142880) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3326251) (lf 6124994647185017716744) (lf 3326251) (lf 3326251))) (node (node (lf 85231410240267290920763402) (lf 8412490002516081475612) (lf 8191327237512327004198) (lf 85231410240267290920763402)) (node (lf 1126004372998013082) (lf 1035927976699183158) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025179345) (lf 1130525561656688652) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473755) (lf 8191237149027105013768) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204359) (lf 954857688331354156) (lf 7674521155976508391444) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 8412535047308448284716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 1026938369496236104) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 1130504672680280102) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 102259413696523) (lf 7231952421693516349462) (lf 95118293082253)) (node (lf 4228243495) (lf 1116987274044571692) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 1008922871877861460) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162371) (lf 138002265882694) (lf 3162371) (lf 3162371))) (node (node (lf 3557007381) (lf 125351037190155) (lf 7453313358275015016484) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 9150611980239078457396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 126452293779558) (lf 5973385289) (lf 5973385289)) (node (lf 3359035) (lf 6272631650169745866760) (lf 3359035) (lf 3359035))) (node (node (lf 156132597465100) (lf 7527091322972686172188) (lf 972874282441424944) (lf 156132597465100)) (node (lf 860289795624386718) (lf 100064014712886) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1035953273856082082) (lf 134700107087892) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457383) (lf 5682263784414951669772) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 819754097556504628) (lf 7674593213570546450452) (lf 2483134469)) (node (lf 3825508361) (lf 963864884029227052) (lf 3825508361) (lf 3825508361)) (node (lf 1495237412451287052) (lf 125352782102600) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056419) (lf 1130511270018580522) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590002182) (lf 1116994971229945914) (lf 7674755344256643710998) (lf 81605370723245044590002182)) (node (lf 3288702993) (lf 837768495193604148) (lf 3288702993) (lf 3288702993)) (node (lf 1531272257522515988) (lf 1117010363385856086) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326221) (lf 1130534362313244752) (lf 3326221) (lf 3326221))) (node (node (lf 954862087519248516) (lf 1117015860944044043) (lf 7969930278730879074340) (lf 954862087519248516)) (node (lf 9076653869361651925142) (lf 954863182198407222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1130500272620437512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260743) (lf 7453232278088559411208) (lf 3260743) (lf 3260743))) (node (node (lf 1826975) (lf 7822338307344378200092) (lf 8191291218610912624696) (lf 1826975)) (node (lf 15235375299) (lf 9150503897146556252218) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1130507970141470742) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473779) (lf 6124994649384040972300) (lf 3473779) (lf 3473779)))) (node (node (node (lf 73735) (lf 98965107064884) (lf 8191237155624174780436) (lf 73735)) (node (lf 837764100167843978) (lf 954857685043019820) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465227) (lf 8486466156383682871372) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 1103503966308384816) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 8456306699) (lf 7010528444612839030810) (lf 1187857)) (node (lf 12550856883) (lf 8486421107193269551156) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470535) (lf 1026943867054456922) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195163) (lf 7969624018563054534664) (lf 3195163) (lf 3195163))) (node (node (lf 5972877321) (lf 126452293746699) (lf 7453313359374526644262) (lf 5972877321)) (node (lf 136901614297269) (lf 7896161326730020814902) (lf 136901614297269) (lf 136901614297269)) (node (lf 105785658228184424664121374) (lf 1130534357481406472) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211601) (lf 7674638242969750470664) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 1008892084881145884) (lf 1071978764487606342) (lf 2885984291)) (node (lf 954875284410613892) (lf 102263037837370) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16644882660) (lf 1130511268944838682) (lf 16644882660) (lf 16644882660)) (node (lf 100064618266635) (lf 6272631652368769122316) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 286731) (lf 85771235967004) (lf 7453313345080875483148) (lf 286731)) (node (lf 99517413499013) (lf 810742496966901804) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 112157300195400) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911055) (lf 1103496268921569316) (lf 16040911055) (lf 16040911055))) (node (node (lf 614411) (lf 1008906378532012043) (lf 747680006213517334) (lf 614411)) (node (lf 1062946280693907620) (lf 8412724198492798189612) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 112158642618444) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056429) (lf 1130522266477199422) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 116556688949259) (lf 7231889378995314442276) (lf 1812127763)) (node (lf 1098977826827436180) (lf 1026919677798596660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603593) (lf 9150621011627589025888) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178801) (lf 7010438362724686807048) (lf 3178801) (lf 3178801))) (node (node (lf 87421711769747) (lf 774704906270769180) (lf 7010591503803715354666) (lf 87421711769747)) (node (lf 69823216705583) (lf 8412724203990356328502) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958062288) (lf 1103472078591655956) (lf 123709958062288) (lf 123709958062288)) (node (lf 3318163) (lf 972852292208869384) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 1026915282100977708) (lf 6125057704176870785044) (lf 1335435)) (node (lf 1035923583015338118) (lf 837764093523214380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 927853687049044106) (lf 117656200593480) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 137999849930790) (lf 811059) (lf 811059))) (node (node (lf 112710479093893) (lf 954865384912748602) (lf 8191183113528157863958) (lf 112710479093893)) (node (lf 11879702695) (lf 7896026217641687826484) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 1026937270387376212) (lf 5704933395) (lf 5704933395)) (node (lf 3252619) (lf 138003205521478) (lf 3252619) (lf 3252619))) (node (node (lf 99516339626131) (lf 9329000538) (lf 8781478931584518651940) (lf 99516339626131)) (node (lf 105015777091751) (lf 1035926878798266420) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 1130480481410842632) (lf 8120901705) (lf 8120901705)) (node (lf 3522875) (lf 7231862342004387381256) (lf 3522875) (lf 3522875))) (node (node (lf 10537312397) (lf 9150404801462079504412) (lf 8191327243009885143088) (lf 10537312397)) (node (lf 1515697) (lf 963872580610621498) (lf 1515697) (lf 1515697)) (node (lf 1603336999258325028) (lf 1130517865612050452) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 6493920523659648335884) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 98965375221812) (lf 6789194534027151147028) (lf 4630814725)) (node (lf 1333096279248764936) (lf 1035922479140896812) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 130305886871749) (lf 136347495776328) (lf 130305886871749) (lf 130305886871749)) (node (lf 1859763) (lf 1130522265135022122) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 116557292929096) (lf 8191327228716233981974) (lf 1433745)) (node (lf 11879686289) (lf 98962086887476) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 1008923971389489238) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260687) (lf 1130534363252768862) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 123154631475296) (lf 6494019617145101828134) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 1026920777310076982) (lf 1515577) (lf 1515577)) (node (lf 1558297154224209946) (lf 1130507969201946632) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490121) (lf 8781397851398063046664) (lf 3490121) (lf 3490121))) (node (node (lf 12819095703) (lf 954848888949997596) (lf 936856480001867844) (lf 12819095703)) (node (lf 55531042054213) (lf 8265096210403906191418) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911075) (lf 137998776188950) (lf 16040911075) (lf 16040911075)) (node (lf 3375481) (lf 7231799293808627335180) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122439) (lf 1116991672963498036) (lf 7969903248337021779988) (lf 1122439)) (node (lf 26941055131661) (lf 954857686116761644) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1026932871938129996) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 1130507972423172152) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 1008918476045942860) (lf 8191210137324945391642) (lf 3288473609)) (node (lf 12550824083) (lf 7896161325630509187124) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 123153758814298) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3391773) (lf 6272559592575707807752) (lf 3391773) (lf 3391773))) (node (node (lf 5973155861) (lf 9060728938) (lf 8781478932684030279718) (lf 5973155861)) (node (lf 1531963) (lf 8486457137089800208438) (lf 1531963) (lf 1531963)) (node (lf 123160269340878) (lf 1130488178260787212) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391829) (lf 828737102924939272) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 85770363420700) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276964839556) (lf 9150593969139103825978) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630363545429098538) (lf 1130522264061280282) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 810733703893778460) (lf 7231862344203410636812) (lf 810733703893778460) (lf 810733703893778460))))) (node (node (node (node (lf 548899) (lf 810742499986800684) (lf 5682272796012252938260) (lf 548899)) (node (lf 810742502000967812) (lf 810742498040643628) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101460473106039078920) (lf 1008922871206674504) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040960177) (lf 1103503965503078436) (lf 16040960177) (lf 16040960177))) (node (node (lf 1663115) (lf 100064618692662) (lf 8781397859094644441110) (lf 1663115)) (node (lf 1433647) (lf 8486529189186280128556) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 8486466160781729382484) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523735135) (lf 138001863196740) (lf 8523735135) (lf 8523735135))) (node (node (lf 14161191059) (lf 1008923973335646294) (lf 6789194542823244169252) (lf 14161191059)) (node (lf 34638441930775) (lf 98964502954036) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510288983) (lf 1117015861346893920) (lf 6510288983) (lf 6510288983)) (node (lf 3391797) (lf 7969669054559328321544) (lf 3391797) (lf 3391797))) (node (node (lf 711654513434574986) (lf 7896017197248293535772) (lf 7453313364872084783152) (lf 711654513434574986)) (node (lf 11732696719070564040734) (lf 1008906380545622070) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181492323) (lf 1130496974890811412) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 7969903241739952013320) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 1035922481624170540) (lf 7231862348601457147924) (lf 1597603)) (node (lf 3288653861) (lf 837764094731173932) (lf 3288653861) (lf 3288653861)) (node (lf 1679437) (lf 1026943867054456904) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 1103500667102363686) (lf 2056437) (lf 2056437))) (node (node (lf 7526974222789667537028) (lf 102260621656075) (lf 8781505945485701529622) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 8486322028001467220020) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 9150621005030519259220) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 1130517869235929162) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670533) (lf 9060728922) (lf 7674728330355460833316) (lf 117108525670533)) (node (lf 105015642841255) (lf 837769591081353270) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 1130485978969063432) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 7969732104954111623176) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 9150422815860589019164) (lf 7674728341350577111096) (lf 4228112411)) (node (lf 5033730115) (lf 1035930175722291258) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 1130534358286712852) (lf 15369789605) (lf 15369789605)) (node (lf 3244399) (lf 666609715362562060) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221568645) (lf 963869282075574283) (lf 828743699994705940) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 7822338316140471222316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 8265096220299510841420) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 1130507971886301232) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 6040387595) (lf 7453223280784909303834) (lf 1695883)) (node (lf 1466419) (lf 98963160629300) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 1026938369899003990) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227927) (lf 6124949611188743929864) (lf 3227927) (lf 3227927))) (node (node (lf 963857191810515078) (lf 1117018059967332363) (lf 792724798580326438) (lf 963857191810515078)) (node (lf 466999) (lf 100064014434358) (lf 466999) (lf 466999)) (node (lf 69825498701915) (lf 137997836664840) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260747) (lf 765686708141637640) (lf 3260747) (lf 3260747))) (node (node (lf 1843359) (lf 9150539909450900865052) (lf 8191291225207982391364) (lf 1843359)) (node (lf 117111747289283) (lf 963872581952913466) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781927) (lf 1130525562327777302) (lf 16577781927) (lf 16577781927)) (node (lf 3473785) (lf 6051225687487578062860) (lf 3473785) (lf 3473785)))) (node (node (node (lf 139273) (lf 837769590141796363) (lf 6272586621870053474326) (lf 139273)) (node (lf 1351106279510458380) (lf 8265105209906579554348) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 8412724216084984234060) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 1103496270263746616) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 1117004866834595916) (lf 6789149506826970382372) (lf 1187981)) (node (lf 1387139475112869924) (lf 8486457135990288580660) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110881943) (lf 125352782102618) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227943) (lf 7231790284410349322248) (lf 3227943) (lf 3227943))) (node (node (lf 10330573028832359645192) (lf 136347898544139) (lf 7674728331454972461094) (lf 10330573028832359645192)) (node (lf 1414164371814629418) (lf 8265105215404137693238) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926440472734) (lf 1130500272888872972) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3539285) (lf 8191183105831576469512) (lf 3539285) (lf 3539285))) (node (node (lf 15235080355) (lf 9150611967044938924060) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 1035930175990972474) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 1130494776941264932) (lf 1941733) (lf 1941733)) (node (lf 819740897712504843) (lf 7969732107153134878732) (lf 819740897712504843) (lf 819740897712504843))))) (node (node (node (node (lf 1204357) (lf 819749699509993516) (lf 6789077440436839301140) (lf 1204357)) (node (lf 8412526040113556504708) (lf 819749695013699628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 1117009263874179144) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941713) (lf 1130496976098770982) (lf 1941713) (lf 1941713))) (node (node (lf 81000833945388945089052676) (lf 1116992771199516683) (lf 7969759134248457289750) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 9150620983040286703660) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 1026937269984641108) (lf 15101206735) (lf 15101206735)) (node (lf 14093884494345342271550) (lf 1130522266879852612) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12013756563) (lf 117656804900950) (lf 7453277329477995986980) (lf 12013756563)) (node (lf 34638307581975) (lf 9150593965840568942644) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1117018059967381604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522869) (lf 693629114103578632) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 810733701947621404) (lf 882802288686039088) (lf 1286173)) (node (lf 12819325087) (lf 1035927976967716918) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 1130504671472320532) (lf 15369789635) (lf 15369789635)) (node (lf 3539301) (lf 8781587002582412951560) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 8191093040436098662420) (lf 1409359877)) (node (lf 3288653833) (lf 9150422824656682041388) (lf 3288653833) (lf 3288653833)) (node (lf 44535388872717) (lf 123153758814280) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 1130534359494672422) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 1035930177937129530) (lf 8191237156723686408214) (lf 253969)) (node (lf 16040583343) (lf 7896044232040197341236) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1117009264277127252) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 1130534361910591562) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 1035951068658057312) (lf 936838887815823396) (lf 954848892909928580)) (node (lf 135802505322647) (lf 837769593363054646) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354006221012) (lf 1103473177297993736) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227973) (lf 6494001586253917896712) (lf 3227973) (lf 3227973))) (node (node (lf 6375858207) (lf 1026906483658915868) (lf 972878680487936056) (lf 6375858207)) (node (lf 13624713411) (lf 918836584605384762) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 1130496975025029142) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 8191020978444014092300) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 1008905281637974068) (lf 7969849205141493235732) (lf 11074183301)) (node (lf 102816082665643) (lf 8486421102795223040044) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027697804) (lf 954875279644983372) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523817079) (lf 1130514568956166192) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433759) (lf 126450682888203) (lf 7453232287984164061210) (lf 1433759)) (node (lf 12282405043) (lf 7896125296833490157620) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1035945570495938646) (lf 1761367) (lf 1761367)) (node (lf 3408153) (lf 7231754255613330292744) (lf 3408153) (lf 3408153))) (node (node (lf 1543675913) (lf 1117019160485757030) (lf 8781442903887011250214) (lf 1543675913)) (node (lf 8120639541) (lf 8486421108292781178934) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451415) (lf 1103500665089097736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440973) (lf 6789194527430081380360) (lf 3440973) (lf 3440973))) (node (node (lf 1843345) (lf 8412679153700431380508) (lf 1071967769371164742) (lf 1843345)) (node (lf 117111747289221) (lf 1026922976333479994) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 1130496975293464602) (lf 1892581) (lf 1892581)) (node (lf 3416479) (lf 6789095450437302304780) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79174032212100) (lf 918834388602028086) (lf 6272631657866327261206) (lf 79174032212100)) (node (lf 130304007577771) (lf 9150548925446248644652) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730831) (lf 1008918475173527628) (lf 16040730831) (lf 16040730831)) (node (lf 1117028512710705334) (lf 1130525564609478712) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 11879456905) (lf 116554273030155) (lf 7453232293481722200100) (lf 11879456905)) (node (lf 1387139475112755220) (lf 963869282344288308) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1108007568621101266) (lf 136347495776346) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3408169) (lf 8191020976244990836744) (lf 3408169) (lf 3408169))) (node (node (lf 50029725442067) (lf 774704902646890524) (lf 1071947978161831974) (lf 50029725442067)) (node (lf 105015911276715) (lf 9150548930943806783542) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338137) (lf 1130514566540247052) (lf 6510338137) (lf 6510338137)) (node (lf 3490135) (lf 882780298453483528) (lf 3490135) (lf 3490135))) (node (node (lf 1351717) (lf 1116978477548781596) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 102263037968442) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 1103483074781839396) (lf 15906676909) (lf 15906676909)) (node (lf 85770967253020) (lf 7453232280287582666764) (lf 85770967253020) (lf 85770967253020)))))) (node (node (node (node (node (lf 286725) (lf 963856091493089308) (lf 7453277316283856453644) (lf 286725)) (node (lf 99517413499043) (lf 810742495758942252) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964745) (lf 1008918473160097864) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503516619794991923246) (lf 1130511269615927332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 106507) (lf 100061598367755) (lf 6494001593950499291158) (lf 106507)) (node (lf 130304007577741) (lf 94565114265644) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 9150621000632472748108) (lf 1712209) (lf 1712209)) (node (lf 16711884985) (lf 138001460543550) (lf 16711884985) (lf 16711884985))) (node (node (lf 1204243) (lf 1035944469373550603) (lf 6494019616045590200356) (lf 1204243)) (node (lf 1098979476296319140) (lf 9150548929844295155764) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568553951382) (lf 9150612004428334268512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3375405) (lf 6272568599774962565128) (lf 3375405) (lf 3375405))) (node (node (lf 85232590831888008332066826) (lf 8486276978811053899804) (lf 6789194546121779052586) (lf 85232590831888008332066826)) (node (lf 1126002723126591642) (lf 100062672404534) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321433) (lf 1130534357749841932) (lf 15101321433) (lf 15101321433)) (node (lf 3490139) (lf 8781532959386884407304) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335431) (lf 963864887586111532) (lf 7969669061156398088212) (lf 1335431)) (node (lf 127005338427555) (lf 819749697295401004) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291233317385788735498) (lf 1035945568885194824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 1130507971215212582) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 102263910105146) (lf 828744799506333718) (lf 112710479126669)) (node (lf 7449468967) (lf 819754093060210740) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 134704133701702) (lf 3187075) (lf 3187075))) (node (node (lf 5704491029) (lf 126452897726554) (lf 7674674287159932289060) (lf 5704491029)) (node (lf 93696104703966975552176150) (lf 1026919679543509044) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901717) (lf 1117019159881777254) (lf 8120901717) (lf 8120901717)) (node (lf 3440955) (lf 6493992579054663139336) (lf 3440955) (lf 3440955))) (node (node (lf 10537361557) (lf 7822239228152575868956) (lf 999895880608301104) (lf 10537361557)) (node (lf 12819308721) (lf 1116992771602710582) (lf 12819308721) (lf 12819308721)) (node (lf 1876069) (lf 137998641971220) (lf 1876069) (lf 1876069)) (node (lf 3359083) (lf 6051198665889813790732) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 837768496066019380) (lf 7969741118750436147220) (lf 4630618117)) (node (lf 3825606665) (lf 94564040376364) (lf 3825606665) (lf 3825606665)) (node (lf 1495239061920055308) (lf 126450951569480) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056403) (lf 138000118366250) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 1116994970222805003) (lf 7969903249436533407766) (lf 1187979)) (node (lf 1369121227842879504) (lf 918833285130944564) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531270608053633044) (lf 117656200626262) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 1103503968992739416) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 1117015862219309152) (lf 8191291207615796346916) (lf 1237015)) (node (lf 9076626847213796245654) (lf 963870381587365942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 1103483072902791176) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293511) (lf 7674593206973476683784) (lf 3293511) (lf 3293511))) (node (node (lf 10671579287) (lf 9150503880653881835548) (lf 8191327247407931654200) (lf 10671579287)) (node (lf 1613893) (lf 918836587021303866) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 1103489670912180246) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506547) (lf 6272568601973985820684) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 98963160465419) (lf 936830091722801172) (lf 188423)) (node (lf 837765199679471754) (lf 8265096202707324796972) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465223) (lf 9150548943038434689100) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 1130525564072607792) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 954875276826345483) (lf 7453250302382673575962) (lf 1140957193)) (node (lf 12282388643) (lf 918833287144243252) (lf 12282388643) (lf 12282388643)) (node (lf 65427317907527) (lf 1035951066443415642) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277083) (lf 5534689829625983565832) (lf 3277083) (lf 3277083))) (node (node (lf 5973155863) (lf 136348502524010) (lf 7674674288259443916838) (lf 5973155863)) (node (lf 16711622839) (lf 954863182601158710) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 1103463281961631756) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244369) (lf 7969786148149640167432) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 1026906483659063324) (lf 8191291228506517274698) (lf 2886000675)) (node (lf 1026932878448541828) (lf 8412724206189379584058) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076801099) (lf 137999044624410) (lf 61030076801099) (lf 61030076801099)) (node (lf 117656804573195) (lf 6493992581253686394892) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 548875) (lf 1116978477548142599) (lf 7674674273965792755724) (lf 548875)) (node (lf 125906229502117) (lf 8264952087519248678956) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 1117004865827602504) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 1130517866685792292) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155211) (lf 1008906381418037302) (lf 7674593214670058078230) (lf 1155211)) (node (lf 1062946280693907596) (lf 1008900881645305900) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750363153) (lf 1117004866230616140) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007277) (lf 1130525565012131902) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 117656804606038) (lf 7453250307880231714852) (lf 10134659219)) (node (lf 1098979476296204436) (lf 1035926877187555380) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426882133) (lf 1035951068054077536) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211569) (lf 7231799291609604079624) (lf 3211569) (lf 3211569))) (node (node (lf 102815008792731) (lf 6715425576528734748700) (lf 7453313361573549899818) (lf 102815008792731)) (node (lf 69823216705567) (lf 8486511180285328752694) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 1130493676355878932) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 999873890375745544) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597579) (lf 1026915279751708683) (lf 6272631656766815633428) (lf 1597579)) (node (lf 1035927981061849222) (lf 7527109346167288709164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113263389532298) (lf 123151745499208) (lf 113263389532298) (lf 113263389532298)) (node (lf 679987) (lf 1130514568285077542) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 963872580610506763) (lf 8781478923887937257494) (lf 112711552835717)) (node (lf 12819243183) (lf 819754094268170292) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 9150611997831264501844) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 134705073340486) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 136347495645195) (lf 7969849213937586257956) (lf 117108525670547)) (node (lf 105015777091735) (lf 1116991671688314932) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 1103463281693196296) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211583) (lf 738665110377365512) (lf 3211583) (lf 3211583))) (node (node (lf 86321998758028) (lf 819740902544556060) (lf 8781505964177399201848) (lf 86321998758028)) (node (lf 12752191664) (lf 102260621770810) (lf 12752191664) (lf 12752191664)) (node (lf 1603336999258325028) (lf 1103500665894404116) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506539) (lf 6789068428839538032652) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9463472261) (lf 954862086109429812) (lf 792714902975676436) (lf 9463472261)) (node (lf 1400875) (lf 94565114118188) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8456585288) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 1130525563669954602) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 116553870278667) (lf 8781623039076013375510) (lf 1695889)) (node (lf 1450157) (lf 1008905279020531764) (lf 1450157) (lf 1450157)) (node (lf 117112149942421) (lf 9150593984532266614870) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 5460866824533992112136) (lf 3293455) (lf 3293455))) (node (node (lf 118209782145171) (lf 1035953267681312868) (lf 6789167522324991524902) (lf 118209782145171)) (node (lf 3825655861) (lf 1035927976699035702) (lf 3825655861) (lf 3825655861)) (node (lf 1558295504352788506) (lf 1103489669972656136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162443) (lf 6494019600652427411464) (lf 3162443) (lf 3162443))) (node (node (lf 14966579351) (lf 8412670146501176623132) (lf 972885277557702724) (lf 14966579351)) (node (lf 55531042086981) (lf 954865382698156090) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 1130514567211335702) (lf 15504007335) (lf 15504007335)) (node (lf 3408249) (lf 7453160222693544607756) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1237127) (lf 98965107228724) (lf 7969930269934786052116) (lf 1237127)) (node (lf 24741897609229) (lf 9150539918246993887276) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1035940071327088716) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 134702523007032) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 1026932871938015243) (lf 882790194058133530) (lf 5435957257)) (node (lf 6863008549520194945170) (lf 954862083089530932) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110882003) (lf 1035953265466703962) (lf 122610110882003) (lf 122610110882003)) (node (lf 3440925) (lf 6493920521460625080328) (lf 3440925) (lf 3440925))) (node (node (lf 5973155849) (lf 8456585227) (lf 7969849215037097885734) (lf 5973155849)) (node (lf 34638576115739) (lf 954863183674900534) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926440472734) (lf 1130493675819008012) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424597) (lf 7453313342881852227592) (lf 3424597) (lf 3424597))) (node (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 1008908579568877626) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630363545428901930) (lf 1130525562596212762) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 810733698323546123) (lf 738667309400621068) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742494416699403) (lf 6051207677487115059220) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 9150395803058917769260) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663051) (lf 1026937269984591944) (lf 1663051) (lf 1663051)) (node (lf 1958097) (lf 1130525563267301412) (lf 1958097) (lf 1958097))) (node (node (lf 1155085) (lf 100062672109579) (lf 6494019608349008805910) (lf 1155085)) (node (lf 3288719403) (lf 1026915280154820652) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 9150548947436481200212) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523735103) (lf 1103496271069052996) (lf 8523735103) (lf 8523735103))) (node (node (lf 10403111059) (lf 1008923970718318603) (lf 7010555471708161441828) (lf 10403111059)) (node (lf 31339772698647) (lf 8412724202890844700724) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 1035953265735155812) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424565) (lf 8191029983444245594120) (lf 3424565) (lf 3424565))) (node (node (lf 837756402579759242) (lf 810733700873879580) (lf 7969822198936891752496) (lf 837756402579759242)) (node (lf 96114251522628260181950494) (lf 1026920777712959542) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913024067) (lf 1103478675661520916) (lf 6913024067) (lf 6913024067)) (node (lf 3424613) (lf 8781559980984648679432) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 94567328989228) (lf 738671707447132180) (lf 7158066364012550996100)) (node (lf 3825524773) (lf 8264979109117012951084) (lf 3825524773) (lf 3825524773)) (node (lf 44535388921925) (lf 1035951066443415624) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 1130522264866586662) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 102263910252602) (lf 882787995034877974) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 819754095341912116) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1035944470984310868) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 1103500669518282826) (lf 3514795) (lf 3514795))) (node (node (lf 117110136348821) (lf 9329164378) (lf 7969876235535350530084) (lf 117110136348821)) (node (lf 105015642841239) (lf 837769592289312822) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570708) (lf 1130488177992351752) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3547567) (lf 8191093033839028895752) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 837755301054070812) (lf 7969876246530466807864) (lf 6375596059)) (node (lf 5033746499) (lf 102261695512634) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 1130488178931875862) (lf 125909316706469) (lf 125909316706469)) (node (lf 3285391) (lf 7453151215494289850380) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 963869285632622644) (lf 7674674278363839266836) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 918828888023990316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697860) (lf 8486457149184428113996) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007253) (lf 1130511270421233712) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 123154362794056) (lf 7969732114849716273178) (lf 1302663)) (node (lf 3691421747) (lf 1116991671688036404) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 9150611998930776129622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277079) (lf 6272523563778688778248) (lf 3277079) (lf 3277079))) (node (node (lf 963870385950048390) (lf 1117018061242564708) (lf 7453277330577507614758) (lf 963870385950048390)) (node (lf 8120639543) (lf 7822338321638029361206) (lf 8120639543) (lf 8120639543)) (node (lf 69825498701911) (lf 1130514566271811592) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293515) (lf 7453250292487068925960) (lf 3293515) (lf 3293515))) (node (node (lf 1286289) (lf 954848891365916700) (lf 8781623064364780814404) (lf 1286289)) (node (lf 125907840311491) (lf 9150548933142830039098) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 1130534358420930582) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539321) (lf 6125012663782550487052) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4899086345) (lf 837769595577647158) (lf 7010456384819777716246) (lf 4899086345)) (node (lf 1351104630041640972) (lf 8412679162496524402732) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 8486511192379956658252) (lf 7449862223) (lf 7449862223)) (node (lf 16577781975) (lf 1130517868027969592) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456909) (lf 1117004867103031372) (lf 7010510435711887654948) (lf 11879456909)) (node (lf 1387139475112869908) (lf 954862084163272756) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804250415255) (lf 126450951569498) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260711) (lf 666607516339306504) (lf 3260711) (lf 3260711))) (node (node (lf 1261056277933621256) (lf 136348771008632) (lf 7969876236634862157862) (lf 1261056277933621256)) (node (lf 1414164371814629402) (lf 8412679167994082541622) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609909481630) (lf 1130504670935449612) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359063) (lf 8781478916191355863048) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 1026906485403975708) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 9150620990736868098106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941709) (lf 1130496975964553252) (lf 1941709) (lf 1941709)) (node (lf 819740903416971292) (lf 8191093036038052151308) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1335429) (lf 837764092583575559) (lf 7010438369321756573716) (lf 1335429)) (node (lf 1026919682631049348) (lf 7896026213243641315372) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829979607107) (lf 116556688949320) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941681) (lf 1103478676869480486) (lf 1941681) (lf 1941681))) (node (node (lf 81000834017446539126980612) (lf 1116992772475125814) (lf 792716002487304214) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1035922480751755308) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 116556688998484) (lf 15101206733) (lf 15101206733)) (node (lf 1040505) (lf 1103503967650562116) (lf 1040505) (lf 1040505))) (node (node (lf 14161240211) (lf 117656200593419) (lf 7969786163542802956324) (lf 14161240211)) (node (lf 65425170161703) (lf 1008905281033994292) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 125352782151780) (lf 66526963769429) (lf 66526963769429)) (node (lf 3359031) (lf 7674539163777948139528) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 9150395794262824747036) (lf 7674728336952530599984) (lf 15944730714125)) (node (lf 12819292335) (lf 9150620988537844842550) (lf 12819292335) (lf 12819292335)) (node (lf 15369789603) (lf 1103486372243030036) (lf 15369789603) (lf 15369789603)) (node (lf 3359079) (lf 8191327221019652587528) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 94567060717612) (lf 6494001592850987663380) (lf 2483101701)) (node (lf 3825524745) (lf 837764097147093036) (lf 3825524745) (lf 3825524745)) (node (lf 1495239061920104516) (lf 1035953265466703944) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023651) (lf 1130500274902138922) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 1035930178205564986) (lf 936831191234428950) (lf 385041)) (node (lf 8781505959783715651750) (lf 8264979113515059462196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369477) (lf 1008923970718351446) (lf 48933972369477) (lf 48933972369477)) (node (lf 3244301) (lf 1103500669920936016) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248530) (lf 1035951066443415563) (lf 972867685371658276) (lf 954862087519248530)) (node (lf 135801968320663) (lf 9150422830154240180278) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007638) (lf 1130494775062216712) (lf 136354476007638) (lf 136354476007638)) (node (lf 3162439) (lf 6789149491433807593480) (lf 3162439) (lf 3162439))) (node (node (lf 1302683) (lf 1035913683047874588) (lf 999900278654812216) (lf 1302683)) (node (lf 14161584323) (lf 8265060181606887161914) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 1130500273559961622) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359091) (lf 8781316788803793485836) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 1008905281906409524) (lf 882786895523250196) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 918828889097732140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 963882476483821644) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147495) (lf 1103496269726875696) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 136348502523976) (lf 8191102050933888303130) (lf 1695903)) (node (lf 12550840499) (lf 918833286070501428) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721031) (lf 1117010363385987158) (lf 52232775721031) (lf 52232775721031)) (node (lf 3424537) (lf 630578719320277000) (lf 3424537) (lf 3424537))) (node (node (lf 3825393685) (lf 1117019159478976523) (lf 7010591501604692099110) (lf 3825393685)) (node (lf 8120639541) (lf 918834386655871030) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451407) (lf 1130522262853320712) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457357) (lf 7231916385199915925512) (lf 3457357) (lf 3457357))) (node (node (lf 123155906789520) (lf 8486466129995403804700) (lf 972891874627551302) (lf 123155906789520)) (node (lf 125907840311429) (lf 1035930175722438714) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711999717) (lf 1130500273828397082) (lf 16711999717) (lf 16711999717)) (node (lf 3359103) (lf 7010456379322219577356) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79174032212100) (lf 954863185621057590) (lf 6493992586751244533782) (lf 79174032212100)) (node (lf 95119232770189) (lf 963864886713696300) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 8486529206778466173004) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 1103512762938409016) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 1008922873824018516) (lf 7674593222366639472676) (lf 14026940553)) (node (lf 101716973740197) (lf 8265105214304626065460) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917878962176150) (lf 8456585306) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3457321) (lf 8781316786604770230280) (lf 3457321) (lf 3457321))) (node (node (lf 50031738724379) (lf 7527046286976412385308) (lf 7969903258232626429990) (lf 50031738724379)) (node (lf 105015911211163) (lf 963870384271835190) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338129) (lf 1130517865075179532) (lf 6510338129) (lf 6510338129)) (node (lf 3359067) (lf 7453367386077380771848) (lf 3359067) (lf 3359067))) (node (node (lf 3557138469) (lf 85770363551772) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 1116994970625966138) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 1130504672546062372) (lf 15906480301) (lf 15906480301)) (node (lf 85771235688476) (lf 8191102043237306908684) (lf 85771235688476) (lf 85771235688476)))))) (node (node (node (node (node (lf 548869) (lf 85771235835932) (lf 7969786150348663422988) (lf 548869)) (node (lf 125905692565667) (lf 7822230229749414133804) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 1026932871938015304) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538181550126) (lf 137999715713060) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 221195) (lf 100064886997046) (lf 6789149499130388987926) (lf 221195)) (node (lf 130303739076749) (lf 1116987273641672748) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 1035940072937799756) (lf 44535523156041) (lf 44535523156041)) (node (lf 1121531563521802424) (lf 1130514569895690302) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1543675923) (lf 1117009263874179083) (lf 6789167521225479897124) (lf 1543675923)) (node (lf 1098979476296319124) (lf 963869284760207412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 1026943868799320160) (lf 1777753) (lf 1777753)) (node (lf 3457325) (lf 6493929528659879837704) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897477251082) (lf 774704904928591900) (lf 7453277332776530870314) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 1116992771199811638) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 1130485979774369812) (lf 15101321425) (lf 15101321425)) (node (lf 3539291) (lf 909801896486158344) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597575) (lf 94567328858156) (lf 8781325800401094754324) (lf 1597575)) (node (lf 127005875298467) (lf 9150404810258172526636) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 117654858416200) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 1130511269750145062) (lf 974899) (lf 974899))) (node (node (lf 112711552868493) (lf 918836587893719098) (lf 7674674279463350894614) (lf 112711552868493)) (node (lf 7449600047) (lf 7527091336166825705524) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1008922873220038740) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 138002668585030) (lf 3195139) (lf 3195139))) (node (node (lf 5704687637) (lf 126450683035659) (lf 7969822192339821985828) (lf 5704687637)) (node (lf 101717107957927) (lf 1035926877456089140) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 136347898544234) (lf 6510288969) (lf 6510288969)) (node (lf 3473723) (lf 6789140484234552836104) (lf 3473723) (lf 3473723))) (node (node (lf 10537361549) (lf 7896026204447548293148) (lf 7969903263730184568880) (lf 10537361549)) (node (lf 1564857) (lf 918836583665827898) (lf 1564857) (lf 1564857)) (node (lf 195719848542276) (lf 1130514567077117972) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391851) (lf 6124985642184786214924) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 98965106786356) (lf 6494019607249497178132) (lf 2483200005)) (node (lf 1333096278577676296) (lf 1008900880974020652) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 114912724082885) (lf 1117019159478976584) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 1130514568553513002) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 1116994971498381370) (lf 8191264178321450680342) (lf 1187975)) (node (lf 11879702701) (lf 954862082686779444) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522401300) (lf 8412724221582542372950) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211535) (lf 1130525566756962392) (lf 3211535) (lf 3211535))) (node (node (lf 5838725143) (lf 123154363039840) (lf 8191327236412815376420) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 100061598515254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 1130504670667014152) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3342663) (lf 7969741112153366380552) (lf 3342663) (lf 3342663))) (node (node (lf 12819095707) (lf 918820094346887196) (lf 8781650079365475319864) (lf 12819095707)) (node (lf 46734412161093) (lf 7896161328929044070458) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 1130511268676403222) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539315) (lf 6493929530858903093260) (lf 3539315) (lf 3539315)))) (node (node (node (lf 319495) (lf 98965375500340) (lf 972858889278636052) (lf 319495)) (node (lf 1417261) (lf 8412670155297269645356) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 963882478899740748) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 1130534360165761072) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 963882479503720524) (lf 8191120065332397817882) (lf 3288473613)) (node (lf 12282388627) (lf 9150503893848021368884) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 123152416637018) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 6051198663690790535176) (lf 3293467) (lf 3293467))) (node (node (lf 3825377289) (lf 136347495776267) (lf 7969822193439333613606) (lf 3825377289)) (node (lf 16711622837) (lf 8265096208204882935862) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162959) (lf 1130484879725854732) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342673) (lf 8781442887394336833544) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 85769021243420) (lf 8191327260602071187536) (lf 11208532131)) (node (lf 1026937276495052932) (lf 8486511182484352008250) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 1130514567479771162) (lf 61030076604459) (lf 61030076604459)) (node (lf 123154362793995) (lf 6789140486433576091660) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 8191183108030599725068) (lf 286739)) (node (lf 125905692565637) (lf 8412526040109193527340) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460473106039095364) (lf 112158642372680) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407076245678) (lf 1103500666968145956) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269899) (lf 1026920779659116598) (lf 7969741119849947774998) (lf 1269899)) (node (lf 1062944631225090188) (lf 9150593961442522431532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 963886874530332756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16779215084) (lf 1130534361105285182) (lf 16779215084) (lf 16779215084))) (node (node (lf 10403094675) (lf 117653784674315) (lf 7969759141945038684196) (lf 10403094675)) (node (lf 1499191) (lf 98963160776756) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1117015860944126048) (lf 5973401685) (lf 5973401685)) (node (lf 3309873) (lf 675614715594063880) (lf 3309873) (lf 3309873))) (node (node (lf 102814874558611) (lf 810733699665920028) (lf 7453367404769078444074) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 1008906379203444790) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 1103473178103300116) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 1071931485487415304) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 1026915282369413164) (lf 6493992585651732906004) (lf 1335443)) (node (lf 1035927981531652230) (lf 7822257251347178405932) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112163810721930) (lf 136347495645256) (lf 112163810721930) (lf 112163810721930)) (node (lf 1666396739890462770) (lf 1103496269055787046) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552966797) (lf 963872584167505978) (lf 7969849206241004863510) (lf 112711552966797)) (node (lf 16040468655) (lf 8264961099116549947444) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 1026937271729553492) (lf 14430150867) (lf 14430150867)) (node (lf 3318163) (lf 138003608223814) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283283) (lf 136348770959450) (lf 882795691616272420) (lf 117110136283283)) (node (lf 101717107859607) (lf 98964503085108) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043093) (lf 1130484879457419272) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277119) (lf 7453223270889304653832) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 837755297430192156) (lf 882806686732550200) (lf 1302559)) (node (lf 1597507) (lf 1008908577555415098) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 1103503964429336596) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539307) (lf 7010429357724455305228) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000343173) (lf 954862082686615563) (lf 7969786154746709934100) (lf 10000343173)) (node (lf 58827831877675) (lf 1116987273641525292) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 136347898544200) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056518695862450) (lf 1130534359763107882) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302667) (lf 117656804573256) (lf 6272631660065350516762) (lf 1302667)) (node (lf 11879686289) (lf 1026919677798449204) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 1008923972731666518) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326223) (lf 5682227753418909384712) (lf 3326223) (lf 3326223))) (node (node (lf 118209782210711) (lf 1035953265466703883) (lf 7010528451209908797478) (lf 118209782210711)) (node (lf 3825655861) (lf 100062672257078) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1130511267736879112) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 6789167505832317108232) (lf 3195211) (lf 3195211))) (node (node (lf 14966841503) (lf 8486457122796149047324) (lf 999906875724578884) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 963872580879171642) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 1130517865746268182) (lf 16577847527) (lf 16577847527)) (node (lf 3424633) (lf 7674521151578461880332) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 98964502642699) (lf 8191327227616722354196) (lf 1368199)) (node (lf 26941055082509) (lf 954857687458938924) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1117004865827717196) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 138001057890360) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 1035940071326973963) (lf 6272640672762163413028) (lf 5436219409)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 125351439925338) (lf 119311441748119) (lf 119311441748119)) (node (lf 3490077) (lf 6789068426640514777096) (lf 3490077) (lf 3490077))) (node (node (lf 1261038683465875464) (lf 9329164394) (lf 8781505954281794551846) (lf 1261038683465875464)) (node (lf 34638576050203) (lf 954863185017077814) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340830) (lf 1130494775330652172) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473749) (lf 7674674271766769500168) (lf 3473749) (lf 3473749))) (node (node (lf 11476983971) (lf 1008892086894460956) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 9150611983537613340730) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630361895557480490) (lf 1130534358689366042) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 810733704162213916) (lf 7453223273088327909388) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1106053) (lf 810742500255236140) (lf 6124994653782087483412) (lf 1106053)) (node (lf 1026915284114751620) (lf 810742499382820908) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 1035944469373550664) (lf 50032947060803) (lf 50032947060803)) (node (lf 1958065) (lf 1103512761596231716) (lf 1958065) (lf 1958065))) (node (node (lf 42334217805837) (lf 100064887128118) (lf 7010528442413815775254) (lf 42334217805837)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 963886876946251860) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523604031) (lf 1130517868833275972) (lf 8523604031) (lf 8523604031))) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 7231916400593078714404) (lf 12013723795)) (node (lf 34638307680295) (lf 8486511179185817124916) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401673) (lf 9150621013826612281444) (lf 5973401673) (lf 5973401673)) (node (lf 3473717) (lf 6272586614173472079880) (lf 3473717) (lf 3473717))) (node (node (lf 837755303000948874) (lf 8412526031313100505116) (lf 8781478938181588418608) (lf 837755303000948874)) (node (lf 12819325111) (lf 9150611981338590085174) (lf 12819325111) (lf 12819325111)) (node (lf 6913024035) (lf 1130500273425743892) (lf 6913024035) (lf 6913024035)) (node (lf 3457381) (lf 7969930263337716285448) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 1116987274648551468) (lf 7674584206371291693076) (lf 1089541)) (node (lf 2617548809) (lf 8412553061706957799468) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921869) (lf 123152416637000) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 1103503965637296166) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980976582794) (lf 1008908580441292858) (lf 7453367393773962166294) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 9150404814656219037748) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 1117009263874359380) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 1130522267282505802) (lf 3383707) (lf 3383707))) (node (node (lf 117110136283269) (lf 1026943869403299936) (lf 8191237164420267802660) (lf 117110136283269)) (node (lf 105015642742935) (lf 8264979114614571089974) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687700) (lf 1103472077786349576) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178821) (lf 8781388844198808289288) (lf 3178821) (lf 3178821))) (node (node (lf 4228112407) (lf 918820090991411228) (lf 8191237175415384080440) (lf 4228112407)) (node (lf 5570617411) (lf 1116994970222919738) (lf 5570617411) (lf 5570617411)) (node (lf 15906676933) (lf 1130493676490096662) (lf 15906676933) (lf 15906676933)) (node (lf 3309935) (lf 7674512144379207122956) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074117765) (lf 98962086723595) (lf 7969822183543728963604) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 8265060173910305767468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 936861435992506508) (lf 954875278302806092) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007221) (lf 134701986136112) (lf 2007221) (lf 2007221))) (node (node (lf 1433735) (lf 125353386082376) (lf 6272640667264605274138) (lf 1433735)) (node (lf 3959857203) (lf 98964502806580) (lf 3959857203) (lf 3959857203)) (node (lf 1098995421161226388) (lf 1026938371241181270) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293463) (lf 6493884492663606050824) (lf 3293463) (lf 3293463))) (node (node (lf 963870386419851398) (lf 125352782102539) (lf 7969786164642314584102) (lf 963870386419851398)) (node (lf 8120639543) (lf 918834385582129206) (lf 8120639543) (lf 8120639543)) (node (lf 53332690001951) (lf 1103496267042521096) (lf 53332690001951) (lf 53332690001951)) (node (lf 3342667) (lf 7674611221371986198536) (lf 3342667) (lf 3342667))) (node (node (lf 15100780689) (lf 963856088204754972) (lf 936859778536783942) (lf 15100780689)) (node (lf 125908377182403) (lf 963872583295090746) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 1130493676758532122) (lf 135805726941351) (lf 135805726941351)) (node (lf 3187075) (lf 6272586616372495335436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 598025) (lf 100064618414134) (lf 8191048005539336503318) (lf 598025)) (node (lf 97318390292645) (lf 8486466138791496826924) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 1008918473831350348) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 1103500668310323256) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940557) (lf 112159515197516) (lf 7231871364596804927524) (lf 14026940557)) (node (lf 11363446580124630417428) (lf 9150539922645040398388) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631447) (lf 1117019159478976602) (lf 122609976631447) (lf 122609976631447)) (node (lf 3309863) (lf 7674512142180183867400) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 6641602571436743295004) (lf 936839987327451174) (lf 1269787)) (node (lf 1414164371814563866) (lf 8486466144289054965814) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3408215) (lf 855758700689211400) (lf 3408215) (lf 3408215))) (node (node (lf 15235113123) (lf 1035913683316555804) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 1035930177333149754) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 1103478676735262756) (lf 1941677) (lf 1941677)) (node (lf 837755296490422283) (lf 8781388846397831544844) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 1597573) (lf 837764098019508268) (lf 675621312663830548) (lf 1597573)) (node (lf 1368103) (lf 819749696221659180) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 117653784674376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1712305) (lf 1130500274633703462) (lf 1712305) (lf 1712305))) (node (node (lf 81000834017453136398098442) (lf 100064618856502) (lf 7969786155846221561878) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 1116987273641803820) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 8412724220483030745172) (lf 14027432081) (lf 14027432081)) (node (lf 1040481) (lf 1130525565414785092) (lf 1040481) (lf 1040481))) (node (node (lf 7748434236364146507923) (lf 123151745499147) (lf 7010591500505180471332) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 8486529193584326639668) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 1117018060370149476) (lf 6510288981) (lf 6510288981)) (node (lf 3408183) (lf 7969687068957837836296) (lf 3408183) (lf 3408183))) (node (node (lf 156132597514260) (lf 810733703289798684) (lf 7969876242132420296752) (lf 156132597514260)) (node (lf 12819292319) (lf 1035927978309894198) (lf 12819292319) (lf 12819292319)) (node (lf 15504007363) (lf 1130507970007253012) (lf 15504007363) (lf 15504007363)) (node (lf 3408231) (lf 8781623031379431981064) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 94567329153068) (lf 6789149498030877360148) (lf 4630585349)) (node (lf 3825606693) (lf 918828887084433452) (lf 3825606693) (lf 3825606693)) (node (lf 12248998395249496195084) (lf 125351439925320) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023635) (lf 1130504672948715562) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 102263641948218) (lf 972859988790263830) (lf 647185)) (node (lf 1450033) (lf 837768493851426868) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1026938369496268886) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260685) (lf 1130522267685158992) (lf 3260685) (lf 3260685))) (node (node (lf 954862087049461892) (lf 123154631311456) (lf 999889283538534436) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 837769594705231926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007636) (lf 1130496974085505032) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211591) (lf 7231871349203642138632) (lf 3211591) (lf 3211591))) (node (node (lf 1302679) (lf 1116978477548503068) (lf 7674755362948341383224) (lf 1302679)) (node (lf 15235326147) (lf 8486421110491804434490) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1103483073842315286) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391859) (lf 5682272791614206427148) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 1026919677798285323) (lf 7674728321559367811092) (lf 13221798021)) (node (lf 783720904639398026) (lf 9150503889449974857772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062963875027648652) (lf 8265105227498765598796) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147479) (lf 1130517867491098672) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 136348770959432) (lf 6494019610548032061466) (lf 1695919)) (node (lf 12148170915) (lf 8265060178308352278580) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 117656200757334) (lf 52232775720983) (lf 52232775720983)) (node (lf 3490073) (lf 7453115184498247565320) (lf 3490073) (lf 3490073))) (node (node (lf 5972877333) (lf 1117019160754192486) (lf 7231952430489609371686) (lf 5972877333)) (node (lf 991289) (lf 9150503894947532996662) (lf 991289) (lf 991289)) (node (lf 69825364418639) (lf 1103503963624030216) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490125) (lf 792708305905909768) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 9150548916650155622428) (lf 999913472794427462) (lf 1335331)) (node (lf 125908377182341) (lf 102261695660090) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040039) (lf 1130504671874973722) (lf 2040039) (lf 2040039)) (node (lf 3383707) (lf 7453178237092054122508) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9195012228) (lf 954863182198259723) (lf 6789140491931134230550) (lf 9195012228)) (node (lf 130303739125901) (lf 1008900880974168108) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1026932872340865100) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264353848) (lf 1130534360702631992) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1450129) (lf 1008922874092453972) (lf 7969741127546529169444) (lf 1450129)) (node (lf 101716973740181) (lf 8412679166894570913844) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 136347898544218) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195179) (lf 5682272789415183171592) (lf 3195179) (lf 3195179))) (node (node (lf 50031738740763) (lf 7822194192156302082076) (lf 7969930279830390702118) (lf 50031738740763)) (node (lf 1126004372998078634) (lf 1008906378532306998) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288977) (lf 1103500665357533196) (lf 6510288977) (lf 6510288977)) (node (lf 3391835) (lf 7674728314962298044424) (lf 3391835) (lf 3391835))) (node (node (lf 6778363941) (lf 1116978477951549468) (lf 6778363941) (lf 6778363941)) (node (lf 40136939708425) (lf 954875276826345544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1103486373316771876) (lf 1957999) (lf 1957999)) (node (lf 954848891969896476) (lf 7453250294686092181516) (lf 954848891969896476) (lf 954848891969896476)))))) (node (node (node (node (node (lf 155659) (lf 1008892087766876188) (lf 7231952416195958210572) (lf 155659)) (node (lf 125906229436579) (lf 7896017206044386557996) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 1035940071326974024) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361574202983892762670) (lf 1130514568150859812) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 352267) (lf 1008906381149601846) (lf 7231871356900223533078) (lf 352267)) (node (lf 792728653582860428) (lf 94566456442924) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 1117004865827848268) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056379) (lf 1130517868430622782) (lf 2056379) (lf 2056379))) (node (node (lf 1812111379) (lf 1117009265149542484) (lf 7010528450110397169700) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 1008905279020679220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 1035951066711900256) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522861) (lf 6789077433839769534472) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897410068490) (lf 9150359765465805717532) (lf 7969786166841337839658) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 100064014581814) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272273) (lf 1130488178797658132) (lf 15101272273) (lf 15101272273)) (node (lf 3277151) (lf 936823494653034504) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204363) (lf 1008900883859898412) (lf 6125012668180596998164) (lf 1204363)) (node (lf 819750800901554310) (lf 819749698637578284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 927853687049044106) (lf 1117010363385823304) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 134701315047462) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 954865381221548043) (lf 7969822184643240591382) (lf 95118293049477)) (node (lf 11879702699) (lf 7822239241346715402292) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 8486529211176512684116) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 134704670638150) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 7114276875) (lf 8191183121224739258404) (lf 46732801187861)) (node (lf 101717107957911) (lf 9150620987438333214772) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 1103458883646619656) (lf 8120967257) (lf 8120967257)) (node (lf 3506491) (lf 7010501413119470108680) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 8412535038512355262492) (lf 7969930285327948841008) (lf 86322065875085)) (node (lf 1564849) (lf 954865381221662778) (lf 1564849) (lf 1564849)) (node (lf 195719848542244) (lf 1103496267847827476) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441003) (lf 6272559594774731063308) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 98960878764043) (lf 7969759133148945661972) (lf 4630683653)) (node (lf 1333096279248781320) (lf 1026915279751938092) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 114912724082829) (lf 126452293746760) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 1130517867088445482) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 102263910547514) (lf 8191291199919214952470) (lf 1302673)) (node (lf 1450159) (lf 963869282075738164) (lf 1450159) (lf 1450159)) (node (lf 119311307530437) (lf 8486511197877514797142) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 1130534362850115672) (lf 3244303) (lf 3244303))) (node (node (lf 5838921751) (lf 123153758814219) (lf 8781650068370359042084) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 1008906378532159542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 1103486371437723656) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457353) (lf 8191102041038283653128) (lf 3457353) (lf 3457353))) (node (node (lf 14966579355) (lf 7896161312436369653788) (lf 882809985267433534) (lf 14966579355)) (node (lf 55530505183301) (lf 954865381624414266) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 134700241305622) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3252619) (lf 6789077436038792790028) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 1116991671687872523) (lf 999880487445512212) (lf 581639)) (node (lf 26941055131685) (lf 8486457131592242069548) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1008918473160212556) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 1103486374658949176) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 112156226453515) (lf 8191183115727181119514) (lf 5435957261)) (node (lf 12550824099) (lf 918833288486420532) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1117015860944044122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3375389) (lf 6124985639985762959368) (lf 3375389) (lf 3375389))) (node (node (lf 5972860937) (lf 136348770959466) (lf 8191183122324250886182) (lf 5972860937)) (node (lf 136351858475188) (lf 8412670160794827784246) (lf 136351858475188) (lf 136351858475188)) (node (lf 123710025162911) (lf 1130485979237498892) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375445) (lf 7231952413996934955016) (lf 3375445) (lf 3375445))) (node (node (lf 11476967587) (lf 1116978477548650524) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 1008908578226700346) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098570) (lf 1130517866014703642) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 774704907143184412) (lf 7010501415318493364236) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548883) (lf 85771236130844) (lf 8781532961585907662860) (lf 548883)) (node (lf 125906229436549) (lf 8486313016404165951532) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101460469257547055112) (lf 963886874261880904) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1958125) (lf 1130522264732368932) (lf 1958125) (lf 1958125))) (node (node (lf 1400971) (lf 1035927978913873974) (lf 8191102048734865047574) (lf 1400971)) (node (lf 1062946280693858444) (lf 1008900882987483180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396576851988690042896) (lf 8265105231896812109908) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800687) (lf 134703328313412) (lf 8523800687) (lf 8523800687))) (node (node (lf 12013707411) (lf 117657073041494) (lf 8191120070829955956772) (lf 12013707411)) (node (lf 34638441930791) (lf 1116991671688183860) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 123153758896224) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375413) (lf 7674521149379438624776) (lf 3375413) (lf 3375413))) (node (node (lf 6862900449933387776138) (lf 7527082315773431414812) (lf 8781532978078582079530) (lf 6862900449933387776138)) (node (lf 11732696719070832476190) (lf 9150593966940080570422) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181475939) (lf 1130494775867523092) (lf 7181475939) (lf 7181475939)) (node (lf 3375461) (lf 7674755336560062316552) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 1035922479140667403) (lf 6789140490831622602772) (lf 1597587)) (node (lf 8486322024707295297670) (lf 7896044227642150830124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113263322349706) (lf 8456454216) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023669) (lf 1130517866820010022) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 102263641817146) (lf 8191210135125922136086) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 8412535051706494795828) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1035944469642133588) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 138004682096710) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626117) (lf 8456454151) (lf 7453367401470543560740) (lf 99516339626117)) (node (lf 135802102669479) (lf 1116991672091082804) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 1103464381204840456) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309887) (lf 7674584199774221926408) (lf 3309887) (lf 3309887))) (node (node (lf 2080595991) (lf 837755299711893532) (lf 7453367412465659838520) (lf 2080595991)) (node (lf 4765294659) (lf 1026922976333332538) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 1130525562193559572) (lf 15369789637) (lf 15369789637)) (node (lf 3162479) (lf 7231790286609372577804) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074084997) (lf 954862086377865268) (lf 7231952420594004721684) (lf 11074084997)) (node (lf 58827831894059) (lf 94566456295468) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 954875277229064268) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 1130504673351368752) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 9060433992) (lf 6493992588950267789338) (lf 1433739)) (node (lf 1450129) (lf 1035926877187407924) (lf 1450129) (lf 1450129)) (node (lf 1098997070630109380) (lf 8486529212276024311894) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211543) (lf 6051162634893771505672) (lf 3211543) (lf 3211543))) (node (node (lf 819742003734659206) (lf 1117018060974129252) (lf 6789194543922755797030) (lf 819742003734659206)) (node (lf 66524279136309) (lf 1116992771199664182) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690034775) (lf 134699301781512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244363) (lf 7231889363602151653384) (lf 3244363) (lf 3244363))) (node (node (lf 1302685) (lf 954848890023739420) (lf 7969930296323065118788) (lf 1302685)) (node (lf 97926681079912863791333380) (lf 8265105217603160948794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 1130522263792844822) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 8191029985643268849676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 837769595309211702) (lf 8781623037976501747732) (lf 1122313)) (node (lf 1351106279510458404) (lf 963864884297777196) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 112158642487372) (lf 6375989319) (lf 6375989319)) (node (lf 16712130775) (lf 1130514569493037112) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 112157300195339) (lf 6494001601647080685604) (lf 9731940489)) (node (lf 31339638464533) (lf 8412670159695316156468) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653084887) (lf 1117018059967332442) (lf 135804653084887) (lf 135804653084887)) (node (lf 3522845) (lf 7010429355525432049672) (lf 3522845) (lf 3522845))) (node (node (lf 1261056277933637652) (lf 136348502573176) (lf 882796791127900198) (lf 1261056277933637652)) (node (lf 32439015923739) (lf 963870381855916086) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269275294) (lf 1130496974353940492) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490133) (lf 7969822176946659196936) (lf 3490133) (lf 3490133))) (node (node (lf 12013854883) (lf 8486529180390187106332) (lf 12013854883) (lf 12013854883)) (node (lf 56630687883331) (lf 1026922978078392378) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355938164155175485482) (lf 1103473179177041956) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 819740903148535836) (lf 7674584201973245181964) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 1138821) (lf 819749699241558060) (lf 6272568606372032331796) (lf 1138821)) (node (lf 1026919682161262724) (lf 6863008545114027376684) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 116555346772040) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040730801) (lf 1130534359360454692) (lf 16040730801) (lf 16040730801))) (node (node (lf 80999653353768227677749252) (lf 1116992772206690358) (lf 7453250300183650320406) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1026915281496997932) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 1008922871206723668) (lf 14027448525) (lf 14027448525)) (node (lf 69826438225983) (lf 1103500669115629636) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161207443) (lf 117657073172566) (lf 792723699068698660) (lf 14161207443)) (node (lf 30239992635415) (lf 1008905279691817012) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 1035953267077333092) (lf 8120901719) (lf 8120901719)) (node (lf 3506485) (lf 7231817306008113594376) (lf 3506485) (lf 3506485))) (node (node (lf 837756402512576650) (lf 8486313007608072929308) (lf 7969849220534656024624) (lf 837756402512576650)) (node (lf 12819325103) (lf 1026920779055136822) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 1103483073708097556) (lf 15504023779) (lf 15504023779)) (node (lf 3506533) (lf 8191291192222633558024) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 1116987273641295883) (lf 7969732111551181389844) (lf 872488965)) (node (lf 3825606695) (lf 837764095804915756) (lf 3825606695) (lf 3825606695)) (node (lf 42336231399437) (lf 1117015860944044104) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 1130525563401519142) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980775231620) (lf 1026922978950807610) (lf 7674728322658879438870) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 819754096684089396) (lf 16040452263) (lf 16040452263)) (node (lf 963886882651390098) (lf 116556689129556) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3178765) (lf 1130525565817438282) (lf 3178765) (lf 3178765))) (node (node (lf 810733704834072708) (lf 1026943869671735392) (lf 8781532974780047196196) (lf 810733704834072708)) (node (lf 135802505322663) (lf 8486340043499488362550) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454570708) (lf 1130493675550572552) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195205) (lf 6272640657369000624136) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 954848888547246108) (lf 936849882932101176) (lf 6375596055)) (node (lf 6644359235) (lf 102263037689914) (lf 6644359235) (lf 6644359235)) (node (lf 15906676901) (lf 1130494776001740822) (lf 15906676901) (lf 15906676901)) (node (lf 3342703) (lf 7969660049559096819724) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221601413) (lf 98965375369268) (lf 8191183112428646236180) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 8412634126500250615852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 9150539935839179931724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 138000521019440) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 126452897726536) (lf 6789149501329412243482) (lf 1695879)) (node (lf 3959873587) (lf 7822338320538517733428) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070629994644) (lf 9150621006130030886998) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3326231) (lf 7010393326728413020168) (lf 3326231) (lf 3326231))) (node (node (lf 7896026205551422750854) (lf 126450951569419) (lf 8191147093527231856678) (lf 7896026205551422750854)) (node (lf 466997) (lf 8265060179407863906358) (lf 466997) (lf 466997)) (node (lf 52232909938767) (lf 1130517864806744072) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375437) (lf 7969759126551875895304) (lf 3375437) (lf 3375437))) (node (node (lf 1843357) (lf 8265105201110486532124) (lf 999910174259494982) (lf 1843357)) (node (lf 125908377247941) (lf 1008908577555562554) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 1130494776270176282) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3219847) (lf 6493947545257412608012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79174032212100) (lf 100060390408203) (lf 6125057705276382412822) (lf 79174032212100)) (node (lf 97318390292621) (lf 963864885371519020) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 9150593979034708475980) (lf 14966989007) (lf 14966989007)) (node (lf 16577650871) (lf 1103503966845255736) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187977) (lf 963886874261880843) (lf 747687702794911780) (lf 1187977)) (node (lf 1387137825643986964) (lf 954862085505450036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068439) (lf 126452293746778) (lf 135804653068439) (lf 135804653068439)) (node (lf 3375401) (lf 7969660047360073564168) (lf 3375401) (lf 3375401))) (node (node (lf 32437673631771) (lf 6715389547731715719196) (lf 972868784883286054) (lf 32437673631771)) (node (lf 1414162721943142426) (lf 963870382929657910) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018385) (lf 137998105100300) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424599) (lf 7969849198544423469064) (lf 3424599) (lf 3424599))) (node (node (lf 8338730055520019054755) (lf 9150620974244193681436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 1116994970223198266) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 1130500274499485732) (lf 15906676941) (lf 15906676941)) (node (lf 837755301926486044) (lf 6789149493632830849036) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1138823) (lf 918828887084204043) (lf 7453160227091591118868) (lf 1138823)) (node (lf 6912663591) (lf 8264961094718503436332) (lf 6912663591) (lf 6912663591)) (node (lf 99740291179273090748661770) (lf 1008923970718318664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857723101360) (lf 1103483074916057126) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 95117487743109) (lf 100064887291958) (lf 8191147084731138834454) (lf 95117487743109)) (node (lf 7449468971) (lf 94566456573996) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 8486511196778003169364) (lf 15101206673) (lf 15101206673)) (node (lf 991329) (lf 1130534361507938372) (lf 991329) (lf 991329))) (node (node (lf 1220629) (lf 123154631229530) (lf 7231952429390097743908) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1026919678201331764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865737) (lf 1117019159479009382) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424567) (lf 6125057697579801018376) (lf 3424567) (lf 3424567))) (node (node (lf 1279038238836817932) (lf 819740898920677404) (lf 936845484885590064) (lf 1279038238836817932)) (node (lf 105015911309471) (lf 1116992771199942710) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 1103489670777962516) (lf 15504007331) (lf 15504007331)) (node (lf 3424615) (lf 5534689831825006821388) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 819754097288069172) (lf 747678906701889556) (lf 1409392645)) (node (lf 3288637449) (lf 954857684640268332) (lf 3288637449) (lf 3288637449)) (node (lf 1495239061920104460) (lf 1117018059967332424) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 1130507971483648042) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 102263910383674) (lf 999881586957139990) (lf 647199)) (node (lf 3288719405) (lf 9150422829054728552500) (lf 3288719405) (lf 3288719405)) (node (lf 1531272257522516036) (lf 117654858448982) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293453) (lf 1130525566220091472) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957683957892) (lf 1117015861950873696) (lf 8191264186018032074788) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 918834384642572342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 1103478674856214536) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227975) (lf 747672309632122888) (lf 3227975) (lf 3227975))) (node (node (lf 1564831) (lf 85770363273244) (lf 7969930289725995352120) (lf 1564831)) (node (lf 14161633475) (lf 918836585679126586) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1130504671606538262) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 6051207673089068548108) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 1026919680415924276) (lf 7969876226739257507860) (lf 1105927)) (node (lf 837765199746654346) (lf 918828890439909420) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 8412679180088710447180) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 1130522265537675312) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842271574581133446) (lf 9060728904) (lf 6789167515727921758234) (lf 7600842271574581133446)) (node (lf 12148170899) (lf 8412634130898297126964) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1117010363788755030) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522841) (lf 7674476113383164837896) (lf 3522841) (lf 3522841))) (node (node (lf 3825393673) (lf 126452897923174) (lf 828753595599355942) (lf 3825393673)) (node (lf 12416639157) (lf 918834387998048310) (lf 12416639157) (lf 12416639157)) (node (lf 105784551419033653416149022) (lf 1130525561388253192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178833) (lf 7453277314084833198088) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 963856090620674076) (lf 999917870841004102) (lf 2617548835)) (node (lf 1026937276964839618) (lf 1116994970223067194) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2040037) (lf 1130507970409906202) (lf 2040037) (lf 2040037)) (node (lf 3473791) (lf 6125057699778824273932) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9664798854) (lf 963870384875814966) (lf 7969732112650693017622) (lf 9664798854)) (node (lf 97318390243469) (lf 1026915279752085548) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 9150611993433217990732) (lf 16040845519) (lf 16040845519)) (node (lf 16712130777) (lf 1130511271360757822) (lf 16712130777) (lf 16712130777))) (node (node (lf 1712273) (lf 1026937269984591883) (lf 8191102056431446442020) (lf 1712273)) (node (lf 99517816152213) (lf 8486466143189543338036) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068054) (lf 8486529217773582450784) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3309867) (lf 6051207670890045292552) (lf 3309867) (lf 3309867))) (node (node (lf 50031738707987) (lf 7895981168451274506268) (lf 8191291208715307974694) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 1026920777310224438) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457315920) (lf 1130522263121756172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440987) (lf 7969876220142187741192) (lf 3440987) (lf 3440987))) (node (node (lf 6778429477) (lf 6715425585324827770924) (lf 6778429477) (lf 6778429477)) (node (lf 48933703852103) (lf 963882476215304264) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 1130507971080994852) (lf 69826438324327) (lf 69826438324327)) (node (lf 954848888546885643) (lf 7969759128750899150860) (lf 954848888546885643) (lf 954848888546885643)))))))
set_option maxRecDepth 524288 in
private def p42201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4af2967c5ff141d4b366ed81af1b754a3604581a925194afe0ad8d8aa57b0ad434383a106524afc02592bca597377411e8ddaa59301b403b52c789ca0522962c2b500da4b0e19482268dc71ecc37152c180ee354a95fc2b500da1a1c1d0832901e201dc95ed2b31bee37ec1218d36a5674acc6a082411c9d4ace11f823d1a8939f60df80de9c07380c69b83fd1c090b2634392bc80fb1a24343807d2566022c73e82c9056a0e9c14492bd83da098a95dc5bf07ed4ae60ff8cc4859339f470b92b3059238e411a8d610096483295bc2b506854ad60d292a29cfb4acc03e827f1cca4ad46b083a5048639f295ad2b300aa01a41648076a56701f4958c3a725594abe3eb86e0a55b1a24343828b051e023c15886d2859301f434486870186032416480f105164aae14786d383ce098a03ed29b1c9a01f41d38e6504d2360c078929b1c9a0e9c732807d04d2360c04582671c2e01541d292891cfa02bc0d48db100aa059436946a38d461d7c247520b8862112c2238eaf1d3e3b040338463075e0fe49538ec908f615bc2b9857509b2482a954c7d50e754a9e23180670366030436186c70d461aa43af873f091a153c1f852a58dc21f5c36252a38d0e4a860468192a513191431c806b00da0d0c944527381de01da408c1c514fd1bce085814e8da701dc6b046b58da61ecc379407d8d0e06fc950807d06be4a2493983a080fb4a841d18e65037e01f435a86870426385c0ff8231102238e4939832907414a8603e8e7d2542084c70b823d074e3992950ce7d00fa19143188303060a016410a81e51c7208dc11d8d6100f63992939c0c9056a0aac71c92731cc94a7e0278076a53b1f743dd529b8d0e4a460479290a533111c21552218122488294bc6ad0de94a5602580768f4b1f643d252938656053a947c687251d4a46158825e8437481476442138426006c10d528f8226065a946c053015d4a2e2378eaea5131a1c06980d507414a1e93d8e16a50b1a1c941c0c7250303241d0527f80da49f615a927b83ca089a03ec5df00f920ee03682b503ca08a203ec83b149a49ec41a807c90771a6c527883b00fa49ee03a8d6080fb01f493cc6890c8218c402780510b7949de00e8031042149d6028920094ff1a1c414c08d032d1ad654b86b50d362a5235ac82924ea1ad453f8a970c8618e4318854d0ab229cc2978685065613f2414c82924eb29fc54b8a890aa21ad635a8ec890531a1c41481d1074120a606482b50556399471c882924e708e403f8d609f273e4c39052718ca614b434241f183de07c432640a381461172937c17b033949b63e587118fb21c42934c65524d1139e33383ed09cd49a616c8304a4bb19c432783630d0949569128032a49f193c256852d0266134238dc7dd0e353e4e3ee870e905b129c26047db828e0c823dfc7bf0c591dee24e861e8ed71bac36ec7cf0ed51ad654b869d1512075c4c086b5038e20b453f819123da043492a924f152a193c35a81750a9a160c2688a65094e048c2a3819d0ef61f7437346b58d6a4952359c6b30db91ad6414882d0fb62a5c34d8a950d6a29cc2b28567249a17745488a4700ea29fc414882d0b0a076430f807f0be6295c549842b082e17fc7c946b58d6a29fa8bcc0750a2a3c4235aca970d362a54327854d0956075c4c09179146a05ec92e8547141a1dec1b286b50dce193c2c1819d0d0a047c31f8304a2f31f6c26c882d22f249a4935c1c10ae549a606e9258a2f32a5c34d8a95072a0e5c2ee8a91144220a4523822d07da087c8bc85ff1525499e02c8214a4cb151c1b987830f1a1c9a931c76724af1f743bd46b18eee1514358877e8fb7495c51a8a97249e2a5423f85fd105220b42a681d7038207644c080df05720ab430583ab15220d9433087db14194986316877f0f9e1efa92fc7670ee71f743b947db85aa0d8c92f8a210e1e0e1c35a87db0d31497616a817b0956151c3bd87830d6a1acc38787670e4e0dcc92e925f0d0a19c454b83871441497e1a4925aa4bb14142988a65024e130292dc12105e54966343837f07020b9c12e5257a4ae1a1c416837f07020b9c159825ca4af11fc414882d039a0ae40ec80dea4ab2a2434e8a96a4a70bcc928c6eb0e271f3c389524f8d362a5a926c2cf058e037a925c4ab0a8d4926307868ca48f00b401785a0a48b19ac2889243828e13a2920c6410c661a3291fc2af04b948f62fb83d708a548ee2849239894a12fa91bc019005e0f8291ac1e903ce0e0a919c37f0706023c0f382b104b948c60858136a45f04dc016821687071a1c1c1522d8196036c0ed522b81ee01e23a0c7410f661b4a914c2db0605489e0e0856ea44b07a40f5864ca44702446af922188f610ba90fc6830a79487623f80dea43707042b5521988c2124290bc1bd03b5485607b920ca42748142b65211821604e2907c68717f101ee03480f900f54836034807aa4170fc424692098e76481e3ea875e8a03140431e84fa8adb354c2a08d5e884f02441dc84268ad315b406d8568a40b07042c2920388ee15ba900c06901f601e2213c44508ea109a8ffc20f040e00ca8fec6430c6a1a328fdc2b304bd47e60f6825aa3ef105c2f551f58f961e463ec8790a3e7190c31a91f18bf61a328f7c4170a9547b608d8190a3d712bc2588032a3d307b4157822ea3cf153c2558544881b143c24483ed0819) (ReplayFast.packedGroup 6 0xad49c692131bb54e360df83a70c62191499f8811256a0c140168019255a08429c5c3511c414e061d293810e3e377c9c39389875239429c3c08d0d121a1c15e81bb032e064c95a802d004200640e9821100ee0a2c6a4826304720abc71153818e3e0c049c0471f8c62191438f8303074a4de29c2c5cf04594de6322863106060c246ef808d26fd1c7e1a8871e8efb1f643be471fa6f2199416b869b270a0dcc39087230fba1f3c387871f05e20c7c0ff821f270e34642ec8d1ea70f17742ef8d12a70b4de434d8b2b0cca0b5c1b987230f9e1c7c18f821f0bba2c929bcc2d726f2349432f8353270a2cb41b987210e461f743e7870f0e3e0bc418f81ff043e346c2ec8d20a70b25b4318864526f64dfc9c1c30927030e949b893779b3a4ddc0ac804f1a914dfe9be83a51bbd4df6343934ca6f718c4322937aa6f30b5c1a89378a6f739a46ee933f06094de631886450d0e0dcc39087dd0e1e4de47348ddd038a4cfc1d08305056a0aac5968e211c9e08c417853798c62190c1b28b2d05e6047c0928cb70d0613429bbc159242a35229bacb83174218e4321854d0aa215645c68b770a5e13f23e6c7cf0f994dce36580c0a6e3377c3868dc0a6df13c42b4536d9b664cfc6c2536b9b7e1c346ee47698fb21da29b4c2d505e54d9e16a8372a5cf03e4973536584c638fa9b1cded0d12483c34b92e11bd54d8629584d0a6bb1a1c9ae8a36a6bf37b434b8deaa6bb2a7c1c38a22a6b71a249acc49b0c3d4d5e16a82f0a6a302343439350a6ab1a6c5955353838a0e829a8c26104be00b406c8a7ea69f1c3404686310c8a18e4343834115660c149a6c1bb021a065a9a5c69f1a1d1c360e1870c834f0234343810d034e065296fc2d7070e0dca946c0f125194af66ec85e51bc939ce15e8e7305924af415e8e7305920e9496f4e73874a39cc95e92df9c4208c411c8dfb2672351295ec237047a090c6f893391a75484e6eb82371bb915b62b68d329ce71a1c15c81bf07420e94944929b066a173c306822908be11e423f802d03ca204496b92df0d0e0e8419a82bd24264af4031934b047a38f4739829301da1ab29a5cdf31ad6382c14980e70d594d2623c80dea58f0a4c14a8e18a57f018c7258e43257e06dc96353478766004a9a2c46f1c514d0e2ac8dd0a6831a1c0e4832b07414be607792f8a67f0434408533d93121a6c4c3529380d6072494952eba5d6183299dc30104214ca600c922aa6430b549905315a6524c546b75339809e485299bc06901f601fa99ac42b262e10c401b8098a667078c2e08220a6631f1c378532f9b7236440ac8d3ca65b03a40728d28a65708c411c8d36a65309b41348df2a64f1794715532588e238a2966c06301824b340a4532381da0302990c2f11f260dca98fc7dd0e414c761dc845ca63703a407292d5253234a298cc0db07414c5e048842b1aee111c75252c19bba4b0473c531584ce35aa960d2c125454c4e34386450c7206fc1d2834307414c4671585c11d414c3e3eb86b8a61b38bc94c8d6ca617375c2e08de2a6131a6c5fb53078b4e4a76316929d0f1d4c163488cfaa607015405753018fae1bf297fc0c101324bf636187d50d6d4bee02b80b2a5f3022c02580ae80f301e497bc04b009a06aa94cc47525314bd623684711d411abe3a280c10d5e1b32354c6a925e71b1c06052f1875e03041f986c725df1f1c39f52ed80ca019c71452e583ba098a94cc08b25314b6e1d984e507ed4b060eb856ea51f11c472b4d738bca0ecc2a084228e1b023494742c985924ab494d82b500da1a1c1d2870d1c7a06fc1d083351b72057c69e80f71ae54afe0818109102237626b9c15b00ee01346c8470da5b601f416483a5255a4a6c15a86890d0e06fc1d083350e1a35cc6b392bf04ce35ac960861ea5c703dc94f52c181fe057c9658d28a57f018c14f8087257e4b046bd80ff048634a411e8d6b2597013c90652c181da119c35652bf8d1206dc9708d808e1b1c34909cdbf00da4b8c11e80f7253e36d2386c269010e01b403192bf035e4b2c121823d242603fc07b870d08ce355a909c269010e484c06f8017012220cc2f292c0a42706bc0ad921300ee01340278d8aa597018c0728269053e021c96592e501be4bae22f86aca5cb1a2407f861ea597024441985e51cdd4afe03686450c624afc6ee8a7f2546068c00c802d03a60c1403b8211256637ea95fc06d257e090c9658d331baa03dc02792e4a57f19143188a7f2546068c00c802d03a60c1403b821125664afa96dc3a5056a1a1c0df83a1066a4b6a974c68925c14b6e6dd92db1c9d4b9e0268076a5b7056c0af8d951a824b460269214a587024423a80de85930ad403692d103ca4b0c0df82c8a5a71f1c36852cd8da21f1c36342c9856a03c4968805501160b24036807d0d0e0e8406f8335256a4b4c13292d7259a4b949738dbb25b6393a973c29908be01b403b92e300c6484c07486aca427018c22f86430c72354469e870d08ea11dc9098d530a06357c2f284e5197d1c3614c92d50d5b030436582c30d5a1c32972cddd1bb6090c03b8d32a59b4b3403b92e3035e37741218d32a5c736fc1218d30a5c3481430f52dfa5ba37ac0db8db2a5bb06bc0d98dd0a5b701dc0af8d40a5b317946e552d7810a021c6ec52d581da03a46ab52d383ca01543228631251a0c1410852d1837e)) (q (ReplayFast.packedGroup 6 0x4a1e18680d901a64a1a9cbc3fd07e54e562df8228a727036c06c93918b9e18329c7c47325154e36364938b8f661cb29c3c46f1b914e1672883191b754e0e36582510dff1e2437f5381874e38fa369c6871bee38ec04786d2a6f74dec6f6534b83ce4d2a9bfc7d50ebe124a9bec73f07e14dee1b68e4ca6c706c404293628e731f1c39c537983ce0a2a9bbc2a71c311d163988744a6eb022c343827704bd4d8e1c681810e5e1e2437253618d3626fa936d26d26ad4bf697e80c0a6bf015413d81e704214d7636280c0a54b0db406092a503014d3e71d836d1ca14d3604788bca6971a1c047827504c14b160f292c4a68701640f28210a61305646cc52e786da0942960c69f18714ace255854f0a8d49f62a78d0497cf01b49094bd1810e09420c9c1930712181c386808d0c8a18e434481bb256a4ac41a08347117a0ea414541938c0e1c345e8927d1b6a023434381bb0326068c5f3527d8c0e02341c4868724fa4acc10881bb0326068c44852b38e1a191431c802d03ca20441a3527d811a1a1c00c81bb032d2f9e0ac8d8a97a3181c04686310c8a1a1c0fc8bd10376064c53f92b5034600b41848de9165a07ec54f4bd18d3607e4303870d011a0e2403786310c8a1a1c0dd819314fe4ad40d1802d06122f445f381fb1bd20d8c54e4de98d121a1c147828d1b0f0a9c1314be787120d8c5954bd18c8a18e41a08b83874e4aca45ec68717a1181e45e8d8717ce181c6ed8389048608e46ee8dd7065a36cc6f486071bb6090c6ee868317061a6c03a8c489bd305846f44607917a361c303806925cd181e69983a70712191431c860724f30ea41a046078712191431c86070552483a303c3890c8a18e4303920f87520cfa303c075117a361c085806b1bbe01841c4832d1bba09040b581bd1baa37a40a881e509b213c41148deb1bc616fc2e7846f07ea37b439f82a50d2e1f1c3d886068d831d9439886c08d7f1bfc3c486be84ff022c079827f26053a2634d8b2c917b22f4699889380d2224a5e8c1ed055e098a45ec389117a05646d9832d0752273e6eb82391bb525a64b48af3024626624b4c121024a273a45ec389023e22446ee83571bba21840b28d33112703dc03f48918c6219141af83048d571bfc00987890d551c7e6e886971ba51bee154822687171ee437d438987122f4438f88bd11221a241c58d870e1a06ec53f92b51b0a00b46b28311063236646c783a9044e0abc6ca88931b210e2e45e871f070e25b4448868707161c340dd8a7f256a064c016801903a601dc1a88969075235140ac936a92d325a46988b8380ea312a4b4c68902b20c646948d411a76089c1578d3d11270a2c134935c871722f438f838717a218c4321838b1d1232dc2688b8312d2224c0a381bd1b653a2638f88bd17a20e1c1c5812502462cb44fd836503ae2e4e9a58d2497072f4431886450c861354296836718960c2403a805d242a34ca449c71f117a22440aa8969028e36ca1c5c6310c8a0c146ee834b16590e261c4889517062e845e8871f117a2244343838b1b0e1c340dd8a7f1b0a064c016815f03ae36645c683a90aa236546d782390ade363c06e822687171c7c45e8389174222440ac816502ce4dac1d4838b1b6637a46ed81bd0472053c0aa8dd7005a13c411585cf26bd0e2e44a8b8317421a1c38681bb14fe36ec0c9802d0472075c6db8b8d044e154406e856f1ba10e265c9871f117a2e841c58389112a2e0c4498bd10d0e34cc696870d037629fc95a8d310326040c69481d7171a056c2a88d451abe0ea42b785691a82117c26c80e525992e4e5e888bd0e3e03dc44886310c8a190c03b804f00a249e418484d517262acc5b581ff024a362a5e8c68717a2373e046934c92d32ddc1c38cdc912325a41c3889097a326bc6d98bd117cf4b446994bd182be05846ee8de90752376c11f8dd506021a0c1b349af80d62f4245ec687117a3a246e78db3135e2f460858bcb837a053a4d7ce891b9e36cc31886870c86361c5e88deb039626bc5f3856909e213446f4851d179526be34388bd135e2f2c93e8154935f1a1c0eb89ae97a3373c6c3868717ba483c2ac855117a22f9c93e81d7179626be09189aea4fb18c432193609b9f1a1c45f8dcf0376064a6e7c1a31d121c34343920f0c62190c6e784d126121a1c5ee920f0a5a14c45e885692685373e3438bcb0e1a3a246c286310c8a049455e830506ca2fdc29181d70a7a373a909c2a924f53a2634388bf241e3a240dd819303ae1a745f34e898e3e1a1c59c8319062222f46ee8dd707524d8c15b93848e4308fc6ea471f8d0e1c7c59c872106a23a246ef8e6907521a1c55e86891ca24e1c0dd92b51bfe0a3c0fd8a369d131c7c3438b3906a23a240e283a1056a0aac1d2938d2716393c1188dfa9d130e946ee47218e3e18c4322872106060c14744938d1bbd3a2634388bf26f91c86343871f117e4dfc318864527051c7e39083a50e421c7c44886310c8a3a245598303060a4dec02c933f24fa484c6eb8ddb047601ec6994e898e421c7c3438e89173e0d5c9b58ddd028607149ba83a101ba4b02744c69b17411c8638f8ddf0e424d3c1ab8e688e434dc438f872115664ddc9bc472186924dc438f8ba105aa0dcc39087dd0e1e0bcc34d8b9f0d060574744537786024dda38fc71f27024e341a88e68a71b1a1c1d381bf0742) (q (ReplayFast.packedGroup 6 0x16fc30252bb86da1a1c95d53939ba215046e5528ba69a390c1b68eaf1d5a150434b8ea1072610bc186928aa7134e2414e8e82a7134d3472146a78f8e1a9a93cd39b24f1484e909938f1d59484e30b8ead08ca3a926b9c1bb1b8a4d3496b81ad00c24ef49c98d731bda37649f2829f018136162f28e849ae735cc6c293bd1b8a4d3431c8643037e07049438e3f1d1a484c6e0850309ca3a142f28541197d49e671f829f1d1935ce6c29393277a06ec6e2934d25ae06b4030814303924f0c71f8e8d053e030436287d70e9a484c6b98e84a42706ec6e2934d25ae4e4c0d680611b0a4ef47468e3f053e030406d80d901a60334701c42f27320ee473f4d85a7264ef439081bb1b8a4d3496b81ad01a601841c2939b01821b1436386c90fae1f1c3d986e10dfa1cfc3c393dd27ca06f40e0871f1c06484c0c093e7001a041c08482511b0a099493c928d1b6a09ac6b35213838206f46e2934d0376036c066806126f60db49d38e471b72392c722840109ca10bc1d683f08e3f4b5c343921317c2061c084871ea4274dec1b68db91c961a5c27285629c0706640dd8dc5269a4b5c9c981ad00c24ef49cd80c127ca07040de93dd0d921ecc39686c70f8e1cfc36287d70dfa1b8439080d302f64f9c9c493db24264f4c9f4826504a2380c0f08db4a7d3036c06380cd0d1202bc05a801d00ae10bc22953d38c8618e4281868727a6360c93d8d66a4274d349cd827f24264f4c6c1830d0d2e0e4a9edc6430c72140c343809303364f4c6d8927b1b09380e0dd8dc5269a4b5c128825503c2385c70985e51c054e260e880d301b237149de81bb269a4b5c9c981ad273606f40e093db0c8618e428193dd2712100c2008ebd1d2a4f5e2668534a71306ec6e2934d25ae4e4c0d68061277a4e6c06086c90f661cb436387c70e7e036406993d70b7e0e3c1fa855927114f9e32186390a061a1c7268db924f6392a93cc6450c7249e490953e5a7264ef46e281bb01b6036406980cd279a10bc9cc83b91bc14f8e266853ca7c310c421553df886212329eec61d0e414f6e03080c10d921ecc39686c70f8e1cfc1fe83af07e64f662df93d7845a0c341c653d5803608a29e9cdd11b5e3604084819b03014f46321854d0c72140c3438be117aa15049e7c4e51b954f366e2934d03764f2e0c993c9a57a37b29e3cd791b0615049d9c5e508454e9e0d681bd038236e472584e50d2e15042b1539b853a4e6a9ccc6c70f8e1cfc1d6803100c20ff49ca83f2a7274ef4238846f03823b229c4c06107ea0fcc26c83b30ad24e22982c42f1c894a1e0e081bf1d151c866e28721250e39449c982c8a50f1c849438e56a57717943498bf888370a741b6800f0022061c20d8256a50f06ec3908ddb1b8a4d3471d836d27264a1c732528b8062089a943c6390d0e190c0de81c11b76140c731927b89ca1a5c5ea47219b8a4e4c0dd8dc5269a4b5c03082c927761c840e08ddf1d1a38fc74581bd1b82042498292ba8e4337149a682c927764a1c9d981c11b8a0b249a693bb250e06ec96b81ad00c2030436487b30e5a1c8434b93a71c960db41c6830d24f608fc7094721837637149a692d705924eec0d6806101821b243d9872d07220c341c78721047e4e62390c1bb1b8a0db493d8720a50f06ec6e2934d25ae06b4030937b03823b2494580c10d921ecc396838d047e4a1a9c4c0db019a018475b842f1d5a0eb41dc9388a76711cc23881c11d594aee0d693b301821b1c3e3873f25760c3474193c589ca4b3297ad2f51d5e11a475c53c39d16072c6e053c18d8603029dfd2991d094ef69c98dc4a7774e7414b8e3e9b8b06f46e253b98c2a398a9dbc6151bb54ed62008492a76711bc7415397a72e0a8c1528e22a72f38e41508e8ca7134e5c74e53878c3a391a9a2ce3f1c8a1a5c2a08cf6a60717049cb4dc5a606036406686871b6e37146dc826303ce08d46da4dc5a60636dc6e28dd3047218546dd4dc5a60636dc14d81c11ba24e1c0dd8db31b8a372c982c5410bca4c126e2d345037636cc04281ad01b60334030842b085e3724218802f003a0eb41dc85c11b8a00f41fe83f30e761cf439f87d50fae1f1c39a86a50d8e0f3400980c10972041c0718d851ace06a409c534581b2033434381dd03c6098c6dc53038c8a18e40a1930327120e141a39344a75b073c13f538da71a03029a2c1bb047608e49a28ddd0752376a9a2c235047208ec18c82a103824d1473c83a91cc54d1606c934506da1b4c1d48e3d269637ea9a2c687268a2cca9c4d303275a08ec11c93891cd14ec62f28e3ea75f1f643de862ca75b050c06c9312a757078c1b6826504a14ea62ba8492a74f07046f55345821202140d68687167a156c2ac92cd00e62cc2981c1c11c6e4d1406c81432626388c0dd8dd7010a06b406680610d0e4c0c70c825f04ca0b2c70e80e9052e1ab2981c0d902864c4c711829d038238dc9a281cf260638741d4815f1c414c0e0dd8dd7010a06b406380cd00c203a4356826504d2099c6b693031be14e9606d80d90bba18329b2c0d9019a1a1c0ee81e326c94e8e26c85750ad14e862df860ca73f39349a58e16a73b0a741498e50a7370a947264e0381b60334030806f1c0e10bc70283ad0772139470183f0a7334d3493d8df2a577036c06c80d3019a3a142178e8300620eb427292bb045d49ee06c80d324f5) (ReplayFast.packedGroup 6 0x16fc23080eb010a018414e80c10d8a1b1c3eb87c70dc21bf439f841b1d5a4ee603092fb88020fca709c17f0d0e023c709401f82fe3adc75f80730d0e03440658ead27fe3a2c1d093fd1c96007c96e934127e9007e200817f1d6e03ac00f808500c24bec14993b8a5f7118497d53e59d6e1184075808500c21cfc3e386c701820a4c9f253ff82fe3ab420080cb01a21184075801f010a01840d893fd1c960a7497dc0c10d861b143ea87d70ebe1bf42478431082e10cc21a82551d3a360413292faa7fb1a1c709c8bd04c638dc0f382351c2505fe309817e9ca7018423786a91ca54fee07480e31ae1394e030873f07e60ff471282391ca54fce71d93f1847238620bfc17f056e0ab414880dd019e15049ee842b085e10c41d683b927d24fbe71793eb847239729f4c1b3010a01840758465254e030474886c3080e1a8a9eece591ae708e4715417f8c2601cc34493dd02fe02446b9417fa7ba18340bf85411d0a4fac2e79312a7bb05fc9f4854103660214039868708be11f47508e8527d63ac41d0939301d60c3408484e5259a0a4c9ee53e98a8201cc9f4860d27de024421593db085e10c47238e43004a0eb492692a71c76173c96353ef8d0e3914390c08f0e414fa634380d108fa3914390c8bd0e414f761d38e5882ff184c0bf53cd81223716217802527d105fe039868902fe024423e8d73885610bc01293f082ff05fc14e93cd0a8206cc00f808500c24e4c758810901d6119406086c30d8a1b1c3ea87d70f8e1d7c37086fd0e7e06049f78eb108ca03ac06880d701963a842008dc51ae609420bfc541277a05fc048847d004a10ba9e6c541003e01cc344868700d64f3423c861727ba4fa47228e5901fe037c0458d79051609a440e53e981224fa421553dd8d121a1c047825f04c6037c0f393dca79b01ac00f80730d1205fc14e93f30a8206cc04280611d6203ac23280c10d861b1c3ea87c70ebe1cfc9e693ef8c1a16fc75093ed88ca03ac03084010926153c1fa53cd810a150475880eb0366018423280c10d8e1f1c39f86c50fae1bf437086c30faa1d7c035807301a2032c75084011b8a09446b981810206003c9cac3f1268f13640a84dc580c2077400881e307e64e547154d7383321a241328d73015e02d402b84529ae73ac423286890d0e11646bc809517861544246417f8a824ef49ed8d731c85007e0be817f27de371400f80d505724d1c745401f9ba2007c74583a502be39e200fc68706da4d1c7258023003e098a982c02501bd37163099305010a1a249e6809108fa10ac2178431075a0ee422e809327da0a4415c93891b8a3a0a9f6c689279a024423e842b085e0ee422e802527d94fe61338e72a79b4c142a093ef27263a141d2815f1cdd4c162a0868706da4f34011801f004a035406b826326094fbe0bf817d00e61a1c03593ef268e3a2c15c93f7a6820e849face79066a08ec71b53e5874e398a9a3c08500e61a24343836d1c96023c45e82b304be4f6c1318e371d6e07740f382a11c2600ec9a38ebf08f24f929a3c06101d6118406086c50fae1a949a38eaca7df184c03593cd27de3a0c15c80730a821a249f593f3812211f4215842f27e3037c1dc80f108b94fbe309854100d64f3434493eb012211f4215842f08620eb41dc845d01264fbc14882b9254e4e229f7c6890a824fac048847d085610bc1dc845d00d64fb603993e6a7d701cc3438e8505724d041d08e6f066a08ec71553e9893a037a9f3c0f101bd4f362a0836d279a390c9ed8ea0a7cb037c30b93dd81ea0a3a9edc68727a7023c1598263006211f421753cd86da184c6b9c54100e61a249de809108fa10ac217843100620eb41dc845d1ae603c495380df0566391a9dec6871c8a023c45e82b30e414a9e0428dc581d610049534d738d0e0a4414b80df04c603cc71d472184c638ac0f380bb846a381a039c1bb0e4203a407180eb00e6376c6b48de72532185c9e64073817635cc390868700e62eaa05dc1bf1b8a1c8407480eb01760db4743934d0c3a4d3a05dcdc50e4203a407580bb24f64d3472681bf1c7e070472586971ae601cc617527b9cae185c7524d738176036c39080e901c603ac98b8d731d62361630e8e589ae7150439080eb03823afc074861d1cc502ee0e081bf037a1c8407580e31b8a4d3431c86870c86140c9de80bb251636141b68bdd179a2f849e885e50d2e35cc93d8dd0a7a33b242728dd29b0b190c31c85031d1637047468e871aea139494c8d85197d4a2e32186390a0638fc6dc8e4b1c9a139434b8cc281774ef432181c10c7206f428181bf0e4203ac07180e91b8a4d34909928b27120db493d8d730a8202ec731527ba75a49ec9dfcd8125323afa93dc68724f54eb66c192991d8135ce75c8eb70d2e4f4205dcdc5269a1c8407180eb0382484c0df938906da06f49458109277a02ec0dd92d7076615047648d810bca35cc9d68e12a7133a2c7438d750a824efa945d3931ace4a646e652139c9635bc7238541253239126b9c0610076078435582568e4306ec6b98de31ae61c840dd8dc5269a4b5c0d68061251606f40df81c12712484c06086c50fae1b846e48e431d0604249e1c36d030d1b3636680c0a51735cc39081bb1b8a4d3496b81ad01b6036406980cd00c206fc0e08e832712484c06086c90f661cb49de928aa74f1a5c1c9830d045a)))) (q (q (ReplayFast.packedGroup 6 0xa7403080c10d861f5435b86891cca506404893ad1d823716134847517eb4f84a0046a9a71e018406086cb0f121ed436487b30e5a01b49d38073260a4e3c03080c10d921ecc39686c70f8e1cfc36187d50ebe01b47578ec10d520e4c1868bd50b7e08b25eac06101821b1c3e3873f0d861f543af93ec871f02740bf801f071e2fd46e280e901c603ac9c482ab17a9371600f817f013a0e3c5fa8d850122037421783b9075a0a449c781b3010a018406086c70f8e1cfc6e282ab282e394c2e08e1d074a090c7104dc5803e36140308e831c464c0c73f4bf58122037421783b9075a10ac21882910c7219042eb824b271e06cc04280610d0e0e141b682bb1b8a030407180eb262e4eb434b8bf50b824c326e2c2910c7219042eb81b30d0e1b243d9872d1b8a1a5c1c98bf527d2087c30e8e2e9b8b1b243d9872d0d8e1f1c39f86390c82175c9c780611c723abc74f920b07fa15641f8438f82fe0e3c6e280e901c603ac9c483a717a9371604e801f071e361414f817f01224e3c0d9808500e6018406086c70f8e1bc4904941728364ffc23a8dc4a8371a24a0cc4830c3d505e71494158472395a904c01f271e02140d9809d071e361414f806101821b1c3e386f10e7e1b0c3ea875f02fe01cc9829415282e4822a09c5c12825482604281b3053e018406092092825505e3548e8ca82b4ffc7525209a4123a32a09c3a71c45482636587890f6a0a7c904530581224c129ffc29f00e601843438e2f1d0e078c2e083a1061a0882746c3a71d050e3e00f863902fe19042eb809d03660214039868706da0a749ff869717ea4f341c780eb1d190e3e34b938f00c20e3a9e6c475279950461dc940581e611729ffd3ff01c603ac9d653ff9c720a7431c86410bae4e3c03080c10d861b1c36487d50f8e1ecc3af873f0e5a502c7578091271e01cc90586a91d824c1623a8101254f4c1421746a980c21004354520b8d0e2fd410f83928d5302442ac855107e212341d684310859027600f809d0d524d34a018e3e8d530274354920b05620a9c909ce2304723942905c6a9003e02746c2817f280a482c9cb829905460e9c70e520b81221a1c1318031085a10c4217847503ce097c132938f03660214030868901821b0c3ea86b727fd3a3671785c11d49361603e8e8c8d5302740bf801f271e06cc04280611c9a386471f82a3241650143548d84a417027471f82ab27e5361636880730d0e0e8418692bf047636e49a08e3c813b05fc048801f271e06cc04280610d12361406e8291085610bc2188031003a0eb41dc809d269a0aa47218e411c764a9c01e83fd01d2484c06080930d860a2c3ea86b70e6a026c1e793150b46085204ec17f0122361406e842f00620a4406a868724160a9c130809d281f03a40758bd5a7f64a6472e409d84ca007c31c817f012210bc017842b271e06cc042807300c21a1c32180c10d921ecc396940b0d2e50342419299013a0e4c186849b17d6153c5ea814f0a050276042806101821b0c3ea86b7012210ac218817b013a4cd46b685c10e415036344861ea81738e49ccc2391cc9482e0bf80911b0a037421783ad085610c4148801f1c863934953920b01c6484a6c2c17f0122007c9c781b3010a0184a028d8500da4d34721939b0182502421384751c824e642175409a69a391c200938f010a06cc030939b01821b2c3c487b50d861f543af8e4d0d2e18142df806d012208a40189407885a10c42475405812201cc34380e101d2038c075921304c6008c06f84751cba4dd46bd4d85803e0e149cb817f01224e3c0d9808500c21a2434380c10d861f5435b8d852416097c13182650062079c217842d08ea10c49ffc61f26ea4ffca00c03701354ffe6b682351ad5482e34b801f271e02140d98385272e018406086cb0f121ed47218e19241317043024d858122021403986871c9a097c13182650062079c2168e170862482c01d809b1b0505fe2a0817f280a15046c28e4502fe0a4400f8eb9271e06cc042806106da1a5c90482a91cb203a41c7c38f0181482600f85411d721a5c6c28e4506da48221c7c6c90f661cb41c74e1389b205526c2c01f271e02140d9817f052201842a082a71cb203a406788bd1d720ac4742869726221c8606086cb0f121ed4302417f803e150475c87211c8a0a7c0bf938f036602140308e13018203a46c24e13803e15043908e451c263a149fb94031c55384e36487b30e5a384a904ceb90c8218e434394008e431504390417f803e15049c781b3010a018475880eb02fe0a4406086c90f661cb49ff8e452412501674282b505564f72a00c5d726222fd29ffc0cf117a0a9c9ee417f8a823ac4075801f1d724e3c0d9808500e601849ff87211c8a0a7c06086c90f661cb40bf806d28023a14a01c3a70591500675c86890d0e0db434b88c701be03f430f417f9c5605fc9fb8e848e431a1c39053ff803e12029fbc23b047239bc1d18e58a4131504709ceb902ff0db40d9829f0d2e0e3a00fc07302fe007c048847d085610bc7568431075a0ee474e83fd24123afc70993e5812211f46e252099c26118c075860d0b7e123c90493b8803f184c0bf801f1c270ab415b93f4803f05fc75f80730d0e007c7098e4b27ca06c496e93f71d154fd673182391c6d4f9630685bf02fe3adc9fa8e8b27ca3ab497dc46100c20ecc97d53f58c1a) (q (ReplayFast.packedGroup 6 0x6c4042809c9cdf11fc757425582fe0db400f80730d0e095495d8e6f0ade3ad43498bb69d6b100c2008eb50b023ac2737c17f053a095495d8e6f06da007c23b8eb10802037403680850362018406086c90f661cb436387c70e7e1b143eb86e10d861f543af8ebd27474f649dc4ebd810a003c0c08199275248b2737c25502fe4aec7158239047639641d48e6e84ab007c75e82551d7211fc9df425582fe0a7404281b100c2030436387c70e7e1b143eb86fd0dc2007c039841b04aa037415b85730ade13641f8840308024e8a75ed3b527ba05fc14e80850362018406086c70f8e1cfc36287d70dfa1b8436187d50ebe0db41258385003e01cc20d940727324f942b9856f057613641f884030c26160c75e53b582fe0a7404281b100c2030436187d50ebe007c039940f0552095475c847f0c2615bc758857527690956036817f053a02140d8806101821b1c3e3873f0d8a1f5c37e86e10d861f543af836d003e01cc343841b27ca100497d841507e216fc2188417086a13649ea88bf04aa15cc13280cb08fe02cc6c1540fa81e185475c540f82fe0a7404281b100c2030436387c70e7e1b143eb86fd0dc21b0c3ea875f06da007c039841b280e4e649f285730ade0ab426c8ec107e21604763c4031d8d501e0398061080210541f8841709b2095c2b981e308fe38e29f2c07300c24e642b9856f09b20fc41fb84030b7e18349d1cec10b023b1a9ccc47708fe3b0220ac06108020fc49d1848c82ff06c400f80850d0e05fc048847b085e00c420a8e25117a4f6c13182a7282e11c4a054e259c86118c9028e46882b01cc23d857309b2024421783b9075a00c41c280610d0e105445e93db04c64e5c15380c10d8e1f1c39f940b282e01841f883f707fa1704712441580e611ec2b78575012210bc1dc83ad085610c40308e431c8210541fe873b0e7e1f543e3875f0d8e12340608e4705224f949cd417f803e4e640bf846708da4814758417fa7320a940d8801f010a018406086c30d8e1f543e3875f0e7e05fc9a68e451c86500e9a680610766500c20ac07300c215cc2b784d907e2100c2008414a80711dc723840127d70fc426c93a90ad105fe9cc82a50362007c9ff803b282e0a940d893dd010a018406086c70f8e1cfc03983b302fe38746f880dd0ae615bc26c83f108061004719ce330b0238ba6f8c08f0d0e098c0f38d6b847e37c20bfc3b300c2030436387c70e7e01cc2e092fb07ee13642b9847727d500ee047808500c2030434382a72696482c12f826304ca07740bf803b1d410e3e07e80de80771b143eb86a50d861f5435b808500c238146bb803b071d05fe042806101821b143eb86a50d861f5435b8d6b007608d47158d6d076605fa6b5c6c50fae1a9436187d50d6e02140308e071ad60ecc01b817f82fe025a9ffc2a5010a06c403080c10d8e1f1c39f8e451c32390c0398061076617041fb92fb09b2391c23b8572a733007c3549398a7db481476053999c9a023c45e8e3927be4e629f4c4d925994f8623b85810add4f7e726808f117a38e411a939e8d5311fc35493bf856e4e42354c6151b8a1aa4981d3031d4211849d3c6131d494c0e23484631d3b184c7584dc5852e0a8470e46a98c2a06c4042806101821b1c3e3873f282e01cc23f857309b215bc03093bd07660fdc1f885bf0806100430682b3082b391c2c08e48813b042418c92cc803f007c04e84150d5222e47458dc5260522e674e808503620db445c4e9d81c603ac9df48b99d920a7c75684710122018406086c30faa1adc45c8e6328363afc94c847517ea360245cce9d1d923ab4238829f00c2030436187d50d8e1f1c39f86f1117201b436487b30e5a1b143eb86fd0ebe01cc15493051d7e4e9c9dc85bf045208b40ee830d04ae17fc1c953a781220eb4a0348b99d920a7c756847100e6018432086390d0e38dc2eb81e30b82088445c83f5061a0c6426c81551ba11aa604e84151c96024445e8e37274e1aa274ecead07fa100474e84271d7d4e9e04882a727f9105604e841501d2398c075861d1d7d4e2671b8ec90c8218e43438ead26eb175c986c5c117e1482e1539374882b007c04e8eb7082a3a2c9059303a80638da905c09d1b8b0e9c3544415803e02747648415269a4aec7254415803e0274764846d010a06c403082a501821b143eb86fd1c6e105472585e506da078c12b4415813a38dc00f8ec908da02140d88061054a030420a86a98472398a20ac08f0d8a1f5c35286c30faa1adc04e808500c21a1c153937504be098c6c0826503ba00dc1c7d401012e10540bfc1790025027600f817f013a0e3c3548dc501c603aca0193889b8b027400f817f071e1aa46c2829f01224e3c0d9808500c2030436186c70faa1f1c35b875f0e7e482c1648e511d061b2c7438dc527112fd61348bf4a417007c9c78085036602740bf838f0d52361414f806101821b1c3e3873f0d861f543af807305524c149048e8d0d97024403086ca9d3f100404880611d3d48261d38e869ca7030436187d50ebe1b1c3e3873f01221b2e2008493091e153c21883f1075a10b2354c1b3010a0db435482a9281e024435480dd085e00c4154829d271e01840608e530d921b2c34b87b30f121cb43da83930c0a0c3403685bf04551aa6038829d00e61aa49e6940c9d3f4ee41fa83ad0a9e4f7c2164e53a71e) (ReplayFast.packedGroup 6 0x40c00781090b820fc49a38dd2817702140d8806101821b1c3e3873f27be4ffc2e0934b25f602ea1f7c3ef1d06106c1f7801f00e61854a0ec6871d5a3abc34b8be112620db4721941b854e1a1c047825f28330b3406f441b87de106c7415415a766107471f8435241635d220dc3ef003e018420d8db4a8271a5c9fec57b0ac1158e34b85629b6b007c3438ead1c523abc34b8be106da36d220dc1b108be037406880850d0e11f47508e290542030436186c50faa1f5c35b86e10dfa1d34748841d000a106c9d5ce432416097c6bb826501353a4615080cb01a202142188433086a3a446bb920b00ae390c9d580b29c0b06c4042841b1b6b390c11a934b1c090fbe00f808500c2190431c8463080236d430a93970bae0fbc7458e231b0a06cc2e080c119ee1b0c36387d50f8e1d7c39f84930aa64ea21f7cdb50c2a4e5c2008463003e02140ba807300c206c406086c50d8e1b243eb87c70f661b8439f87872752136407e83ef012210bc012802f01be0a9c0a8871e87df1b1c3e3873f0d8a1f5c3a686390c82175c231801f010a0fbc9dc93fd2622170420e940fa76610d4a03ce19241635b29fec01f08021a1c9ef93bd86da2eaa1f7c3b307de3adc75c93ad8d2e33da9d4c3f107ea0eb41d993b526223ae26dac40108c6007c04280610c8218e46da8e8b1c4606cc30a8d85272e175c2e080c119ee1b0c36387d50f8e1d7c39f84930aa60fd2746cd75241638fa6dac463090602140398061036218549cb848101824ea426c8e8d010a06c403080c10d921ecc3c386c50fae1b8406e80d1003e05d438f93fd269613946da82351b6d4ea636387c70e7e1b143eb86e10d861f543af81b1019603442008463003e0214039806107e20eb4007842d030610c40cc848d0aea076a746c0d70c8a18e4907815482f3018436286c70fae1f1c370873f07e200ee0d8801f010a003c1d9818706da4ef200fc01f02f200ec07480eb280a0e9c9d4403b80763a3475e801e807700eca0393bf281e0b249d6540f874e4eb2a03c4830d12501c9d683a70c3d501e30a8e8d282d4fb611c8e28a75b3a340bc8e829d1b007c01d81791d1a4eb49f693bf059250129f6ce8d003e4ba49d68e8d003e4fb49d45405a40a3a1a9f6c61327d708e471753ad9d1a007c039803b0ade15d42b984d902f2506c9bfc40108c601849bf82b902fa0fc41d683b3276a3a12746c01f02f23a349045381866a0e82746d3ad00e600ec74e81792702018401d801f00e615cc26c856f0aea10042318e8ca6ff118c30685bf26fd4eb60bc801f275a482690292089c6711c4039857309b215bc0308e33075a0ecc9da93111d6a0fd29dac091085d38ce23880730ae613642b7806107e20fdc20185c11c654eb60bc86151b0a504c030803b003e01cc2b984d90ade15d40bc86151b0a1004238937f82fa0fd2746c3b307e205f69bf873a8077007c344847708fe187c0bc8e8d003e11fc23b86890c3e05e400f84772412007c23f84770d12187c0bc801f08f64e040be8179003e11fc6c2803b08021a1c2f28bb282fb007c23d817902fa4e061d38e8482fb117c0428179003e11fc6c2803b053e01840be80c10d8e1f1c39f86c30faa1d7c20083b327d500ee00f847f08ee1a2430f817900764d349c0403b82f2007c23f8d8508f611dc06e80d10c8218e42eb803b276a2ef49d68179074e35d25dec689012610d422c8bbca76b1a1c9bace45177f0b2c12f4bbd8d0e2efc5e185ff177900ee0bc801f08be02140be817b26ea05fc01d93ada4164e0201dc179003e11fc6c2847b08be35bc01d8d6ca6eb05e400f847f1b0a11ec22f8e451c5600ee151803a82ff00dc1d9843501321aec35c87c70fae1cfc3b0841482f3007c0bc80eb02fe3af259cc3190bca2ce212ac4771d4905fe00f817901c603ac9da808b01d24ea49ba836d01c201cc32086390d0e09542b793d90c2a05fc9d685d7253210ac717844b0b06170474a8bb0a7b301b415480de84ab007c23d8254a76b48146bd417f8c2a48147588ec10bca05fa9d4d2051cb94dd69028d7b2416391a99ace4d2416360a12ac17901d6038c074801f08ee4e647588e5d1af6482c95d8e4682ff190431c868726ea38ba0bcc01f04aa11ec0bc817f266a3af49d3c467277e3aba99ac01f08f601cc2b78e29266a1854a0a5335812211ec2158eaf08ce126c752417f82f2007c12a847b08e2118c0bf93bf1d33024423d80730ade10ac30a849b27dd3a5620183fd1d3105fe9f6801e82f3007c039825508f615bc2ba857309b2024421783b9075a10ac218817f053a06c4042806101821b0c36387d50f8e1adc3af873f1d2a3a4401e81791c523a7472b9219262e09a404d5219880e123274ec091085e0ee4012842b0d120aa4982940501bd05e612a8091003e11ec21783b900e615bc2158431075a15cc26c817f053a02140d8806101821b0c3ea875f0d8e1f1c39f8e951d2200f436287d70d4a1adc2ba81e3013a004c6e4817909e24cd4754840b09193a56030841507e2100c1fe8e990b023a5212ac2551d3a3a8400f82551d3a118475ed2051d493a7623484631d3a4bd212ac17f04aa3af495d8ea09d7b095400f8e6f1d5e4efc750801f00e639bc2b7857502fe0a7404281b100c2030436287d70dfa1b0c3ea875f06da38a40f18257082e3abc90c93a6813b))) (q (ReplayFast.packedGroup 6 0x393c27293411b750fbe34380dd01a2001404293f304c6079c30b83ef052a35aa1f7c0dd000a0fba30bc0dd01a21a1c9f9825f04ca11f403080c10d8e1f1c39f861725d616fc11c92fb1c55185e06e83ef9c3a08d4369417f88fe00149fa8005242605de2008005010a01846e280c10d861f543af857b0925001603982bd000a05dc0bf83ef24f64e3c75e8eac87df05fc22f82a908d20fbc982861725e90fbe74e8eb082ff117c23184611d3a3a820bbc17702fe06c41d39209124505fe1d3817f02ee0014154934d00da0af400f807304aa49ec7638e871b0a040498283ef01bd095612a8e431d223a0c7568ea98d0e0db434b8be09d233abc736c4791d4905fe1d3817e8e9f030421086c482ff05dc00282a9269a007c042807300c205fc30a927901821b1436387d70f8e1d3439f92e50e9e39b445c856f1d3a3a4475a83b31b6a4f923a7c005055205dc0bf861500da007c03986870e9e0db45f088b30d2e037c0808ec082ff05dc002934d010a01840bf8e0324f203047548e8708ee3a2a754c6c50fae1d340bb8e03000a4d3400f80851d5222e423b847b273236d47584e0388fe11e475f417f82ee0014154934d003e0214039806102fe49e406086c50fae1d3470192e59c7e3a1c6c293051b6a3a12701c01f0d0e05f43a7c177000a4d349c3417f8d0e11e4743817d1c8d05de00282a900da007c04280730d0e1d3c70181b1074e03f449180df011602444598e831aea3a140bb817e9c070e9c3a780051c064efc7638e8287df0fbc7424ec7a69a007c03986871d5e3a74721836d17ba39be2f28ea09c071d3c002934d003e021403980610802380c30a927901821b143eb874d1cda38fc6c28db51d3a3a12736c6c70f8e1cfc36287d70e9a1b84002934d003e02140398061117215cc26c8e9d07e23a4400793c29173007c0428ec91c9622e46da8eb69c071d3c00282a9269a01b400f808500c2185493c80c10d8a1f5c3a68e6d1c7e36146da8e850122380a736c74f000a0aa49a6806d003e05d4039868701fa037c45989330d2e4dea3a7c3a70e9d39a66e4815f1cd936d61d993b297af0fc400783b30292372a4f2c68717c22f5c2a98bcc8e9f1d3c4f281b11d0527963a78e83000a4d3430a9279010a018406086c90f661e1c3a7801f0d0e3abca098e4306da2f742f28ead08f63a823a7c615000a4d3400f808500e6018434384011cde06c40d789231c7e36146e0847b1d0a0ecc2f2941517ba1d3c0bb87c702fe279439f8d75035236d46ce81651cd139be002934d0c2a49e400f808500c2030473786c50fae1d347638e8b1b0a11ec74283b328293b1e002934d0c2a49e4042806101821b243d9872d0d8e1f1c39f86c50fae1b8473782a900da007c754836d030e003c9d14ea9a69a392c23d8e918d8e1f1c39f86c30faa1d7c9a694031c8939be200861501a20014154806d003e0214039806101821b1c3e3873f1cde36147488db51cd23aa42df822903ca09046ff4ea980c2030436387c70e7e01b49dc8241075a0ebc6ff8e7f03ca01740b2803302163672748c54d0c72190c2818dc109ca32fc1fa85ff198539be241854d0902100400f8687277a120c00282a9281136d6154806d065a1bec116802d0b7e055c26c83f4977f3a0c721817d1d59248e0d881b31d15105600f868702f20db42a98be080771b1c3e3873f0d8a1f5c37092fb277200ec7424005874e00121f7c08f276224a2002c00507de187474343ef800a007c03983ef082a185475e845f00e615bc00f81750d0e11c497a8ec1260a109c2c082a71d2a4dec5d5441588be18549c78ec908e250721f7c3ef000a10540d8808500c218549cb80c10d8e1f1c39f89231c663af2491c0730ae613642b780611d823abc2c08ec72751105600f86410c721a1c06880dd08ee11fc23d939904aa38bc75885d70b8233cc2f28bbf27fd0fbe002801f00e61a1c20a861507de38dc7178e390d2e04045f089311266037c1b6937687df105430a801f00e6190431c86870bae50741f785c112462f6c67b836d0d2e506c72544158c2a4e5c6da81b1010a018406086c90f661e1c00f86410c72175c20a8e371c721bc634b856319ee0fb461744158362021403080c10d8e1f1c37880dd01a2007c34383ef0b822f6c67b836d070e1a5c72592e504410fbe00f86871d924f7c0bec36d0d2a2f82002c415000a388c1f780731cde15cc2b7861509b215d4741840102fa02ea737c01f010a11fc23d8e831b0a3a142e083b325f65054702c73d08431f5c3a64005800a105623184670c2a3aba002c3ef000a18549cb80730ae6136430a80850362018406086c70f8e1cfc05d86c50fae1d3437e86e10d861f543af856f0aea38a4757809d1b9213c4754840b091a10c420a8ea1083702442154415803e02147028435276635dc9058e428177018420093a8800b06c41f7801f010a018423f847b272e030436186c50d8e1f543eb87c70ebe1d3439f80051c5238ac71c83b3281e1052002c0850362018406086c50fae1d3437e86c30faa1adc23d80dd01a2007c34380bb080239bc7508e91084210742f28005275502ee04281b100c2030436287d70e9a1bf4370863908fe19042eb847b01ae007c05d8ea11d22381420e40bb810a06c403080c10d8e1f1c39f86c50fae1b8400f80730d0e02ec1b6818717b6) (q (ReplayFast.packedGroup 6 0x1f543e3875f0e7e3a7a300c08d032e00841c745e3800a01cc07180eb1af64ad46f3442382b236a212ac00508fe086c23e845f01a201cc34382551bca3adc715870d032e372c0818319278910563868db90d0e02340398197021a0dae0ac8d9084ab00140c9841702fd086e0da81b91ba21c346f5417f81121004030817781821a8c361403b80c2022435792fa803f388c6c286410c72175c74185c119e50016038800502ee007c211807d0592095411c9324803f05dc00f868702fe108c9c7841500760db45ee8be10c02086a01dc17708464e3c01d8d8506d63a2a211c6130845138e1348a30884700ec752817708be4efc01d846908de3ac474c8ebe82ff05dc0bf938f082a086c23892051d5910560bb938f00763b0475f836b88e23af212ad28f1cc905fe0bb817f1c8611bc7128e4a82ff4f6c9814177800a05dc0bf82550592108a12ac17f02ee00ec039868705720e8412a82930da6184c18680851c5e0cd49df8dcd1cda380c08481af278909560bb803b0c26391c04788bd27d505fe0bb803b000a007c042806107de05fc9a693bb01821b143eb86e10dfa10541b584e31d0609549dd83ef010a1a1c1b68bdd1166061c0c2940d001a041c0cc825104ca09a413393171cde178a271c36b082a00ec1f7808500c205dc002817f269a4eec06086c50fae1d3436187d50d6e007c2718e871b0a36d47428091253211d45fa8d7489c70dac20a803b07de02140308177000a05fc9a693bb01821b1c3e3873f0d8a1f5c3a686fd0dc2007c039868706da2f745f088b3030e0614007800d020e0664128826504d2099ca0684e30bc63aa42ff88b907ee1bc626c85728bc736c46c18e1700b21bc2271c687003e0db44598be1010a032c23b847511724f1c34b80af1b62016470b436b82ee05fc9a684e306d6390a271c2431c790dae1b5817f269a00ec7238e3f082a39341f7808500c205dc00293bb01821b243d987870d8a1f5c3a686e100da007c0ba807309c6481438f88b91c26158a271d34d010a0c34196928b1b7215cc08493e886d705fc9a6803b1c8e38fc20a8e4d07de02140308177000a4eec06086c90f661e1c39686c50fae1d34370821d003e05d4343847708ea1c7c45c8e450286158c34b84e309c22f8467d836b0bc618b43de87d907221c741218322882b00ec1f7808500c205dc002817f269a4eec06086c50fae1bf437082b7115e248c20a8e86924700ec00f80850d0e0db44598187030a0034083819904a2099413482670c2636a46bd8e0b277e016406580ae915f0adc9a68e47082b11e49c8424fa64e38e20bfc17f0da638a20bfc17f02ee093c20a86390c82175c002801f0d0e2f745f08bdb0bfe502a378c0f5015d093e0bb824f003e00ec0bf86390c82175c1f7808500c24e5c06086c90f661e1c36387c70e7e05dc3698e391c3222bc71986f11c6d22be06e8df08da708e40bb43ef83625014491417f8c2605dc01d93ea82ef00ec002801f1cba05dc4578e570592387473286410c721a2434385c10bae33cc5ed823502fe092c2f2824d1cb22a0494c828a82ff38ec15886d282ef001472b80051ca206c40428061115e399415280c10d8e1f1c39f86c50fae1d3401d8e5d003e01cc0bf934d1c7605dc1f7840311724f8472f417f9cca39740bf84771c6522be002803b0c26397201dc0050076117c23193a71cae118c9f646d186da0c64599403b89060014344803b0c3d108e1218239074a388201dc03b00e61a1c21182b907421b4419483351cd11b460029416884700ec00f868708464d349df847f177d1aa69d7879c88470014a0b803b89060014344803b0c3d05fe31c86410bae394470e8e651cc605e634b85c119ed00ee0bc8401003e00ec15c860d0bba30bc34d8c2c807705e49df8073007606c449185730ade13642ba937e8077100401d817702fe10561b6824f8472388a0bfc01f0d0e2eaa0bbc08500c200149ce80c10d8e1f1c39f86c50fae1b84125801f00e61a1c9a788af030e040c007810907e24d1c6dd403b800a05dc01d8dc5052a388a01dc17702f2021403080c127e24f6c15993a1007505de0028e511c764f6c35481771cc505e624180050d12187c0bf80dd00e61a1c23f817912464e0496e417988fa11fc0bf934d01ba1004002801f00e6018431c86870c8605e41d0830d06520cd4281841508460a4c30b8cbf049e2f32211c401000a021403080c10d8e1f1c39f86d117ae185c2118e7902be3742211c423279d185e73184e51b7510567258e451b720ecc95f84e50dae1d141f8417988fa11fc0bf80cb01ba035c0688401000a007c042806102f24e7406086c30d8a00ec3ea87d70b7e1d7c37093d50926123c21884151d6e3a2c21a836d1b0206140cc80b0882b1b1c3e3873f0802007c03084151d0a0ecc30b83f082f311f423f817f269a1004002801f010a018471f8e4b1c760a5c06086c302f21f543af84930c2f154c617417f89060014344817f0c3d0fbe7288ea91cc905fe002847f02fe06cc9fa417f88fe00149fa800507de092c0bf92c7053638720bfc3ef01ba05fc23e8401000a021403080c10d8e1f1c39f861708464fdc7154423810a018406086c70f8e1cfc36287d70e9a1b0c3ea875f0802007c1d992fb08460fc42df84d925d60934249857513c9185e06e80611c3a39641d9823b07e2) (ReplayFast.packedGroup 6 0x2ec002831b0e1a01bc10d86d3049e360a037c0bb00720c6c343808d00e6065c086802d0c721c34321806f0d4602ec18d808d0e1a1a1c0398197021a178c01c80bb272e0c6c3868687011a01cc0cb81030c024bd411c8e59270a36ec30b8089259901be34380dd197d00e601c86af011a1c34039868717b900e603793bf00de12a438686d301761804343808d00e6065c08681d5056600e445746d3800a01cc31c864304361a8e2b986cb0add180603992b527f500e61d9846901123714343808d00e6065c086870d00c2030436287d70d4a105401c85e39b6e05646c740398d0e02340398197021a040c03081e3002600e411c8d9483ab1a1c0468073032e0084951860d01be16fc07086130bc607542b745e39b8a001410d93dd08d200ec9f744a980de4efc05d831b800a273a037c0bb00e61a1c068831b0e1a065c0868bd701761a1c06e80d100e60c6c0cb802d01ae01bc211c5cf045109569ce93bb1c7501be34380d100e602ec18d8197021a1c3423c817f00de22ba0bfc4231b9901be1d9845f01763714002847f043611e42f180610d0e037406880730636065c01682630e1a0434037808701821b1c3e3873f0c72190c28192a30326100445c825502fe0fc42df84350c2e4bac12692b503ae27946c0431b800a11fc10d84790bc6117c06580dd01a201846ed8de51bce378c14b808902fe00ec2188433086a16fc6f08d6900ae02cc13292ea8177001403986870176377c9b8808d062b065c08681591b3902ee30a80730d121a8c05d934d055218046d28cf309060244215842f28224f6205dc6a3000a01cc34380bb062a02442178de3005e065a18ac0bb0c2a1a8c002819300e61a1c357808d0e1a065c300810d054e248c3de8e450d0e02340398197021a1c3400281930bca01ba05dc615272e1a8c002807300c21a1c05d857309b21b4c048842b085e10c4018802f075a0ee453f8de11bda375c985803d07fa11c41fb873b0e7a1d0c3ea87d70f121cd435286f5079e0f346c380050326163c03092d71bb2078c9998013046a0c6c18a84a9260d1b4e3518073017615cc2b786150c72190c369870d0d97160c27f40bb8c72185432085d7272e1a8c002807300c2086c05d8091085e00bc1d683b914fe37846f68deb26160ff4238869707e6258439f87c70d8e030407185e3253235a205dc6390c2a19042eb93970d4600140c980730c8a190c97a80bb0e3e1c3430083470a060a9c36580870e9a17949888eb71b961a5c6b5474d8d0e0234039819702061c34002821b1ba64f4471c8319259a038c3a6471f8c7219042eb800500e6379c6f68dd71bd633cc08086970b82023c153895f01bd02ee30a92f5000a086c9cb86a3032601cc03086450c721a1c0758da3011a1c340cb8601068e043415386cb0e3e021c06086c70f8e1cfc05d892309ca4b626d1c0eb25ea00146f68dd71bca170401d46018d0e1802679c00527951a8e30a8005032601cc06e86a31b06086c679934d273636a47488e430bca368c7504da981ba035c30a934d1b4a1c3434380d100e6065c01681031b06117c37d830d1b524c142f18ebf1b9a391c2728daf810e4b326d4c61d09013696002819300e6379c6f69305257933ce00286a31b060374068861500e61a1c6798de30e1a065c016810d04c62f546d1d3051d49360e06e80d1000a064c039868708ee4e6423d8de71d62065c2f2802d04c6391a679c6390c2a19042eb86a301ba0014039864319e64c147608de71c5e3afc2e0870d0d2e37342818d6b89ca3362679c61501ba034403986870da61c340cb802d021a32fe1318bd48d9718e432085d71c961c7436546d3800a064c6f68dd70da64af2351c6a301a201cc34386af17eb1c345eec197021a2f5e6e481591b452f56002819300de248c3dec5e5115d01be037932e8d5f00146f146a381ba035c0688615000a064c03986870d5e1c340cb802d021a098c9cd824f045216fc351847b17ae22e2351c6150d5e1c3412780d70d0e03440398197005a037411485bf04c64e6c017840101d6120c22f800500c2086c240842d08621ef42418481000a086c34380dd01a201cc3578197005a098c9cd810d0e1a03ac22f80610d46021c06086c30d8e1f543e3875f0e7e3a7c38f46a38d0e037406880730d5e065c0168263273603ac22f80050436190c38686390a0639347258db90d2e139448d8bd4849f1a1c06e80d100e6065c0168263021a1c3400281930d4611ec1278bd7836a374c6e58bbf8bca36e2127d39b000a064c45c871d049e1704491cdd3117b05646d848b981d6117c01d88af9b9605646d246a38e1a191431c83470d0e03740688073032e00b4131939b021a00bc20080eb0906117c00280610436120421684310e3e1a8c3ded28b010e05da3a6d2b51b051c7e6e881591b5d1a8e9cd80eb00c21a8c38e80871ca51c7672685c11c311a8e31c86410bae4e6c07580610d96021c35146cb9c9a38646dc869706322e72357c0eb08be00140c980611bda0a94357934d25ae4af423d821b1bd6030434b86c30d8e1b243ea87c70f661d7c39f87870d964ff2357c0051bda064c32086390bae375c2e0871d257a11ec6f586af27591c7600286d3a69608d46ea46af800a37b46eb85c10c7219042eb82a501d6120c22f8061043612046f5869712c21a8e06086c30d8e))))) (q (q (q (ReplayFast.packedGroup 6 0x34f49028e4b01fe02146b780e501821b243d987870d46076c2ba85870abe392426d8e428d474bdc90a44a98d92030203cc01f00f212a470c836d062a387470c8e2f0d121a1c14584591ada10d41348a2a8953007c03c842f062a12a22f1c461264512a623f857309b215bc2c180651b8a1a24343828b08b2178c1b684a91cba35ec1348a371462185e20b8a2a895301940d8808508c2185c6b88d7f01da030436387c7095235da30bc36d01ee01a43438435145609a4135929f1bed178e23f857309b237140d880851c7635bc7238e4901ca118406086c71c861f1c254c3b307fe4df2217c255062b012c034927284ab1a24343828b08b209541b6842b062a397475f82690a8228c2215c68905161a1c6b88d810a8201ec51843158d0e10d45158bb904d2150473142558d120a2c71d8d6f1c96391c2a0843514a601ee99c931480f337140d88085000a34ec6ab8d3d1a820194076846106da078c06086c50fae1b8437e825104ca09a41338d291a6e022c02a928d01e234b405781070332060200fc0050d0e01e406680d9035a007c6ef8de51a66375c0448065054201ec0c98ded2696482c12f826308da37546b482650036010418a81d501ce095218ac0051a6610d412ad2011bcd01ee15e93b6809f013c03d417f800a34ec6988d610ada357c18c831481030c6408482a100ca1a1c1b681e316662cf4110855901021bd200fc08500f24bb430a92f502fe3a147118d851d064d941d985c1037a3704084801f0bca38fc746934b1bfe010400986a50fae1cf496d9286803f185400f854103823a2a0bfc61d0c7201e430a86410bae036406686450d0e05fc7158eb9262206f41a38dcb06322cdc1b6937482ff01e40e086450c7209541a380790c2a19042eb92ed01b20334344868702fe01cc905825f04c61164217826503ba12a42f1861706220ea47104255837a01e2039c0731c9501e612a800500f234ca12ac255000a352403cc079011e1a1c153842b04c5185e3448459063237346b38dc9086a2ef42e083871909178e905824b0bc61a8ca0386171c5d178e2f18b808d4717047528d770c2f10d45ad85ff16bd178e5cc841716b112a60428dd31d824cd49cf8eaf021212a212ac0850362185497a92ed0d0e01e404782a704c6008c12f826524164d2c2f1860108560952300c10108ee037a2f1c6150d0e01e404782a704c605e4215c0f9085505e631c86410bae001469d8d611aa215b40bc8d5e89530ecc020843501ce026c00986a70d7510be34484590d0e4e4c6e68d67086a2ee4637838716a9095600282551aa510ae0118415803601da12ac0051a76355c69b8d290542010421a80e703ab4bf404d40818f121b540a4407984aa18540c98639000a190434385d7010235247428e231d06361403480f90b82179403c801e810318e430a86410bae09540c9864501020d1c343836d03aa38ac6e58eb926220c6459b41d584aa18540c9836d0c8a18e4040834703aa0dae07c831b80d201fa0eac0050d0e34ec6988b391ac105fe1b686450c720d1c321850303aa15040bf8ec884ab1854322863901020d1c71f8e191b720c6412a43158d2e2e1a12ace4d0c8218e472185d70e3a1a4c5ce41d58d0e2ccc5e683a9028e36dc1878dbe817f191431c8347000a1a1c69d8d311a9215b43684081810218540c9817d00d6191431c80be80f32fc40bd807913e9064e9e4860682ff17949c4417d800a190431c86871a7635246a98d6106da17942eb930d1aa102fe1d4833f2652053a05dc541000a1a1c0be8d488103001469e80f900d601fa039ce4d0c8218e472185d70e3a4d12037c051010100e60259272800b00e4002807300de093c1644073800a024403986870176065c017842f01ba02fa002c03902fe064c99f803900e61a1c15a83a1065200140af9308800b00e40398687056a0e8419a8329000a4db40b2936a832700e40bf80730d0e0ad41d08335065200146ee815f1b6505fe002819300de00e405d80bf05620ae40ea807d082a17946b940bf8e1a4c4c01c40bb863601be1d38039800a00e49b88ddf0d0e02340398314807302ec002807300c200e4048806f00da4d3412a824f02fe02e405f821b08f615cc2b793b508561b4c26c83ad077210c438684f11bc63a542c283f11bce1cec903861682ff024400280730d121a1c0bf8de3032e00bc1b5842e82ff024403980610d0e178c25481970c0200bc086842f085a117c23a843102fe03040438083256a35ba0bfc6c30faa1d7c0bf86178802123a254c00500e601846ed8db325ae37b4074847101821b1c3e3873f09524ed41d683b91bc20ff41f884d909ca15cc6f545e3800a01cc030870d1bb64b5c6f680e908e2030436387c70e7e12a49da802f075a0ee46f083fd272912a6344836b88ea187a127c47d277d01be01c8091000a01cc343806f17ea378a037c0bb007201bc04880730c8a18e4343864306361c340cb8347005e10bc127847508f637347178ec11d7e140c18c869709ca2dea037c00500e611f49da802f14fe273a01cc03900de4d346798687011a01cc0cb810d0e1a22bc01c806f269a33cc343808d00e6065c086870d000a064c9a6836a80df02eca0b803900de4d346798687011a01cc0cb810d0e1a2f521b5c4a906d6179445e44a9977e374a0eace591c761794732406f8072) (q (ReplayFast.packedGroup 6 0x1dbe3c6876e8ebb1e343ae47498f1a1d22376c78d0dd91ea63dc87a88f431ee43d0475b8f721d6a3a3c7b90e8d1e563dc87948d4b1f7435247a38fba1e8a3cdc7dd0f351cc639887b68ecb1cc43b247898f121ed23c3c7b30f0d004e3eb80128e6f1f5c39b462d8f8a18b23ddc7c30c591d563e0862c8d4b1eec31640138d4a004a350c6a100251d361b681b1053a0e3237dc06d0df51d0e33792708e7f023c91f40b7811602da059c08b01650c1e32a830686131954184422780da089a214c091085110b6048842c845f01b4117422b80da08aa114c06d045108b6036822c84c7023c131425b811e096a12ec08f04b9097e047825e8e77023c8fc4261811e09821bfc68706fd134632984d0829f01ac0a7415580d605520abc06b02ad02c604580b0815f022c05740b5811602d20a9c06b02a5054603581508b7b19442de44d78ca6135a269c65309a5133e32984ce89ab194c26a43058caa0c12185c65506150c0e32a83028d0b193c34243818d0e0e021bec68706f91cbe04691ec832302340c8418f811a063a0cac08d03291cb6209807280ef023c03b421b8362086a38fc65524511c7607d92ca80a3014490a470d80da47a2382c0051ac11bf60028d5e8deb00146ad46f3800a355a370c0051aa51b4e0028d508da300146a646c9800a3512363c0051a811b160028d3c8d87001469d46b9800a34da357c0051a611a9e0028d2c8d4700146944631800a34ca30bc0051a91156e0d4855a8bc701ac37945638f721c122afc5f70d19156e078808b016247c4057455780d62f2a271c5fb0511121600c9214885f1d7c248442b8ab2155c9c683928847059c86143918382160c0ed42ef8d0614ea12ac7890e5d094611b823b1ebd065e0028d311a8a0c4c69d41938aa629ba060c7310ea901ce1d3801f80e6007c04680050d0e06ec0cb8021003248ac6a98d49011206ec95181a303324ad438680051a8234c49968d291a5a0a5c03181b5007e064c04b86b90fae1b142f180c11aae11ac9028d5e83270014132826926a234f203fc08d038e180203bc6871b0d01ce00f8687011a06ec0cb801900424a8c0d180fd0e1a0ea403b80051a6234b40ad8d44806b018c0328db6803f007c0398de51bc6019c234807f1bb6377c1d580051a6603dc9a68dd9053a4b5c036933900ee375400c80350096014413381791ad237846d980e5086e06d40ea407f80e6007c9a68615032501ce039801f00fe39440028d4901ee4d3471f8e8500da1a2499c80771bfe0a24026804b25ee01441338d9d1aea094473f407f800a09546a4407380e603dc03f801e82f301b40de832d029d01ce177836d02f2007c9a6839100e510660f284188723007c20c801b072101ce00286891ac24b840394391a69a0e44078808b000a350403686890d0e0adc20c81e51a6e0a2413380af1462073c90e856c88330adc20ac06d08450e460028d411aa61a24343828b1a52138c1349205146e28c422c861685df05e400f806d269a001469e80f71c8a38ec344933900ee0a24026804b25ee01446c88d6f262a3904128c45b033610dc4bd4179803e18540bc825104ab03f403fc06d00fd09460028d53257635820bcc0fd003e4d3403680051a7a4a5400f934d1ade001469e8e450c62191434483a91c7a05f46f9830302f2013497b80511b22390422d819b05de10dc4c7417f837a037a0bec06d25c505e607e92c88073079410a401f8072007c6eb8ddb000a34cc99c82311ba902fe04791fa8073007c01c8e231ca200146a49339046237fa03cc2b30c1900e600f807925d200e205dc0f700d2023c343933904a201da039c0051a7a15b47548d5e8073007c00280391aa638ac72c93390462381a01cc01f00f2001403980bf02f234ec71b80690a821a5c4978039017505e605f806501760c540bc40bb88da05f40478dc50362021434486870176035406480d902fe4ce4147841504c105fe002856d1abe4cb434b80c10d921ecc39687870722158c18684d902aa05fa05fc17d000a358499c80be82fb023c00286871a8203dc99c817d04a3006c0258de904c105f6002920d1a8101ce1288079003e01cc0be842b085d094600f825100f210640394251800a350471d86a3085d02fe71c82311c2d02ee04786890d0e4aac12f407b88ee187a03cc689003e01e404782b30d0e097c13181e7051e008c00d807b24e61a1c159808f04c6079c040c005265634ea03dc00524e6350203cc1b10c8a18e403c80d901b618342df807b1c5639140de81c1068e372c0408eb680f701e406380d3037a070403d80bb252a02fa05dc0c701a6001494a8d3c80f7007c03d8419017e1a8c12a407b8d120a2c3228639068e001469e8e3b1c32392c6dc8541063201ec50e4079803e37140d88085000a01e46a98e2b1c8a01940f1836d062a391472c86890d0e0a2c6bc826901ca28c41288a3b0dfa1f5c36280c10ab63adc9028eb108b228ac2428a2880f3007c03c92050abe1a8c20c8315017510ae02592008177481400280bb1abd10661b6801f1b8a06c404286890d0e0a2c271842b04d20394518881b146e150420c8e370182078c9c144e3800a1a1c2b684e31a511a8e1b680ff240a001434486871a82398c034854126720a246fb8a3104d64a546b8455fa40a37140d880051a7a38ec70c8e4b00ca11ac2a08315000a) (ReplayFast.packedGroup 6 0x1304736c2f31cd31c643b84e658116023c0468fd1219a09a48674e63811602340d5830106cd397e045808f07520a1a4b9c08f011a397c4b98967049a0e94870497392e6226a72fc89b05ae20e472f8973870e25ca72fc08b011e0dcc391879307520a2c14385f903f2254c72789669a5303346944e5d8b92193272cc5f50515395e3ca85a49ca707f44764e5192660e1c4424e4f8b1e169a726c0290429392e34d880e9c9319543464e478aa2151a722c69b113d390e33786849c830abc0f682289c7f07d40f285d9042907d61548e3a83e707cc0fa864c9c7b021c14993729c7707941144e398b0615c271bc5c107e938ce15081b925e538be0e2837b031d38ae07e8e7c889311243464e2981fa38960e080de9c470a9c13a8e1d83ce096a70cc06b0a0135e62568d789c2f163c2d54e1380ba2e02211c4231c2605640b390cb0bca4262709ce1302c2405c2f290249c27411c2f2906e9c173edc0b08f9e9c0f05747814e0381fe03c47da4dff806e10d404c4df78a82107235fc2690d7d37ce02c813c9be31adc04b46bf812e1afc5e84de78bca107a6f0c08f0562037a6efc10502123e826d1c5f50165367602e80329af7167433a864c92c316f42fb85f9016d256e14981e104ce094a4abc1c30226055a4a6c67106c21a1249dc28301e602ca492c28905164ce40d283450c621b141b6861692070e54170837c91db16342d348d9894a141c260482f8f361e3a2f5c7910b4d05062c693068277050400c813a87d30fa44b085eb1af6256c4928085011214c447689028bd71a7449d43e987d217ac41743e987d235ec4ad864f11b225342fc868d1bce190c267890291b335ec4ad864f12ae34da2f5c8d907d2377c08f8de1129a36742f589029b3b133c6ce87810ac61d5a2f5c3c90bd61484262495787d223643218957099e0f2448143e987860fa46f3890307ae25344abc9570b1e35fc2d28d838f261e9a476cda31aed1d5e041808703fa09ca1f4c8ed07d20f0c044808308821d5c3d18df107aa360a6f8cddf00b60f8c6f0cd7b0bbe256a1f4c8ed07860224041890308820214044875724ae37821efc3df003a0fa26f5c05708960ee41f04de98e320bc26efcddf1206379e04480851b4637866bb89248bd717ac3b64ddf89a2368c6ce4ddb85b60e0a313c7690f22169431384be9bab0b6c1844dd38cee140a6e8c6770681373625684d29b971ea42f64dc9895a13426e2c2d9060d1c0e3d187029b830f5c2de4dbf9f264da26ddc6dd0e4536e62a885489b3b021404484a31b3936de04280891aee36d6253877f0dba13026d9c7370ec136c609884d49b53166c2cc80329b4b0b14a0c4da38bd61e026cec54b1249365609983089b231d6c3c04d8f8596187a6c3c2d506ed36160f3825c9b07255c4a68d7f8112021c6c04d7b8d3625822f5c7a91b061d6c04480830bd620bc6bf8d7a9b07022404385f1129a255c6c0c58f0bd917ae04380830ac609c415e87a90eb602242f58d7f890610fc476849b12761a744b045eb8112021c2f54d7b8bea022404382cb0bd7187c2fe85eb12ad35e609984d09aef129c2a54d7585620dec9a94d7381164f9a6b8c01904211aa635485c49adf015c058439386da0e4a6b6c41b263a4ed26b5c30100b2085a6b4cd6b035e35a26b5cd6b20e606dc8744d6b836a06c40dc90749ad306cc0d890ae9acf4c3c39e474180c613943df87410291358632a8651042d357e6af91a1081246626afc3fd080646726adc04b0161355e08985569aa717ec22d4d5181f201ba6a6c213042a0b741824d4981ce010c21c809a9a8b3514232846f23a935168f1846323ad3506308868c9a7b194c34644239a7a05642114d3da03e05848344d3b811606aa69bc5f50d1934ce043829d254934c63d7877f0a8934b616c83029a53009c0a74cf380d6072406f4cbf805a04da5fac61b0d192fc60e5814e97bb0064906417f80d605fa5ebc0dd09412f562c3921e979b0e6406f4601855607343004b59839a2d625e5c1390282043c1814bbf875e0fc25dec4d902a12ee62f9868c97331cc43014b8191720f925acc2b924392ce616a8370966f10e404c4b338062085a537c2fb042d28de30c868c9463177c1094a1d8f02479a4fac03107c527969128214939f193c346495f89ca0522497c02d0431248e352870e885f1e3421748bd875e0fca3bcc7790f7522e61de83bb0c990a1602a828508a202ca457c1b30f19206e2f980b28fbb1c6c38747d9809a48323ebc0ff09411f562db868c8f9f1f1c0a8455b80a6156a3e3c677067d0d16142868c867b0cf431f834483ab020c0ea403b88d200ea3e2c08725cd1f0e07592188f8302246da409d854202723dfc46b25b51ef602c922e8f731a1c91947b788c64ee23dac083280115b6002856c8f67016499d4181810a060204dc0830135094e0438252830702140c14187810a061a1f9c06707e5025e0418096883f022420f43f180ce0fc21fbc06707ed0fd603383f4830b02140c2422180ca08820a4c06302911076044841c8133020c04c4257810e095a3d7c7cf0f7d1e7e3e7879e8eef1f3c3bb46db8f9e1b6a3c9c7cf0f251ba63ec86e88f1b1f549e046a18faa1a823a5c7d50f5d1cce3ea874a8e531ccc39447198e661c62383c7330e0d1bbe39986ee8dbf1ccc36f47838f1a1e0a3bcc78d0ef1))) (q (ReplayFast.packedGroup 6 0x9c00b808d03ae22543fb88ad07ce14c44548139094a048c0a38e632022407c2a088b287cf05b444a88ad110221cc69480d1019e0334342866d117618341d088c7117e17fc0a3830fa16242ac1879090864305b469483211032075c1f388951102202441187e70d0a203441947e78fce02440138017011a14c409c8821094a048c0a38e632022407c2a08824901b34a406880cf019a19b4418860d074220f42ff8387216246ac189916c901305b444081d71a52033c066808f1136202412683a1101e0e1c40648f582ca428244dc16d1102225469480d1019e033404688f502f60e842b9889b1252093448b855912d924a6047808d21be435418790e091eb05b472888f5049a24a247ac8811a52033c066808f0742203241cc12312e520368a69095062646221f3c81903ae0c841f3816d107220344038d29019e0334045808d11e6025449e892c90330c8416b83e702da200c6948091011e23d441c88190ca624b448388f312ce093420b909723160c441b887250d1a1ea473f493d82f63ef47ec831107423f6a483c653177120661f388f5127a0c840b68091011617cc22c8839019e00a430e8967049a089c0618017011e483440c85d912ba087c8a5914904863cda40cc8dd120e20e40158017011e00a44a983e5103124f6694816d07ce0c8447a88f3120e250c06880cf018600ac00b802911ba0f842508227126f12241e29171216e0c4c8d848fd83fa16b2354c21f0d5123d632788030d1a05b406780cd0c360e841d5489f913e3f342198fc8913f10d421b90b69137439c83a831321b522168068fcf06263fea440c0cf0052089a3f9c091011600ac00b85df07ca115430c845a86431fcc1904819842a0f240fe91088fe70f9c44d816d110a22540eb87f31102206244ac52f1c85220644f817b01a20334047808d110215cc2ac90e5049a22521f3ce45100605b472f869f07ce392c34d894902da34a434d8807126623d40bd80cf011600a40468095044e3f647de83131fa5222e34d894887cf075c44583e711f91eee3dd891f8ede12fa47ec1d711fa148c44582d70cbe022c0138017011a06ac08f813d0caa209c49b893d11fa163c48f84a711d3130440ac76f0f750f9e0eb80910116023c0468653123e06ac099835507ce24f4126918b082e157c47443e790b6005c0478029126e08641009105049a24f20b6c16d07ce20544878e5f8d3620f2403c5f3100d39662d389258f2a1c52487c08b011e0b2c72c485785a6496a429c2d305e520560b683e7102a1a6c46348498a563722420c78926e520560b682651006005c01483a9242a205442488411cca35844294849819e00a4113808f011a435486e82391e29205600b92150752033c0148227011e0d9c32a88151092215c4878f37047e4522487c23504623d2a42bc0cf0052089c04790ed220608e479048498d1a005c0148265109120561d283a904ca022c1b6885710a6205242bc26b04ce4002429c68d002e00a4424c5f10429210e38893569083022c046826b04ce3f5a40acfe704d2444a403c0910116126c22c480583fa393a401c0cf019a02441d0801e82db34a406780c30122005c014864f06ca4834113816d07520e940eb801f0642201442188070422205440181fd10be209e2f8868c9007023c4014807874a0ea40478807124920160488365074a007c0eb83a90186005c906864f0d1a201440388270d3a20f2403c0170052397c2fc8216900b005c01482650422201c34e88c7011e2012403c08f116a20160fd88039cca200c1b690f31e4e08e48894803a20e41e418c90ec8ff7163c12685e88fdb105c2a2432191161a7444f416d86ca34a40b683210fda1fec09088408ff7005c1b280c3241a1fea400c52d1b911fee04681211086215c0bd87fb028e05740ac88530a5a3c723fdc08d1dfa01d442447ed804e005c09b80c3241a1fcc4028dc91006051c8bc87fa864305b4013801706ca04dc061920d069234a4047808d10021fcc3fb87ed05ae0bcc387871b100a0c8440184ad0cde13fa190c2d70641201640280d1019a14b429887fb100615ac4038075028e153c7894801921e0d941a4887310820b5417987170dda3a1a0b6c365069220040b6887310820b5417987170dda1fcc743c19d02f62212400c8010246048442748018fda049440043218cd6051c745832082db033c0148227121e1fdc16b834906ca1fb417987170d66009c00b8137018648341d2816d00ea1fea487c027002e0d9409b80cf0052089c061920d0692243c42182d305e61c5c35983a502da01d4451416d82da3bbc18c8ee69d0b033406181da921f009c00b8365026e030c06681db1a520d241b280cf0052089c48780c3002e48342978d29019e0334047808d07423a14745901a9d0b023474283191d1a3942742ceef02c24162487c2d7011e023474382f30e1e3a1474581470632243c746c17b204d3a2e80b836d20213a1e046885710a605ec0a390109d0b0b5c38d931f06e605ec4878e838cd61f6a4b9c4a50a1a13021f3c8c512e60f9c406817b1259398e33581470a1a048c274925f09810f9e7318e5f10720244045802b002e023c04681ab074a0d9c00f865502661a34483892d0be217cc4a983e711e6259c1e5824d082e463273fc5f10be6254c47989670b1e093420b85ec9cf3129c28e81251cdf) (q (ReplayFast.packedGroup 6 0x1b4035806910f63cfc79d8f0102b63b9c26681db1e7a04cc1fc8845069a21d243dc57d007a14b443d887511f6233243dc57d007a14b43418e4500d221ec244893511f621e42ee85f3111e0fb43698f691c9224da47dc14711f524d62ee8e8491f715f429680d701a601ac03485711e2521ee4438ebd122100f62be868300d601a40128015007a177c49e83e510f6221c46988fb129624d243dc57d1c8a1a0c43d494b87923d9c1898f0a90f7177c32785dd004a00541f2806910f6252c75f8351043e3d9c7b483f911ad3afe034887509120f2443c86d117713af60358069028e0d44783493d9c8a00f42ef857d0d06009400a83e5127a21d410f85dd11ad24f62008407235a24f40af806b21661004728493d804a005475f403d8afa1a0c722864f00da01ac03486c3127a136475e803d1d82057c8438ec79cca1a32760c06d004a00548ae8ebf8bbe0f9201ec0eb01a60314036806b080e00f443a8351210a457c0ac8463075e40f41f881db03521cf40cc8ff7261e2cda75ec06d00d21b0c0358021002a3cfc79d8f0108c6056c773813d027206a40cc8ed11c92039c7328f3d07f20ebc021843907e239fe6b380989ccb009400a85b507c939461a88874927b14d42be488d80d601a48dd8f8b02be42fa41fc5f90d1915f62ef883f0afa01b400a80231cca0d9410b888d21fa0ea411f9154911b08d411c83a9223520fe728857d00d23e6c73f836524ba01b40348f4500d63c4400a8023127a085c79882311ec60e8c7bb8319107e07fc4464e518afa391472880691f3610048ef457d8afa0d947324eb78ce20d84496457d9d6e39143278069002a008c2ef82170afa0ffc20586d31e5608c45fa8f5c9d6f3adc7224eb989be41da75bceaf0afb15f44694eb580da01a479f8eb1a1ee08fc8a84e878cde3a1a757c06d00d20ffc2058f3e9d5b248c1784ea983fe3a72752c2f31d4324942d2493d8bb624f24a5c88d043e252a74fc231046a3d8a74ec32111d93a6611c816720593a56782815d1dd53a46036806b00d23a44780816720293a46036806902c205747734e8d85a607fc2c688ed0cd24a72745ce8b122214944664e8b8a2214544694e8780d6240625684fe90f7240410f887a9c8b3944722806d1d163a3474391e5230208e430e91a89d0f01b40358e91211e3a2c74383630bba1444443821f12713a467458e4502c23a3603580691f363c4c26f8f8a9d1701ac722850112313a1e722806d00d601a473f85011d0e3e6c7b88f131e8e3e2c18984df10fe19c43424e879c8a39fc743806d0476090c8bf861d22ad3a1e035850100da470c8dd90a922ce137c342866d0ce23a1648a821f10fd39fe06b80d31cfd399606b80d300d639947428e8702c239fc8544e879d0a035c0698e7f23853a1673280d701a601ac0af816b219239fe72185709ccb035c069806b00d2390c2b88f9b1ee2058c7894e459ca2391272fc2210d6a0522728c0d701a615ba725c16502b24292722c0690dfa193c0358683146e4704863815f1f2d37a60ff91349233246434e89109bc3237c34e88d29a531c441794b99824a4da438b876f12e5272e170834692db034c0628025002a076c099868d06160c142db864b1a9a13542fd83e292cf17ec10a495380d2235c4a985c112923dca4a9c06d00d23cec8a7823f21e1252611c8235222124f643a821f11ad24de1a88357107d24b6036806b05b20d0a3bcc6670ef2139a494c01b044d1b9613182e106fd1afe1d783fb07e11af606580c90c1906061dc8428800707c4113400186da09a400181810002003435f40038dca1b8c37f86bd0f8a000c04b41878a82061a35fc2930d7d245e0d781090291231e1d2837c917f0f0432648bb821e006c16e813690830a6c11042c180ce170404485e503c60b041298b990e010b0616088410c0522de3d1870e909705441a347d38e321f4c33e47fd8ffa048409289ca8ffb26540918aee8fd3212c3f481250ff9212e0918121109522d6819903709be404a459c58f0b2231ea3fbc0950fed22b6343868c915312b4451c6770c99226e1e484c50eda1dc43ca87190b5618a417a4881879221ce2c785a4907b188c3128e6e90670f1c2d24831837e3782412c3c90c4d208e2c685a5087620863ae8796903b19dc27c481985be04b4184480f8aa21512406c58f0f1e1e8c2f348098bf602b414547f783421dac26147f380ae02da3f3d14b22c217948b444578b1e0f9e2d383219bd21e62187c16d06420c3c462881d10e634a406780170052089c1a983e7043e22ec2ec88b7042a07f483e8873019e033418c83a122390f9e40e80910116005c047802922963fdc8b0826904d6453c878861b0c3a08542dc845722c6457421988a4861f033c06683a1061d0c462f29158861f0c84439816d11020c3c2ee88bb103a005c01485df116e08540fe821f21e20c44879430f82da220419088731a52034406780cd07ce1a1433688bb0742231c45f860d0bfe0c3a1f3c32107ce22d40b6888110e634a406880c30056005c3f388ad0e8622a445187f3114a0f8425089368fcf141419083e7116a21cc69480d1019a030c0458017011a136433587e710121fdc454856b114648340d590bf1e2613341fe90b89013153c45947f7894a022c04684e90eea1da4260811f03551f9e1908e8507cf21cc0b68d290122) (ReplayFast.packedGroup 6 0x148ef8eab081628dc8ee47e5863a01a43f28e311cca3b1c7c48f87080a3de40348d4f12cd3b1e03487e51c623b1c6ac8f9507f2259c7bf4ec780d21f9471883ff07f63df40348d5512cd3abe0348f691ede0ffc7b64e65863a1f947188e65127228da732ca3700d235646a783fb1a9538c606b80d300d6190c31c84ff0ae524e601280150ca619441f247e580d23e2c7cd83ff12723e5a18ec4870fca0c742c0806912731bf46ae8a368afb1334718431d8fca0c740348025002a24e473286fd1f2e0fe42be8f809ccb160c2434e319cca38c24a5d3f90d890b0623180691d5e3d3c14d860f1296186c7c18f7b05823d6a757c0d5004617d412e4e65899a3992728c021002a1954329813c9b3f035c0348025276a1cb639686e093973e3c21b8ede927301a43f284870b063e2a3f2c48712721f924a2c005146d24e61fe8407000a24e42c08eab146d24e62c191dc8fcb0c743f284868afb13342be47e5800a009400a87e5099a0f941f0855f8ca2157a3f2c7e50802160c8e647e58b0e160c8e8457d87ca0f842fb8e3089df19dc4e54487890e00f449f84eb8d3625121dbc06d22ee3abc8ba43b5a276102c89c431d863a01a403a8ef2863b0c741fe83b51b3e01a43538a36876b0ff46cf840120ba01a43538025002a008c2be431d80d20ed418e803d0a5e3bdc1fd83b71de10c761da80691df2121c034831d07f63bc41db8529127d0ede0348d2b0d4e2124763431d89b201a469586a71dee13ac277831d1092160477a8ec711190c76034806d1dce01ac7718eed0d4e017c3f2893f1ca23bd44468463076e3c9c7e48efb063a16fc30a8eeb00d201b477385e1046216e4772431d8fca0c7449c4f2780d203b41d48eea876f01ac0348ee3036a0e94777431d80d20c740368ee700d63b8c69586a700be3f240078efb05a239721dac0691df20ed401e8e8b0a763bda1dac0691e4d0c76034806d1dce0a8c14a8efb0c2a3baa007d2f325de0fdc00783b7076a4b3418e8fbc9f93170415192f325de0fdc00783b7076a4b3418e83171f7b19f435287c89e4f160c2c28f159dee0ffc77a4e518c3201a4695868c890f15d42434dc7946e3e1a3c5c7150716091236dc6191ca115fe51b8f6c890f371c24385250afe1e2c36d81729e27191c31d84fe9ca338c4722c653146d38c601080151c9204f26e3c4871b8e39447188f131e2a0ff401e853d0ca64f8c7228a3700da45c41d4823123353c5606b80d31e2a15bc8ee4f15807a14f43298e45146d3c4e7288e31007a371c29e8653090e39140118f1507fa3c4c01e853d0ca6391451b91389e2b3944718803d0a7a194c9f184871c8a3c9c7288e31007a371c29e86531e293c9e51b91309e2b39140118f138faa35aa718c69f1c613b26036823522f938c6764840307fa39446e38487007a01b40118f1512b238c47938f131e8f16e46b54f27a39e184c8e94f1580da008c2ec8d6b1e273c4c11a823f22fa18748aa4f13a1fa450411c861d223538c62018e4500da17047188a3722f93b262928ec89e071a744b74ec9890e01b48ed91770c3a08e48d04ec18e220be2728c4871ca201b481f90630c3a08e48254e51890e3914012801500460ff46cf8a3720ba15f672883e31d8215f481a4ec180da08d48204e5180da41042dc82352069367e01280150ca619441f28d9e9b8f121c7228dc720a6365c51b4dc7890e39142928dc71cea28dc8df4dc79c8a00f429e84cd0ca628dc8db8da187fa46c2243c03d00d239442438f69081621ec8dc8da127c641426d0ce5100d2121c7b4806b091705648514487890e3b04203840b1ca2391401e853b1d4e472c34685f300da45dc012801507c616e411a913a890f3b04203840b1ca2121c24584d91b42391401e80d3018a01b40358025002a076c0d183a5104e3b24329868d0be60f8c859916f238e027487548278ca2209a6d0cec1080e102c7288e45007a01ac6d081591b8e42f4859853d098e3c0a6d0ce511d82102c722803d111a419c6d0906509d614f4781cf030b6a1a32781c6531c8a009400a84d51da31a342f983e29d93009400a853d07ca472a760c5251ca201a47c4806d1e7e01ac7868487091600f406980c50a7613640ed83a51eea06d418c82a1013a3c640d281a31db63bcc041810525993afe2fd80ad08b914ce26385329ca30fe420080d701a601a4728856f1f013af6346894b81ae00944a54e8587661072728c025002a3a141f2865112a63942742c9530ca639463468e4581ae034c034856f0df925b610085ac92cf1a344a9c025002a17cc2da83e2929717cc214493d90f63da249ac7910ee923ee2c685a4911f101c859487b8802101c8d6457d92ce1a3201ec57d1c8a193c036806b00d2008400a8683007a3adc19e928910f604f46f0868d1cca223444788f507f23da40ad8f0c91eb01ac0348f6702b63c2a447c40702b223d2446c88d0802101c82d488d80d23bcc1fc8ef090f715f43418e4501ae034c29685711bc22234035806908020fe47b88f131f02056c2668ef8807b15f43418e4500d600f443d888f0802101c47d816502be407426690b291f701ac85191ad02b21334828488f90f600142be803d0a5a1a0c327806b002a008c43a88cd028e177c72890a30d1a223c2ee860f0c36085c4a9488f800a25b243dc57d007a1a0c72280d3018a)))) (q (q (ReplayFast.packedGroup 6 0x1abc0a28d2f0d1a254c7e4457d801e05142be8953028a003c2be806b00d224e4357868c8afb01ac7ec83fd080242da277c5870ca60b06327853c801f0b040ac888f0afa0b0427788f50b0e0b040a284ef0afa223c47a88e500d6160c00783178c6a18bc281400f80d20514447857d058213bc47a8583001e3e0402fc3f91f2d003e160814509de15f4447890b11ea047c47288490d063c54346800f0c7e19cc0eb87e9061216dc2f0400f828a223c30880690c363b2414a89111fb6020c072860f028a223c30881b70582041423784ef0afa23d447284d9259a0c5c2c18e1900d21a0c282806d00be1b6c2eb85c1001e2562488c0c5002a368a485cf15177123963418f1500d214e432985870b0624441fc8f8109ca2ee448583f901ae03140348025002a23942148f7b086a15047ed8f17128b069405849118b06035c0698069004a00847cb8f7d09ca242c5dc88e508523e3c2a084371e363f6c0d2819091eb1a0c29d811f0d06403429e488f89de3c544b3481b894e12fa3f2c5810ad51f8e10885bc8fc32f4437f8e3c8db73e641fc8f828c2301b40348ffb1e7915fe04180891ff115f61608159058205740348d590dea05142be8f7f07f228dc7ca457d92a63bc2277c2c100d21b240a2806b09de3c1c6de8401146e392a277c2c102b213bc0348d4305821b240a288f507f215fa277c069058205646a1891089171b243464145858201ac0a2848b0c2205142be80690da613bc49c8025002a16e47684611828a0b04308815900d6223c85d46118c2218647de46118ca62f544a2457d8afa24e430e87e48afb01a43698bf489df399475a82ef846a445a0a2c06905823da40a2806905de3e240358f0d020a353c3698dc700d201ac78683a51eea06d40368f3f07523d7414a831909de03b42be92cd013a020c78c81a51db515f60348d4f0da6118475e8f8489df01b40348f3f00d63c3406980c500420e440ed8f8b07520e942c381b71eba3dd47c3829501da0c64232809d259a3c643f087e309de063a1dac677068d0bbe034806b02ba3c320a2c06900d63c3426c81451f1213747c580d701a615ca0a2c069076a3e1c177806b1e1a3da46a786d3028e05142c18f8b0d061a342fa846500da01a479f86db0afa0a541518f5d0c223e322bece8b00da01a479f80d500be008c97993310afa206a745c0d500d2008c043881b84ba3d4236dc0c500d20054073881b1db515f60f1829b044216fc2f885e0876b0bbc034806b1e1a16142c38f8b09ba3e22177c06905de3da218ec64709a90bbe26c80691d160bbc7c442c1863a0ed42be807505823f5c30c90011f9a3ef47e786830db6404629e853b201b12b426a50019fae01d403486c91a8628da7ebc0750afa01a47eb8f691ece0fe47b64fd7863a153403580750afa3f5c1da80d3058203140ed8683243e14ec26481330a0619dc1b34ffb87f23d0a7edcedf07f23b62764cf5b07f23d82160c0750afa0ed418e806b00d2017c2ba8ec91f9a0b043698f791e1a3bcc2c3868d036e3e1c2ad84651db6020c07384390c363d7414a842e85833f3403580691f9e3f6c78581b70b0e1a341608f7c9fb7161c1d783f91f9e11bc7e6806900be3f5c7ec81b709ca1a342ad8edf0c363d847ed874507ee17043078f989fb7020c14a80e50d993f6603580691e160fe47874fd780d2223477a4fcf8a9a035c069806b00d2009401086430c721abc9da8a7f0a0613942b6890a9f9b01a401080150caa194c09e8d2a9f9301ac03486af1a5e3c2c1fc8a371e1d3b2603a857d00da01a479f8f3d07f23d0c034806d1a721b0c51b4ec7a3fa1352757c6730a053946136809a922b16e4184457d922a0ed418e854d00d6394426686830a7215f432186390a0515f61da857d1ca301a435389669c3301ac6cfc6470c76140a4b3c93912cd245649c806912231b244b345778ee2121e38c82f8876f0edc7b4840923590ede20183fb1ecd0ed618e806d00d2008c24389151b3e3abc1da83b70aee3d8c7ca8f4507f23dfc7a382311e6115de2a68e190b123a2a1dbc0690a9a38640358f871f123c342bb84dd0b1224421dacd9f1ca20edc1da840b0472467a1dac3b70046476c8d0840723963d1c11883b49ca3367c01183fd080610048e78f471d92450248acec7122a100c7284ec7922a00140368ec71c4e28da763c487122a00147638d5f1caa259a763c2391229394600283fd1d8e28da48ac31d0a9a38640348e511ed23dbc26d83fb1ece3a2c03680691e763da401280150936184c1f189151ee53bc60348d590dea1a32728ce511de13ef603486d30d193c5606b80251e29394606b80251ca228dc78ad3b51df70e9400f4ef1863a153470c806b00d23bcc7718ef709ca0fec7788e8b00d201b47738ef3004a005424d861307c63bec48ac5d91229121e243861d1d5f3abc78a90650816418a78ac403080241aa757c0691e2a3bca48ac5c11229367e7578d9f080610048df4d9fa372102c8db44879ca2121a4a2cea708123a3a3f2cea3080e3a3a243cd9f17e90c763f28487063a25127a7c2011e4f0be4718c9250b5925161fe84031d8e25147184ec792723a5a718c40307fa10040028ebb12ce473a243c31d0fca01ac2438e310816058485d4e31800a476c753840712ce472a243c7e5063a121c2c28e309ccb0af411c8eb49c63) (q (ReplayFast.packedGroup 6 0x42a49e980910596363c8128447276a407c865828ea1bf19bc92e84f90a0212cc25a93b521bb036c0a750db8d0e273a86cc6910a8943566f9813d051e006c1538262a1a300b4017826301ba4ed2854c0d901b642a2867c5ff19d543363d48d80a197007410b50c79be620a40d5504b823e0bca06bc02501ad40fe81f82cb2096409401293b4a18705d46bb503f8d0e024423e93b5004a0ee475f849d01be1a340c5903e9c731a1c71c40d781ae4ed285fc3c12769412e05680910596363c8128445093a412c0c580dea17314bc858c66f09f142be3b787969f9319447e6843104ca42bc06480d901ba0a4415882a705664a849da802f003a0f041dc813f241a16f413d8fc9090628dc31886a70dfa4bb436386a326364e3c1f7803f03a942be1318031276a125c855c47d1b1d42a613180312769428e1a090a18386044c0c850978f964256388876905e618ac2605091a3ce498c46c45778aee13026dac5191b6a203a847c7a70dba1e7c26184c107f6170a83ec55907da478283bc14722f1203e253880ea0eb12d43265073894e35dc93184bea0df048c4cd5069896a052c6e95067894e1644354c6610bfe1aa2831c0ed02ed417624d8d6c9b97372c3c0504184b202441659025276a009401783b9204e4104825c6870d1a117431b849d179a0dfa820c2cb204a1a1c04880a501be1a3481fc3990c6e0dfa813c1bb0321409624b8f9388fa187a6c3cd871f264d5a80fc02303ce369414745ef8b2217fc2f75017879248ea809c69d1659400e1a78852a0030f6c7fec20d0b793fee1698fed8f5e1e9a7f3d35516593f8e682869b1a053f865f5869b17d13f6e6c185a69fb3494417c4fd78aee13127e7caf70d362bd27e6c1ed055e098a283c5190a36141c6134fc98c3e0acc2ec860c9f7b328c7c7c69b19493c6e34d89ec9cc72c64728c69b1635392e0dd80de9c7319443464e378cb2197c55b4001852e0002699c1b11a65156e344855a90470f1c4114e3380ca38ca3a0c1b70e810e4e14e8392807703ac01d4e2b808239424a4c23b1291061e0d981869153194c4544ded88e238da59bc0e7166d37961558e2a9bc71294731490b838238e23e2c29d0f891f0623487c08f7f019c3df41ef83de392a47ac4611215071e0e388f48f6b06f40a840e381c61ed26ecc0052445375e04280891bca378c0438dd9269a375c9ed8ded0c8218e478d4f8d8d0e065401792a101b64ed40e2801e9f070354035802501ae4ed40369313003d3a1e16d837c8c67172c319482b8a5a3a1a39dc2af0e75200e34388028aff113413e857e902717d42f98813019602cc00e842c902717cc20d457f8afe238405940ef9f0603bc04180890bea17c4409882b04263fb2415c5f10bea20aa381c3b909a903be40985f51f061c0c2188083010e17c407780cb0afe10a4018801d1f1d03be0778f830106021c40985f50be2084c7c64f8f84323e364158fe081df204c2fa870308621a2c34488e1146e03ba470c01b003a097406e842881df483440985f50e0610c4470803101de10a406e825e91c3204c2fa873f0be23e0c041825d04320a9c4158ecf1fbe08e47f140ef902603bc2fa8f830e0610c404280830062079c214847d1f1a3fbc7f58ff51d9e3fcc7e8840106f63f9c34b88e09f1b17c441588129f07204c7c180f10bea1c0c2f884310166015405a882b010a02240d290d09f07204c38184311f1a032c2148031003a17d42bf88130e0610c405b85f104323e0a7c6c703086217d405a80b30036007402a842901ba09747c1c085010e17c441581a5219920ae0ff81fb10553d4e04280871b0d15fe06480cb04ba00c421440ef902617d42f88f830afe084c30d80870112442c0418ffd0e0617d421891851f1a03bc11f8f529f1b020c04380891ffa021487181a5016915fe7c188130bea1cfc7c780c904ba006c0f3861b0112020c2bf87030862021404480ef1f1a02da7c7c8130bea1cfc7c185f11f1e186c1098083011215fe7f6857f0462400a7cbc47f0566037a7c7c73f0e0610c40428089016a02cc00d804b00aa09741538f8d834a43647c2cf851e5a08e488c4f85846208d47af4f8390261c0c2188f7588f6106a7a8c0f101653c6e2e085d707d123be2ed83e891d70804139481f83ca089a381c5f10e0617cc47547038be617d40418087103e080447782730e0635fa78cc2e1067d3c5e09289729e2b14c43424ef1899e18f434248638f26169a409c5f5102617c442e88631da335fc3d3879310093af6154822c9d6b07f412288ed1d631e4437c4e8b805a006410b4e659b920f92725c325045538660f2822a9b8f192c1a14dc385b60dfa6dec0f5016936ce23f81cd839a15ba420c1e31081368e1e58e169ab705a47714c85988e0f1c6424bd581de356a5e8c1e70429259e073846703a924e632688b91223167c019490b876210cc20e473f83da1cfa177ceb104720bba47ac47b0add2396472897503fe2602472c1fb03fa2652447c10b064e053a319c63b0c66190432381f10e6f0aa411446db80ae02ba35fcef702be408a308c4050872010c0738463075e184435f873d25de1cdc3b183cd0a3a1232308c4050872010c073850d0a220f346d9848c8afb143428881458a2e328a007c00f028a15f430883fd0db601ac03486af146d1b6e03589391b8518460358069001e) (ReplayFast.packedGroup 6 0x20568f38c648c4f0f2c31345779f922022223d0f7088e202209fc1990aee42ac09f87e3085a177c82e857997261a6c88c413fa15615dc0cc8b1d14b215e434e813f1526049c40a905d21e5205640a8b8d04020b4c17b87150f2a394c2ee8d06952706645088b1720ba106c2168ae3019600c400e83b90796025405a821903fa3fa209fc69d03322c7c5498d01024e417420d842d18fa032c23e802f003a025405a813f1f761a447dc45798332104c67d8d1b165a129c093918d0e1e1c5c92b876f0a8a130426185790796343c82e8c88963b15dc85581991fce049c6da869b0d3a2a7468c8d0d20ba106c2168b1d190d36d62bb90ab1fce049c0cc8d1b153e349434f8d0f20ba106c2168c89163b032c017801d07720f2c04a80b5027e3eba40ac41315062a2c6da8a4a8d53126c20d45778332104c70a81270aee42ac905905d0d521f8c9da8f930bb2177c15e91e1102a1a746848ce7186e16442ff866123a6129c847481599fa344462684a703f61464260876d0ece1dc42b192570e3209bc6bb82f7049649ea354c199241642ac82e85771c2a205434e812708264a1c52c90d923f6163c1008b1d079230ac25385dd168e30cc16986a8a3f707ec2ee91faa1b31a7453e8a1f1512129c16986650b1e1d543d787a90efe43642f352878d3a47846818201163a0f2461b48158332482c855905d0aee385409384132516296440a90df0b1e080458e83c918724a1c61750df882634146788b972122129c1698cd521be14141a58e6e902b104c5438a8f152e289c25390910b1e0b4c53d90df0a0a0d2c260883d10294a2e093841319fa47846818d110402163c943c5a7094e1e3c3cb92570ede15142bc84c0a1e7106c21680dd01b600c4017825d032243ca8eaca27028e29ea750cc8119aa345c62083ed078a416a2bbce15024e066434d869f21563a8482e8a8f19d2129c61c81fb06b2147c2bb4ea18d36049c0cc841b085a03740658031005e00743f180b50432097409f8ea123aa02540fd8fa2a157066487b841b08ea42aa82ec09120ba22b406e80db204a18dc1d3925906fa0644016825ca23b03c4057439f85c20e0c1cf81909c2b066488e920b21ee38543438199082617f423e93b5077e0f04943858f0bce1e9c3d586dd0f064174885864f14b24a2c34e8aad160e199425385450f5e15641688afb0cde1932945cb111636129c2a285792513048c260505da76a007482e81d9015d38563439287139e168c1098b2f142607f44568e110d223852943c687139e38e4590520b8332106c21680dd01b611d423e8031005e06446c7825d21e743cc1c148858d22482c2ff8ae115620254442511d83321a6c88e90f7142a22b43288b230276048c10981fd1b114476209841b085a2b9c23a847d1b1e28543f18095164607f488e527b82ea0b441c1480fa3a62c2c4078b14a4e3092c6c04e6d9cda13127f6c1fb0be230ec7f68b48a3f72e247f68cfea29b1b7478b4fed85a647ec8e948b391663fb463d4c5f8946129485c8c5e963b049c8a88e16952345343cb4a5985c2240c1ca867106c61cfc19f4a3d8be617d452c8a5f23a61e9c3c98881147926062f985f10bea295c54b89811522049c8e987a70dba1a6c54a8a47078a48ec26284c314e6141425190b095bf26542f98ae715c2474c3d3879311022b0a4cac5f30be22b7c5918b1d132a474c04a87ab0eba49c293cc67106c60cfa2d2c3cb0b4949ce573869b15c949c622083c51599498e3d3879f0b853f6e2c782011fb5497e38a879511d9496e16986690d49232600788c8a47f0b4c1785239924a0be27f6cfed23a5444e78d9112a4671cfc78c522f82763622915c58f1cb148a617c889b0e2e30a43b78f16a44739b478b4fdb9fb6179a90ec24b1205486624d858882df1dc436f816ea42709ac6c0520ba59e2852904cb1b0bfe2c52903c441104216aa900c79510e547ee3d3871305ed47e62fe861ea3db0d3c1f351e98642368a8f2c69b133522fe1df88bea3c72cb434d90db16554786550869d15194666640919904021c543ca8e1723bf0f2460651dd8e2e475e376819ca23b0f2c88e51d59902240c2c782011cb24662750c69b024e2a5c52f89030b1e0f2c5138ea120051f8e018801d0fc5474e2c885ff0bcd47462ff85dd141d471e04a84409ca31a7c72851c18d362c8a8dfca6d0d3a298a8d5c69b196d3c6e34f8f1aa34331d434e8c88a31b2a7c8c68ba0a333297c5af918d8402462e16982f6a31331dc34e8c8a9a07347434e8d02a30b285434e8a0aa2ff2b9c34e8adca2f32c8c34e8b12a2db0b841ca837e8fc70f041dc87e2a2b3015405847dd863e1f744295157924a0bda8a8c7970f321c643b782f70c56130a8a6c76f098944766d1882108813ef67de869d0d3e32e288cc69d1a19444e4fe869d13d5442e597869d16313e4e23a8f92a21307fc47648238912208a883c475085126464c7899122070f2c91c50f7888e439a879c637115943ae1e49072a1d305d42a4439f85c20e7c1be50e78d0e0b2c144828b204a0d149da8637005e0e0c1be81c50321439604891eb099e13441dc812b0065438e2ff907ca1c34ed423a845c8e07024401981370e0543562a98cbc9b630f646d8503f8f4e1e4c439501f826e1352223c447015a3f2485490d1105243540d54fc984b240fa223d0411f92))) (q (ReplayFast.packedGroup 6 0x1386216879f09c21f7e2f887e289c304fc2708c550f3e29a4579842d07720f041df801d0062106c06e8ca9043208043ef8cb5123e17745b58caf045e305c1e389a68fbf138409f91aa8f3f106c23e8475101d1a66343853f8be6273a270c4e10be6436c29f44e18a7e04fc209841b085a037406d847508fa00c4017801d077e0f041dc85dd123e08bc2ef880f04ba08644598a3d0d3a13846538a6716d230546298c9f04020d2c1e385890b871a0c88f44e18b2217fc33091d30f4e1ea43c9879f0fbe26542e285c303ae42e40c8838107060e1416886990f5e138410f8b60947b32b462c8a6d16da306c65983c70402269e10f90f4932b32747298a629323193c4c0c5f51159247e327868705c219c432648b395ee2bbc56b8af1158a474c1e3903e8a7f14fc442c6510be222b2440c5f1083610b423a847d1b1e1f8a29fc13f0a7e17cc2bb88139f923ef22bbc5f30aee41048734577859617cc2bb453f827e106c21680dd019611d423e8031005e0074407821904ba02cc7e7853f197232ac62b8a6b04023ef40eb89d1012a3fcc3488ff48a7f11d423e89031f9e032c40780b30432036c34d8fbd193632b462c8a6d16da075c2c7820105a60d3c32f819113a60bc404a870f1fa23fcc29f86a4901f17d46c7468f8bfa0af430f44bd8f2a394a1cfc3c91102247c3cb413f827e17d42f885f3083610b423a8031005e00741df83b90432203c2c4850521be177485c813d073e12f4409868f1fd2430c1008a8314ee04942ac90608d1f33b463e8cd11a2630f41e2868e90272c3458f8b2516022b447f4868f8ab20fb48e644bd885a0074018821913222cb21cfc13f0be610b400e802f101e106c23a90df027a16241df90b90a0a17d406e803104ba17c410c83b901b622144c8839f102608040eb858f082606441c182d110c61e9c2d385e70f2a1a3c3488755226a12f481c48138be6106c2ee84750b1214142fa8413147a0f2c439878f0f2e1e8c3b791d3097e129c540439f901e075c209813f0be6106c23a880f085a437c2ee88850bea204c2f8801d006208642c48505077e42e4017813d1322260406e825d0772036c0c8839f0ffa0e0c7f682d1134e22cc1e280951f5d22ce62f8c7b0cc222ca4c0c1d713012646216841b0bba0374018825d077202442098991132a080454d817524b20e0c1708125045e0e9c914902d046e40a254dca9b0796430a54dcc6f21d630324cac1251d41264654b8a5f14f62a6c52783cb07da049482d48858be6106c06d842d005e11d41df90b902a211f42ee85890a0a17d406e80310be2204c0488413201e26542c7907d14b2075c117819115be49641e583a510e61e3c3cb87a30ede179c4428990a0fb177450491d1140e280c83e8a0e932b17c42fa8a0d03ae265286fc13f0be6106c23a880f0b1217d406e842d006209741df802f01b6075c4818191029e0e0c31f85030a71430e0929030a1570e947d5500f95ce2c8c50a8b110796129c25f876d0f2a3fee3ad87a91b46484c220480f827e17d42f9841b01ba10b4018801d0be208641dc847d082642ac2ee880f088e27bc7fd91a10d3a29641e58a8b1a0e08bc10090f5226e17048964ffb8d3a3402407c13f0be610b420d847d215617742fa80dd0062097400e85f104320ee440984132186203c34e8ffb14b24364100900f079644dc3489134a01f31cc60185ff079244da7fdc69d19c233fc52c84a70b2219848e98ffb1711203e407878f0d3a45e48c2917f24120f2c6d1918f04d6403a861c5f3085a106c23e85dd0bea0374018801d0be208641dc8475082636d48618a59045e380410090df079644b489a9131226e43d42bd85c11a15437e0929198a187296409290dea15715e409f85f50be6106c06e842d006209742f890c3163a1a6c34e89031a0646248f08ce7171e163c1e58201094e0b4c33290aaa1e7089c2eb50c388360374216803104ba007410c83b908ea2c748478903218634446458aa10796080489a857b2261430e2c7869f151e33a463c8b910402129c1e582d30cbe42ae94e8e16a11f3474833c69f1a0904fe86d813e9fd30f2c1e48c0893df2c7c58b8ae3164a208c56844479a36343c6448d211046312a09fc13f088e27bc7f4869b03ae27e282ec12509813fa60eb89fa93df111c2bc49a7934e27cc4f1906713dd3f6e1a582f0888f436c2234e3999d231bc617882319ed38065478a4f1536208c52f480fa4ae1e8c4074db596362c8c5738b2910462b52223ce39027e111c6da8e011f93075c82e4e019b6a024420d842d01ba036c7c98031005e00741dc825d04323f247ed8e011206075c47289a91386279c4f88da305a61994253858f253938063438c8b1a3a38045504fdb8d36075c0c888e5138a27cc92c83cb06b20e8c88f4e0187960804700868c9f93075c704d1e5133936d63438b1d0d1a36d423a8427276a00c400e82191c12478468182011c020f2470acc4d1c231a7461b4e098d361a7c6828c39151e08041e48e009b6b1a1c3468b1d082636d42fe861f042638548f08d03040238445c98e089c2b0b1c343868d0122104c34d869f1a0a33a4547820106b2393c6fc878f0746495c86192589b6b36d48f08fdb1a0536d634d869f1a0a3f6c5474b938af61a446884b1d9ca2442a223c2cb1f26111c20d46a988ea1aa2549c7590875) (q (ReplayFast.packedGroup 6 0x105c909529f85a60d348614e6f824a1484737512f894e0f2c20b8e170f1e495c2a2854d01ae44ba943cda3250d44be1e58417042644ba94ac9251c2d4a3e1e5928e87830f042a3528f8792300a945c213227d364624483c723ce364421d52138cd612ac909507385b604cc1b283048f77163c56e8aed16362ab456583cb094e199429087bb05a241ca943ce17078e30427e4c2e11f923c6293dcce918f241cc652418d805a0632938c4ab0cd60804756526398ce0f1c615526184020b4c929c6a50f1e393a922c091254d111e52c8446a4730b4c1a6812505e548ce53d820110c548a6169866b0f5d111e33784ad0a5a1344095844717e213fa911c7490f2d255e16d836521c6068c18242e992ae054c01682e919a1484e93091e6a26b2c1457384ab082e43ac89a520b83fe2852904c51d20e548060ac909ca3f70f0c2d541938aa2064a8fac58f0bd147b6100896d04e61c1c3cc51e58402115a8e8c21f1d69473610f85c487830f0427451ab88fa22fc9da4e7985a60d3473c51998a320f24092834d233141ce20b83cb103641cc3b681750f5249c41c151a191720f8a8ccc2011fad2056255854f102a4aca8c7d2570f1d42be85785aca31b33a434d8feea2ff45fc633518596362ab457d81470ab24312871c2db06ca438a8bfcb7d160e30ac1a6852116fa2c1c61582d3024a0f14736513d80a604f2847d08f16a144de34e917f165a423c56a5135960a2adc69d9244a263177c7de5091882e4242896c5250a22303a88cc5210a1a307a885c525183143de06d84a0a1eb148456550f3822e054a875c3c123cd439e259864ca1cb11d420d50e38f720c0a870d2570a8d437e16981fb1fb543767a880570355436e255854f2489435639f832906f9430e0929222a17311ec21446a18d421cd41e750b18bb2342a847c4a7082e14641e28489097e10ec3ad876ca0fb1b7482e506198ee15f467391ef1a193d467a881aa9c8f391c6bb8c8b082e34921f0c01b00620f82723c4a71c8d416e2fb801d01520f6c657504b8a3a148461b50398a4e329227dc9af09f515f667384a71945142e2618ca28a0f003c4224145828a141c293857d192505160a2850b207105160a28c8e8a17142c28f8c1ea083127422c5039986e14246655013a14e3dbc0ac90549fe745b41ca818b1c73054419e4e018a76133a69dcd3b1622153c5824d3b8aa6154457c438186fe0e040478d3a9bd302340478380831b06346684db58a2e14a460f456b819615aa69dc2e705d200ca671c08d1a75336620d90dd0a05331e20b90c4995f438422d4ca7869a2e32642c65d0cbe2dc2639c4a30c56412c26a484b872a0b844254b938946133a54dc4ad0a5a133a50ec1f905f127be0ba854a923f240c1ca92329047491417887110ee920563bf877724891e7e10990808e070ee42164447895a32ba1e0c7770efd04fe02980ae81af04fc06b87030f3e0f042238ca7085a104c3ef8815165617744f74447994e106c23e8475101e111a3cfcca70f3d111e653842d077e007401883c1027e104c3ef8219102a208c2bc85dd0d3a111a411cce51a1a2a2c6808d0f195e17741008cc91a0e30d42ac83ed227920561e087798cf615e2287d013162d0f0609f8b93078214c4354858887832e4c09f841318fa106c21680db08ea11f4018802f003a0efc1e083b90bbe1774657891f02ae085c28787790d3a31cc54d881519c6331c6198559078e37a240ad1d30f4e1e4c88447798bbe143c2c78e391b6a1de440a8c8519b2480450e4815901e3804100886320721dfc41188148ef331e46858ccd18720fb41e381ff2259143e7f98cd5188236d4682850f0ef140e65a88c290a9e051c8404ff38d3a30c46628cff21c633823bcccf119aa345c6208b971a0a153c255859105a61de27e8c55121a92a6e5658b1515362bea639cc5d18e62a6c6014caf8a5a42c25c9c13f01ae2e4c381cc7d085a00c4017801d077e1c0a5c9cb1d194e106c23e8475101e329c21683c1077e0074018841b08fa037465780d7027e104c3ef825d17264394681918923c2240c1008fd11fe61a74691882318993fce2c78b8f0aee0b4c45987a69fdf339c34e8cfc9727329c216801d0fbe00c410c841b019602cc23e8475195e340c8c4911323c202541008ff31fea2e4c7f7500f805e007409b4fed8cea167c3264fe98ab215446654caf994e10b41df801d005e00c465780d7027e1c0c58e4fd1a1e619cc29d4fcf80ea05ca7e4c73f06f93a86323863d1951363e668863f0bae43cc39f82b50701344e05483d908b933461c1837f05620972657c0d7027e31f42168031005e00741df8caf0e07075c3814caf98fa10b4018841b01ba11d423e880f04ba240c00e888101ae32bc87285050d361a7c8478a8f17220804169834f0cbe1f4c1784caf98fa220420d847508fa203c216803101ba097401780db032245b41c182d10d361a7c8478a8f1722163c10091ec995308942eb4ca7827e31f63298c5f8be622b25b5c559198922ce389879305ee22cc2d54adf85a604841a69253033d2a6e331858f0bfe474c1f6926295070f1c6264a77a3ea19f2534c3c71871299e02d83e2947b19cc32649a7a472385a459c3c3023e1352409ce5905f11f8e32988ac8aef34448e98d0889c3017402c84d4827f13842f990db027e13842f988130aee) (ReplayFast.packedGroup 6 0x4d8a173cf7519b1062e34f818a831b0b8417386490346363a0c5c44702ae0b8416d80d70319055e0ab80d70af1055e316854502ae035c2c787e10d360c84256918d151e0d6c63e8201031631e43d384170bda092c4818b9105a60bc438a8795106630e2190c7e10d36163c0ab862d12ae0c84547495781ae240c8b6824b02ea33348c68c7d095631e420b8dcb23dd0c862a282010fc2163c0ab80d7190a1a6c666918d172212ac190491186ce0eaa3f0c58f0c5a15140ab80d7151a339c10087e1095a344463e8c77082e24441ab818a92231dfc3d385ed0bce092c34890e907051f862a2815701ae2a341008ce70b1e332c2558911171e19ac3f0491182ae035c3168ce7199612ac481916d049605d46888fe918fa151c63b8781082e43323f0c2d30fc122de339864d10471674488462d888e035c31685231f7918b6223854505da055c06b88850d36208c5478c5f0402084c29e8e0c8a8b18b434d81571a1e22dc31681570a8a255c58d4a1f87862e4a4abc50502ae04cc6e48517199915162c788b70c5a055c58d815702660c14184834903f215145c8865f14ee169a45bc62d02ae329458d865518be148c411469987a21352316c15701ae22146868447163204cc18481f90f7205d46738d110a8a31f45c78c7710c63fa431688b70d31218e25684d5109701741f1881580620852316c66519963fa454941578d3e055a285c62b0a8d055e28580d70d0e111c4318157095a06341ca89030cee22a47e4824b0b160d2434e84470ca6035c5978d25211e062c3d385ed082e317c8c4418d8d3a194c5d18b2f1a4a2a84169834d0b1e080417887150f2a317c2d58a831915062e3c9871305f20bc408f862923f613520abc86301ae06340ab890322da1cfc0ba818b109619d434e8cdf1542348c959877f0f26394a0abc69d10c6035c285818d02ae05d4316817519be4acc3bf8957102a2e7a4abc4ab0b1e48a45d1462d956a205458141578f720dfc1c1856919be2cbc6928aa117460e6439f854f0956163c10082d30cd6055c87f862d21021c6418982f0916f14141e184d690c71a7406b8cfc8afb01d4792450b8a161a7c34e857c8d33385c20b878f24ae15222bec13306121ee40ba83050caa035c442835f19fa2e8c40a8cdf095a135402e82150062317c1f1450b8d3e111e06b88851a06035c2858a8d088e2c641008d0d0b1e344434c88850afa255c5c7916d02ea218c481824b072a2a3458c82011a1a18bc7e48349042637f4092869305f222dc8fa495785a619943f0c62d0e323f6a285c0d70a164782220c0930881142e34c844701ae2c742bc869d04023fbc2858ba322da05d44ab91890fc2391a4abd16d01ae2c744428c5f042604940d18d888a17035c7f78447163a39e434c444781ae1a6432a857923c2163c4ab8c5f18ee0f2c8c68417088e05d4285906092af0b6c06b85790caa1a6434e8cfd18be4824645486398be31dc83087e1a31e368a3ddc5f308b9151616d818d0a891e7e2598d7a8d33035c7de454592060e541af873f1f9219dc7f9450b8efe1e043c98ffa888f0b6c2be8d0d07061ee412583090bda047c3d386dd0a1510ee81f91f487830a4c3f0432185a60d3c75642e98cd6218a06bc0d7088e22144ab832114b21a1c8bc82e917123274169834b0a7e30c464b84a71cdd0ba64428957064245e452c869d172e1e7c65640d7864229644428687078241cc1748569087634045c48cc51a0a338429f80d7028e15646638c7088771a1c34e8cd5172e346c67881470a9e14fc06b90c5082e32021e0c32114b22214343843b1a022e246628d05193a1a64252853f18e20f045898ce1082e15642a2914d0efd0f06252832114b222145c490e302ea051c2868ce10ab20f0221dc32114b22214343869d19aa2e5c656853f190210ec8bc879f9cf233c221dcd1b05b60d94182811f212233c2190c321088e0c84839843b14b2221417485690f762a2c6648b17171a33946878201028e15643cf47bb864215a452c82e920e610ec44286870b1e14fc06b8a7d1b221eec251862b095629c46668c5d0402105c45987a70bce1a4494547bb8f762d5c50f8b9116e2105c100855925151eee2c781ff0f7529f653e8b7d160e0804169834d05e21c543ca92631c2d1eee169834d1d5a1a66332866b19990c8621d8a5912ae1a641908a8b194231d458b8b8d194e339410084a707960b4c09282f11cd2130a190c88512ae1a6421d8a5907be325c3dd8321094e43646018b56a1b3105c897820121b22a3a601c2d318060d34737432198a2298c5b28201069a0b4c1909286992f45fc64b50e1a1c21c3a491c92305ed364656e8417230931be94e8da2952712ac431c1470781208e93d8d0e8877218c223886320e61a7452c86870a7e2a4c637843b153e2e8466e820105a60d342a784ab104510ee34e843b16be2dec5a884171b2110ee2c7869d05a644d421d834d226d10ee169858f0d3a105c24483c7242610ec9198758a26f0b4c52f927118c944d634e8c0d254630a2847c201241531be6378b8719f62a1c169834d04020bc438a87951c2e0f1c6174a93965a44d458848638d3a296434389570a7e44dc8cc88631cf22d7c8478ba090c71a748df8cb718b2306c100858f082e12241e38863152546665c38a871936466461751378d3a2bdc89b8b10a547)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c42c492d8cea24b2443c351110d45ee20d85f30d5235b22adc68b0ab50e4e0d88392864315341904d53815a354a800c5fb200137062fb8dc09c570394715517982161ed274cc2351d31455e32e867c8fa71f4c9b4514d80b648dc09c51378f2216b289ac4ab02f6151a897c2df060944b607f9348a21749bc92893688ed7129c09184c10ed649ba87bc2ad1c5143a6045809108b5439e0a584fea1c7052c1a150d999ca3642866c63d0c7e0472000c0e5000117562ea864ca18f485436450c5885a007a85bc60b04c542ce958801e99cf06ec4144cc99fd2332467350a98836007a848c67721cd41d6576881b160d0b16146828f058a098a63bc20f18ed4186212858884df0934137421180b20842711c6c71c461a8a802cf0b003d3ffe1ea84af09a939ce33990749bd702340478382998b02446f54a8b9516461c802826b22352a2e545826704da3ffa545cff104d244324a5c6c7003e252c35c47df95822ca45968a150b2209342f643718fbe10a210dc24d06e1083606390f68387070c0a8416983ae05a42f88651198a22b43468a8b04ca0b2c44892ad05160834102801f269a098c9ed90d1242a42a47c992ed05221c1441486c70c2e1b4c2b784711bae4cb410d86ac951719442f8868d0c8622b40cc81d3039e0c6c351906115161b1c711801f1e163e4c1eb93b509aa04cc3ef4e23a53639cc13486c49517020c1638e23074e007c30b8a8b248a4f349cd86d308be11ec37980670436039c2dc935d0da24c3c59bc043166d418632086b91b82351400f83a712961b1a662c1690be2194483088ad0d1a331410582cb255a0a2c00f90a921a2431a662c1cf0a7a424499c86f50d8e1a8c66282690d8a42b60f38260a12318e4321804f059e0b1c1d3801f0dea49140a2847b09f1404e35f9012a0e70d441ab8ab49ae30b6c18246bf8d7e05940ad8f10903b15bc40e4cc1805a35c2541ccc11506336a7c8d17b1f2208e48d2506182d217c43288891115a1a340e9853d06361bd435186b9198a09b413586c70d8a0b1c12f4deb877200ca6a2c42d0b320ee42de4b839eea0ae498c4915843e327a448c2cb051d05a60b4891503ae224248ac5f10ca204cc34686430c8a245426a489182d20c542f88651035214f434686f523fa18e43228891028a0c1427f83a50752155c00f802f1f264ed20b4c5f10ca222b40b4432188d635120b4c6510be205a4346864106423704440801f062a1ae41d28b82864319442f881690d1a190c0d485b909a905a60eb86510be21a341908315035214f435381690de90c861908deaa0b303cc6bd504b8562098a81fc5190d36328a6f5c5f1062a194434686410d9216f46f58efa92974a444a5432183ae0c82408c5e504a50c8618a85f10ca20c8434686430c7214f46f986f5021613fc0a24321862a4d7c02a85f10ca21a3436486c50642084405688811df50c86353819903ca1b0c14d88110c620e941b38617061a0c82408c031005a20a440880db20734ed400f43bf877e10a27fdc343067e07240a84ff39ede464c11c91648aef031c2bb4fe3853a0c827edc2b504510c861b683209eeb0ae43064189831206f408e4da39b462a82451c2d911451f3e3e7833c9eb33d848cd83fd233d3c2e7c9841a9917322c82c4c77a3fe363c63b4ead8cea33943264c7782520c122bec1fb0af9252663b8f25129243c26dac5271b69391e0fd93569c2f0d0c6fec1170c99372e55f824d1655368e692824d17f5364633b90749b1f0b7416f803299cb0b8c6724d7b8d7a187a193c3270c993406276864c998b2e3c6514c77998a31da672c2e50065336623b84a08c47188c25f4cc98aa63302651d04b2216328a663c81906120b740194cc5847e08c479d4cb989121042653c1330615329633b84b505ca193264bc4ab0ab2139a28cc5190a37146c81c43b59b6615bc2b481cb0769324e05684588a33313465c85191a21146e28f851b1871322e85681591eed321628e912c98ef453c4a48f5898eb1a6c46f4c5d8ce22fc2601c10f02221932348c6590d212fc6172833e979b0b541698b34872f0e5c5e64b9397e214845c94bf1992a145460d4b938a1a30a25c6cb8d0a421434613442588b235b42129220971f148c2948a3e971b324c28a8c18971336147434b579c620bc21aac355156d29c685b8f0b080242ca358c66b0956105c2ac86b114e12c5e27f8bf109f12a4e02e83e2951b2a641008b26951711f49224a83882e318a53ec00f11b529c62ac8a7094ef1f2c33e4a718956490a0c5c3cb031529a603a8f309137049444d45e78956179a4abc1b5085d22ce0eb80d68fc3195462f479385a639ba2f3c66b0bcd1d663bf87931c9d1a46331866516f118b621087608bcf163c93042e98ab212ac1744577819615ca0c5c3c91815055e1e388fc81af055c442818b01ae3f8a223c5910bd106361ac8355155d062e34f815701ae2214681415781ae15e40c684470316055c17082d10c5a1a6c5478b9118fa08041a78c7914d2110694a82f0831b111c2c7818b02ae0b6c168864b01ae2a3458c820111661d643bf87a71a2231f463b8ce7082e179c2bb85fd0d2206342a484d502ea0f0c22081aa888f18b4223818b02ae0b8431b82d101ae1a6c7de8a8f1722317c100834f23d231e2316c15705b6035c58e45458402455c70b4321820e) (q (ReplayFast.packedGroup 6 0x4b141968fad24264d3c3db8fa690230fe4978429f853e2042398d29710810fd60758dde813b3ec404e8730835b0fe45df409d835a3ed423183f51f4a224c0dd81c1037e3b2c7d08fb91f5a03ac272809c835b06b476580c7063506b60d686131f754d8e074861d1f514d7e0f982629c7b03a46efc8931d950fd61fa8731837a3e7a1fac0d91c7a0c344498ecb035a01d47dd87310376070471d8ddf1f7216fc7d888d909ca11bc36b874507e938f606380d9044e006c0f2920d1d9606b47dd87319f4608fc71e41ada6a206f40dd81c1037e3e7c7d08fb91f5a06b47d28731013a13947d8535188e23ec20d6c063035a1cc607480eb26a23ea20d6c1bf1f5a0a940e08fb90d2e11cc0dd8fa1010a06b406c84a90d9a4e2c39886050b7e08b4720830d07263e9a9aac00b1f4e0fdc2df8e40a6a70c3411353518c3a3ed20bfc0fd02fd38f630a8fa88f1316fc0068fb5055e3e9c1548fa9056e3eec03182911c7a1e243028e5f81ba036434b8fb90b0a15c2006c2af1f4e021c1548fa9056e3eec031829101ba036407684670d9a1cc430286970ae63ee2004c1b500c60c6400392f3259a4cc40068220800f001c0048e5ea5f70a4415482ab1f4a3eb40f1831924f7088435a89169fd348347654dfd822a37f26cec40108063ed42c08fb692b71a6c7f447b7810e0a7497947b1848618cc7d4476591723672149c29105260a5414c8fa71f4a49ec7dd474b81ee08fc765455588020fe476580511f5d05de3b28fa503ca03b43a5875f0f624bbc3c4847100ce100424981770b7e390471d8fa7056a38f47d681b51f3e090c115832d1f5505de20084710f6e4bec1fa81771f6615540e38fb88e171794149895b04ce4c0438582c2a17308c47d1876584724ce476544499aca358c34641c7835a03b4231844907e64bbc3b18919092610c42ba90b9038e00bc7d081b1035e3eb47cf8335029d11266b28d63075a0ebc85c84491f5d05de005829901da118c03386cd02ee1d94249843107663ecc1d690b90af63ee29a7c55702263e840d883a51f594d2e2e083af08e20fda72ecdbf26cd1b2e36585028b9b173472e51cfa6963dfc20091cea6970fe41fe8f94a6930c0c934934780b204e29a2cfbd163a049c88951e1a3c21a6c774c69f151d381e7038ee89f8b4d1413582671f894d167df826920f54d066728dd092fb053433b84fc92eb4d044be812512e94d06090812314094cfe2eb85e0a6134c2475d51bf8762108621991bf0bca1d84210841ea37f10cc8df533b8d82123a99ac3b907c907161c181c506f927364e68125132d4cce092812313394cbe2568a3c99c704cc671532d812a049c0d0532b8bee4caa944c4a725114cae1eb90e891171a7c4455329802e00a410b532784d609a4816531d8116023c145808b002e023c01485f9042e0a1a7a4d31d1e923b3c1338ed49e9309a41358f229e6f3cdc2f28f48a64b12b429584fea64713341f24ddb811e02346ed531d9da63c841368f4a8f171e2c17a53178bea273a18ec3d7063a37027fec5f907ba3ff298ac59b040a3702988c69b19a94c3634d8ad4a617193c3298538a613100475352f583324c0a837c2cb04253e3e07580e91cb52cce58981fd14152a2602e8b3307c920860ff81fb1511110e22188210b59328e31482f08a4f328c29185270ca641bc0eb8f8ea0df328c29185290ca619548378121158941be32989b69947193c329906f03ae328a837d2f50c9e1954291812520dd4c1e052828e8e6b4aa439a5305889e35ba981c0e711be10d473f52f58c9e194c32a8af502422742975c9d1024a266a974c69d1a454b9e33a8346a39b19a48e652e583fe0d2c169845680070ad400151399e5e100c89c49f5803627d2971c053016d4b8616e8302a33b101c8ce52dd87ae133a86cd0d9006543de23f90f6863f087c16b831e9e1b018478652db8d120a244a54f0d80c6019c78652d983ca35aa51aca3503fe280296bd0390772007a967c4ad1b92133c02d9230a593212429592c780b6133a3f6c4ab0fd94afe24d8452a57b0ad41134bab849a2e9420b8baaa5770acc13152b581fe1622955c1fb03fa2c82953d2a7155e07ec51052a783fe07f44ff52a586021ef2951ccc1026d4a761168229065e07c294ac02b07c54a2e23d8180a50f12c40a8527b83da1052938c5cb0c9949be1f1802f026d498e7c68630a4c30a843c652438bea17cc5268095181548de353868ca4530064914437385ae0dca919c1cb02a948a601783e285d700c401782eb1171480e0e59202a42707b415782268387044c0e15209842600e48ffc2d906be016418251fb8bea0a228f7c10b02a547a615b822c839307240aa4d29824a34a2429c12710a546fe230848e8433017410c519fa33e29728d2c13324d1467e34d8a5ea3330e6c1d5455d8aba12a28c9c4b509fd463e1af9268a31b0d7c69651858b1e1e543d491850b4d3c0e91084f892bf0174662493f80d60e040898032923303b424748df88d20ecc1f848d9836e257a44ed3691cd22362435c4eb0d3e2464275889d0aa621ac46f8357001d237e46688d38aa6237a44ec4eb007a3c0a43fc87f0aa62272443c8871e0613aa443c69f09d5216616a86a489d713ac00788d289d7221c275893f1d6e21628c3c7910f4a23b48c2d1f503f2092c144517f8ca61934264830890b3) (ReplayFast.packedGroup 6 0x45e08b80711f3e061c1548fa91c7a0ad47d681b5001a3e8408d81191aca358c9b88788822f001c7dc8187055e3e9c043841505523ea471e80711f3e0ad47d681b501ba040c016809d0de2045a0c3c00d1f42046c01780190042009c0168d651ac6089c11485cb1d5902f623d921a80170084013809d01c20fd406f84771f69001e01680071f4a002c15a9353000e3e9400582b500e23e7c0db8fb109ca00347d08415020602f496680871f4e0dec7e640bd805a02f2005c0071f4a00b47d68255001638f47d482a9017b02f42df822880173eb412b8fb1020601c47cf825511b21b5c3a292d3000e3e940db84e5001a3e8408c8063082a00b496687b700163e9c1fb82af0b7e061c1178fbb1ba21a5c48d42579f62040c0388f9f04aa236436b874525a6001c7d281b709ca018c20a8257259a1edc9aa4257801a3e8408d8d651ac638f47d482a9253a16fc05e4255800e3e9412b8fa91c7a0c340388f9f036e15340068fa1023600b411582271d5e1e22003c0711f3e001c18c83131f59001e85c8fa91f6209547dd85c1071e01c47cf81b709ca105408180bd000e4b32189d0b91f5201c47cf83130ac10e3e7d880711f3e040c15382ab1f4e3eb418c85d311b1095685c8fa900e23e7c0db8fb109ca105408182ad0ea2061c12a92cc830f00bc0448786801b00347d292f1030e3eec0108027013a0ab43a8838f030e3eec0388f9f035e02147d88063082a117c23e847f08f21b347d98fb91f6a1d141d984e50aaa0fc223ac47f12150e362bb80de830f00347d292f1071a03747d8800d1f4a17040388f9f013a0a9c1558fa71f5a078c97d831924f6136426f81871f723edc1fa87e51f690e367d8800d1f4a17040388f9f071a38f405e82551f510e360068fa525e201c47cf800d1f4a061c12ac3131f560c641d18fac830f3ec423880711f3e06bc20a808500c61b343a29373252e00347d285c1044242e400881df1f520fcc7d180750f6102f67d880711f3e040c0108027013a03841fa80df1f6a11dc23a8fb90e823eca006c02d001a02f471e87371f5102f60ba800d030e00b412a82af056a3e9c7d680bd0c010956006936c830f3ec40388021004e00b404e845f08e211bc7dd8fb9056e08bc06f82e5023a12d42bb400d805a003415a822706523eac0388ddf1f3d003625485bf1f5a172c2e781871f623eec238807102ea43347cf81af010a1054081802f00320084013802d1aca358c96684d909be3edc0068fa90df60b94756834123d61a0c29c400d80e23e7c2df8fad0b9e3eec0c380631f6211c40d78415010a4dcc12a8103259a1364006802d0c023e9c1c6836904b609947d8847100e23e7c0d7808500c61054356438d80e23e7c04281af082a018c9b98255071918060388f9f010a06bc20a80630e9900360d782af001a3e9c7da8e5f0725061e7d88fbb08e201c47cf81af010a018c20a8103005e00b404e830d04ae3ea471e822724264d7436680dd1f4e4abc3a2836d276a3ecc1d9818707ee1bc47dc410180e23e7c0108027013a18040808fad27b20c647d246b59f6a35946b18a368ba71ad44204257855200b49a94117a59a02f6186822a80e302f40388fbb056e3e9400c80c9055a3ea411c8fe880e3095c05e81171f520aa47d2806502263e842e98085082a4d449ae836b00e23b2a12bc1131f4202f408b8fa905563eb41538fa706da0aa47d281e301ba1054017930104ae17949da8fb2822f42e47d28bdd1d9600b408a81171bc937b67da92051f7137966b28d6304863eac196822b0ba249c25eec0bd01922f722e9c0bd01ba044c7d08021004e06c47d688931bca0ad47658fa904723e9205ec0bd1f5a174c7d287c1a1723ea41b58ecb047615861d18faa89530fd47da889326c63b2a05ec1131f420454081802d070a02f425486e30f8211fc23e85611f711f0605e8117022a35946b185cd0c1a02f22b0cfb3030e0db42b04787a6ca3eca254c0bd0ea2044c7d081b10ba63e940328085082a12a43c384631f611e1e05e81131f4206c404284150ba63e9403287510952009c010809d08be380c06f47518042009c04e80e107ea037c23c8fb4817b044c7d081b1070a04540818021004e00b404e8fbb1bda03841fa80df1f6a11dc23a8fb11f723ecc34b8541017a1d443e085618baa3e9a05ec3f51f6a11dc7dc84751f66150405e86e30f0e060c2b081990aea48b26f6cfbb02263e840d885d31f4a0194042841526a24bcc977936b09b23ec49a58ded1f5e014403a8ecaa6d7044c7d08085082a06c42e98fa500ca4d449b9929726d617047d8536b870a174c7d28115022600b404e85d51f4e210418681548f63013c76545d586fe098a2e9c1131f42021408b8115082a35946b1936b061a0cec19a832d0c9a3eb47d581b11f62019c9b685d31f7617547e684711f4e1ec43a6d37304aa1d323d8c01901c248343d88ecaa6e319cc938536d805a08a29b5c02d044d10569b58291005a089c9b584151f760a947d6833506523e7c7d58ddf82be377a2eac2e502260cd41bf4415a6d60a4401684148ba7174c2ea536b9f4a0a547d482a126cf0e9c7d6536588fa4ed2750c2e31d423fb293dc2a309ca170493d534f88ce0a949794bbf977e3e9430e92f1a1723ea25dfc3af08e20fec2df83f325de019c28283a91f5203a411f8fa31c16))) (q (ReplayFast.packedGroup 6 0x11ec197400b88da002a398cf7d086a3dea385c89f21691bc60498fc520f209b484946d7803600b409c46d595860f2c56246bf80b62e0235ac3011be518ce4e6812302422bc2302c0f10169180e0938fd688d711ac6fb460180b201540d5407980f23dd41be45d3821a06422bbc10d204d15c6078856180a602c22aac1ff102514ce34f8c788953092c4818bea88f319546c790390c9911de6648d1088b700b400c821487cf1a7c1f3867c882b33c48678cec88232c245048e5316150f661ec84d487eb47fc8c643e787ea1964312862119d2116c6788411162207fc1ac83e68823196432f8b87231a195c32c865d1986197c5c3865b19ee116c678865505b211dc23c85d7082201d4617441199e207e467d8e4f0f2e1d240f58647185e33c429484150822120c8c7880f24cd11e632c865b19ee172c32c8cf103f20d7410e84790cbe2e1c32d8cf7044a0b6432a89330cba330c4988d91006608249044479800a33ec1228eb11c9d11de0fc859d2122175c002821d19f6393c1ae8eb10489116e32c865b0bb233da1fac65919d219641fa865b19ee33ec2ec8659162233c41ac8625089307fc22b441587860f2464d852b099d0fd632f8659170e0d7c32c86570cbe2e1c32d8cf70c16182416c83f503b224cc67985cf06850fd616c85cf067d0e3e2fd828e871b0b648c6835f231e0eac19f80591c7d0cbe1dc93b4864f1cfc9734325864a27240908aea864b048c09289928627024423d8e24855b0ab481090a502ca3c3a156c2ad1dea057c82942ad82b605647b642aba02601c4155901902ce3c1a155c16102ba3bb2154d22d0ae10a4e31e864b0681095e328883e84ab0364114422f85960eaa111cf9b1f3a1a5c7bb4221a39e101c7c441ed8c9e19c492e927906820eac3198d010385071e2fc85bc82ef0b4c86141638a2e19f208dc209026a0c22054c0f5015d027605483d908b501fe2fd8c9280e31afc0b1816b1ab500ee23281b90f19004615c8e7c801b112c381400b8762379a004c4ed09e607c2003c007001603f41498fa8800f001c0048fb0800f001c4498ecb00223e7c0af90aa800f002c038800711263b2c11f8239001a3e8c0f28fa4801b002c06488931d9608e41138fa4800f3eb40068fa5007601fc7d78007010e3e9c0f680891f66002c062895f1f46046c7d4874b001501fe0058071007602247d980871f4e002c701809d255201fc720409d91263b2c203800b019635946b1875f048639047d585cb0cea0c94326891908620efa01dc0111f3e06d400580e10192224c765806125e64bbc35a811b00763ea47d7823f1f4638ec03fcfb10b7e02e201dc0111f3e224c765800b018a030c0038d651ac6046c7d4815f1f560c94197803b0e963e8a01dc1e50ec9004600580fd1f5201fc7d488931d96001c04e814f065a090c7d5400b80163e94006c8931d9608e4110400b844238f44498ecb00c2001c6b28d6300da00ec0678291056e0abc15a8fbb1f4e3eb4043800b1f6a119c7d88401047e3e8c0f28177001a16fc2e886050c06090c34b85e51f563ee47d9822f038e20447d7400d91263b2c110803b056e002c11f8fa3057a090c7d5800d0d0617842f8861e80173ec4008800b084e3eca005c03b055e3e9c15b8fbb0022002c1108e3d04461c2c7d1422383ca01742dc8e190bc2085c16c8361060900464498ecb0016088411f82431f463eac00886830b0e4042005c03b056e3eec1578fa7010e0ad47d68291019e01b411085d10b96088c12a8fb3084e3ebc1d7800a84ab3eec7d380870766002e2df84711c7a224c7658061000e02746b28d63047e090c7d18fab045e3ebc1fe8bbf07e63edc977800b25e606d47cf422f80ba16e45378764807701b41108e3d11263b2c030809d1aca358c01d8fb525863ecc0448fb108d20ecc11f82430c263e8c7d58fbb1c764b1440f832d064a0cbc14c85bf0b963eb47cf864d036a4bcc97783f307ee1efc20183fd09b23ee47db8faf1b3a1a0c299403b8442224c765809d1f62118c11785bf0b9e3eec14c823f04863e8c7d58177258a207c19686051f5a3e7c34b81b51f7200ec7d9847b248908be11088931d9638ec11f8fa28443046c7d4418783ea2f9c2ec9208829317640fa411b9aca358c5fa411988da101c8df411783e208a2080d2ef177a0fc205cc46307f222f2038c0fd1f51004603f800d9c320cb4705400b82a2053c27684f3064d001e7d88007001311bc2318dec800f001c7dd860f0891001e00880071f7202e47d4800d00e23e7c08b8fa5001610547d885c100124d9a05cc11700ff42e47d24011801a045c7d28fb100e23e7c20a807f00223eec2e080091f5a0aac978407f81ba003408b8fa5000e3ee47d880711f3e040c05c83f51c7a3ed47d48101055a0a9c0a48fbb1f4e1b542e087308023003408b8fa500e23e7c20a810305720acc7d68fa7036a0c646d7400d800e3ee47d880711f3e027426c84df1f6e00341fa800b1f6a03743f2400d80e23e7c08b8fa5001a06d43e08fac801b01c47cf81471f6201c47cf84df1f6e13640038fb9001a11d47dd400d8232045c7d280071f7200347d08fb100e23e7c03184150042170408d92f325de4cc485c82211f5200440ef807f07e63e8c7da84010f61046e0038fb90042009c04e80891f6611ec1c64119800e3ee404e80dd0ae5) (q (ReplayFast.packedGroup 6 0x2334062806b00d2008400a813d0a0e21ac155812503ae0e4472b41779056003c1b18365119e2334464887502ee141a467c06b0cde20ac467852f09fe128c00a802106ca04f41b1800f119221d428382d3024a0bcc38b876f0bba130446b821f1d21233e1b28363001e13ac46488750a0e39e4467482b801e20ac298925d10ea177446b8eb11f06177c46a8e8d0a0e0d9472489531de120ae41588cd09d6234c01e4eb19056003c46684ab119d3abe32584d09d5b04cc26a4e89a4024132742cf0104623bfa73ec235210539a67a48a8b02c21bc272fc64b09a90e3e056838e9caf406482884e520ad374e036806b0e42374a725c1331c7f135471ec64b0609389611b8f229c4719b434245958bea39222c9c5930b29385e11f8f4496f701746a642b185622dea705d1110d06446a2e3c58d0b8d381630492d69c0710d40714df78d36419a599c8211665275e4f089d70ab227b269dc5e523212c1e0468e4a95f734ec57d8b068e6b1c1c13740b98872010c1fc83af01721cd41e74ded810602247ee400b8862002a6f2c67709fe3c4c321864b1bc9196632e86588d83118421a848d0d82026a6f3d1eb09a9379684890d88e57137c26e91a2872706c41c9836d0e564abc0c2489f8d124d34145470b913e1c2c7e5843921811e86231846708c24762249c46709251d1e0e085888b8f1e543a387a10b52103c11a85c69acf127c30f4d49899a04ea129c1e30536094a63dc1ad1ace3522629c08f1f2d22be04288ae980f301c62983c918f534162c681ff0b512bee58d855915f52dae5b58d049bbf15442a78c289b9349b433e4dc783fa482a6d7c46720c5367699380069b234ce41854a9189b236d42888c3688d311a470288de8b4b0f2c54885a49acb36d461385251995358e01793b48db7116436d8452906716344194d5ba5ba191c6e04d01a66e1172679ccf321ea2bb2679c5250a3a2b12676c5251f9d33a600b929492fb159c4be4cc39dde058480d49d393a6147c4df4ca3a666274c0908af6992704ec5868136991f052c08e4c8585260ad43904c2b819e339433b92b72681307625684ce8a17067437586e70e26495c28582f295eb4bac091812115e92f7632487c085430b5422441d581ca075214ec2a1053a452a262c4c51cd21f925dfce6905ed2dee31f86370c8a192c9af46598cbe19645bd4bbd8d3a337a5d1c6910cd62e8a5c6ccc919f92e066f4925891d319844744b578ca64cba596c68725b524662338918800306c4000446988d23a120d6c46303592cae9568e22964b17cc95f4b1f859647ea448c5f5112115c60d485708aef068c2bb4b0d895a4b22580c0f526092bce1728e16876b11fc1da4ae385da423a4a5c6871295228e32a88a291b323645c64ad185c63fb255ec5f320492ace60e8c2f0aa630aa537c0f11add251607889449493016492a4a4580ae0ee422583e2947b0acc6c247218c7a371a202c1b90d2e1c82110c221239e100c1ff83fb1ef908861108a3d081210147c34a3da392102c7bc42218442472a49ec93d236d2846098812b1045273615a822c881b488c20649998a5a072c3a149338bea34f2350c60701ad16562c685950d410c7e334831e8e97079c95d450f8bea0b2c3a58890855307041544425884a143a0fbc22503ed24c629884d090cb17ec69e47f78ab21bf2303c5fb11591096303893315c62b442128e891656075c4cc91e30be217d458f8a11012a1fdc29892b5042602d418d893090c307f476747f795a224cc5718b1f078e26647448b2b15e604ec1ef81230a42417c3fb852f094a2c02303cb2d03ae3a24595864f157a24cc5718ad1084a218443289990c0e27342988d370b124ad42ee925d142212646de831b03a22c945598095161a037c950821f00ea0e1c76b817b056a3f4a4e6c9991d122cac4998ae315a22bcc09d8123078a14844e68b010a5e177c1ef905e939b12943fbc93315c62b441e2860713323a24595864f1a6e1fdc50849339fce17cc0eb8607139d1dd61e589cd2205181e4cc86871f1a181c55e817b161910967f389330eea2254337852f0bbe28f45798801095a072c24d842509fe06a49674a3d95a2177459285df163e2c3425383c90b1a273429084be939b395c3b647758bba2c044e6853115e6129456885050a9a2c9427387750ed2177c80b8b1e939b2b442ee8b2516020fb428a807511263e22499c5f5142217cc57181d903ae02d44cc80950bea28442f88b1f04260c6c568893183fa01d476742218442476a3e7c7cf029d23a62c885ff0b89236629485170a46303a45ecc852232304428a8c8e911f016c99146f18de23f147e148418b2e28f241fc4ff02162c5a409c21f028e0c8a408c22d056a0df23f2c2d505ed1ede3db8a030bbe177452381ff14920d5c08f925f05f11ede3f287b68f830d041a182b5022d1ede1b287c1148222543db47c194321c7c51482d70f8228fc08f84a50cd60c0c31f86850a0a177c2ee8a471492163447447e586c234b23e0c7b70a621efe1b287be8f6f1edc52247bf860618fc34247b78d3a293a0e5c4ad1b92133c02d83e3005e0ef41dc84f909fe072c949814f111e007c45447b18df209123c4c2d7275d1e1e231848e8ecb08043c887111946169a3a8c3c3023e1512223c5ff088d1d360928a648e97084c10b85f526f11d0616a8b568e6f) (ReplayFast.packedGroup 6 0xbf47e24fd385ce007a7e7c655023646827e5cddb05b635c40968cc69f8f007c39bc7370a053f1634c83d985ba38441ec88d495730e1c55c48178786205a7e1c15d06453eee0a991ef096213426c7c6871b1d3ee63648d3c96d73f445b54fb78ad2470a7dac5f51e0d3c8e3238f23126d3ece2918cac804300c4017801d042a0082259c02f09662c5a7d8c64b05be2c5a239c303061604bc46a440588e610127d7c303060a116c9a3439981b209741cc4a4985ba29221ccc3991d0d3c1e78382889f5b049c7364fab81e20a2a7d4c3dd07aa00ca7d3c3d505ba384227dc56709f5331e3298cc69f4b03d48ac4fa3907e21227d0c13b000d180e1e286029f3f19ec7de4b8981b20e645c44f9d8d361a7c5c84f9796a21a745a34f87980604e27c1c0cb015d3df60ad882c9ef716642cd8e1092fb12b4295897c9ef33adc00f4f2382561352789c0c901613c3e33b90e69e0f45641454ef5893a125c06f48758d0e21d2652d24719493bc6018801d04293b7614981169daf12b42814b6b96d63382769d17906793b3616c835f231a482419f4ecba4123ac675883429d7f27cc54b8095190115ae063856a864f0b841ca916d120642841934eb78e5a2caa758c2d90656054408583049c2304d4708486f85c221bc1bf4eaf8932037a748d2c709a139e62948c289cbf04340ca4e5785c20e54851916c9c530d7c8d24d539aa64da2708c12d006537f60e183469bcf1a6c4f94dbd82160d0a60ecaf31ff52eae1ce80de90571294093882a8f9b126c1c7807f1d7e017499a47af896622da393c373189a2d3c3e68e11137a2ed46268c3f0f5e30b416b838702f64b7c39386ed14ee309c2ac84ab24c929de424811f03391ebe4de8c19185a0b5c332817b094e4b7c39187af0b1e31223e6c3730f1331340eb8e1086e70d741b946e7837e4a040ed43738d360dca27dc4ad09f515262958c1c89f7212429584fa86e736f46f38e292582194c5db82d7137e1e242828373070a145c61484ad109237f460e811f09f630bc2a6856525ae067437586e70e26495c98f90030a920ddc56a85951772293c5d58c4a86e726fc5db851706e630a23c4c9bf176e197c3c488491bfa047c0ce86eb0f9a19f23c4cc41185230bc5db865f095629dc3c4858f18950dce4248dfd023e0dcc8eb87269c53306c29189bf1836197c53b8769251230ba6fec17b185d379e0eb8de58d364b0260fcab30aa2156460f4de18d3a30c26e9c69b176d36f634d8b509b771a6c6204da996a21a6c5a74da583e609823bdd0a1068d0b3e167877a9b2b051c7e34d8f9266035a6b9c05d10fd359628b865d0fa704843e94d5382f64382672c78f0f4647d2663c4ad116d047608e83d90065331626a8177096212bc1048203006531de0de815498eb134425881aa98a707ec0fe8acc98570b548f244698a8211a25dfc70b0a0e057c5df8c2b086a10cc8034c2ba35e10e480449cba44a085a283c507139610cc21c8edc977f402c8de843723612d661ab8351154506ae67381aa960f135426b84ad0a75290628b8a40952330fc28b8c2094fb08043a04a498dae0c22508c1910ba6116c6ea400f801e379a4f7c00f18a525be0078b0692c7003c6f2495f801e29224acc00f1855254e0078a108627003c1894823801e208a45bc00f116d11e60078478929f003c4af4011801e004249cc00f268124de0078da8925b003c89648f1801e43da46dc00f1989235e0078c76872f003c1cb48d5801e363a469c00f198d233e0078ce48703003c1c048cd801e24e2418c00f106123260078e289183003c6d24897801e35ca446c00f16b1221e007924c81bf003c06f4033801e00ca43fc00f23d521e63ce91cc90eb34dc459486f83860d02435c5fb1c9121166de80b501e6187a0e4c32b0391189e3138a76906b17ec4e7482b977e417240bc0ad1aa606ac20989ee8ff305ec9448dbb06e51cd672787350f31131609284c4831730640c58c3e8fdf2a446b247e98bee1172398c10b02a11c866fe81508a0f1cc476c44eb87fa45c21e6c3af07990e462fb8e48855b0b5474e41779cbe0c2206ac1331cbe3652069c1331d5e3652062d1451f3608d48c0406d848208ec87f406b846234e2034c5f31c9100f67578308804b148c09185a4804740ec77582352059008609c8308802b3c4418c8f76801f0094007802100d23adc01e84eb002a0d4443f4015801e00840128069007a15341a48f8300d60054011866f0a06192c2ef806d060501a601e854d069221ac6e98936804b221c010c02106a2003a010c50702ee003c1a48f8301aa034c0628069004200540118025112e193c49b8075177221e415683a110de075c11787ef031e02c440b825b012a3b5c766836d1da50ab638f85df1f060054011806da62e0852012c7f91f06209c0bb800f03ae0d24035806d0e423e0c0628069004a008400a813700e20e442c38dd3055a4c2c5dc83e3111a13543f447f980d6003c1a4806d067a0e540bb8f830caa3adc4968bb912de23044ac88f10b2a209c41a894f12c60f1c2ff824d0875141e1ae800e82ef31d400788db06a20d5c43a8eb71089003e007817718ea29f20bbc00f02ee141c44a8de08a0f20ac464800f119a05dc0358021002a14342838eb710ea051c85385350ff2075c09c47f9801e01ac80c81d702461fe2283c8c9001e)))) (q (q (ReplayFast.packedGroup 6 0x82404885cd077221fc2678bff0d120eac0df866c8b9b235484742b18412080c0b786550596243c2fa822f10fe0ac469e88ad03b219148258f07060a303c59242b1837e17d4529922d03b6225c07f828b2562187c15885cc981f0f44708466d8412080c32a81db01861674662887f05fe133c326866d0a752ffe0b7853b0cda0eac529922d037e225c14592b120c2412a5facdb52121134e71e84d297073dfc77084391f2905ae0b5916502c242120b5c16b02be423259fcf3f07f63cf23d0d15f0802458a0c3c8bd1d61017e7c0805f1f1505be449818714921e840b782db0e3e231c5c183650e7e14e446c89b482df061c524918d0caa05bc3df88d90dea2cfc1d489b5174b08ac2ec8727146e2ee45fe4b3f830e05bc3df88d91492463459f83ab257a3ac259fc6f50ab719545fa416f8f42061c5248261231a141429c853506ca17742c38fd7219a0c2c7ee822b0ab617cc307861b17960eac00e842d174a1edc3788f49177e303c7968b3f02de2ffa5d2c30b179600747ee887b09d6094485d4b83858e0e8c12e837c936b26d474f8f310472446a4dad1551c2e43f24abcf312282100489d48e185fa016c01083e48ff30c0c30d90088f43061c33c83650a72236437a85948cf32c7c11782b106050ae68a291a9047e3e6a0c3d339030e19e43fc8b8311b20ae41af830105f60e945d289b50be217cc307845b0c0a0f7c0a982211e1a1c9c74388c703ce09745e888e10522294c2ba8c011f22141c7ca8f631e223ddc04487a101da255a4dac6790ff22e0c4da4c01980208e47444c01a08605648464bfd87be08825d2c6790ff22e0c46c86f51457195451b42b98cf21fe451582b90be23ebc17f82aa8573195433c87f91706236437a8187075606fc51b861f05722e948c78d7107412e9646c80590dae08542ec883b1d612e0e1b290ce8ff319e42fa87f9136b236437a8e488ff317d433c83650d0a18e47244679830e141429c853506ca17742ef858714560eac41d8e3b070a19e48668faf0be6183c16d82dd0c0a0f7c10a9067003a10a45df8b83136a2cfc5d28bfd0ff230025c1c3df09d621ec76d82371a7519e632a85f5115a2e0c40741878caa0b2c1d483a70c36061c515833d219a433c46c86f50556016436b82150bb216c433c8f86a19f177c342863f1f5d433629c85df1f5e19144e750c3a33a469a70acde51c293dae7b58f44a1830164912864d12be166410a4f6ba2e6101c8be4f6581ce10ba76ad0f11fee09ac8a54d3b9eb63d847ae8f651daa10e42e08c0684a3094411b82391ed5094612891831a764652128c23b04a13fce6f08c409d633fcc758823704763d8a758cf450486455261cceb11e8913ae2758c38a1771c7c8c69067276a2d6e1a88bbf16b5205640a83e49e6b117420d4be797ce49fc1d54d5f9abe08e4758d17307fa45da529c0c901b2076a515cfd705b2418a4bdc2d90cea0cfc1ce82d90cea3ac23b5ca2b14a625ec3b58a509e5b090c120823b21dd3b3e7958f351d9e3c7c7978f290b8202e2790cf2d1e6a17947904ddf9e563cbc1fc8f28987342ec7a14c1f848208ec88090ed0bca43e2559cc1f1566377c61c480d901a393a85dcf3d07f23cfa128c2511e973d942f28f4a9e832cac3464edb847613ae2758407080245ba275c4eb22e93b6676c8edf07f23b6a188d1490622454a79bcf371e8129c60af8a71080e0ff485d50b996560eaa85ac6e70755345e67f869d1a2d42ae28a8a7882db0d7c6ed816ca14f4b4499c805102ed429637986d107f21b4a851ca5d212701d47a44da18b6a0f541ee85b91c92234c26686f4927b334c67785591a3921ee49e887b1b423db21ecc4cd07a20f62848c5250a2a332a469c35f11a637540b64d91a5a2364245dcbe70df60c0c45d830aa0c319546ed82db1ae216748304ecba31a0b641ce8eca9c770d948c682d90ce20e6c1ce8e3b1d611676324859d0b3e423e70883049edf3dbc8d9507980ea05c2607cb41028e303a0b7c147210a05bc10f89ba82df20e4091816e90f721ec1fc8f66a0cf037498c506386060c1402c92109edf3dbc1fe91b8a0c313243264fdd9fba0c2a82fc937119e22a2791d32b07ae3c8a7ffc31d26560f5c2fb8fff195e01540079315015e032c07a93b52479417624d9060a083191c2694817905a206c08f8816a077023c045828ca04f16442ff91cc9ee73ffc0bb83dd11a53dae7b58f730bca3d32812c3151aa20a3a50fca1f0d490f661ec8304897712ec43950218d0e24ca239c47316f5406e0ff923ea0330bc4312867c88e7392c67183d508e5404e115801b2429402e75e91e90c3d3a1e93f92131d0d2dee653813316f6392a804c6451c9132e603a8cb8a00f34f432186c925a21352801c12105f13e8e33984ad0a563e8a7f6c123024a26320c4c15302aa04540c44f7b9b824cac7bd831c87b3192c1ec4fe98be64102167c5f3059d124e0768492974719745d141878596061a4becdf71a0513ee4be84fa90af0d3442b4ded89361eea34cc0851bd90ac61bc82b080ef12bc34c404b80964bda026c689051e01dc146404b80323e34343804b009a06aa0f6c36303d910862308420933319bc4cc455586b215526d7c2d9269124fe14c8dae91af37a449f447391ae11ca7f3c1bb112d3f7602d8bca9faf47bc897815298ab0f1c62a4fc58c96) (q (ReplayFast.packedGroup 6 0x4749ad81c91c090206381801f255a4a148ac403582de000c1af836502da00f41d1805d0bc2116c425803917a2054c411843118fa241c01a86c30d8a065431c8dd70c621bd4357829b010206bc29d85750da61bcc31c84630bae10bc30a92d50d8d0e8e0018365007a0bec180835f02de1954269872713020e8c26a44d382de000c01e830106ca0bec0b6835f0692195426a8cc50c8612bc25889071c9210b40a983a3032a42b43218a3703f215dc10e860509a6196433e87d1071601d412245778c8e18f431444d380ea141c6438b5d18c6051c33c43a38f722e2439740818c26175a01ec00302de02041d184d3007a0f541eb8827085a3bea01ec16f0a0a000c1b2803d05fa047c32a835f1032054c3938a910d0e31f445689810ff21fcc66881750ba215dc5a745d18786290447e87970dda1a6c0ce89be89a70e8c0b780031b420e8c040816f1032000c0b6836506be19542f087270d0e0b6c6ea88ad026a132c266861b09a623321d1c081074515de4de8c27149a490c0a381fd1f7d0e8e0b7800306ca0d7c0b680b90e4e37541ccc3a50aee370a158c2db19a20e642e940b991761e82040c16f00060d941af80b905620e8c1658b1f0b2a1b1c909808087471fbc28283a3104e17421d1c3a307721c0c91092188747252c1d1801e8ba3241c3f98529215601d428a8c6313ba334c04a8860856302e41e1816f00060d7c40c815302da0d941a486550ba213342638da10612375432282d10c7e19247e28e490b2a1fcc30d8da50c52087415890a321262a845428a2514f21ac454e42b18cb219f43e587c90f221c6c41d9093056120ee3788323144221cc51145d1817205bc37a85d10ff3241c41389f48ba302e40b78819000605b47d4816f000605b43fc86f5017220641b286550bc23a4472484d10066186c17e88b909a717444da40b982de195405c850504d7133c3218176817305bc00180b9003600c4469836506be1954135853b09a620ec4488595085a1584942801e9077195400180b9006209ac1b2853b09a620ec21688d58e5a252a41dc655017200c40b7800304d60d9429d84d311aa0b7445d85e10b3e39248bf861b1075235651b861d220e252a45dc5f10b3616f2135c6f50caa05de51b82208173000c0b6816f0ff202e428284ce8173000c1b2816f02da1fe432a80b91122133c29d84d30ae205da05cc00306ca05bc0b687f91c02000c1b2816f02da1e842f087f910320d7c32a8177026a0bf441184d3016e02e445d8d3d115a1ae436886a304c21b141358a5d078e2a5245dc5e10d12186c30c864d10771744275883b05de08e42008f5889a72ee424d90a48173054c05b80b91a7a22b435c86a30d5e0984362826b056102e605b83490bc2196433e87cb0f22208c2df86890c36183c30c864d0ba213ac05c883b09a608d42d6483b9bbe08c45ff47a18be216f432485990f4102e627580b905de134c11c8401233502e62758ed91d9e08c47ac8f5b01723d723fcc64b095e1e86708830889a70ff417742b18d364752001cd910005065e0e1833c8007065c8c6830b02de0ac4604830309a63e9c26687bf0c8a3924324863f0c96000c31444d38f4205bc26981970606192c26786451c920ac48c68fd70ff2161c38f918d0caa0c0c3228bb906164a341d582dd04c2183c833917b12922d6c60f8ddb047a23523fcc1970ff11e860cb83030c96191431f918d0007195445d800307551c2e3d08f3a8cf31c2c4e18bc114ba31b4126817b20e1065e1588db5181205bc269819700ba19e469d805d109635349468e3a8cf3133433c83050dd3191441341979b6a2f9c0b78197099e18f432186470d0a34f441386298c1e4cfa0cbc4d3056205bc71f928d05fe04b409a811f1b6a2f9c6048fd703f21954282853109923a240cb821517a21c9c3439235115a0df48608175070a195c6d4883b1b2a19f43e587c90f221ba438d8e9f0b4e393c3148e8318493a7e0ce89b89b2b26f461392431b29065e2f88827200e065c1ae8b4e9d132f9c2c3928d1d12303e607887a9d13161c7448ef1214a209a744cded085a1cb471ec61b1a7936d60b784d30562463c9468db5099a38ec2dc884a9c7717cc82e4db582de463c09682d91b6a209c2ec86391c2f19fc7fd4db5856205bc6da84cf0c7a3b2c1c64ddb9e963d7a6dac16f09a614c4158897ba41225ec2f04c099bb60c3a41dc35d06a22d3a33fc83b03ea0eaa269c4d3231a0c0c38f86451c92186c85a44d38cfe14ec3f786f5104e05bc33f853b0fde1bd448382b11de22a4c33f85e1056205bc29d87ef0dea134c09a82ff007225ec2ad83ab14a615dc0df87b9074119fe158816f0cfe1a142ef863d0c7218fc778853f060a04d41f184ce97eb2efc604467f8562177c22d8bf502de19e433f86551c2e15a455986fd1c76177c6da4e178bbe19e433f8655214a385c71dc01b244a13246a64e178bbe19e46dac215026a38fa5fac5dd0c3a0eac529922d0f6a1f5c41d93130a7d1fbe5fa87ee9af7133c995887e9a77081c1ea85cc981f13ac11b8edb17ff3b247ae467980ba13346a642b1856219e246acc1f1e411aa676d8dde856305bc10582b10d5217d469e86391e2a1782354c2b10cdb0b2c2fa822f037e076c07f8d7a85630ac4048866d059617d41178f930d520764008861e8cdb0ac4165816f0406) (ReplayFast.packedGroup 6 0x3b32173c689003e4b5c79a416d801e00d43228305060601643438003216a1cb40b68743245a358c09c416d801e00d432283030d0e42d413f83050006200c31c86890c863de401080330a7a133422e849702da42e216fc3c91ecd0a6e16c8fae84a3094418887e704863cda107c61d08b908261048241047643ea104cf2f04663d0a01ac00f0006195401a866f0e86177410482d91b5e418c25a87c0841300d400780030cde177c3a1820905963ebc604864b245a05b6163816d110d082600780350bba000c52985df0e8608243368fae8413003c1d581bf05b60e820b6c1bd1192140a01ac55b001e0eac0df80030caa076c06180350a7a12b40b6918d231e0fd416c867711524894096859d126e16842ca8ef082db003c1d586e7001e000c01a853d1ae21c7c02c8fcb023900d600783ab037e076c061922d0006195401a918d231e0fd416c816d242212b440e416d8cee0d0c0f28962806b003c1d581bf14a600d41d040d3935e44bc0a74035801e0eac0df922d000635c42f192270a01003e00781d701a600d400783650006081c29e81330c8613541e88db10c8218e40b683a50752007c55e8478840f35e481f86f481a700d41af80030c8618e40108efa806b01a4007803506ca05a201ac00f006a0f7c914800301a614ac0998d8f0b2a017e67390dc806b003c01a83650006017c0eb853c80bf12b47564035801e0d9451581d706be0884393859501ad003e1d4800e80672c5c0178f0280430b9c017842c802b159c2b28886801f003c010830106ca0d7c0018033041e082c2dc85b7002a190c31c83a5006a00bc81c8f83195d00d62ab8b170d964042019c00f06ca0d7c00185e10ce617cc00a86430d0e1c9c1d2801f1f264ed496b802f214a155c9028502802b01a4007c021001e07648ac83a5060200cc10580150d0e3e3431886c70d4e185c35190ad03360004362401580420054019c3a500661a24802403386ca1784010803305f605b40018655041219540018021001e00cc1b285e10ce60c0442483df03b245640e883a50aea0d7c22d8ef10aae1b2c78682070e5e079440f92131d0e2e94216869905221c9c28285831ad201d42838ed900be1dac1908f650069081e00183650bc219cc365864709a500ce1d28655146e186480240158b6e3922007c02105f605b41b280030caa294c91687d7001e14f481f86f5002a083c10385b10b6e00cc16f40158dea0084007830105f605b41b2835f000619542f080150413080c104880f0b9200ca00ac3df103e0e9422d86051b0a155c00a88c70e4e3dac11c90c2801f0c040b6800f05350b7e306861e8537000c256830105f60d941af85e10ce6218c26a80811f9d00567a28b831dee00544d0812316a500ce73987af006500d67b08edf04d23d52010c0030caa008401a83910bee3dec45686430c7219043228a490b7a0c241ed813902161cdc00f904b165900d6010803505be0a6a17ecee504623b9a16fc00305be1ba418442df8be214ac8a682b18b7a1904413429b804200d40b6835f000617c414d85bd056245341ec42b18be213ec7b98d3d0bc618e49924021806a0d941af8655085e29240108bb90fc2126c322935b0bc21c9c18490b7214a138c4704021806a0084184864b0c7e0b7c1af80030aae1b2a010c2fd0562141421783df149200d41b2835f0006178433983990e4e26bc2b8858711220084130842d0d96128c03a85071e92295c528839f14b50ac61af800305620f6215dcb8f0aed0ac61b2835f0006178433982b10c8620fa158c42f149200d40b6836506be000c32a8e490bea186430785890e8e0ac42b283a503b22e9413082bb01bd15de2908a6a885f00d4001835f06ca3e8c2f0429b8c8e192431d883f061100d601a829b0612191403442dd805e0f9214dc365053614f481f86f500d200d214dc2fd006a05b41af8003103204d41d28a53245a10bc48380b98d721b1c11886c2806b05b41b2835f01720c24322863f0c920b7414d853d1ee600d4269c6291c910f66184863f1f6102e60b6836506be000c17e83a5053614f49f18135017220641ec442f844e08b40189039198d0f6625685e10ce63f4c663429b86be0d9414d903f14920e8e01a89b48537000c256829b099e16d491683a5000612b426792d71c910a6e00183650bc219cc0e541c98be216f208ec8270bc1000e08e800303a60c6a069c3df19d227d409980d31ae613420b7d0c902b241b208ec11d0392177c0b78003023a072414d836519c604cc65383d9060a212c3229316823b05bc001811d06ca1a142ef86390c7e14fc182813307bd04760b7800302d20e8c09980d3023a13421d1c00302d205bc46c83df0dea01a20b7c16f000607241b28e4b0537075c29a41c98006075c29d41879b7630fa0b7c16f0006392c0eb88bd0dea392430d8655146e165441381c9053617744a68e19030d0a6e00181d70442035c4bd872682df072432a800306be0d94180816909ae23640b741c98caa000c06a918d0f7e23640b4816f8dea165451b81d701ae0884393403d8bbe05a2001c16f214e000a01aca53044d000e001816d02de00f4180800f006a141426884d7023b190c257805d120e0f8a007c2070b72083c0074035800600f417d830102da0d941af816f0bc20e8c02e803504060b2c2ca887f1f1a1bd429d808107a2))) (q (ReplayFast.packedGroup 6 0x55e0fa918d0e5e1a6c311873715c6055c52f87650f961a7c63c84a90f321c6417882f90c4a047c33e88490a2e3192254ce4f1911055e34d872f0e6e07d48c686230a263ba434f81571b1e2fac6158d0e82af1cdc39781f50d362b8c2898ee90d3e27b404a81570f321c1c38c88eb26ae12a20abc1571bc9144e0eb81f5231a1cbc34d86230e6e2b8c3d787650f96144c3cc871905e20be4312811f0cfa212437445139c9e16b42d383c30c421524289867c8f5f2b8c4c487bf0f321c64801473783ea463433d8b1d03ae07d48c6872f0d36371c5738a150e6e1ebc3cc870704e6092c4818ac1049a1092311c62315c61ee462c87e70f321c6409282f88fcf477c2d647b98c461ee47748f9f079604947a747b983ae188c3dc8c59138a1f0629185c48f732b8c3dc87c90e2a1e543e047c999460be23e0c76b11f91ee653689890796049c793462395ee285457383cb11fa1e5c3b785230796188c31347a195c20f2c578472f838e19ec4be81d70e5d16566568fb30b291cbe0e381f50d363afc4f98a97231a2c8c0fd81211fb206820fac003038e07d46fb869b0d3e2c6c5c892e51a1d07d600187a10d361cbc0fa81d71b8e1f047d186590dd219f43e587650f722b9a3e0c989144e297c50a88570e2a1e543dfc5ad078e293a3dcc7910eca1ebe0ab8ad483eb1a6c0e3867b06ce075c0fa47a183ae000c34d81c70cf60d9c09d81f51b8e328c817476b87960f1c60d4737933a025457341f596462a5c4f98ebf024207ec81792e31fc905b60b681f48e5f19ec0e385e08e3f071c6fb437f85c237f41bf46c181ce1b02289c69b19ba144c62546e98a2e39e2373c6470c822f72339c90322da390433941978cee065a365c4ad1e1e0f741ea905e8d63220403946998d0e0b841ca8fc90cf218ec454467985c20e54481873f032d19ce850833c838f071c2e8c6510be217422d8c1bd0679071e0e380fd00de1c0c39688268b2b04942d841f785c607da1b8c261017e3a820e3c59506e217e414786510d1a19040e345cd85c608a21b8c00306e217c432885cd0ba10dc62f88f9306e119b64248629961a12b42958f0f026d174e1ca904a838f29bc0e345d18b7a190434645cd80a2252c41345c995da2b7456583c520e909c613882728b8b049c2d8c83d212e19f207cc0f9051d16861a98aa48b3b19ec1b3889306b71b24413435586b60d52151c2a312cd165e33b864d09fe0cac00f45958cf605a205ac0b50d7a21122bbc5290a46306a012c0250a4618843134271847a09c22b3c61b151515866698cef1a321fb463f455b862a4cdc22a450785de3cfc1188f5c89f731fc67784171a31134e6728e4e88f30b6c1c181c5142111de3008f508887105c903442f8456386497044298b1e461c43c411b82360c0c10185cc87b7294c11643d98cd2204a0c5c14903150e6604a844287231b5c180438d94d6315c04a89d0868727d445c85a0815332bc02980a9015e114c06590be86433674815430b815e03cc1854197832e0dfa188c58d0b890c2e35e8d66860333442e9825d81b209740e242fb9892302c20b8c2c84a31bc40ac8f4881673d4405981aa840f129c65a40b38166031c41441eb905e169a0a4c14919560f141e48c7e82930f1c1e48c568043008465940d3a4fa33c2034d1890d3614ca01ac69d1a11008634e8c9e801f332423b8b8d0a9e337a001c893004200d4007918f0006081c1658148800700d401e80210b2a46341fa8e4d006a00848c78129000619dc16c83f5231a003c32a80691c8600e486084ed068501a600180210cee0fd48c68215007207ac2694021806a075c01a800f000601a432283050266034c2ef800f006a01a4322830500420b2c103c1a921710086001803500d219140078305026604bc18186390d12190c40a8ef103523de4657802081a714f410340698b2a00d401e855b001e0eac0018c09006a073c06b83a1056a074c83380111062034c034924f0a7e0f7c25082fb06163534778805504a10bee00783ab181200d40e9800301ae419c00884a1249e0f7c0e783a1056a20c406981a905f60c0c7788251981e094217dc2ff07be303c3db8f491e5a2522034c00f006a073c069872700d22dec29e82aa80d300d432a81330a7a01a451b8bfc84a310a41288bf485374a3c60841f5993a0f14638416d878e0f246284035801e000c01a889502da1914182830303ea0a6c10582cb045e4ab40ec81d1073617842b088970c124d6a14dc1f5001e0bec0b641f5801e05b432283050c72190c01a8003135e1b2a0b6c035001e000c0b6918d03ea19dc16c886b04160a6c6d79063096a1b2a14dcfcf0a9107d601a800f03ea0eac001816d0cee0b641fa918f231a195414d834303ca0c047ed859716ae3e1a180c16d231a000c33b800f05b200d414d920906850a6e001918d0cee0b641fa865520c612b42a488a9244a16cc10a41f5800605b433b82d9231a00d400783a703a207d41c6854910d6082c7e741f58cee0b641fa918f231a19546d78f8720c6009c1a181f50b2e367c14d8565118105b632a88271a6e00d40078655177205b40e880d30006212c2a4830082db00d400781d101a6000c0b6830286033ebc0b6c64b0c7e1b2a01ac16d001e00d417d82cb045e4ab4078839d03b50bee3228305251a42e40a4c3a70c8a0c0c31c833f0292) (q (ReplayFast.packedGroup 6 0xd0419f82550e61002600183490bba002452c85a304264974282864f112602cc3a181190d72329429f81f1027a0e9c163817e827b0d241d58879073608a400d8241027a234a0f8c5a30a0a04640e7821309e207c430a861d110e120420983570f421e3c3cb87a30ede1f7c34e85c883e30d241d5833510f104666e381fd046607fc50784251406281447488250f3902ce92e8893069217740e78a590b46084c338864f0a6a233435c853f1a7a20a430d86e7075621e41cd82290232006c0f884c9016509060b2815b1dfd0466338864f005a08a4579400986920464004417f8ce2193c76e833c829b1ae434641198ce2294c91683a702fe0d0419e85dd0b99002652c85a304264974327834914a6224c916825f0bba046429a813b09b2053443c824110c21ae400d803100120f9449c839d03b603fc435825112e9053688e8897003608a40a64193800e3674136904482330d242ee8a5914a6097c91688930b46084c338864f0e86204c1ce8f750552076c44b90b901c203fc1678829083621e4466886113ea064c4609147228644fc7998119221d234e81682431dc9090609d81fd047a09044ba8eea919b168c599869d1b8d231e0fe823303fe13ac501414d873a053419e48c1a22a090c79448bf847a0904775406d80da3cca409c671102608a42d8c5b11031204e01682e3102521e643c8f2d1c4a3c7a43cc23d0466090479c486b800e40ac81990352062367463d486382ca3d22430ca5304511e8647687a10b59214e09089869097247c33b8678908b2c740928fbc90770b9487148318d3a328a414c7b5248e1c820f6c2e1072a07b48b6419386922acc5388bbf1e92297c0c98a549047403c03b481f917e10b240ec28b051e079c2e9481998ba38e20afcf4902be1bc240ac53124b9204e3da83409007075c33646478c8e192c60e47f987922b5a3f6c79111d910361e3840d10651ee62d18c0707961ee23f3c0351a451f060bd8bb48f7f156489a47798bf60a043d74755896a323a37fc0fb08b91a9606f88c123311a3e35e8659815a076a300c3951e3116865598fb68877000c12cc35d04b103a607680e91ed90966040843b04b202b42d083a7256220241c791f11aea079c3008d608b43096433d852386ce08ba28bc4bb12bd0c3e2f99240814703ec0514259861e020406b867b0d36096458e44a989523a9a25dc031219510ee040867b0b4610ec329802506124ca416589811222074c0eb906700221284407443b861e1a6c28b87be861f075c040430984260092040c35d0101094e37f82528103000c187808106124b947ce43098d361efc040c0810976194c187869b0cf6148c2fd868d0c0e19642d082d30cbe115c0fc86530bf61a342c782cb06124d6c58f87150eaa17f41258c73078610ea2d0c6530bf61a347c68607167a26ac2d08b868cb33e3433d899d15822c442d0c17b06ce3772291c52309760c3c34d808118fa4b945138c2b1679148e04084bb061e1a6c50a85f318fa126c560824d1b8e1cd434784d2897712ec291830f0d364b945b644bb8a460c3c34d84bb25ca26aa25dc69b09761fe2291c69b15ee1a6c71b85230fce2c4225dc2d30cbe163c42985c50e2a1c3c3ca84bb0d490e2659984d2861f1a6c040830f0bf616844fd8c7d0ca62fe4346838902f633ea2d0c4250d3632dc3e089fa861f1de43f680810936109463e830f0be61a6c2d092190e8e076436d847b0626221c30f8ba1153e182c16982011d3a34822d0c5050a5619642d0867d0f961d9451d8d6514f51fb6212869b0fda26243e08a6c8fdb1a6c3b287cb0fda1fe432f85770cf91fe63e08b6c8fdb1d943e589ab0cbe274c33e47e795ee19f43e58769194620b22d0c989133a26cc32c82011b910c262fd82cb09360c22040c5a301010d562a989d48103000c04085a106aa02043d781f90fce0b4c34d845719111f9e34d8b5e86ab020434d8ae681031a6c1aa80808c470164497813681031a6c3f387af0c46084c16585f51a7a190c04087bd09a908664fa82188c471ebc0fc862316da4b9465b47e78d361ebc0fc82130fce109472787950fa21ebc1658e370bea19f469e85050c86020426747e79c6e2bdc3138ad50a3e2bda261c3cb098516861ac85a08f930f1c3a047bf8d3e2c6a3dcc3c718291ebe1ae80248e6f1344748926f099d1cbe1eb8d7a8b3f0d2c80d41f78b3e07da38fc4d917451016152840488430ec4210462585963ed22cac199064914ce6518daa82db1a7c0b644a987fa3a5a0fac69b1945055e28f85c4804b00940e3869b0952055c0fa8df71b1e09620fac4a90d3600940fa85178a6607fc33d8fbd0af20f2c09289a683eb12a438f415789521a6c0128157038e07d46fb825983fe19ec28b82d508ae15e20fac1c71bee19ec34f8579163e2244972825903ea2e42254c1d702ae12a42ca869b004a18944e28c591912049c2c785548c4b07fc1768623196e163c65185548c470bb41e585ad0f321c643e445958d3600940ab81d7038e1654254c653130212a228bc69f17d507d68b6922d1fcd009601281f502ad144e361868c804b19ec58e81d700490c2640785fd2309009634d8ae7133a071c5918157004a2bdc18484a98bea0b2c58f88911a7a3f345ea80b886132c8c4ce802520422bda0fac89103ea15c418442f1878a32e20fac5f52011) (ReplayFast.packedGroup 6 0x344c045843b10fe089425791ab0bad12be2f98d13011621fc321865300fe22b41b884bf03ed022e045809108b1027625786430be6126c24b93b5013a13a4445887e89d3194c21d86131d41034e0698b6b19a912fe7248212896f000c10943838c6e0e0a219c4330c5a23d2219c46108661f0a252c3f90f0d11ce34683450b6e3bc422d821313ca11cc25b4477868a11da069cb6b01a50bbe8d4872b213e136c84d423d847a0bbc25282310a0e137c78044a59e56137c77f42ef85de08fc11c8eb882c3059c74c8161202912068a291a90462460211ec23d09be41ec73e8f0488bf411c7ab8159213110462fa8270876f322c661816702ba3c221cfcc410ed63032143d2131d7a0a1a16ec01905b909c618a80f90635097612e819119a109560648bd6847b141c88b4229843e051c80a4209876e3dba0f8c31d038d04b631e864680db457c2379166802f414c82783f920a1002603680090122007c061808b002e483475b40718c3a0822004c07100120d2432887d51a5901c6036807106ba07c2038c5df0013000c004806d06ae217a01cc2d90ce200e4934812d1c2e34b2036c00300da00242ee85d9045101b60368071069208f412a85f9112a05a411782cb019a07640e8831b0d4a4a8422f856509323e4c40e839f059617e432882650b722c7c3468e4124c6375c97686c30d8e1bf40d992d5052a1ab212ac071047a17e4036834904aa05a411782cb03b2074435284991f26203c40e847f04e20e7e1cf8b2522b109c62d785b91ade48646e0853884ab177c11ec06d00e200241a4822924ba193c44a8271047a17d42c188930d1a1fdc12a439f858e17e42e9828886ab39047ed837c83eb07d457a433d8aa20d52104c2090d510b1e2fc859b040a16f2149cfab1e0d09c61ab8b2284ab0d5c584422986ba08a211ec35715f904fe33b883a80e30d74038827102d20952038c0710bb20952038c07100da200c09d827115ea09540ec85f10ca20c6c91b40bf85ca1d52038c25504e201b405f813b15ea08f40e881d9027e1814003815f11b214e418d8071209a05441368cc1206d04fe09d8af50936236429c831b20d6419477b8401005102fe03682550ca207642f8831b027e18140af8f41017d057e2f886510d621a3205fc25504e201b40e881d9063604fc3028349047a02fc398833d1c824d0c0af40bf80da07640e88349017e12642c380df09a24a1c64240bf80da095409f860503b20c6c2f883490cf209c430f80bf069208f41638cc10b721ed414984d4858f218c101413f83b2126c1eb87e9027e3ffa138c5df04ab01b4004834904aa2254114425584aa00242ee822884ab0024163822900da084c00483490c9e19c409e825504e21a2430d81d703a20eac41488930c0a4a440af427180da075c036881500121ff409d864f04e10b1e2f0806d03ae01b440a80090ffa04ec32785f304e3224c91b425586ae2832120c6711e2902ce1ac8ad480db01b4059423d86ae284a114c357164101b600485df00da0d5c34e8b22841308cc2754203917e234a036c35716250026001800906ba01b40f8c35710d107b68a885ac834349440d0416593f2049c65a411b9962049c4fb40cd872a19cc33a8e5680db033400485a3069201b406683570692046c425835d0012284c0fe85a304262afc2128dcb0e6a08dc0eb813b15ea40ac39d9028823703341a4869903ae00241ae83571336033450984251b96163c402878f0f321e8c38385ed04e2104c049809515ca17cc24d8fe90db5033600480b386ae2c72036c22f03a207641cd80df0932203c30485e080530d5c56940098006002401483490ce21a142988165121e046a014c009002e02cc2d1932901864834067802b00520f9448785dd045221e430e88c704120344066856f00da0d5c2bd885a82cb0d5c42740b38b46002499480c3002e48340678027005219c41a487430bba08a47fd88790c8a38f2004c3490ce200243428531112a193c2d185dd007202cc08d81650bea075c449868d02763fb4353416582ca14141cf85f503ae224c346813b12d21a9a08dc349112a168c33886850a62177401c850502ca046c0f683c906ae2b220f6c5a3097e1db43ca88fd08223414540411b82360d5c5018acf15aa2b1c72986610ab21e3c3cb87730ede3df4274412f83fe07f4501411b879212fc3b687670f2a1dcc47e811b0b5216341ab8a0e8237371c0ff812f192e281a059c3490b4619c400488950d0a14c42ee80390a0a193c08d813d016617d416581d703a2076444985830d1a4a843528f930ad902ce1ab8ac5140a2ba45788af71ca624d464b403985b200e493480b3040634b20b2c4a7094a0d5c57c411b86ae2baa004c0030012046c1a486710d0a177428285a3059608bc44981f107be05941ab8aed15960f2403a823c82cb168c1ef82cb06ae07b45628acf158616341e585a502ca08f61a48f5b047a08dc460867f1e7907c61ce839b059617d477a880f0d1e20720f6c69d15ee2ca41e488fb0f2e1dbc40d8b10827b1a1c0f6411b80120d2409e82d924d2046c01882d90ce21d0c2ee80b2827b002444983490e8615a42fa835715f61bf469e412f83fe283a094d0170b8e1db208cc1ff03fa282201cc2d900720464183845b1c2d00e616c8d2d24d204bc09480391ff5046636b80b381663f6c6de8ffa8167))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc8b1870b22be0fe408dc05122b9029651e914a8137026c04c8269033238bc8a5407d801209640c64073903a0eaa020c8cf0f8d00462af800d8d0e00f421885f904ca00447e6800d040a09d42dc827b20964aec22e939709061c7436992ed0da2498c36386a30e0a11c402183ef03a9003634380111f9a00f47c68dd70c8a190431c8643086217e4132836f07a6409493186b90d860194006828f0d461cb4020844527a63764379870503660a8a006c6871f9a1b0c032808f08620034052844f04ee007c37086f30d8e1184076829523f21c1444686d30dfa0ecc23581b30e9d00463209001007a17e4008828d12c2138c0068072802317e42dc811b0b7200f4218826504fe004494c871d240a007c36892630d8a1b8437e861305920ec4235807d0d861d4c2f282528023029401e827f0bf216e4874864120020994229817d023a483497692630d8a1b1c37986d325aa1b0c382846303c611f4008861706da06c41e0417d8bf200f413f91f8823b093c0be87048237083c14540b5a1521a3201ac95d016a0dcc5f982cb0bea141c01a880f25d234246b38499072d00d6691803506e62fcc08e824b0a2e347c23f80b50bea0b2c30985fd09d212c459386871a7a1624658811b0a0a33d4416876d0f5246148fb8d150abe320a08ec5171a3e032c2fe80b506e62fcc2588b2709d204745cd85f505960b4c3438b1f1e0e07e463e811b05ee1c548c2855f1a29145e7ba8507816a12c408e8522896302d42fa865506e622b45f9437386e633d408e8b9b096202d42f0834b1a460e1c4fb85f90ca205ec99081f90d1a224418a9262896305a42f040b58fce13a408e8b9b00062c9c16980b51a2a2a3468f8507023612c2283cd1f000602d468a8a99023a2e6c59382d309d6335c2f38cf489d721243a88548816b33d43288003164e13a44fb811d173604841a680b50bee22b48858bf2816b13a44fb811d1736000c593812119ea2a64641809515be05ec5f986870be234f409d80b5000d13a60eb87e6823b1f9c0eb811d17e6000c59389f7001204849b487170dda06740bd8cf489cf463c1af8e411da5132e09091dd05f10476343811c880b3624346437380062c9a1b7c6510b7a1a243264321a2fa469c11c8f9485cf0b9c4c6812315890b9e7f68121136d0ade2dc83de847b08f44da429f8a2a139a128c3591551065e1a583531605064e128814183260c82060c01b197d013e1ca82e1032e1802015c02b255607fc509402ba5562a52005c01d005600c434380fb009e050436182b7003e1b84396928520ce412c00186c5165a078c25d9277002209943628705053e16e42ef87010da205a4060800b0c490ade3618065003a00bc01888db0da6429494c86a30c3a184c04186c716561c1498d86170b82101490286fc82831a249a6822b257a1bec11386c50b7e185c00f86c71f26036415b80871e164c6c382861f0da6126c033856f080a1bf2027c373003a03ec343802f0062013c39385dd04561b0c17384cb16922d345a88b4b0bfe19843828615274a4aec3638a7f0d8a08c4318836f028220342a18b448997007407d803104561b0c10f8c3b1886000c9728ace85cf2cc410f8bb081f71a1c18a920d019603ec94182e6809f1a1c2ef8c2d02d226f43e0804e86e71a1c00e867b06e605a402786871ba619ec343837302d2132c0bd936089971a6c617404f8c82498c027920d0993176435e44bf8b1e080417b8545143e1c3a258d22b05ed12be25585591a61109e2138003158d116610a822e863f0e1c18f44279852109c22c85df184112763e581f9108511660ff8459095e2ea424e82ad184512be24e8c291846163461285ff03fe169c269878f04961e6c813890316851276614869b0bba309a22cc00906962d0a213c69b184d0fde4ab913908160ffc79543e38a2a29a212fd28b084e1622059c5f11a8a22142ef80b31ba62ed2059c25f0b7207e42ef85d9016600a42ef8169137a04848858c2c81671a6c0598c470cb6372470a830f8dd215242bb425f8bbe4c34569422595aa4d5c5db421580060d9a027c5f1009e16f493a8d510c3d013e38e804f0c3d04ce07891588257311462685ff189103568cb916b04723dda04ec8791291022e53281fb15dd01de21d867500ed017e26884d70962017a03bc08b0876463c03b843b0012168c04e802500ba028625d83e2813b02742fa808b1d8d027603b843b0012168c184408b813a132c21d85a300ee04ac09881330ca6022c050409d826601dc21d80090b4602742678643004a24cc109409d80ee10ec2d1809d014304c40998009004a4ca410b895319510276329843b026204ac264813300ee168c045c60b0c12002401293290426145c25d850f207202845d5407f81ae097a03bc30f011619ec2df85a300ee39146d8849d241a125c24d84310332184c30e87050d8e01fc2139299276a4c6c3698e010da21a8c1d6847109b2010c73f83f680ff007c75b80ad089e252c26a8133042501de0458db10b4610ec04e890700ee01fc90a821511a901de2f98db1001201dc2e7861f242a0ea436440778d0e168c2eb93d30c1218549da880907a201dc77880d525a21ae4852812e813b194c0188ad1044a02749da81f78c12175a04ec0090be6007c03f845925360c540fb86c906be084a045c5f30ca6168c321864b013a) (q (ReplayFast.packedGroup 6 0x16dc1a289e480ff05540a88339003211cc04e406d83664dbc8b3404f9c3e388434680570136013a020c027007e026c70f8e210d1a01048ae8057009f0a14228893b0139010601381a521ae06a481e803f1e76059c8b2858322ce15d402091610a8210ca020ce21004e387c346803f1e7603ac0d4903d034a435c083819922be118c033844d0afe11dc8a5809d1a660e9c8ad403f862a009a01bc0530352000c9184027814a45740138041210a00dc0dd90d70382459c06d8ff70906457c38584e5007e0cbc8b04041814a046a01fc43508d100de01380a522ba026c01b816b00de3cea01bce1f014a45740868027210a014479d8159207a133402d8e21006e075c3468139179616ec140845a806f043401390851c3e026c052915d00a23cec0ac903d074e456c0da80631fee039c71081db0332068c34690d7021200dc8b384651a66452c153827900fd00de07380830136457c2318d3322960a9c4f7831322d2458415292fd1bfd009e0868ff701ce120c0de802722f205540a881c3207a0c34016811521ae066c8af8067006e3cec3858167084e459401f853b0b06459c0d980410672456c06382a70ba901061d38bf0807f06f40aa83a7103100de0de815100320382013cff7037a00dc086814f004e043c073915f00ce06f42f1903d007e355c86b819b029e040c0178019005a0e9c8ad81b11a66452c1538381012d00de7fb80a522ba043401b804f033240f401f84d901ce020c241809b00de3cec030816722ca13b4278915f0e16459c036930322c202441dc811d074e456c02081b9053a01743c68ed51be104760cc8ff7207a00fc33b8e1f1c420a9c0f983a722b63c640dc8096809f40f409f830d037a0e9c027915b0f9e065417190d703363f8c8a582a70dc900de09f84d9037a0434052915d1fee026c02d806f006e0474048916102fa066409b83a705b21f3a0becf3b01ce120c6ff86bb25de457c38588de806f3cec01b805b09b2120c71083bb077a0ee4451916122be1c2c97a9230823b016c1d38040821b026c052915d00de387c710809d0b72000c69b82128133039c99d8098814b026c052840706363cea052cff708720f0c241811d014a05f41d3810c82fb043c21c80e702fa066499d8b3682fb0e9c8ad810f1e76018421c80e7091e1d7c08780e70106387c7108d4122d20a943c681b50362421485090d6821b456c046808f012237a486b914b08aa0db445240a5823a3cec7fb914f014a1ce408e8f3b229e3fdc08680a588721aec3b180e31c562464132826921e202948b4410da29e3cec03084390086020c977809d047e05f481e8059021a457c81e83af08c60fcc1e681ad079e199c25c84d90b1a04e48bc85eb034642143ce90d7035e24fc188410da07a0184081810b021a421486b81af127e457c1d7846307e606b41e786670b2607ac188417d823e0564842915f037a0ebc0d683cf09b2168c3da815524d23a2a08ec09b0635043e233846522d223c48b340e181364832063d14b053a031a04bc08304b64aec1329169012e0a9497e40c786da0214215836d010a06141c986e30ab9026e04d80e1031a192431f80c71c3e388407b8f3b021e4574390908502d605642c193d72079043e08790d7018e032406588971fee03fc8b18439010603dc79d8061018623248a780e1031a192431f811d1c3e3884390908502d606bc49f847522d1043e07b8f3b01c2063408785830ad5043e8b281d502d50386070915d01fe458c8af810f09e24594308817c821f03848ae80ff22c6457c0c6863f0c96032c06380c909fe225c7fb84390301038607f916301c2118c8af40e181c24594278908500a2063479d8159207a043c02d84cd03a604e2070c0e10a0a063431f864b09fe063431f864b0666045458b40e18196032406180f7119203840db916483ab059c6ab903d05c2373a0dbcf3b031a02740f4805d0b72059c10b82ff207903868ad80c301960324464914f052e03c47fb80f71e76018404184d9031a047407084f122be42140da86cd02b21d1404e903d11be07a4087894f22c106360be818d22ca03fc8b181b722ba18448af41b78186032c04d80c9119203dc79d818d22ca031c70f8e2102d6059c81e8731021613dc27a88b912be02720c6c09b0196031c2c1856e8303032c07f916301c212943b192ef121613640d6409b8136457c06380c90196459c44b8ff7036e45840c080c70192032c44b8ff701fa453c0c680c70192032c07f9163112e3fdc07b8f3b08ca0474070933b01c506de07f916301fa453c06380c90196225c7fb80f71e76119408e83b3086a06dc70186bb0d6e4bbc39988df0a9e10720dbc0c9031b0994136826921e236148a5409b81fe458c8b3811d22be03c47fb80f701fa3cec8a78037013645840ea82bf0d81026e07b8f3b01fa453c04d80ff22c6119408e80e1030212343b0809d261e038c13282690149060607f9163019610c421c818122b9026e8b4818d0106019c07f916308ca047407080cb018e387c71082bd0532124c3b0875f261e1e3401d88af01ee02740db915b21ae3cec0ea9085006e4584089809b086210e40a7915d06720efc912894e83ab3cec01b8061229e020c07f916308ca047407080c9086a1b04246826504d21d7c04e914b115e00ec70e90d706f6456a0c6c0fd229d05f60788ff6823b) (ReplayFast.packedGroup 6 0x7ec53942918d361ba2121c823015103de2a789e880df0c5407b806f08b90586011816104860574742428da13a05647b1402380460bf411f82392051090e0b08e948477090c11b823b1e09090e7808243210504061a88100850f4ce49688dc4850b12b441f42838bea084a140ce4f08490946004825116f109ee16987dc807f0f5c7ff8d5b00b200fa13cc69d00e509c62c6859f03fe396201fc03f09ad09be00483630d9109a620d856c84bf356c0e3425b8a4a148404d404f80b6403c09b804f14cd09662988643099e24c412f80510ae23de201cc3610071094e70c8286849f01442ad407f81fe01fa102c52505e101b601e87cc8087010c036419d824206720f2c2d9067e0d040f2820511ad002e00590c480530bb41ac85df0051061e06380091692000c1a58acc818f031c5d7824f148e000c5668187027a2d2486f80c7175e1a1c0c3864f1882094c1278a4700062b3438b869d18622ee460286ed18264cb40eb89b884a7093c0638baf000631f47f98253169220541848c3e84a7031c5d78ff3187a31f46028003049e291c620830d1b7630fc0eb89b90c0a177404a8c3b042617fc10f8c531fea47a47ef424f818e2ebc6dd8991187d09363bf84a70a3a41f2063c0c700062b32063cc41018e075c6f040c7830e031c9ab870f0e3626e416a8c41049a378492e850506c6205444a8c131056109a126c18718822d2418f85dd1875031e4dc82ed018e314c52340c79882031c5a4838703f22c7c1258b390e461c4c42b40c783f20d8c2ee81fb148e0b2c4488b1f062a031a10dc3630e85085e0ab809a8363398c0cdc5dd0336085c0d8925d048a086c124d3390821091670c870d163d086e0cd85dd042e06c492e8b15155a087c32785f50a25085e0048351155906c60cd88930d06193c2fa848a8337066c58a8e510bba2c620cdce511632066c2ef8b128337168c2128e511632282c58d85ff03622ab452c819b00e506c62128a0b1ca620bc813419b849a0e22072c395045e212a023c2010b1e0b5412693571b0e110438a870f008e158c3d4931f11d609bc2f485ed167203940cd8437054a11b40d892fe841f0b5410093570e2a1c3c3d4931f0ff61a4c10d420585b61a1c32a8355066a0cec3cf886e84070c5418d80510dfd078e0ff85ad124a0bd20e9d0530d0641aa039cfe10bbe3f840e98003175a2aec5f181e3001217740ff8be500ea01cc3c887651d82341451981250786080c04d407397c6078c55d81ff00121be412482bd17c6078c55d81ff06c6002403982131bf614fa039c5f3045e01cc1ce80f10cb1080e08f91f309a907ce44986d283a7000c55d81d3166a2eb45f181eb1775074e0e98be9175a2f8c5dd83c700062aec00481ff0b5a1e5c3a485dd17ca49741b18505113601d404d840f0e860fb45e741eb878e07fc718859e83d30d8433882d90012195402886c90d7e384c18341e383c6000c55d41e388762fa42ee8be5166a2f341a58ea883ab07fc3f641d38d362faa0e1c6830d9106de8f79076836b43ac86d41b3824227aa0d7cdc1038d0696004843a832b38a421d418d85d6299a02fc8b300bd056e004815b0849062677c84e51dc5061602c92a282b70d2c5cf40fd8be2194407e85df030a1a340b4800d02b5061607e933903ae07640019159104e22047bc40fd8bbe03f20c1cf4d230608fc88240fd83060ea4001810f0ba2060c07e806f06b5060e0c185f1074a06144138641003e16f4381844b1f2635b20c2c6510be2126c24c80b4830704b40ec831b06b5033e06780d10c1906061eb85e082fb014c02a8dd482d71944420415b893617cc2dc85d90f76015418541519b8e2a5c0fd8b2282730cdc08b412d8006043a08ed1ef21e6062208dc69d00120d5c55b411195ea3e82087c00906ba41ca086c12302422a9a083c00916b1040e0ad8ef28203087c01340e7894e205a052c61b139d026e7de80a501c22bb416c8361060607e404d40e181c244c464e40e183fe02940048fbd027a2f2416a84571941031e720809c814b2d940528aed06960b4c0638c9f22623aa464e40a596ca031c48a8fbd06ca10bc05240dba67209c204dc09b018f17747de409b818e00247de836311261b2404d931714c5031e64f8fbd16ca3864334891526720d44013836515da0b4c6088075048a1e2c37b921f0e363f0c7a240a586a2009a04dcfbd226209940018aed01362d94004813d0bba2f2464f8e47124a265204dd131193a000c57681fd21be1c543ca85dd11da327a04cc203205e412411f8eec812f11fc7ba409186f6412a03fc58519b101b6231843907f20262027c5af180501060018c92807f04ec09b8111099d009e01391631c3e388451b4027808215d401f915f08c6009c2418e1f1c4207440278f3b0e1603ac036928d0c0a447481e84310032015c0ac848d22ba42143b183af020101b67108e1f004e00fc02783450d1a0a0c04e404f97aa47c497c4041804e0c5404d803f03b606f484281bf004e3cec0ac903d045e4a3201fd15f08c6019c01384831c3e38840cc81a9034a40f486b8107007e3cec38580eb02b2059c8429165037a0104036804f22ba0ebc9b7916700fe456c04883f109b2055409685b109aa14da048c0850e7a4bbc95792f3269e060c14891690a82225c23e916080ff06f434683a700fe13cc276809d00aa))) (q (ReplayFast.packedGroup 6 0x3c344e780db1f123c44146845f1e623c741f58105010e099c02286ab0f89036e08f815d1c0e3a5477e8eff04ce0db42fa8a2e81333d140ae8c771e01013e5548121134900fe213807500be007401083650692497401f889301320304115804f043e2aa45b8852519da1b641d48711143a26d2027c0c10276109c32782ab1e8a1b0c3408f470a4a013c78f81b11ab64ae204cc0751dee14945b8821f07b63b9a01fc89300be00841b2925d01322aa410f842700ea0e9401f8ee71dde1c340f78b0506fa2ae201fc021084e01d492e805f06ca2aa410f83a5003a0d2401f8a071d6a03f457e403f80420d9409d925d007e4c5c321801f0d86133c52283a9113d00fe12b803f00150266213807500be007401083650692497404c89a5043e0b4c3c581f903fe07ec4ec897f0bf2036c080813b1ab6096469e41019dee1a9c2908d3d138d0266449842700ea017c00e802106ca0d2492e809902763bdc2908b610cd2087c1d2827b1dce1c340f78b9306fa0e1c5e2409980be00841a4925d0132040450d81fb05f203f438a84bd16e5040600e802106ca0d2492e8b77031a0be438a87951c9e2dcc01f8100831b49740fc81ff16e6356c080c25904ad026692e8021084e01d402f8349043e0b4c42b83a50f161c540fc838b048e0af404c93170c861a24320800b003e133c1478dc114890266169842700ea087c3c580fd0131017e213805f00420d9457f925d16ea0404630405f80420d241b2801d24ba2dd4213807500be2bfc4ed88570e2a1e54090864f01f60634135836515fe276c090834907860f5c66792a503fe3d3c35c883514e90636010836515fe135c35383c307ae20d4667896d14e903ee02892d109ad017e57f89db10ae1c5c3598121084e32442908172803b00841b2925d003a177402f8aff16ea03ec63084270203177c0f58cce80bf177400e802106ca0d2492e85df020203ec4cc805f0412002c0eb81f3159e031c60a8bb1031a07fc3dc84c4831b096c619851d182905de1d4802080bf1a1c02f416182c226d208ac2bf0c56078a04cc1ff052900ce16986690e36496c19184a3028613fa00ec09901f600742df81010cde177c010834924ba00cc27f84a30c8607cc06381d71d1a3e5a019c64f0bbe19bc92e81cf029e12d408a924700661932080c66f24ba12ca02fd317116500761228021003a485492e80fb0202109c1b2864f104e4c5c0bb83df00be1a04459818c848b03ec080842703e7193c4138893262e05dc1ef8a6700bd0406010925d074a002a07dc5f30a7e080c8fe81b70066109c0f983ff07f61bcc3688445089e3de2019c02124ba18e40198efa813316fc010836524ba026408081d70336091429f80fb036e087c2928aa2848b00841b285bf013204042ef899903ae33cc44981b7075226d498b821284130e9401041b791261bd2094ce8b0d69040692e822b045a00b406c80dd03ae155c2b7850081f71b0c02580fa813300841b2925d1552087c2df83490c9e177c2138afd00ea3ad450385f5048a09242894021a4ba390c71181290412000c01082e31551008600185df041204a401086850c72388c92e82c90362075c98b81b7042602640808aa3254e0f8a04cc22b01820262164c69d0006082409480211c86497456a8ab7028e0fb428a90bd23de419204cc22b1c3208b475e801b0192483404c420985921a1431e8e4304120b6426788bc85b30b640ff85df05920bb401086850c7218f40eb84cf262e04ec1098357205d082616c81ff0bbe0b2417680210d0a18e431e8e430412075c26793170276084c81b420984120d5c2d0420986ae4154968820885b3177c0c381291c86497416c8b7307da14541ab91b885b30b6409442eb843e0d2c01342c98bbe0bac0c38e4324ba014409486850c724c5c176821305922dcc53983510af90b2617683ed0592084c953851522750bae3428639262e4974094858d05d60bb42d192a7078616a401087990e320d5c17c42eb869a0b4c094858d0786008475242c9869a14548dc42ab98722cfc204840322dd04a62ef82ab1c4649740948b9d0d3a2e2a094c2ab0252008471182c903fe462c38a87951c9e341c09482c903fe00848c587150f2a393c711869d1a410b261558e231a2d0aae342863d0556075c09482ed0c72177c29f8736855706dc09482ed03ae04ec721925d18ee0aaa0dbc1d9063504a60018e23159e388c16482eb24ba2ac40948af10d0a18f44988e4324ba224c0db42eb9c46000c1528b288593388c72182c88253388c72181290593000c57f4129800604a215fc3cb215e130a094d25d1c462ca415f89971562378c2ac8b0a804304a4342863f023e0c1471182c90c66388c01086850c7e047c1828129057e2ca2010c2c902521a1431f811f060a388c31981d7024a0082164c11f059104a60948e2324ba0b8e153810085b3388c92e821f0696009c153c9cd1d7a0eaa094c6850c7e047c18286571c46390c92e85df054e2aa45588aa3155e0fb41648129154d0b26342863d09a10a9e08f86850c7a134434286390a7e177c92e812516ce2d047118b691c862d845a9840d0136075c15389a2825314241e48128857f075c15242a78d0a18fc08f830524ba0432152c69d03350a8e92e85dd05962244122831513690a7670c82cb1abe3c447cd84e51f110a6607e85e0852b) (q (ReplayFast.packedGroup 6 0x421c7e086112115012e953815d0116051c05184db203900b6016804b062a01446f6404ba4ba007426c8c77014a00841b2804b24ba007426c8c77015e040432780650d722ee2032d2a720ee314c501402d80ca00b400e84d9017a093a032c01d09b2008492e802d24660d9402581b10a2202bc32786f500ca0e941d483b7139e10942fb821301460114146921308be0aa4350921b01b611fc23d826708463c82032c01d00420d9402581b10a220194025802106ca06c400e84d924ba00b491980af00420d9402580c70d3a2852063c021015e0d94109801d0a2202bc010925d07524a344da92131cd100b6327802d0d42031c18a92d1090a06aa063c021015e0d9400e804b036214440328213018b007401083650362144426c83a915f60ae2016c01d00420d9402581b10a2202bc92e802d01821ecc96883a9074500b6025802d003a00841b281b10a22136492e83a914a64ce490a8afb12521202016c01d00420d9402581b10a2202bc26c925d005a031c26b83a907ae2bec17782131f3608fc8a2402d82a605540168cc101b22bec11380c4818f00841b2813b003a06c428884d924ba2bec0b78166815f00740108365009602bc0d8851109b220d457d85691d8902be2fd801d09b249744e78c77018d012e00e84d924ba012c63b80af106a031e063933700a9031e00e84d9004216243a38573074a11ec00f40af82ee0564025810124ba008400e84d918ee0d941a4818d01ba032c24a831b075208f49098227003603040578e69031e07fc9539077018d063e45a83f7024225e20c6c04b0936012c00e84d924d61622045c1ff11ca4a9c6f1808a82ef075c025415981fa012a080c01d09b200841b2925d042633040a99339014b157c02ac6f50d5e137c369404b82b2012c0528055003a1364010836524ba22f40bb81010bba063481b863305ce0fb489d418d83f625d4826823f04623bdc80990428203007426c8055117a0dac080417780420d9451841679dee3c440a3809882c30b9c6008ef682b317ec02580a500aa007426c802106ca497441a8569001a05640b086a70d7207fc3fe41618bf60c548128d0082b3136425d8e8b02a6053c18a8051195d053e37e86f509ba1aba025c0a500aa00841b2864f0d42053c02580ad075206ac745838e809700841b28055029e0d2400e80a50c9e1a840ac812501c21444025415d83f607fc3a64159842613640ac88bd206d029602a802106ca04ec0a7864f014a05749688349003a047c35081590d7214fa0aec3a9071d05660fd81ff104228d444e8a6482834b440a0414f803a136445e8064814b04ec6f9803d1d150156010836500aa0294060814f0e5e01646ad414f80420d9402a80a50182007426c925d23de03ec952810c828307ec95390770f6d043600e802124ba0ea45298227047904162ee822a814b0154268802109ae0f5c1b28643106a084c00e84d924ba43cc07d8349014a03c4953903720fe056479840a5a0ee084c26c80c7156604bc0a382a92101015632786a100aa134426b8c7508a247f202ad25d0042007426c811d00aa03ec1b28349023e029433582d3020a145406381470a221abc61a8835097e084c3db410581f6040637a853e814b015401080fb003a0d9492e80f1014a084c953800081e314542888b468193462c38a870f0f2a1c6c06480f11c9e144468340f18a2233fa064c2d307b10006010925d03320e941d481a9034644ac4da911b1fe2434c90980012219029643292d10de9012e025853e8147084c8119037028e4a9a025c6890dea012c02880a3241901960db855e80bf04941e285211cd901562af864325b900762ee801c808b0ea40b0403f80ca4982011c0230e1a08ac116825309c6006c78940338e1a07bc408401d803a00841b2925d007e00cc08f804500be4ce402a80a51b9a18cc1738099043e0aaa052c5b900ba143c109405580be047c010836500aa02942dc84bb1cc90296010836500be013c99c8045023e49746e686330132087c36189ce813304344d181251315017e06482cb023e200405280450042026418a89b501920d9492e863305ce017c290810d1345017e18a925d043e1b0c07885570032017c13e89ce814b026418a80450149032604c8315008a047c92e817702c2447400c8556813300841d48891008a047c04c889302c1029608f8160813349742ab925d00420264052802d003200bc1d288d6814b155c016826081330114010836524ba02642ab811f003248544da80a512ea059c7a440a5896a134204cc66f00420d944808975151605743784045823e00841b2925d0e1a08ac70c822d1d7a006c01680c901b2485402f814f04a620040c98974806700fc337801d00420d941a4925d008a087438681ef0456273470c822d1d7a006c01680c106fa032406c9215029e13fc28088010946153402f825302820edc06d8099014a4da44c2898312ee1c3c2c8803281b727fc50083871429029604c82d51aa6290c7378a608133285c51487931459017e05784e30161011601f801d24ba00841b2866f008a224c35380a524ba00841b2866f008a224c3538023139e013e2db8282808b0a1409d403f884e017c00e802106ca497403a803f009e087c449811f084e008492e83a501321c340f7822b1c3208b475e837d005a00c40ee80d901ba063c0a99039076e) (ReplayFast.packedGroup 6 0x342a04bc091032a394413282011d3a1a7c16a80d700e50246001869b0876002433d8e5104021d943e5851900e101ee001807a81170a448ab8ccc80f71a7c34d81990102343c40287990e32163c33d800904ca168c0d882131c8e15543d78073024e31f47de4071801219f480c86211cb10196329853d207e39d2031c39b175501762f993588043224c1ab802103ae06c41a8811a8043041c0048351021e0d24010805d06ae01d403880630a5a026452985dd045a019477382cb046e3baa031c07506a20d5c0878349001231dc55480630bba0b2c1538ab104760fb408140718a5e14c42c18c77155202640c48ef280cb01d402e800906a2043c1a4802100c614b404c8ee7046628c4772406380ea0d441ab810f00122aa42ee85df15624a9c10983ed1e550176087834900420024060813b099a14c402e8a53020e0844113807110f1017600489af0276403c060810f0a62294c9168227262e4c4c81c4055a6f20a3a026c43b12f901262fa82cb052500be024804d095a138400184ad0ca600bc050867713960132017c04d014219dc00484ad0c824ce4364802f03ee019496c84d4805f002402684ad01424ce4364802f25b20ca496b84d4805f002402684ad00ba028402a802f26721b2401886410d121a1c33b85d70c2a4aec6b5828b1092135452283b501463b5a02ac4ad09c21904004865300c601949da80550a56165c86340658c8219dc00480cb25961b240fb8329065a3f1a031c6410cee0024256854909aa015406587d90d924b640fb40558cee002481c93b5039a41a476b93390145014e1d286c8809b004c0508009095a013426a868905960a3c18a8a45011501362fa804d05960a22026d03b0092017445485cb095a194c5688013009a331c0298277058a0e5433b920e80a7017400988490cee0a3c053809f0ba6485c1a3404d8cee052c05f8091068d012605080650bc100de33b8653068622a2009c5f50026006c029804d1a79004e69e803700aa02942a4830d09b21a1c35c86d10d5e0124031807b00620eb416281a71bae18c448b81090d9e004c0ef81e10d864d34362407b895a02bc0599221003e073404b872d00f502ce33b8ed6815f002436486770a06190433b9221003e0ca46d985d6814b19dc25684cd09fd028e3649293003d00de1658037051d028612b86411ffa028c90a80a0814700342fc8d450e0643941059339214a02ca050c00901173bec364406580ba12b4329852d153601941eb808b0c821d0c3818596811701942fc8a9b0a5a017445485b320761b2a032c8010a5a12b47488a9b0cee019400c93170e86022c1e880ad1e0642ca045c6770395006600c813680cb14b44a6405d8c8a24ca02ac31501f2483200cc14b005e19dc00c888f2325006600c9215096a052c172802f0cee0024328805512b204fc364816b022d01560a5867700aa35248c94055829619dc8c9836101fa4f8a025d35700e5010e3fe81fd12e900b66cb8d990d19008e4298a1280171a4438f8cde8003177444985df000200b41ef8001001600b400e84d900420d9492e8023008622f412a820d045a012c7458213265237cc1658209180201fc49680d504463c447a2829d06322d42025d25d003a1364016800b0046010c12a822d0c3a08f2021c20d02a9008e00e84d924ba31dc00e84d90042002c00088bd0dea0d9492e864f00463864745821320de37cc190822102c230040cc83451dc23e240218f7e8047008400e84d90016000445e802d06ca0a8c11084d9117a061c0979133073e1a7414d40018016007426c802106ca0d2492e8023023a012c02a84cf09ae190c08f81310bbe48542b480c50bba24cc0a08001019203c202ac02324ba007426c811d00a201742da80551a79017692e805d005a27d4082405d80a2012c011925d003a136408e80551c7a08f2025c04b00ba16e4267405d8096190c2db8d3c809700841b282130096133c3218932809700841b284bb005a2a4a011c02300420d94016804b00ba16e4050404b8bbe00841b280230f7a135a011c02309ae4b4401083650182007426c925d23de002c086402380420ea4011403389b2275c2a980f68047008c2ee925d00160f6a011c051003a497426c8c770479002e01180fb003a136492e8fbb0c9e002c2c4814f146d002e010802301f6007426c925d1f7600b41b283a50752002c4e780330bb6012c027823c809708b406e926a8067008c92e802d00420ea40e080fb003a13647dd83650c9e00cc1098573047a03742ee822c80670e940058d368047075c00e84d924ba31dc2ee802106ca04ec00e925d004618cc0228893006501165678c15253e2d2a019c0750a2a3bda011c01d0042008c99b805506ca193c346804f00420d9409d8023266e0e941db83a900ca007492e8045242600cc129819301b625d445a80fd00950196010933706ca04ec016925d1f4a03d4058801b04560112011c02106ca04ec016801d24ba019418a808b04420b9c1d4813300461812045c31507c235bc11580f3056e08f2032c02106ca04ec016925d00ca0f84115802100a200b415b804480cb00841b2813b003a49740328893044201141d283a9242600cc12983b70326022c06d406580420d9409d801d24ba4ce470c822100ca08a41d48b410a1a0582045ca3f253e2862032c0990c66087c0a3908d2112)))) (q (q (ReplayFast.packedGroup 6 0x1764159803d01fa08bc0df83a106f248b403c4071807a0044024406f801a1a3202ec2cb0bf222040b4801f010e4ab2020c69b02a100de86a837e805b00dc004869b00e2020c045890f005e17d402e822f03ae07441cd81d901be159400190690082328c016405d8bea00bc48780fd00120d7c02e8025025212ec037849f093215dc03181d720721a342c3853280df0024012880f059617d40eb874b052501761af82cb0bea00bc132849b00ba075c09d8ca303b207441d2806f0d4e1a346958da71b36364c03080eb052e0b0c38480c900760a244f78dac8193106411c8d8c8117020c07e807100121a6c045852b00060c240a8821303ae17cc10186b90276328c202408b8d3601c404180c901fa035400a80030115035607e800906be0c240a882131c1e38345dc40c981fa0024064835f06120544109849b0be6075c03786b90d1a34f4293922e8193141400a80fd0f5e000c10c830e802b201c90c801503b2017444683aa811700241844083819219ec34f80090d36020c547807712fa19f432d90b0810701c434f80090d3600bc04d80830cfa000c06381b0810700bc28d40718d3e002434d808b05220024041869b0cfa197400180711609020e07e869b01063352063c125107900de1708deb22da240c1ca86870d36031c1488677019203f40628347061e15dc0898653095a2c3463e88b7006d032633d85291c29031e34f80090d3619ec33e86570cba196c0638ccd1a1603941af81b1019200bc04d88451079032634f867b151e01dc2ec897c818f0b846f5916d12060e5406280c7068d03160628e40818f45b40eb90a0818b0abc39f85cf0bea0b2c4078d6703763aba038c1ff00e1020e32e8162807f020c01f40478106011a01dc083007503060418e32817f020c979409f8006027c34d81ff15a9027e00180090d362b5405f8c1b0aee027c3e58070817f000c34d8ad5001202fc62587cb08ae01c416a8291176e00bc459866c817f1e4438882811c9e4d5c3b28ec11766292c09286871266305a05bc3cb03fe029408a402980122b4c014872681671b541e387f881531a7400940a580060082051c021113500e62988000803b14b40004013985e007401c8cfd01460f9c3e58791002633c40018b1103fe0292009c013007233f400e80a307ce1f2c3888003162200f442b89e88027028c01c8cfd003a2e1c2ec8003162202cc0e385f7016e27a42e28c9b035e07c40c0825f0b3202a400980bd81fa14ea05bc03902d102ce0018b11007233f400e80a307ce1f2c38881f926ae22145f040a3807233f40048353170d00e62ee80750bbe33c467b8039170e0d4405180031621028e10f81d503fe1ec201cc5df19e200e458881ff00722c442ef8cf101461c543ca80a59c9e33ea051c00926ae04f45f040398012028c54385df19e200e41b081e9050e0b7c64d40a38bbe33c467b8e530f321c640518b870012000c09e8b111c8e2f82051c35123a102860e3905b1e4606ba04fc1252129007628285290a2a007467e409999f227e45fb913519b5025e0ff82ac8123065c128408982fa02da042cae51336025450940838006020c34d886d0d3e251c07e808903fe02144b5408981061a6c4aa4087a2b23e942ec9058810b393c6c18d7e8107025c0438001000614c404280830112213401081d70ffe048405088a7027a2b7c43e40898002000c2978505011202440eb87ea81230004282852f000602240108125014202443b887192472075c3fa813d0fe102460008505024a36dc29789731219022604486eb0e261b740488127098218ac01082f2812320e44284089810a020c0484087812e027c04c89651afe1eb43d587291da220dc043808911861f8c4824099812e027c4b28d7f0f5a1c1c3ab85f5106d021e04c80850106021c1b48f5306ea0ddc433838505ae22641af8d2d231e397c1d5827f04ea3f52044c08501121e0c6bb892a813f03f44a8409983ae025e04c80970006027c05180a501de022404280b323ce36e448d80010a5a2422059c0010c9e021404480830efe1e043c287770eb61bbc394819d1ea602cc1f480bf017a14b43ff88a711961a844718489087d02fe04484ab0a9e06d414f8877027a2282059c0bf0002232c059852d084d02fe000864f0112020c05980bd0a5a1ffc45386a111c6122421e83c70bb623fa05ec8f70fc622aa059c001011213640da853501661f8c43840b39a7a02be449826e814b0004042884d0a5a214442384ab0a9e4acc3bf8777053e17741f440a3810a02240438d770f021ea405184251afe21b442e85ef11dd028e0448085049a35da04fc0010c9e2154010809f121a14b447c80ef024a028445688b0814336fc7a9409f804221540428087013e23e446880a111623d4c6c387230e4a07e4389875b0f524da408f80a3063a249c6bf89208147022404188e7091210f407783c31d8d028642a8021013e23e434380ef1a79027e78b8b990ee222c438c813d2472220a04cc941123a027c48984ab010a0224001854b03361e143948f53013201ca04fc0010a0a000c296809f033502664a380010a0a04f4001888903360264489852d013f03840928db681330004282808505d1025e34e89708123048c0cf4039805e00e203dd18d07ea0d7c481839509ce19dc0f2407780f619ec88981a5012e1a6c048869f00ee) (q (ReplayFast.packedGroup 6 0x10242018e8e807f001401d802b0ca2193c32980651d8614f401f8eaa80cb001401d802b0ca2194c2048e9b07be126c12d406189de00aa01fc3fd09360f7c74d403b8c5e18d401f80611ab213f401d40618c9e194c29c8317007f00ac3278653007e35642c3853c807f005469f864f0ca61a2c32a85271a56042c89e8df31a4e0a3c69a826d0576001201dc64f0ca62362015c03b007e00ac6a1403f807601940358d2f1a9e019c6aa8d5d08ca02c426c864f0caa00fc6a581ad25de0d9c195832d017e351a01fc09f007635640358d2f1aaa357423280b10ca2193c329853d07be0b742ba8431252612440bc8d470ebe34e40dc803e8077019400a86510c5e193c329863500c23e3c18b802b018a0014200840701220f7c16e843109f201b47558e550a7a4a4c23285751d0200ec24840bf802a06e406080bf052e386a062cea3000a00ac73880151cb6194432983fd1d260b740bc82391c5900ee3af82970075019604f864f0ca60194002864f0ca614e498440919d1e3a4c2008d4a80d7050c18b809f002a1a2c30f85fd0ca2193c32a806b03f2084c74580c50122031c327865119a6195458180150c6e1a2c66d82a1101a134c5e9824b070607141458191015a2a0a063c64f0caa0244328931101921a6c3298655192a2c1406386268193194c32a869b160a319421d802d192a17144ef87cb0ed21df40738012818b0054345861f00d610640628d5d1cc208e471a40c589ca005472a8d4f0472389a035c0150d16187c01485cf00d502c600a8f8f01da34fa04fc5050b12022e3278653207d01ae045806b1a6a08e46f7406b847e01aa045c0151a7e37d411a8e1a810f0a3c04140658a72356200ac2cb06d6194432a8213002a193c03240158c3a0052032c0831a6900560328005002a193c3298ea3080614e475d4065800a005432786530802102c29c8ea6808b1944327800f0876034a00ac015005719540104015810e18dc00a862f074e483a00ac0870c6e022c04386510caa0cb400a906f1bf10056043832d0052173c328864f0caa07e41658065005601c4022801481170ea41d38dd0810f193c32a83670ca2195416582130c9e37e4041c041005501b673884011cd5011600486510caa0cb419a84f11bf239ec7338e770d2e0542014c6510c9e1782002c00300da075c043804505aa01b40148001004214bc2138531011615d400282e726d21c3c38b871b0ede020c06283630162027c41c89ba818b01b4014852f084e14c45a08839133d020e33183870fb501160368029000214c429784270106001409e85dd0089020e0368029000214c406282e7004214bc2138087000a2ec44d68ba710721dc40418486818b075c0364083805207fc041408b800a02c46234087800a02c456740838bb6061a036c0290bba00140458c46800b00a42ef8003030e1634014800500da2b5404382a480db061c0ff81870052020c052910904e21e6438c935700da1a740628b5080db00a40368b46810700a400081870a5e14c421380210052442413887970f321dbc38c8f1726ae2d0409e8ba6800b061c04180290c9e0014109812f04060532002c0290002061c04182cb121e032400285fd0bfe187c1678ad50d06125c138822f00c62d42064c029030e020c2128271169a273c101826e800b061c01480a50596020c21491850e2a001456a8b5103fe031609e8224800b0b2c0418029230e1b6421480a500021a74002819b168e0a84036c13d00e5001628280830052273c298806d000a0b9c0b940b59a7a224c35c40b18bba00a204fc0291866090460a4087805200042978531010e109a045c69d1865020e01485dd005200040418689262e177c00182130d060a9c30d88930139020e04180290d124c5a043c029000214140018ac30eea2b12041c029027a0d8c33880090002141400186890c9e17742ef853f0c1e186c30c8213030e0eac0978893252244a47059123013a060c0748fdb066227d488f8421103e4482014c087030e00a421d80870052061c04f8de480531e24014808322da05d40018ad3001230b44de90a10242022c61b850b0aa23132045c0290106240c1258c4922da0e540018ad305c2237407e80c5030e4b9c0ff812b09a5020e0418087030e07fc5a782d3011617d4626866500521a1c6168d3d1832129c624858f24a5022e0438187149a2d3c6268665185a000c56982d3040231242c7808b18160bec2578427016230642758e148163163c2538c6e8117021c0c38a4d1892163c0018ad304022d3c1698c4d0cca00a46168c7d116630644de84a7024e248a014c029149a022c0068726811700a4526800d030e2ed40018ad305aa00242248c4880532ed40018ad30052021c0c38c4d041e3122043c0fd1c29020e0018ad280fb06cc0d840799ffe06142fb81af03e20f5c121407180fa0c22037cb330097012c0d8405da63a4ca43bc903a806700cc4eb833d13bd006e10f8ab480230b34983400d8bf21944487805d003600440068063016900362fc82cb001a132430f401b8bf20b2c006861f110a00f432880cb00de3c1c95d801b01620152006c885007a0b2c07e85f900f20b1c006825500e2032c1318f0680e303f43eb400d8ca2003451b405d8006177c0388257001a0172038c071101e01e42fc82b080f300f42dc8b01112101c62ef821500e2) (ReplayFast.packedGroup 6 0xa4002407f800a01fc43d405580aa1a24165828f062a015434482cb05124d3405c4055a672015416586c90012004c34381d707562cac83380a7015a25140e6826880ab00341d2801f000a015494c8a45214901561d4801f0d121a1c02a828b21a235ac0d5406785da0082018c97d03ae019c0188bed1a3a27c40488cab024e004c0bd84a7014a022c34a8d528123004c03382ed004200c45f689f102424da438b86ed0e1e495c4be8d1d02f6397453b86952496334a033c003164100c60338031164201c44f88121152a1a1c0368c7f012a024404b8b950342215a04bc0e522da0b841ca867721aa1dea048c031164224f40338d190d0e3474036856109f61dfc3c087130f52474c01a809113e20c9c42b8b948063019c45987e108f20b6c0188dd508b602260f3825c80630b6c1c88a9513e231fc04a808908f20b6c343813517a234f496884fb060200c439f842d0c363e147fc409183ae340a045c1271cb9021e10082f880ef16bc026400f801e04e203ac00f06e101c6007887480df003c69b406d801e2ee2035c00f23e1019e007898080bf003c51b4057801e1a32026c00f0c9900ee59782d517f500ce1ae80030b3a005a014c67b0d3e2c7410b8f1a802f0014294800300521a6c00b85f300e1005e007843b172e197c019835d002e22b45f781d70fa627ca014c43b0cf600a44be40338cf60132014c1d7002e10ec002869b1a360b2c2fa801300661ebc6408f0b03f2105c0148d3d003e1b8494292ca8067003c2fa801313e600cc5dc8bef02f6080c9314029972e27cc6568c81069e147c3014017800610ec8e040138052005c0018013054a017c00b8057000a02a45be803b03d6338200bc1d7002d015e01480010a0a000c02f80570a5e14c40358b5515b6313c62d82d3024a00840a38d290db201940b8405780ce01ac02b8c4e80d7000c0108029000214fc44981c280af00a42ef8c6900062b6c000850500ad019e03380170052177c001853f0be6190c0358db1015a143a035c003042600a444980010a5a273c05a80130ad204645998fd10df9019e0548c6680bf00a42ef8067005202bc1b18003000a14fc02f8b0915b60f1c41987970e921dbc0358aeb24762be444a8205033501ae002800300be2c240338029015e14fc56d88330f321c641b1813d001220543a1893300de103457c405f805204f402f8bd9002601ac5e3881504f101ae01480010a0a000c02bc0570009017e01480af0a7e002400282d500d631a4036805f193101b600780290026019c2df80af06c6002440a8743249233842b48fd1082a4712035c0670012025a033c029015e14fc014803b027a000c00480050bba33ac5858bdb18d607fc3e4406580ea001201fc3d507ba233a014c029007d01861e38004807f005c0eb8fee8057003c62f4017802e00a40154033801e181a00bc003002e04ec033803f06c600240028061112601d4776401780ce019401f83630002002410d85df006615a40028003024201ac069807503fe005c96887bd1e4901ae0029057099a4b448da8f7107fa46ea019c569000a00cc4f1807503fe3dc499c912680cf019400180a90361019601f8005000214c41b18009000604ec03a8325002d018609081251391005e7768051266e005a015c02b001a33bc0018b0f03fe00fc004806117be279c09093690e2a1e547278cf880c300ac4f38003161e00fc8b681750012003467781ff099500ae4f38003161e00fc0048a8500c200d4015890319f2092c009844703f61e9c389900280572f7c032802b19dd01960308035150a000c587803f001208041564061950a000c587803f00120c9c0098bdf1fde03f4677820f19f101161e48004807f00a40308045007e2e1467792e519f10186014803f00550116001803f00522c3a01fc0030002141400280450a6214bc01f899315562bac57c85951072051c01087710dbe41e201fc001008a14bc29880050a0a000c01f8b6f13aa323416980210bbe3eb41e48cbc807f00fc00080050a0a000c94f85df16fe015e0ff80a2807f00040228531000a141400189c916c6165401f4045800a00042828003008a14b4054819b13c22df404d82d300423eb41e485df19c1011602b80450025015e002800315f22dbc65d89d510ae048401087170d6633b2022c69d000a00042828003033627845be8121007f008442b81470e2e1acc83c403b8052177c015c0fd1fdd00a634d8012801f224c0074015813604940d8400f80560054002800f08061024205803b09363a8a007c029001e1614015c08b002900a600a80051aaa0ffc6a740158056356400786530c9e353c00280151a960fe401f8d54802b00a43288653005619540228a89002a1944327868b0caa021c69a40458ca2194c1ef80151a7e1a2c32a844f00ae187c1f285cf097634e41188d348057001400786510c9e194c01583df00ca00ec20383fd02923a8c2c0816c80770014328865307be0194007864f007e0242015c02b00763a9a01fc5810a7900ee329864f0a7a160c007402b800a003c200802b0b06194c0028401058200ae007862f0c6a3aec24d8569240613fa007c6510c5e193c3298635005600ec002803f00c213e403283c307be11142278431093605147538eb31afa11bc1d9804501a6003c03b802d01c61f2c35b87910e6621cc20f40658952))) (q (ReplayFast.packedGroup 6 0x17c42ec80fd005e007400b92d1042a000c0af922d0fae402c04e401b803a176401a85f1002e3dec1eb88bb042a0034101822b0042019400d8f24805f00740b4401984f2024200bc0170bbe005c017804507ae0f54028801902d21fcc020803f085a3de2020c08d011e030c06885d9014602b4067916d094200d40248065008100fe00b8677095a00fc03b4019808a000c42481d70031011600b84ad005e000c02280470ba2330480f4047807a005a022c017008a12b4270404587ba1742020c0251f323d542ff80ae807746c47b680ab236d005e001801d002e075c01d802f023e47840088009163a00ce02a8024802f00bc00b80110076188c00c8549163a4784100804700c201a49688032802f00ec0388629163a00bc25680170b1600ec08f800923c2004410080870e2a1e542d5806118fa01a201dc009095a212440084d500220f0c022803b008e005c2c58b1d040216ac3cc8719010e01f434e8040808f011c58e80110012080434e8741012100ee0228801095a13541e18011109200240388047163a1a74100803b08820092023c011001206c453e8072808b2004424802f23c1010e38787e4807301844d34037808a07b2011c003006e075c01181f50042000403780fd0086084c03687fd03ea0f7c2e180450166018409089c0806f075c0118893000607d4000868300d5008e0eb8039004604b400f804d01fa004400180470106084c030911f00a200a60328f24804700e414c80fd000600e400f821301060044026804700c2008c01b85ad0f2e1e643ae8707007203f40088061003e01343028025005202548e382730bca3fd2026c0030be600e400f80fd0406020c10986b900ad011e9398121013500de1a480030072007c07e860b0c1207641d281d112de037c5c0805c8053000c01c8e090072007c99e80a701fa0044012812d023e21241008047009a31f404d806108820b4416980290cea212c1ca80368083018c090804081170304050408992b602242a7808a802f19dc00b40b1a4e603f40308010800b0fe400240ab87fa0012054c401000901ee203800480b70fb4002404b8012012a00cc05b003101e605282a0801f003c4e6406b814a1b22007c2b5001d017603c802500220a84054402785aa0b4c03d401b814a017400d802680bb07ec175805c80bf00841b3853b0fde449202ac2012456021a024c4890009007e165800300420124035801f255a02ac1d290c6803f0154024806b03ae17d402980030596007c7c9917b03ea04ec18a86a6809301540eb8053001a17d405883df0092015c05d86d080ab014c2fa853d207e092437a805680a7017c02a800900060b2c2fa8933018a014c40e405580aa24ca062c01f1e163e4c411903880ab000c010845905964ab4029c31500a500c62fa805500ad004600880308077004401d40c180222ef200dc011003501f6008807c810b004404240238022008a05fc0110719002e008800a817300440884035802200d2058c011031502be0088da2815b004447940a9802221a2053c0111015028e008894281430044665409f80222c0a04dc011138502660088abe812f0044550409180222fea045c01119bd02260088d108103004451c407b80222cea03cc0111189018e0088b2e80bb0044512404d802226c2020c01113f900b60088a78805700445094029802226a2012c5790022000c212802517ee004c0eb89f9004204848854025805a00440018425004a1a1c0358c87005200ac006803080531a1c4998025802600440018425153a0094018820100522fdc02093570e2e1bb43879257005a15e44fc8d2502f64c8434a80990a8e29dc10340418022000c0ad40338d7201b2016c1d70af100a60018028804b004401280fd1a1900a600880251a1a03f400888b313f200c42128a9d0d0e01b4643809500520012015c011196a059405b4029802207ac1e38b9f243a47b2012c0110d3a349200bc68705c20132008c0110bb20d740198011005200ac00180a103f2005c01687cb0e2200944428010805701040018017006600b43e5871100220d7401581c703f20092015c02b005201e40084041802200340198029002201ec170890322da0e5406690d521420d1c31d81af19820222015c00d002100a60018011002e0d7401e8028804b1a7c025401781fa004600880251bce00ac34d8017005a1f2c388800306ba00440a89003164500ae34d8011004a27cc0208cad00220014001802b16450106008869b004a000c591801113e604841ae8017005e00b466a87cb1aca1c445f782f90d0e07e403587ae80570d740ab402583ae19ec4be8011834a10ec0088025005600b43e5879103f201842d6402b80560104810802b0082017402fc05512650176008800300ba1a6c5e1405d8026020401687cb0efa00ac020802f002201745738ad90f7e263a02ec01101021ebc24e802c805710ec0028011004a07e401687cb002244dc1e487911c9e315489b40118056004421d802d0f961c4402e81ff26ad017600881ff087600b43e587911c9e1a6c5fc4011800610ec01687cb0f4a1e443e880410bf6109414081f900ba0b2c58f8011230a092c2fe8d810c3e104c24b805f00c6007a02ec0410b460172020c69b00822a7c001843b0082002401687cb0eca1092020c43b005a1f2c3c885a31c9e07e48c680408053) (q (ReplayFast.packedGroup 5 0x177c0018213000e00042c380ff0016076c52988930bba18740de81bf00d602740bf822c801f0194776400b800e000c00580070bbe000c010800f11261b24014806f0425003e00385df000600c40a8802100120f7c0eb889300fe2ccc00785510025003e0328f70800b414400290528017002c29f400d9dda02a48284009800e0004341800d1a7a186400380011126000c01086830012005a006c003001500260038001000600244e786830017008444986c88013001c3448001098e000c34185dd0c36224c02783ab001e0272003c013003e006c25580190012025c33180030056001c04080fd0022008c00180250b1e020c42c8042800f03f400880030056001c0118c7d233e009404180a50071002600380190046000c07e801103ae002463e80250b1e020c052801d016202142219272801300640eb800301fa004400d84ab00460094041800900c60264704855902f61d64925400981fa00442c78007001a0074004800b004e248a00ec0fd00aa004200dc019000e003400f802d000e0034001809f01fa004401180670065006600e8003000e006c2ec8c7d004a004458e80790031006e0018035000e014c0178071006e084c04180250022006c00e8e4f0f321c1c38c804b007a09cc049803b11261ae403a403d8d3a02ba01dc007001a14ec3f78567016900be03480350022000c0038053010600dc00d80610b5a1e6458e803f005e1c648f68049243a012a01bc035000e014c00180830426003402f40358bb2007600f85e10006007401a8cc100b200f409b40358bc203f4003800d006a14ec6ad40358bc2001c0b4800d003a03f401a92e30116016c00191e1163a07ec01f8fea803b004c00e85e1000e00dc01d9041039100ee01b8007001a178407e8569011201443f780651f3500de003800d017a178200ec0070bc203f42dc8b06800f00dc7de8041024a000c01b8b1d006e001c7de803b00d202dc00e403b806e007c003800323c207ec2f9803d042600ec02b4007800604ec0034041800600dc58e4007800600dc9a28037000e17cc29e820300ca40fc77b4007803e00dc3028041007e001a020c03700064d1201fd1e122260254034403b9b164b4435c403783ae000c07e801f0106084c01d8605017202fc01b80848077008c2f9813b1b16015a01bc0fd0022008c01b401d807a004200bc03b002e3d9c05491ac802f001403d8f68801b007400f800d096e007400b8215003a007c00680030042020c4498028805f4784034802f222601841cc402f963a080400dc01f23c1003600b801d0be200340968051042a3ee2006d00d003600740b48059001a000c951401b8036) (ReplayFast.packedGroup 2 0x1c0008683000e000c0108009001604ec000800d0a6a008c002800e801b001c001800900160004297800d10620052006c0070002000c010800b001204ec282800d0022074a006c00b0006002409d8021001a00160289337000a413a008c011112601ac0374011800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42201 : (runProg 6 (evenMask 217) (s42201,get4 s42201 0) p42201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h94 h96 h99 h100 h109 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42201 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4084,Z6983,(R u1 Z5 1)⟩,⟨Z882,Z5194,Z882,Z882⟩,⟨Z1825,(R (R Z5655 u100 100) u109 109),Z1825,Z1825⟩,⟨Z2839,Z6370,Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4336,Z7212,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1115,(R Z5287 u109 109),Z1115,Z1115⟩,⟨(R Z2024 u99 99),(R Z5742 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u116 Z3106 116),(R Z6574 u99 99),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4570,Z7500,(R u71 Z370 71)⟩,⟨Z1328,(R Z5386 u117 117),Z1328,Z1328⟩,⟨(R Z2240 u99 99),(R Z5839 u117 117),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3525,Z6751,Z3525,Z3525⟩⟩,⟨⟨Z620,Z4931,Z7627,Z620⟩,⟨(R Z1497 u94 94),(R Z5483 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2485,Z6092,Z2485,Z2485⟩,⟨Z3738,Z6860,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4216,Z7048,(R u65 Z25 65)⟩,⟨Z943,Z5216,Z943,Z943⟩,⟨Z1895,(R Z5674 u100 100),Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z6412,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,(R Z4375 u100 100),Z7249,Z287⟩,⟨(R u7 Z1146 7),(R Z5312 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2078 u100 100),(R Z5770 u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3317,(R Z6632 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z452 12),(R Z4627 u109 109),Z7525,(R u12 Z452 12)⟩,⟨Z1364,Z5406,Z1364,Z1364⟩,⟨(R u12 Z2257 12),(R (R Z5865 u117 117) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3589,Z6794,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4955,(R Z7714 u99 99),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1605 u127 127),(R (R Z5505 u117 117) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2556 u117 117),(R Z6142 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3789,Z6885,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4256,Z7102,(R u1 Z41 1)⟩,⟨(R u20 Z984 20),(R Z5249 u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5697 u100 100) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6464,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4414,Z7278,(R u7 Z317 7)⟩,⟨(R u20 Z1194 20),(R Z5339 u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5794 u109 109),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3380,Z6688,Z3380,Z3380⟩⟩,⟨⟨(R Z492 u76 76),Z4667,Z7557,(R Z492 u76 76)⟩,⟨Z1390,(R Z5444 u100 100),Z1390,Z1390⟩,⟨Z2310,Z5988,Z2310,Z2310⟩,⟨Z3647,Z6812,Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5002,Z7760,(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1704 65),Z5540,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6200,Z2632,Z2632⟩,⟨Z3839,Z6904,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4298 u117 117),Z7149,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5269 u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1981 7),Z5720,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),Z6522,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z334,(R (R Z4511 u100 100) u127 127),Z7334,Z334⟩,⟨(R u121 Z1274 121),Z5368,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2200,(R Z5817 u109 109),Z2200,Z2200⟩,⟨Z3443,Z6727,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z555 12),(R Z4707 u127 127),Z7591,(R u12 Z555 12)⟩,⟨Z1424,Z5464,Z1424,Z1424⟩,⟨Z2425,Z6028,Z2425,Z2425⟩,⟨Z3690,Z6834,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),(R Z5029 u109 109),(R Z7831 u99 99),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),(R (R Z5565 u109 109) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6264,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3915,Z6947,Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4108 u117 117),Z6995,(R u1 Z13 1)⟩,⟨Z907,(R Z5200 u109 109),Z907,Z907⟩,⟨Z1833,(R (R Z5659 u100 100) u117 117),Z1833,Z1833⟩,⟨(R u120 Z2857 120),Z6382,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4343,(R Z7220 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),Z5292,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2041,(R (R Z5749 u117 117) u127 127),Z2041,Z2041⟩,⟨(R u126 Z3197 126),Z6588,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4587 u127 127),Z7504,(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),(R Z5391 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2244,Z5845,Z2244,Z2244⟩,⟨Z3545,Z6755,Z3545,Z3545⟩⟩,⟨⟨Z626,(R Z4936 u127 127),Z7643,Z626⟩,⟨Z1568,Z5488,Z1568,Z1568⟩,⟨(R (R Z2501 u110 110) u128 128),Z6114,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3756,(R Z6865 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4230,Z7082,(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5223 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u117 117),(R (R Z5679 u100 100) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6424 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z291,Z4384,Z7254,Z291⟩,⟨(R u71 Z1161 71),Z5318,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),(R Z5775 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3322,(R Z6640 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z472,(R (R Z4636 u109 109) u117 117),Z7530,Z472⟩,⟨Z1372,(R Z5411 u127 127),Z1372,Z1372⟩,⟨(R u12 Z2262 12),Z5956,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3596,Z6798,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z689 80),Z4964,Z7727,(R u80 Z689 80)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5523 u100 100),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6152,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3806,Z6890,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4268 u100 100),Z7118,(R u1 Z45 1)⟩,⟨(R (R u20 Z996 20) u52 52),(R Z5253 u100 100),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1956,(R (R Z5703 u100 100) u117 117),Z1956,Z1956⟩,⟨(R u121 Z2962 121),Z6480,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4474 u100 100),Z7287,(R u71 Z321 71)⟩,⟨(R u96 Z1222 96),(R (R Z5355 u100 100) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2166,(R Z5798 u117 117),Z2166,Z2166⟩,⟨Z3386,Z6708,Z3386,Z3386⟩⟩,⟨⟨Z519,(R Z4672 u127 127),Z7567,Z519⟩,⟨Z1394,(R Z5448 u100 100),Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u61 61),Z5996,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3658,Z6817,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z748 71),(R Z5013 u109 109),(R Z7798 u99 99),(R u71 Z748 71)⟩,⟨Z1726,Z5544,Z1726,Z1726⟩,⟨(R u116 Z2640 116),(R Z6208 u99 99),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3858,Z6909,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4308,Z7159,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5273 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z5726 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z6536,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4528,Z7367,(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z5373,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R (R Z5822 u109 109) u127 127),Z2212,Z2212⟩,⟨Z3452,Z6736,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z562 12),(R (R Z4718 u117 117) u127 127),Z7596,(R u12 Z562 12)⟩,⟨Z1447,Z5468,Z1447,Z1447⟩,⟨(R (R Z2448 u109 109) u127 127),Z6040,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3708,(R Z6841 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5035 u109 109) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u100 100),Z5570,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6280,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4058,Z6951,Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4190,Z7037,(R u1 Z17 1)⟩,⟨(R Z911 u84 84),(R Z5204 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1844 u52 52),(R Z5665 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 Z2908 120),Z6390,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4354 u117 117),Z7226,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5298,Z1129,Z1129⟩,⟨(R Z2054 u56 56),Z5756,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u64 Z3219 64),(R Z6604 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4594,Z7512,(R u65 Z422 65)⟩,⟨Z1347,(R (R Z5396 u109 109) u127 127),Z1347,Z1347⟩,⟨(R u12 Z2249 12),(R Z5852 u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3564,Z6760,Z3564,Z3564⟩⟩,⟨⟨(R Z647 u109 109),Z4943,Z7691,(R Z647 u109 109)⟩,⟨(R Z1578 u32 32),(R Z5493 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2518 57),Z6124,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,Z6870,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4236,Z7087,(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R Z5227 u109 109),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1924,(R Z5687 u100 100),Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z6434,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z295,(R Z4391 u109 109),Z7264,Z295⟩,⟨(R u71 Z1169 71),Z5322,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5781,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z6656,Z3333,Z3333⟩⟩,⟨⟨Z484,(R (R Z4646 u109 109) u127 127),Z7541,Z484⟩,⟨Z1378,(R Z5419 u100 100),Z1378,Z1378⟩,⟨Z2280,Z5964,Z2280,Z2280⟩,⟨Z3613,Z6802,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),Z4977,Z7743,(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5527 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),Z6168,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3821,(R Z6894 u99 99),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4279,(R Z7130 u99 99),(R u65 Z65 65)⟩,⟨Z1044,Z5258,Z1044,Z1044⟩,⟨Z1969,Z5710,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6500,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4483 u100 100) u109 109),Z7314,(R u71 Z326 71)⟩,⟨Z1235,(R (R Z5359 u100 100) u117 117),Z1235,Z1235⟩,⟨(R Z2185 u110 110),(R Z5803 u117 117),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3425,Z6718,Z3425,Z3425⟩⟩,⟨⟨(R Z541 u76 76),Z4687,(R Z7581 u99 99),(R Z541 u76 76)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R (R Z5453 u100 100) u127 127),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2404,(R Z6004 u99 99),Z2404,Z2404⟩,⟨Z3666,(R Z6822 u99 99),Z3666,Z3666⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z5019,Z7809,(R u96 (R u80 Z794 80) 96)⟩,⟨Z1743,(R Z5555 u117 117),Z1743,Z1743⟩,⟨(R u116 Z2648 116),Z6224,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3862,Z6918,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4315,Z7176,(R u20 (R u12 Z158 12) 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5278,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z6550,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4546,Z7491,(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5377,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2222,(R (R Z5827 u109 109) u127 127),Z2222,Z2222⟩,⟨Z3501,Z6740,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z570 12),(R Z4731 u127 127),Z7607,(R u12 Z570 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5474,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2452 u127 127),Z6060,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3715,Z6845,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z853 65),Z5045,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,(R Z5577 u117 117),Z1787,Z1787⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6352,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z4063,Z6955,Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4196,Z7043,(R u65 Z21 65)⟩,⟨Z915,(R Z5210 u100 100),Z915,Z915⟩,⟨Z1885,(R Z5670 u100 100),Z1885,Z1885⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6404,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z269,Z4363,Z7234,Z269⟩,⟨(R u7 Z1139 7),Z5305,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2064 120),(R Z5762 u109 109),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3237 u61 61),Z6616,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4618 u127 127),Z7516,(R u65 Z430 65)⟩,⟨Z1358,Z5401,Z1358,Z1358⟩,⟨Z2253,(R Z5858 u117 117),Z2253,Z2253⟩,⟨Z3570,(R Z6772 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z652,(R Z4948 u117 117),(R Z7705 u99 99),Z652⟩,⟨(R u96 Z1582 96),(R Z5499 u117 117),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2541 121),Z6132,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3783,Z6877,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,Z7092,(R u1 Z37 1)⟩,⟨(R u20 Z976 20),Z5233,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1937,(R (R Z5692 u100 100) u127 127),Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z6448,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4402,Z7269,(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z5331,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z5788 u127 127),Z2136,Z2136⟩,⟨Z3373,Z6672,Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),Z4654,(R Z7547 u99 99),(R Z488 u76 76)⟩,⟨Z1386,(R Z5427 u117 117),Z1386,Z1386⟩,⟨(R (R Z2292 u76 76) u100 100),Z5978,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3635,Z6807,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z725 7),(R Z4996 u100 100),(R Z7750 u99 99),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5534 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),Z6188,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3830,Z6898,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4286,Z7141,(R u65 Z69 65)⟩,⟨Z1051,Z5263,Z1051,Z1051⟩,⟨(R Z1974 u110 110),(R Z5716 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3019 57),Z6512,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4495 u100 100),Z7326,(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),Z5364,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,(R Z5810 u127 127),Z2189,Z2189⟩,⟨Z3433,Z6723,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z548 12),Z4702,Z7587,(R u12 Z548 12)⟩,⟨(R u20 Z1409 20),Z5459,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2413,Z6014,Z2413,Z2413⟩,⟨Z3674,Z6829,Z3674,Z3674⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z5023,(R Z7822 u99 99),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1756,(R Z5560 u109 109),Z1756,Z1756⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6248,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3875,Z6922,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4326,Z7203,(R (R Z189 u76 76) u100 100)⟩,⟨Z1106,Z5283,Z1106,Z1106⟩,⟨(R u71 Z2013 71),(R Z5737 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3069 u127 127),Z6560,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4559 u109 109),Z7495,(R u71 Z366 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5382 u109 109),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2236 u99 99),(R (R Z5833 u109 109) u117 117),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3509,Z6745,Z3509,Z3509⟩⟩,⟨⟨Z606,(R Z4925 u100 100),(R Z7617 u99 99),Z606⟩,⟨Z1484,Z5479,Z1484,Z1484⟩,⟨(R u64 Z2460 64),Z6080,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3722,(R Z6856 u99 99),Z3722,Z3722⟩⟩,⟨⟨Z864,(R Z5052 u117 117),Z864,Z864⟩,⟨Z1819,(R (R Z5583 u117 117) u127 127),Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z6362,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4074 u100 100),Z6965,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4088,Z6986,(R u1 Z6 1)⟩,⟨Z895,(R Z5196 u100 100),Z895,Z895⟩,⟨Z1827,(R Z5656 u100 100),Z1827,Z1827⟩,⟨(R Z2848 u56 56),Z6372,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4339 u109 109),Z7216,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R Z5288 u109 109) u117 117),Z1118,Z1118⟩,⟨Z2030,Z5745,Z2030,Z2030⟩,⟨(R u116 Z3117 116),(R Z6576 u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z387,Z4571,Z7501,Z387⟩,⟨(R Z1336 u94 94),Z5388,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2241 u99 99),Z5841,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3527,Z6752,Z3527,Z3527⟩⟩,⟨⟨Z621,Z4932,Z7633,Z621⟩,⟨(R Z1498 u94 94),(R (R Z5484 u109 109) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u80 Z2487 80),Z6100,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3739,Z6862,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4220,Z7049,(R u65 Z26 65)⟩,⟨Z956,(R Z5218 u117 117),Z956,Z956⟩,⟨Z1897,(R Z5675 u100 100),Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z6416,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R Z4376 u100 100),(R Z7250 u99 99),Z288⟩,⟨(R u7 Z1148 7),(R Z5315 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨Z3318,(R Z6634 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z453 12),(R Z4630 u109 109),Z7526,(R u12 Z453 12)⟩,⟨Z1365,(R Z5407 u127 127),Z1365,Z1365⟩,⟨(R u12 Z2258 12),(R Z5868 u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3593,Z6795,Z3593,Z3593⟩⟩,⟨⟨(R u80 Z679 80),Z4956,(R Z7715 u99 99),(R u80 Z679 80)⟩,⟨(R u96 Z1637 96),(R Z5508 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2560,(R Z6144 u99 99),Z2560,Z2560⟩,⟨Z3801,Z6887,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4260,Z7103,(R u1 Z42 1)⟩,⟨(R u20 Z987 20),(R (R Z5250 u100 100) u109 109),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5698 u100 100) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z6468 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4415,Z7279,(R u71 Z318 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5352 u100 100),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5795 u109 109) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,Z6690,Z3382,Z3382⟩⟩,⟨⟨Z493,Z4668,Z7558,Z493⟩,⟨Z1391,(R Z5445 u100 100),Z1391,Z1391⟩,⟨Z2313,Z5990,Z2313,Z2313⟩,⟨Z3649,Z6813,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z742 71),Z5010,Z7763,(R u71 Z742 71)⟩,⟨Z1712,(R Z5541 u127 127),Z1712,Z1712⟩,⟨(R Z2634 u52 52),Z6202,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3840,Z6905,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4299 u117 117),(R Z7153 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),Z5270,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1984 7),Z5723,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),Z6524,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4515,Z7337,(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5369 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2206,(R Z5818 u109 109),Z2206,Z2206⟩,⟨Z3446,Z6731,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z556 12),(R Z4714 u117 117),Z7592,(R u12 Z556 12)⟩,⟨(R u96 Z1427 96),(R Z5465 u109 109),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2427,Z6030,Z2427,Z2427⟩,⟨Z3691,Z6835,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R Z5030 u109 109),Z7834,(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),Z5566,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2731,(R Z6268 u99 99),Z2731,Z2731⟩,⟨Z3939,Z6948,Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4113,Z6996,(R u1 Z14 1)⟩,⟨Z908,Z5201,Z908,Z908⟩,⟨Z1836,(R Z5661 u100 100),Z1836,Z1836⟩,⟨(R u120 Z2858 120),Z6384,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4344,Z7222,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5294 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2048,(R Z5752 u127 127),Z2048,Z2048⟩,⟨(R u126 Z3204 126),Z6592,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4590 u109 109),Z7506,(R u65 Z415 65)⟩,⟨(R Z1340 u94 94),(R Z5392 u109 109),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2245,(R Z5846 u127 127),Z2245,Z2245⟩,⟨Z3546,Z6756,Z3546,Z3546⟩⟩,⟨⟨Z628,Z4937,Z7646,Z628⟩,⟨Z1569,Z5489,Z1569,Z1569⟩,⟨Z2507,Z6116,Z2507,Z2507⟩,⟨Z3760,(R Z6866 u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4231,Z7083,(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5224,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5680 u100 100) u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6428,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,Z4387,Z7256,Z292⟩,⟨(R u71 Z1163 71),(R Z5319 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z5777,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,(R Z6642 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z473,(R Z4643 u109 109),Z7535,Z473⟩,⟨Z1373,(R Z5413 u117 117),Z1373,Z1373⟩,⟨Z2269,Z5958,Z2269,Z2269⟩,⟨Z3608,(R Z6799 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4965 u127 127),Z7740,(R (R Z703 u94 94) u110 110)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5524 u100 100) u109 109),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6154,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3808,Z6891,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4274,(R Z7121 u99 99),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5254 u100 100) u117 117),Z1023,Z1023⟩,⟨Z1957,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z6484,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4475 u100 100),Z7289,(R u71 Z322 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5356 u100 100),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2171,Z5800,Z2171,Z2171⟩,⟨Z3388,Z6713,Z3388,Z3388⟩⟩,⟨⟨Z535,Z4674,Z7568,Z535⟩,⟨(R u20 Z1396 20),(R Z5449 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5998,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3661,Z6818,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z749 71),Z5015,(R Z7799 u99 99),(R u71 Z749 71)⟩,⟨Z1729,(R Z5547 u117 117),Z1729,Z1729⟩,⟨(R u116 Z2643 116),Z6212,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3859,Z6911,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4310 u127 127),Z7163,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z5275,Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5727 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z6542 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4531,(R Z7370 u99 99),(R u7 Z341 7)⟩,⟨Z1282,(R Z5374 u109 109),Z1282,Z1282⟩,⟨Z2216,(R Z5823 u109 109),Z2216,Z2216⟩,⟨Z3454,Z6737,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z4719 u117 117) u127 127),Z7601,(R u12 Z566 12)⟩,⟨Z1459,(R Z5469 u117 117),Z1459,Z1459⟩,⟨(R Z2449 u109 109),Z6048,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3710,Z6842,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z847 65),Z5040,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,(R Z5571 u127 127),Z1768,Z1768⟩,⟨(R (R Z2743 u54 54) u61 61),Z6284,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4059,(R Z6952 u99 99),Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4191,Z7039,(R u1 Z18 1)⟩,⟨(R Z912 u84 84),Z5206,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1871,(R Z5666 u100 100),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6392,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z247,(R Z4355 u117 117),Z7227,Z247⟩,⟨(R u7 Z1132 7),(R Z5299 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),Z5759,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u64 Z3220 64),Z6610,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4595,Z7513,(R u65 Z424 65)⟩,⟨Z1349,Z5397,Z1349,Z1349⟩,⟨Z2250,(R Z5853 u117 117),Z2250,Z2250⟩,⟨Z3566,Z6761,Z3566,Z3566⟩⟩,⟨⟨(R Z649 u109 109),(R Z4944 u109 109),Z7693,(R Z649 u109 109)⟩,⟨Z1579,(R Z5495 u117 117),Z1579,Z1579⟩,⟨(R u57 Z2521 57),Z6126,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3778,Z6873,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4240 u117 117),(R Z7088 u99 99),(R u65 Z34 65)⟩,⟨(R u20 Z972 20),Z5228,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1925,(R Z5688 u100 100),Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z6436,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z296,(R Z4392 u109 109),(R Z7265 u99 99),Z296⟩,⟨(R u71 Z1171 71),(R Z5323 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z5782 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,Z6658,Z3337,Z3337⟩⟩,⟨⟨Z485,(R (R Z4648 u109 109) u127 127),Z7542,Z485⟩,⟨Z1379,(R Z5423 u109 109),Z1379,Z1379⟩,⟨(R Z2289 u100 100),Z5968,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3620,Z6803,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R Z4978 u127 127),Z7744,(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5528 u100 100) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6172,Z2596,Z2596⟩,⟨Z3823,Z6895,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4280,Z7132,(R u65 Z66 65)⟩,⟨Z1046,(R Z5260 u109 109),Z1046,Z1046⟩,⟨(R Z1971 u110 110),Z5712,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6504,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4486 u100 100),Z7316,(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5361 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z5805,Z2186,Z2186⟩,⟨Z3427,Z6719,Z3427,Z3427⟩⟩,⟨⟨(R Z543 u76 76),Z4688,Z7582,(R Z543 u76 76)⟩,⟨(R u20 Z1403 20),Z5454,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2407,Z6008,Z2407,Z2407⟩,⟨Z3668,Z6823,Z3668,Z3668⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5020 u127 127),Z7814,(R u96 (R u80 Z798 80) 96)⟩,⟨Z1744,Z5557,Z1744,Z1744⟩,⟨Z2652,Z6232,Z2652,Z2652⟩,⟨Z3864,Z6919,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4316,Z7179,(R u12 Z159 12)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5279,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z5733,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3058 121),Z6552,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4548,Z7492,(R u71 Z363 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5378 u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2225,(R (R Z5828 u109 109) u117 117),Z2225,Z2225⟩,⟨Z3503,(R Z6741 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R (R u12 Z572 12) u16 16),(R Z4732 u127 127),Z7608,(R (R u12 Z572 12) u16 16)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5475,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6064,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3716,Z6847,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),(R Z5046 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5579,Z1788,Z1788⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6356,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z4064,Z6956,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4197,Z7044,(R u65 Z22 65)⟩,⟨(R Z916 u84 84),Z5213,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1888,(R (R Z5671 u100 100) u127 127),Z1888,Z1888⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6406,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z270,Z4364,(R Z7241 u99 99),Z270⟩,⟨(R u7 Z1141 7),(R Z5306 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2070 120),(R (R Z5767 u109 109) u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6618,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4619 u127 127),Z7518,(R u65 Z431 65)⟩,⟨Z1359,(R Z5402 u127 127),Z1359,Z1359⟩,⟨Z2254,(R (R Z5859 u117 117) u127 127),Z2254,Z2254⟩,⟨Z3572,Z6774,Z3572,Z3572⟩⟩,⟨⟨Z657,Z4950,Z7707,Z657⟩,⟨(R u96 Z1584 96),Z5501,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2542 121),Z6134,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3784,Z6878,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4250 u127 127),Z7096,(R u1 Z38 1)⟩,⟨(R u20 Z978 20),(R Z5234 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5693 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6452,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4404,(R Z7273 u99 99),(R u7 Z305 7)⟩,⟨Z1177,Z5333,Z1177,Z1177⟩,⟨Z2138,(R Z5789 u109 109),Z2138,Z2138⟩,⟨Z3375,Z6674,Z3375,Z3375⟩⟩,⟨⟨(R Z489 u76 76),Z4655,(R Z7548 u99 99),(R Z489 u76 76)⟩,⟨Z1387,Z5429,Z1387,Z1387⟩,⟨(R (R Z2293 u76 76) u100 100),Z5980,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3642,Z6808,Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4997 u100 100),(R Z7751 u99 99),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1694 65),Z5535,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z6192,Z2605,Z2605⟩,⟨Z3833,Z6900,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4288,(R Z7145 u99 99),(R u65 Z70 65)⟩,⟨Z1070,(R Z5264 u117 117),Z1070,Z1070⟩,⟨(R Z1975 u110 110),(R Z5717 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3020 57),Z6514,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4506 u100 100),Z7329,(R u71 Z331 71)⟩,⟨(R u121 Z1268 121),(R Z5365 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2194,(R Z5812 u117 117),Z2194,Z2194⟩,⟨Z3434,(R Z6724 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z549 12),Z4703,Z7588,(R u12 Z549 12)⟩,⟨(R u12 Z1410 12),(R Z5460 u117 117),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2415,Z6016,Z2415,Z2415⟩,⟨Z3675,Z6831,Z3675,Z3675⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5024,(R Z7823 u99 99),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1757,(R Z5561 u109 109),Z1757,Z1757⟩,⟨(R u116 Z2694 116),Z6252,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3880,Z6923,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4330,Z7204,(R (R Z190 u84 84) u100 100)⟩,⟨Z1108,(R Z5284 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z5738,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z6566,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),Z4562,Z7496,(R u71 Z367 71)⟩,⟨Z1316,Z5383,Z1316,Z1316⟩,⟨(R Z2237 u99 99),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3512,Z6747,Z3512,Z3512⟩⟩,⟨⟨Z609,Z4926,Z7619,Z609⟩,⟨Z1487,(R Z5480 u127 127),Z1487,Z1487⟩,⟨(R u64 Z2462 64),Z6084,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3733,Z6857,Z3733,Z3733⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5053 u117 117) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1820,(R Z5586 u127 127),Z1820,Z1820⟩,⟨(R u126 Z2818 126),Z6364,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4076 u100 100),Z6968,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4092 u109 109),Z6988,(R u1 Z7 1)⟩,⟨Z897,Z5198,Z897,Z897⟩,⟨Z1829,(R Z5657 u100 100),Z1829,Z1829⟩,⟨(R Z2850 u56 56),(R Z6376 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4340 u109 109),Z7217,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5290 u109 109),Z1121,Z1121⟩,⟨Z2031,(R Z5746 u127 127),Z2031,Z2031⟩,⟨(R Z3120 u128 128),Z6580,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4583,Z7502,(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),(R Z5389 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,(R Z5842 u127 127),Z2242,Z2242⟩,⟨Z3531,Z6753,Z3531,Z3531⟩⟩,⟨⟨Z623,(R Z4933 u117 117),Z7637,Z623⟩,⟨Z1553,(R Z5486 u109 109),Z1553,Z1553⟩,⟨(R u80 Z2489 80),Z6104,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3741,(R Z6863 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4224 u109 109),Z7052,(R u65 Z27 65)⟩,⟨Z958,Z5220,Z958,Z958⟩,⟨Z1898,(R (R Z5676 u100 100) u117 117),Z1898,Z1898⟩,⟨(R u57 Z2941 57),Z6420,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z289,Z4380,Z7252,Z289⟩,⟨(R u7 Z1149 7),Z5316,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5773 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z6636 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z456 12),(R Z4631 u109 109),Z7527,(R u12 Z456 12)⟩,⟨Z1369,(R Z5408 u117 117),Z1369,Z1369⟩,⟨(R u12 Z2260 12),(R (R Z5871 u117 117) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3594,Z6796,Z3594,Z3594⟩⟩,⟨⟨(R u80 Z680 80),Z4957,Z7719,(R u80 Z680 80)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5521 u100 100),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6148,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3803,Z6888,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4266 u100 100),Z7107,(R u1 Z43 1)⟩,⟨(R (R u20 Z994 20) u52 52),(R Z5251 u100 100),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1951,(R Z5700 u100 100),Z1951,Z1951⟩,⟨(R u121 Z2960 121),Z6472,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4416,Z7280,(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),(R Z5353 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5796,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3384,Z6692,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z500 12),(R Z4670 u127 127),Z7561,(R u12 Z500 12)⟩,⟨Z1392,(R (R Z5446 u100 100) u109 109),Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),Z5992,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3651,Z6814,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z745 71),(R Z5011 u127 127),Z7767,(R u71 Z745 71)⟩,⟨Z1723,Z5542,Z1723,Z1723⟩,⟨(R Z2635 u52 52),Z6204,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3841,Z6906,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4300 u117 117),(R Z7154 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z5724 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),Z6532,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4518,Z7340,(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5371,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R (R Z5819 u109 109) u117 117),Z2207,Z2207⟩,⟨Z3447,Z6734,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z560 12),(R Z4715 u117 117),Z7593,(R u12 Z560 12)⟩,⟨(R u96 Z1433 96),Z5466,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2432,Z6032,Z2432,Z2432⟩,⟨Z3696,Z6838,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5032 u109 109) u117 117),Z7843,(R u65 Z840 65)⟩,⟨(R Z1762 u100 100),Z5567,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2735,Z6272,Z2735,Z2735⟩,⟨Z3947,Z6949,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,Z6998,(R u1 Z15 1)⟩,⟨Z909,Z5202,Z909,Z909⟩,⟨(R Z1839 u52 52),(R (R Z5662 u100 100) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6386,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4346,Z7223,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),Z5296,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,(R Z5753 u109 109),Z2052,Z2052⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6600,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4591 u109 109),Z7508,(R u65 Z418 65)⟩,⟨Z1341,(R (R Z5393 u109 109) u117 117),Z1341,Z1341⟩,⟨(R u12 Z2246 12),(R Z5848 u117 117),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3550,(R Z6757 u99 99),Z3550,Z3550⟩⟩,⟨⟨Z631,(R Z4940 u100 100),Z7661,Z631⟩,⟨(R Z1574 u32 32),(R Z5490 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2509 57),Z6118,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3763,(R Z6868 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4232,Z7084,(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z5225,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5685 u100 100) u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6430,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z293,Z4388,Z7261,Z293⟩,⟨(R u71 Z1165 71),Z5320,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z5778 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3326,(R Z6644 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z476,(R Z4644 u109 109),(R Z7539 u99 99),Z476⟩,⟨Z1375,(R (R Z5414 u117 117) u127 127),Z1375,Z1375⟩,⟨Z2271,Z5960,Z2271,Z2271⟩,⟨Z3610,Z6800,Z3610,Z3610⟩⟩,⟨⟨Z705,(R Z4967 u100 100),(R Z7741 u99 99),Z705⟩,⟨Z1659,(R Z5525 u100 100),Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6158,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3809,Z6892,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4275,Z7124,(R u65 Z63 65)⟩,⟨Z1032,(R Z5256 u100 100),Z1032,Z1032⟩,⟨Z1960,(R (R Z5707 u100 100) u127 127),Z1960,Z1960⟩,⟨(R u121 Z2964 121),Z6492,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4478 u100 100),Z7308,(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R Z5357 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,(R Z5801 u127 127),Z2177,Z2177⟩,⟨Z3390,Z6715,Z3390,Z3390⟩⟩,⟨⟨Z538,Z4675,Z7569,Z538⟩,⟨(R u12 Z1397 12),(R (R Z5450 u100 100) u117 117),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2401,Z6000,Z2401,Z2401⟩,⟨Z3663,Z6819,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z751 71),Z5016,(R Z7800 u99 99),(R u71 Z751 71)⟩,⟨Z1734,(R Z5551 u109 109),Z1734,Z1734⟩,⟨(R u116 Z2644 116),Z6216,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3860,Z6912,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4311 u127 127),Z7167,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z5276 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z5730 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R Z6544 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4535,Z7489,(R u7 Z344 7)⟩,⟨Z1288,Z5375,Z1288,Z1288⟩,⟨Z2219,(R (R Z5824 u109 109) u117 117),Z2219,Z2219⟩,⟨Z3456,Z6738,Z3456,Z3456⟩⟩,⟨⟨(R (R u12 Z567 12) u16 16),(R (R Z4720 u117 117) u127 127),Z7604,(R (R u12 Z567 12) u16 16)⟩,⟨Z1461,(R Z5472 u127 127),Z1461,Z1461⟩,⟨(R (R Z2450 u109 109) u127 127),Z6052,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3712,Z6843,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z849 65),(R Z5041 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z5575,Z1773,Z1773⟩,⟨(R (R Z2744 u54 54) u61 61),Z6292,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4060,Z6953,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4192,Z7040,(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z5207 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,(R Z5667 u100 100),Z1876,Z1876⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6398,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z267,(R Z4356 u117 117),Z7229,Z267⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R Z5760 u127 127),Z2058,Z2058⟩,⟨(R u64 Z3221 64),Z6612,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4602,Z7514,(R u65 Z427 65)⟩,⟨Z1352,Z5398,Z1352,Z1352⟩,⟨(R u12 Z2251 12),Z5855,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3568,Z6767,Z3568,Z3568⟩⟩,⟨⟨(R Z650 u109 109),Z4946,Z7696,(R Z650 u109 109)⟩,⟨(R u96 Z1580 96),Z5497,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u57 Z2522 57),Z6128,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3780,Z6874,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,Z4246,Z7090,Z35⟩,⟨(R u20 Z973 20),Z5229,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1928,(R (R Z5689 u100 100) u117 117),Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z6438,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z297,Z4396,Z7266,Z297⟩,⟨(R u71 Z1172 71),Z5325,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R Z5784 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,Z6660,Z3341,Z3341⟩⟩,⟨⟨Z486,Z4650,Z7543,Z486⟩,⟨Z1384,Z5424,Z1384,Z1384⟩,⟨(R (R Z2290 u76 76) u100 100),Z5974,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3632,Z6805,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z722 7),(R Z4991 u100 100),Z7745,(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R Z5530 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2598 116),Z6180,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3824,Z6896,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4283 u109 109),Z7133,(R u65 Z67 65)⟩,⟨Z1047,Z5261,Z1047,Z1047⟩,⟨(R Z1972 u110 110),(R Z5713 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6506 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4490 u100 100),Z7320,(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R (R Z5362 u100 100) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u110 110),(R Z5806 u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3428,Z6720,Z3428,Z3428⟩⟩,⟨⟨(R Z544 u76 76),(R Z4691 u127 127),Z7584,(R Z544 u76 76)⟩,⟨(R u12 Z1404 12),(R Z5456 u109 109),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2408,Z6010,Z2408,Z2408⟩,⟨Z3670,Z6824,Z3670,Z3670⟩⟩,⟨⟨(R u80 Z799 80),(R Z5021 u109 109),(R Z7818 u99 99),(R u80 Z799 80)⟩,⟨Z1746,(R Z5558 u127 127),Z1746,Z1746⟩,⟨Z2657,Z6240,Z2657,Z2657⟩,⟨Z3866,Z6920,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4322 u100 100),Z7185,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1103,Z5280,Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R Z5734 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),Z6554,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4552 u127 127),Z7493,(R u71 Z364 71)⟩,⟨(R Z1312 u58 58),Z5380,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2228,(R Z5830 u109 109),Z2228,Z2228⟩,⟨Z3505,Z6743,Z3505,Z3505⟩⟩,⟨⟨Z599,Z4921,(R Z7613 u99 99),Z599⟩,⟨(R (R Z1471 u30 30) u61 61),Z5476,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3718,(R Z6849 u99 99),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z856 65),(R Z5047 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,(R Z5580 u127 127),Z1790,Z1790⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6358,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z4067,Z6958,Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4200,(R Z7046 u99 99),(R u65 Z23 65)⟩,⟨Z917,(R Z5214 u109 109),Z917,Z917⟩,⟨Z1893,(R (R Z5672 u100 100) u109 109),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6408,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z271,(R Z4366 u127 127),Z7244,Z271⟩,⟨(R u7 Z1143 7),(R Z5308 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2072 120),Z5768,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6620,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z436,(R Z4623 u109 109),Z7522,Z436⟩,⟨Z1361,Z5403,Z1361,Z1361⟩,⟨(R u12 Z2255 12),(R Z5862 u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3574,Z6775,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4951 u127 127),Z7708,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u96 Z1585 96),(R Z5502 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2547 121),Z6136,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3786,Z6880,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4252 u127 127),Z7097,(R u1 Z39 1)⟩,⟨(R u20 Z981 20),(R Z5247 u100 100),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z1946 u46 46),(R (R Z5694 u100 100) u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2956 121),Z6456,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4406 u117 117),(R Z7274 u99 99),(R u7 Z306 7)⟩,⟨Z1182,(R Z5336 u117 117),Z1182,Z1182⟩,⟨Z2145,(R Z5790 u109 109),Z2145,Z2145⟩,⟨Z3376,Z6676,Z3376,Z3376⟩⟩,⟨⟨(R Z490 u76 76),(R Z4660 u117 117),(R Z7549 u99 99),(R Z490 u76 76)⟩,⟨Z1388,(R Z5430 u127 127),Z1388,Z1388⟩,⟨(R (R Z2294 u76 76) u100 100),Z5984,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3644,Z6810,Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5000 u100 100),Z7754,(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1695 65),Z5537,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z6194,Z2611,Z2611⟩,⟨Z3835,Z6901,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4291,Z7147,(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),Z5266,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1976 u110 110),Z5718,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3021 57),Z6516,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4508 u100 100),Z7332,(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),Z5366,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R (R Z5813 u117 117) u127 127),Z2196,Z2196⟩,⟨Z3437,Z6725,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z550 12),Z4704,Z7589,(R u12 Z550 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5462,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2418,Z6018,Z2418,Z2418⟩,⟨Z3677,(R Z6832 u99 99),Z3677,Z3677⟩⟩,⟨⟨Z811,Z5027,(R Z7824 u99 99),Z811⟩,⟨Z1758,(R (R Z5562 u109 109) u117 117),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6256,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3881,Z6926,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4331,Z7205,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1112,(R Z5285 u109 109),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z5739 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6568,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4564,Z7497,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1317,Z5384,Z1317,Z1317⟩,⟨Z2238,(R (R Z5837 u109 109) u127 127),Z2238,Z2238⟩,⟨Z3519,Z6748,Z3519,Z3519⟩⟩,⟨⟨Z615,Z4927,Z7623,Z615⟩,⟨(R Z1495 u94 94),(R Z5481 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u64 Z2471 64),Z6086,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3735,Z6858,Z3735,Z3735⟩⟩,⟨⟨(R u20 Z877 20),(R Z5056 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1822,(R Z5653 u100 100),Z1822,Z1822⟩,⟨Z2825,Z6366,Z2825,Z2825⟩,⟨Z4082,Z6976,Z4082,Z4082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4096,Z6993,(R u1 Z12 1)⟩,⟨Z899,Z5199,Z899,Z899⟩,⟨Z1831,(R Z5658 u100 100),Z1831,Z1831⟩,⟨Z2851,Z6380,Z2851,Z2851⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4342,Z7219,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5291 u109 109) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2035,(R Z5748 u117 117),Z2035,Z2035⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6584,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4584,Z7503,(R u1 Z392 1)⟩,⟨Z1338,(R Z5390 u109 109),Z1338,Z1338⟩,⟨Z2243,(R Z5843 u117 117),Z2243,Z2243⟩,⟨Z3534,Z6754,Z3534,Z3534⟩⟩,⟨⟨Z625,Z4935,Z7639,Z625⟩,⟨Z1566,(R (R Z5487 u109 109) u127 127),Z1566,Z1566⟩,⟨(R u80 Z2498 80),Z6108,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3754,(R Z6864 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4228,Z7055,(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R Z5221 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1919 u109 109),(R Z5678 u100 100),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2945 57),(R Z6422 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,Z4383,Z7253,Z290⟩,⟨(R u71 Z1158 71),Z5317,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z5774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R Z6638 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z459,(R (R Z4635 u109 109) u117 117),Z7528,Z459⟩,⟨Z1370,Z5410,Z1370,Z1370⟩,⟨(R u12 Z2261 12),Z5954,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3595,Z6797,Z3595,Z3595⟩⟩,⟨⟨Z683,Z4960,Z7723,Z683⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5522 u100 100),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6150,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3805,Z6889,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4267 u100 100),Z7114,(R u1 Z44 1)⟩,⟨(R (R u20 Z995 20) u52 52),(R Z5252 u100 100),(R (R u20 Z995 20) u52 52),(R (R u20 Z995 20) u52 52)⟩,⟨Z1954,(R (R Z5701 u100 100) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z6476,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4420 u127 127),Z7284,(R u71 Z320 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5354 u100 100),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2164,Z5797,Z2164,Z2164⟩,⟨Z3385,Z6700,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z503 12),(R Z4671 u127 127),Z7565,(R u12 Z503 12)⟩,⟨Z1393,(R Z5447 u100 100),Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),Z5994,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3656,Z6815,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z746 71),Z5012,(R Z7769 u99 99),(R u71 Z746 71)⟩,⟨Z1724,(R Z5543 u109 109),Z1724,Z1724⟩,⟨(R Z2637 u52 52),(R Z6206 u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3854,Z6907,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4307,(R Z7155 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5272,Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z5725 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),Z6534,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4523 u109 109),Z7359,(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R Z5372 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R Z5821 u109 109),Z2210,Z2210⟩,⟨Z3451,Z6735,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z561 12),(R Z4716 u117 117),Z7594,(R u12 Z561 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5467,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2434,Z6036,Z2434,Z2434⟩,⟨Z3707,Z6840,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z843 65),(R Z5034 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R Z5568 u117 117),Z1763,Z1763⟩,⟨(R (R Z2740 u54 54) u61 61),Z6276,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4056,Z6950,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4120 u127 127),Z7015,(R u1 Z16 1)⟩,⟨Z910,Z5203,Z910,Z910⟩,⟨(R Z1842 u52 52),(R Z5663 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6388,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,Z7224,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5297 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2053 u56 56),Z5754,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u64 Z3216 64),(R Z6602 u99 99),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4592 u109 109),Z7509,(R u65 Z421 65)⟩,⟨Z1346,(R Z5395 u109 109),Z1346,Z1346⟩,⟨Z2247,(R (R Z5849 u117 117) u127 127),Z2247,Z2247⟩,⟨Z3563,Z6759,Z3563,Z3563⟩⟩,⟨⟨Z646,Z4941,Z7666,Z646⟩,⟨(R Z1577 u32 32),Z5492,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2512 57),Z6120,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3775,Z6869,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4235,Z7085,(R u65 Z32 65)⟩,⟨Z969,Z5226,Z969,Z969⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5686 u100 100) u109 109) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2949 121),Z6432,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,(R Z4390 u109 109),Z7262,Z294⟩,⟨(R u71 Z1167 71),Z5321,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5779 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,(R Z6652 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z483,(R (R Z4645 u109 109) u127 127),Z7540,Z483⟩,⟨Z1376,(R Z5417 u127 127),Z1376,Z1376⟩,⟨Z2274,Z5962,Z2274,Z2274⟩,⟨Z3611,Z6801,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z716 7),(R Z4975 u117 117),Z7742,(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5526 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),Z6160,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3818,Z6893,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4276,Z7129,(R u65 Z64 65)⟩,⟨Z1038,(R (R Z5257 u100 100) u127 127),Z1038,Z1038⟩,⟨Z1963,(R Z5709 u109 109),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6496,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4482 u100 100) u109 109),Z7309,(R u71 Z325 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5358 u100 100),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2183 u110 110),Z5802,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3424,Z6717,Z3424,Z3424⟩⟩,⟨⟨(R Z540 u76 76),Z4686,Z7578,(R Z540 u76 76)⟩,⟨Z1398,(R Z5452 u100 100),Z1398,Z1398⟩,⟨Z2402,(R Z6002 u99 99),Z2402,Z2402⟩,⟨Z3665,Z6821,Z3665,Z3665⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z5017 u117 117),Z7808,(R u96 (R u80 Z787 80) 96)⟩,⟨Z1735,Z5552,Z1735,Z1735⟩,⟨(R u116 Z2646 116),Z6220,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3861,Z6914,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,Z4314,Z7169,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5277 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R (R Z5731 u109 109) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3047 121),Z6548,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4539 u117 117),Z7490,(R u71 Z361 71)⟩,⟨Z1302,Z5376,Z1302,Z1302⟩,⟨Z2221,(R Z5826 u109 109),Z2221,Z2221⟩,⟨Z3458,Z6739,Z3458,Z3458⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R Z4730 u127 127),(R Z7605 u99 99),(R (R u12 Z569 12) u16 16)⟩,⟨Z1464,(R Z5473 u109 109),Z1464,Z1464⟩,⟨(R (R Z2451 u109 109) u127 127),Z6056,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3713,Z6844,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z851 65),Z5042,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1779,(R Z5576 u127 127),Z1779,Z1779⟩,⟨(R Z2745 u61 61),Z6350,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4062,Z6954,Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4194,Z7041,(R u65 Z20 65)⟩,⟨(R Z914 u84 84),Z5208,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1879,(R (R Z5668 u100 100) u117 117),Z1879,Z1879⟩,⟨(R u120 Z2914 120),Z6400,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z268,Z4362,Z7232,Z268⟩,⟨(R u7 Z1137 7),(R Z5302 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2059 120),(R Z5761 u109 109),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3231,Z6614,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z428 65),(R Z4608 u117 117),(R Z7515 u99 99),(R u65 Z428 65)⟩,⟨Z1355,(R Z5399 u117 117),Z1355,Z1355⟩,⟨(R u12 Z2252 12),(R Z5856 u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3569,Z6771,Z3569,Z3569⟩⟩,⟨⟨(R Z651 u109 109),Z4947,Z7701,(R Z651 u109 109)⟩,⟨(R u96 Z1581 96),(R Z5498 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2535 121),Z6130,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3782,Z6875,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4247,Z7091,(R u1 Z36 1)⟩,⟨(R u20 Z975 20),(R Z5231 u117 117),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1931,(R Z5691 u100 100),Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z6440,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z298,Z4400,Z7267,Z298⟩,⟨(R u71 Z1174 71),(R Z5326 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u109 109),(R (R Z5785 u117 117) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3372,Z6664,Z3372,Z3372⟩⟩,⟨⟨(R Z487 u76 76),Z4652,Z7545,(R Z487 u76 76)⟩,⟨Z1385,Z5426,Z1385,Z1385⟩,⟨(R Z2291 u76 76),Z5976,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3633,Z6806,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),(R Z4992 u100 100),(R Z7749 u99 99),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),(R (R Z5531 u100 100) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2599 116),Z6184,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3825,Z6897,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4284 u109 109),Z7134,(R u65 Z68 65)⟩,⟨Z1049,Z5262,Z1049,Z1049⟩,⟨Z1973,Z5715,Z1973,Z1973⟩,⟨Z3018,(R Z6508 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4494 u100 100),Z7322,(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z5363,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u110 110),Z5809,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3430,Z6722,Z3430,Z3430⟩⟩,⟨⟨Z545,(R Z4695 u117 117),Z7585,Z545⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5457,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2412,Z6012,Z2412,Z2412⟩,⟨Z3671,Z6825,Z3671,Z3671⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5022,(R Z7820 u99 99),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1755,(R Z5559 u109 109),Z1755,Z1755⟩,⟨(R Z2665 u99 99),Z6244,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3868,Z6921,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4323 u100 100),Z7202,(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R Z5281 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z5736,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3060 121),Z6558,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4555,(R Z7494 u99 99),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5381 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2234,(R (R Z5831 u109 109) u127 127),Z2234,Z2234⟩,⟨Z3508,Z6744,Z3508,Z3508⟩⟩,⟨⟨Z602,Z4922,(R Z7614 u99 99),Z602⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5477 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2459,(R Z6076 u99 99),Z2459,Z2459⟩,⟨Z3719,Z6852,Z3719,Z3719⟩⟩,⟨⟨Z859,Z5049,Z859,Z859⟩,⟨Z1791,(R Z5582 u117 117),Z1791,Z1791⟩,⟨(R u126 Z2815 126),Z6360,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4068,Z6961,Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4211,Z7047,(R u65 Z24 65)⟩,⟨(R u20 Z926 20),Z5215,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1894,(R Z5673 u100 100),Z1894,Z1894⟩,⟨(R (R u120 Z2928 120) u128 128),Z6410,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z285,(R Z4368 u127 127),Z7245,Z285⟩,⟨(R u7 Z1145 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2076 120),Z5769,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6628,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z440,(R Z4624 u109 109),Z7523,Z440⟩,⟨Z1363,(R Z5404 u117 117),Z1363,Z1363⟩,⟨Z2256,(R Z5864 u117 117),Z2256,Z2256⟩,⟨Z3575,Z6793,Z3575,Z3575⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4954 u100 100),(R Z7713 u99 99),(R (R Z677 u30 30) u46 46)⟩,⟨Z1591,(R Z5504 u117 117),Z1591,Z1591⟩,⟨(R u121 Z2548 121),Z6138,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3787,Z6884,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4254,(R Z7100 u99 99),(R u1 Z40 1)⟩,⟨(R u20 Z982 20),(R Z5248 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5696 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6460,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4408 u117 117),(R Z7275 u99 99),(R u7 Z315 7)⟩,⟨(R u20 Z1183 20),Z5338,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5792 u109 109) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3378,Z6680,Z3378,Z3378⟩⟩,⟨⟨Z491,Z4666,Z7554,Z491⟩,⟨Z1389,(R Z5443 u100 100),Z1389,Z1389⟩,⟨Z2308,Z5986,Z2308,Z2308⟩,⟨Z3645,(R Z6811 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5001 u100 100) u127 127),Z7759,(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1703 65),(R Z5538 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6196,Z2613,Z2613⟩,⟨Z3837,Z6903,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,Z4292,Z7148,Z88⟩,⟨(R Z1073 u117 117),(R Z5267 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,Z5719,Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6520,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4510 u100 100) u127 127),Z7333,(R u71 Z333 71)⟩,⟨(R u121 Z1271 121),Z5367,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z5816 u127 127),Z2198,Z2198⟩,⟨Z3439,Z6726,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z554 12),(R Z4706 u127 127),(R Z7590 u99 99),(R u12 Z554 12)⟩,⟨(R u96 Z1421 96),(R Z5463 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2423,Z6020,Z2423,Z2423⟩,⟨Z3689,Z6833,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R Z5028 u127 127),(R Z7827 u99 99),(R u1 Z814 1)⟩,⟨(R Z1759 u100 100),(R Z5564 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6260,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3884,Z6946,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4334,Z7211,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1114,(R Z5286 u109 109),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5741,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z3105 116),Z6572,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4567,Z7498,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1322,Z5385,Z1322,Z1322⟩,⟨(R Z2239 u99 99),Z5838,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3524,Z6750,Z3524,Z3524⟩⟩,⟨⟨Z618,Z4928,Z7624,Z618⟩,⟨(R Z1496 u94 94),(R Z5482 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2476 u16 16) u46 46),Z6088,(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,⟨Z3737,Z6859,Z3737,Z3737⟩⟩,⟨⟨(R u20 Z879 20),Z5193,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1823,(R Z5654 u100 100),Z1823,Z1823⟩,⟨Z2836,Z6368,Z2836,Z2836⟩,⟨Z4083,Z6978,Z4083,Z4083⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42201 ok42201)
