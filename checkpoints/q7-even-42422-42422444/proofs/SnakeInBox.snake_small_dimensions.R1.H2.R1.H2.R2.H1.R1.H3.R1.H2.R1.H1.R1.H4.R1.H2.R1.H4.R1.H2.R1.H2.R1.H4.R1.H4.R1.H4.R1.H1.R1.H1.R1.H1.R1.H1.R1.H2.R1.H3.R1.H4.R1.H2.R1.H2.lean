import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s42277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 7453376409769309945894) (lf 57349)) (node (lf 720662262378037388) (lf 125351036878859) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105016045559963) (lf 8265042159511796252716) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564352197) (lf 936836691678330912) (lf 14564352197) (lf 14564352197))) (node (node (lf 9740205152082650513412) (lf 3457321) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 24741763391523) (lf 1008918473160097803) (lf 24741763391523) (lf 24741763391523)) (node (lf 9445602264933595545776) (lf 8412553067204515938358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401323098192) (lf 6493992579054663139336) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 5435957261) (lf 3211601) (lf 5435957261) (lf 5435957261)) (node (lf 129205167022243) (lf 774704901304713244) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852103) (lf 9150611983537613340730) (lf 48933703852103) (lf 48933703852103)) (node (lf 6913040425) (lf 828750301761896460) (lf 6913040425) (lf 6913040425))) (node (node (lf 14563942551) (lf 123154362793995) (lf 14563942551) (lf 14563942551)) (node (lf 4362477585) (lf 1116992771199516712) (lf 4362477585) (lf 4362477585)) (node (lf 12249052438445024641036) (lf 9150593979034708475980) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1007715) (lf 6494019610548032061466) (lf 1007715) (lf 1007715)))) (node (node (node (lf 1204357) (lf 3326217) (lf 7969885246033140170794) (lf 1204357)) (node (lf 10671579287) (lf 864793387331960843) (lf 10671579287) (lf 10671579287)) (node (lf 12684992669) (lf 9150611975841031946284) (lf 12684992669) (lf 12684992669)) (node (lf 53332287348809) (lf 104465953677374) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 42334217707533) (lf 3375413) (lf 42334217707533) (lf 42334217707533)) (node (lf 125355869642884) (lf 136348770959446) (lf 125355869642884) (lf 125355869642884)) (node (lf 14161600707) (lf 8043699250522946633782) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 7453250292487068925960) (lf 6913040483) (lf 6913040483))) (node (node (lf 14027202705) (lf 3539291) (lf 14027202705) (lf 14027202705)) (node (lf 103915728511147) (lf 9150422815860589019164) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912455614661) (lf 1026926274868330560) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076801099) (lf 909828289194442764) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 972878685320429716) (lf 1116978477548142599) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12282388643) (lf 1026930672914726952) (lf 12282388643) (lf 12282388643)) (node (lf 1062963875027648652) (lf 1117019159478976598) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 958517) (lf 6493992592248802672672) (lf 958517) (lf 958517)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 972881985465417790) (lf 1409359877)) (node (lf 10805829789) (lf 1008911876090232843) (lf 10805829789) (lf 10805829789)) (node (lf 106115691405471) (lf 1116998268757737524) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794139) (lf 6124949611188743929864) (lf 1794139) (lf 1794139))) (node (node (lf 7526974222789667537028) (lf 3244351) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1035927981531652230) (lf 1035951068926492768) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758963909) (lf 8412724203990356328502) (lf 13758963909) (lf 13758963909)) (node (lf 6778560549) (lf 7674737322161552801800) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161240211) (lf 3539307) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 8265123215508996046876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 8265060189303468556360) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 7453250299084138692628) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 102814874558611) (lf 123154362794024) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437512784544503578646) (lf 1026940568519524392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040714439) (lf 9150639026026098540640) (lf 16040714439) (lf 16040714439)) (node (lf 140754200477912) (lf 909828290536620064) (lf 140754200477912) (lf 140754200477912)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 7969930297422576746566) (lf 11074183301)) (node (lf 1335331) (lf 1008916276754251848) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 136347495612468) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869853) (lf 7010438362724686807048) (lf 6241869853) (lf 6241869853))) (node (node (lf 1433745) (lf 3162439) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 1117019159478976523) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 8412616119798322495546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 7305577262904345001996) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 1053936877918584872) (lf 11879702699) (lf 11879702699)) (node (lf 129207314800843) (lf 9150593976835685220424) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 7674737329858134196246) (lf 16040943823) (lf 16040943823))) (node (node (lf 51129505521685) (lf 918828887084204043) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076653869361651925158) (lf 1026915279751774252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085556881) (lf 792710508485935116) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105583) (lf 7969885242734605287460) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 548869) (lf 3293443) (lf 8781559997477323096102) (lf 548869)) (node (lf 846764701413179532) (lf 136348502523956) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015911211163) (lf 8043699245025388494892) (lf 105015911211163) (lf 105015911211163)) (node (lf 14497235140) (lf 101166210785318) (lf 14497235140) (lf 14497235140))) (node (node (lf 900799099506311300) (lf 3260715) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 55528894308389) (lf 1053954470104891403) (lf 55528894308389) (lf 55528894308389)) (node (lf 9445602263833815416992) (lf 864791189785149494) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12986944727638820388896) (lf 7969732104954111623176) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 3288604689) (lf 3359063) (lf 3288604689) (lf 3288604689)) (node (lf 8633913990596238000266) (lf 918820090991247388) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933166964745) (lf 900825484362317888) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121016361) (lf 828752500785184780) (lf 8121016361) (lf 8121016361))) (node (node (lf 10805747849) (lf 85771235426332) (lf 10805747849) (lf 10805747849)) (node (lf 864788446912544912) (lf 1026922976333217832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724082829) (lf 9150621000632472748108) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 7305676349792728727578) (lf 811059) (lf 811059)))) (node (node (node (lf 1204359) (lf 3260685) (lf 855785096081817648) (lf 1204359)) (node (lf 1302679) (lf 900822189384204346) (lf 1302679) (lf 1302679)) (node (lf 35738356244527) (lf 100061329932340) (lf 35738356244527) (lf 35738356244527)) (node (lf 1549291054346977352) (lf 118759604838488) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 80999653353768227677749252) (lf 3506485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 30239724199971) (lf 1026940568519524363) (lf 30239724199971) (lf 30239724199971)) (node (lf 8338874188302428700867) (lf 9150503894947532996662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 7674638242969750470664) (lf 15504023779) (lf 15504023779))) (node (node (lf 1812111379) (lf 3440993) (lf 1812111379) (lf 1812111379)) (node (lf 95119232770189) (lf 900805693153017884) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 8634058116775067467840) (lf 114912455614601) (lf 114912455614601)) (node (lf 13355992209000575549482) (lf 7674737324360576057356) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 1269787) (lf 94560953106443) (lf 1269787) (lf 1269787)) (node (lf 837769598262853778) (lf 112155958018088) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7449747535) (lf 8634085152666482901082) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 6494001599448057430048) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 936856486981271620) (lf 2483134469)) (node (lf 123708011454623) (lf 1035933476472012864) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575607) (lf 1008916274136809524) (lf 12953575607) (lf 12953575607)) (node (lf 12765696388745191374922) (lf 7305541231908302716936) (lf 12765696388745191374922) (lf 12765696388745191374922))) (node (node (lf 139275) (lf 3375425) (lf 139275) (lf 139275)) (node (lf 2751782949) (lf 1117015860944044039) (lf 2751782949) (lf 2751782949)) (node (lf 125907571875973) (lf 8486529194683838267446) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 7969903241739952013320) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 29139004465157) (lf 3457393) (lf 29139004465157) (lf 29139004465157)) (node (lf 8707709976289488437388) (lf 9150593952646429409308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 58829040083011) (lf 1026930672914841672) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906726117) (lf 828747003898052630) (lf 15906726117) (lf 15906726117))) (node (node (lf 120409073901723) (lf 126452897726504) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 1026943867054456872) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223439) (lf 9150639029324633423974) (lf 6510223439) (lf 6510223439)) (node (lf 140754200232120) (lf 7969885240535582031904) (lf 140754200232120) (lf 140754200232120)))) (node (node (node (lf 73735) (lf 3244321) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 1026930672914726923) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421881) (lf 1117012562409111604) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101288655) (lf 7010456377123196321800) (lf 15101288655) (lf 15101288655))) (node (node (lf 1695883) (lf 3293511) (lf 1695883) (lf 1695883)) (node (lf 90067113590792198824411146) (lf 1117021358502264843) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007083520195) (lf 8043699252721969889338) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941351) (lf 8781316788803793485836) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10256777044239291965446) (lf 3219847) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11745452199) (lf 5771788328) (lf 11745452199) (lf 11745452199)) (node (lf 8634058124478226456714) (lf 8634112164368642523208) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1076488969238724782) (lf 7305631313796454940698) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10478164982626875817996) (lf 1026915279751708683) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 941365585509941392) (lf 936825696562053132) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577847487) (lf 8781415882289246978086) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 7231916403891613597738) (lf 286731)) (node (lf 4228128799) (lf 918834384642424843) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844155546) (lf 1116987273641639980) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14497120404) (lf 909820591069544490) (lf 14497120404) (lf 14497120404))) (node (node (lf 352267) (lf 3440941) (lf 352267) (lf 352267)) (node (lf 88255274378863047984037892) (lf 1117004867103031372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033746499) (lf 8633941017687197483062) (lf 5033746499) (lf 5033746499)) (node (lf 17248821457) (lf 7010510420318724866056) (lf 17248821457) (lf 17248821457))) (node (node (lf 10805715085) (lf 3211609) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131661) (lf 1116978477548339228) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 8486403099391829803072) (lf 44535120437257) (lf 44535120437257)) (node (lf 827433) (lf 7305658327697637818380) (lf 827433) (lf 827433))) (node (node (lf 14563844233) (lf 900805696441352220) (lf 14563844233) (lf 14563844233)) (node (lf 105564995960976) (lf 1008911876090232872) (lf 105564995960976) (lf 105564995960976)) (node (lf 130306155323589) (lf 1117012562409111638) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 7010555466210603302938) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335435) (lf 3211535) (lf 7305766433879904206896) (lf 1335435)) (node (lf 53330676293663) (lf 1053944574500093963) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638576148527) (lf 1116992771199516724) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843417) (lf 936859781019861066) (lf 1843417) (lf 1843417))) (node (node (lf 86321394720901) (lf 3522871) (lf 86321394720901) (lf 86321394720901)) (node (lf 88859811120685952419553286) (lf 1117012562409111559) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 11953832472922519257092) (lf 1035927976699150390) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15772475619) (lf 936849886690279432) (lf 15772475619) (lf 15772475619))) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511141) (lf 8633977032190565351452) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502109321) (lf 9150593972437638709312) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407546245291) (lf 828747003763834900) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 50031738740763) (lf 102263909990440) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363716796102272647188) (lf 1035940071326973992) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14027448523) (lf 9150612001129799385178) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 7674593220167616217120) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630814725) (lf 3195163) (lf 1071965575314260038) (lf 4630814725)) (node (lf 106113677893777) (lf 1116998269764829248) (lf 106113677893777) (lf 106113677893777)) (node (lf 105015911309471) (lf 112155958018100) (lf 105015911309471) (lf 105015911309471)) (node (lf 12765696388194831515674) (lf 5534689829625983565832) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 253963) (lf 3506497) (lf 253963) (lf 253963)) (node (lf 26940786647049) (lf 1035953265466703883) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369543813) (lf 9150620988537844842550) (lf 15369543813) (lf 15369543813)) (node (lf 125909249589412) (lf 5903624713299868942348) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1220755) (lf 3391859) (lf 1220755) (lf 1220755)) (node (lf 4228259887) (lf 9150620974244193681436) (lf 4228259887) (lf 4228259887)) (node (lf 99740291179273090748661770) (lf 8265123239698251857992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 828755799991205910) (lf 15906676909) (lf 15906676909))) (node (node (lf 8043618172539944263818) (lf 136347495235595) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802102669463) (lf 1035953265466703912) (lf 135802102669463) (lf 135802102669463)) (node (lf 5436448785) (lf 936823497136144392) (lf 5436448785) (lf 5436448785)) (node (lf 1007709) (lf 828755800930730020) (lf 1007709) (lf 1007709)))) (node (node (node (lf 1122439) (lf 3195173) (lf 1122439) (lf 1122439)) (node (lf 15235063971) (lf 1053952271081603083) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 1117015860944044084) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843359) (lf 6051252706886319079432) (lf 1843359) (lf 1843359))) (node (node (lf 1433759) (lf 3244363) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 900805692213231644) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035937878814244998) (lf 1116994970223034426) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108016365720846502) (lf 6493947545257412608012) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 100615985488019) (lf 3441021) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452263) (lf 126450682724392) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921925) (lf 1117004865827684428) (lf 44535388921925) (lf 44535388921925)) (node (lf 663601) (lf 6272631660065350516762) (lf 663601) (lf 663601))) (node (node (lf 88521223397517) (lf 1116987274648551468) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 9150404810258172526636) (lf 16711688377) (lf 16711688377)) (node (lf 1728595) (lf 765696606900404250) (lf 1728595) (lf 1728595)) (node (lf 2105593) (lf 7453277330577507614758) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 548899) (lf 3211529) (lf 909828291207708714) (lf 548899)) (node (lf 10805829787) (lf 1008906381418037302) (lf 10805829787) (lf 10805829787)) (node (lf 12685107373) (lf 8412724198492798189612) (lf 12685107373) (lf 12685107373)) (node (lf 12618104419557713788998) (lf 101166881923120) (lf 12618104419557713788998) (lf 12618104419557713788998))) (node (node (lf 1400971) (lf 3178801) (lf 1400971) (lf 1400971)) (node (lf 125355869642914) (lf 126450683002891) (lf 125355869642914) (lf 125355869642914)) (node (lf 13624713411) (lf 8043681236124437119030) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 8781397851398063046664) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879456905) (lf 3391835) (lf 11879456905) (lf 11879456905)) (node (lf 1351106279510458380) (lf 8412535038512355262492) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5973352521) (lf 8265060184905422045248) (lf 5973352521) (lf 5973352521)) (node (lf 991305) (lf 7453250294686092181516) (lf 991305) (lf 991305))) (node (node (lf 14564139169) (lf 1026906486276390940) (lf 14564139169) (lf 14564139169)) (node (lf 3959857203) (lf 918844280247222312) (lf 3959857203) (lf 3959857203)) (node (lf 1062963875027697860) (lf 1117015860944044118) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1728691) (lf 7453340374375221149722) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597603) (lf 3326223) (lf 882809992917844030) (lf 1597603)) (node (lf 10625612834976808796176) (lf 900825483422728203) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732417495893667069982) (lf 1116994970222805044) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136904298930377) (lf 5534653800828964536328) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 95118293049477) (lf 3473723) (lf 95118293049477) (lf 95118293049477)) (node (lf 127005875364007) (lf 1026943869403299936) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571876035) (lf 8412697182392592056374) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442787) (lf 7674701293364533772296) (lf 15772442787) (lf 15772442787))) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (node (lf 130304007577741) (lf 8412634117704157593628) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 9150620994035402981440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411962027) (lf 6272640663966070390804) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 85232590957989897477251082) (lf 109960491499560) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 30239992635415) (lf 125351037157416) (lf 30239992635415) (lf 30239992635415)) (node (lf 13893198023) (lf 8486529217773582450784) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 7674638256163890004000) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 7969885257028256448574) (lf 13221568645)) (node (lf 15100813457) (lf 109960223178824) (lf 15100813457) (lf 15100813457)) (node (lf 12819292335) (lf 1053954470104891444) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 7674512142180183867400) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81605370723245044590002182) (lf 3195205) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10920688686960707141640) (lf 1117018059967332363) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 47834058006599) (lf 9150449853951027707962) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 6493920523659648335884) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 7449468971) (lf 94563771711528) (lf 7449468971) (lf 7449468971)) (node (lf 120410282221763) (lf 9150566955237920948296) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960551) (lf 855785094336987158) (lf 7449960551) (lf 7449960551))) (node (node (lf 18143888236557) (lf 837764092583575563) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642742935) (lf 1117019159478976552) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085573325) (lf 720652914447876108) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941693) (lf 909828290805055524) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 12013887651) (lf 1117002668079775816) (lf 12013887651) (lf 12013887651)) (node (lf 106115288670369) (lf 1117019159478976564) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 7674566185375712411656) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 3457357) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 1008892084880736284) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120453701) (lf 9150566947541339553850) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 7453178237092054122508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12416376981) (lf 3383707) (lf 12416376981) (lf 12416376981)) (node (lf 35737416605737) (lf 100061329932328) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535388872717) (lf 9150566957436944203852) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 6272640667264605274138) (lf 958547) (lf 958547))) (node (node (lf 88521223348365) (lf 105557411659787) (lf 88521223348365) (lf 88521223348365)) (node (lf 11585104751532957909034) (lf 9150449846254446313516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728707) (lf 909811795379175450) (lf 1728707) (lf 1728707)) (node (lf 17249018049) (lf 909828290939273254) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 7674737338654227218470) (lf 90117)) (node (lf 846764701413228692) (lf 126450682724363) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103916399583387) (lf 8412616112101741101100) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564352149) (lf 972865488697360416) (lf 14564352149) (lf 14564352149))) (node (node (lf 9740205152083120300038) (lf 3162411) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 55528894275619) (lf 1026932871938015243) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595545760) (lf 9150422830154240180278) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401323098144) (lf 828752500516749320) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 2214731785) (lf 3244369) (lf 2214731785) (lf 2214731785)) (node (lf 6862972516324592599178) (lf 8412490002516081475612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416071) (lf 9150620990736868098106) (lf 5436416071) (lf 5436416071)) (node (lf 991335) (lf 7305631306099873546252) (lf 991335) (lf 991335))) (node (node (lf 12416376969) (lf 126452897726475) (lf 12416376969) (lf 12416376969)) (node (lf 91880723694654925561987088) (lf 900822184887795752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12249052440094493409292) (lf 8486529206778466173004) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1007699) (lf 828755800259641370) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1335429) (lf 3178765) (lf 8781541985277836836906) (lf 1335429)) (node (lf 12819095707) (lf 900822184887795719) (lf 12819095707) (lf 12819095707)) (node (lf 864795044787617948) (lf 9150620983040286703660) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 66526963769431) (lf 107764488560708) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 42333143932933) (lf 3391797) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368103) (lf 1008926169741606923) (lf 1368103) (lf 1368103)) (node (lf 15235342531) (lf 8265060179407863906358) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 828759097586614280) (lf 7181475939) (lf 7181475939))) (node (node (lf 7674638256168252833928) (lf 3318163) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 8412580074508629049372) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125765) (lf 1116998268757917760) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076604459) (lf 936849886958714892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 972878684649324680) (lf 1116978478555529244) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12282388627) (lf 1035937872303685672) (lf 12282388627) (lf 12282388627)) (node (lf 1695823) (lf 1117021358502264918) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 7305649331493499338784) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 2483101701) (lf 3162391) (lf 1071961177267748926) (lf 2483101701)) (node (lf 106113677910173) (lf 1026926277217255488) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 918844280247222324) (lf 12953575611) (lf 12953575611)) (node (lf 51133398278219) (lf 6272523563778688778248) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 7527046280383705464964) (lf 3277119) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8486322024707295297670) (lf 1053965467167572064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 8486511180285328752694) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134604253569890156580) (lf 7969885227341442498568) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707655931444491223180) (lf 8412697168098940895260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 50033081294923) (lf 8633995070778330677320) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071986469458493610) (lf 7674737328758622568468) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 120407060603027) (lf 125353386082344) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091763) (lf 1035947767908483112) (lf 105015777091763) (lf 105015777091763)) (node (lf 1958095) (lf 8634112179761805312100) (lf 1958095) (lf 1958095)) (node (lf 140754200477880) (lf 7305766425083811184672) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 8781587036667273412678) (lf 13221666949)) (node (lf 2617548835) (lf 1008916274136809483) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 1008926169741606964) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321741) (lf 7674521149379438624776) (lf 6510321741) (lf 6510321741))) (node (node (lf 1695889) (lf 3211591) (lf 1695889) (lf 1695889)) (node (lf 32438747488291) (lf 1117019160754192486) (lf 32438747488291) (lf 32438747488291)) (node (lf 98531217821732469624815622) (lf 8486403096093294919738) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526599) (lf 7453151215494289850380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10256632915856606773254) (lf 3506553) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879702695) (lf 1116987273641295912) (lf 11879702695) (lf 11879702695)) (node (lf 129207314768067) (lf 8486529204579442917448) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943791) (lf 7969885235038023893014) (lf 16040943791) (lf 16040943791))) (node (node (lf 51129505521677) (lf 94563771711499) (lf 51129505521677) (lf 51129505521677)) (node (lf 9076653869361651925142) (lf 1116987273641361452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085524113) (lf 101164466003980) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248936127) (lf 6494019617145101828134) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 8781587019075087368230) (lf 155655)) (node (lf 1302559) (lf 136347495333899) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 9150503889449974857772) (lf 102816351084699) (lf 102816351084699)) (node (lf 14497235092) (lf 101166210834470) (lf 14497235092) (lf 14497235092))) (node (node (lf 1138699) (lf 3309867) (lf 1138699) (lf 1138699)) (node (lf 29140078338053) (lf 1117004865827602439) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 8043645207327418089526) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 6272640657369000624136) (lf 15101272273) (lf 15101272273))) (node (node (lf 5436088337) (lf 3424599) (lf 5436088337) (lf 5436088337)) (node (lf 8633913991695749628042) (lf 1008892084880834588) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 4899528713) (lf 8043681241621995257920) (lf 4899528713) (lf 4899528713)) (node (lf 6912811049) (lf 7453223273088327909388) (lf 6912811049) (lf 6912811049))) (node (node (lf 12416458901) (lf 774704900767711243) (lf 12416458901) (lf 12416458901)) (node (lf 105564995961004) (lf 1116994970222805032) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871749) (lf 9150639015030982262860) (lf 130305886871749) (lf 130305886871749)) (node (lf 679987) (lf 7453250302382673575962) (lf 679987) (lf 679987)))) (node (node (node (lf 1335431) (lf 3293453) (lf 909828291610361904) (lf 1335431)) (node (lf 1564831) (lf 918836583665713163) (lf 1564831) (lf 1564831)) (node (lf 35738356244511) (lf 1008906378532012084) (lf 35738356244511) (lf 35738356244511)) (node (lf 1549304248486510664) (lf 130854232744046) (lf 1549304248486510664) (lf 1549304248486510664))) (node (node (lf 81000833945388945089052676) (lf 3522869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88858040197222780681601030) (lf 1026940571136852058) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 981884780365398070) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 7969786148149640167432) (lf 15772459235) (lf 15772459235))) (node (node (lf 3422724115) (lf 3473761) (lf 3422724115) (lf 3422724115)) (node (lf 130303739125925) (lf 8043681221830785957916) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125705) (lf 9150566950839874437184) (lf 119310502125705) (lf 119310502125705)) (node (lf 13355992209000575352874) (lf 7969885229540465754124) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 32437673631771) (lf 94567328481320) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387137825643986964) (lf 981896874993221672) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5302214727) (lf 9150593986731289870426) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 828753601639006240) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630618117) (lf 3293463) (lf 972885284000301124) (lf 4630618117)) (node (lf 10805813393) (lf 1035933474257109003) (lf 10805813393) (lf 10805813393)) (node (lf 12953575599) (lf 1026930672914726964) (lf 12953575599) (lf 12953575599)) (node (lf 12765696388745191374874) (lf 7453115184498247565320) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 253969) (lf 3408193) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 1117015861950873696) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369609413) (lf 8634103147273783115830) (lf 15369609413) (lf 15369609413)) (node (lf 130307497435301) (lf 7969930263337716285448) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10182836931262867980292) (lf 3482023) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1433647) (lf 8486529180390187106332) (lf 1433647) (lf 1433647)) (node (lf 58829979623499) (lf 1035937872303800392) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 7305631311597431685142) (lf 15906726093) (lf 15906726093))) (node (node (lf 120409073868947) (lf 126450682626059) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 1035951066443415592) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750395977) (lf 747672312786239496) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007723) (lf 8781587015776552484896) (lf 1007723) (lf 1007723)))) (node (node (node (lf 188423) (lf 3277089) (lf 188423) (lf 188423)) (node (lf 11208532131) (lf 1035937874518523976) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 1026943867054456884) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843419) (lf 7305604282303086018568) (lf 1843419) (lf 1843419))) (node (node (lf 1302663) (lf 3342663) (lf 1302663) (lf 1302663)) (node (lf 90068884478223274941366282) (lf 1117021359777448042) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007486189767) (lf 8265060181606887161914) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 6051225687487578062860) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517546408279781031942) (lf 3375485) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 119852807651368) (lf 12819226795) (lf 12819226795)) (node (lf 8634058123378647646346) (lf 9150620998433449492552) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 909393) (lf 7453205266386399789082) (lf 909393) (lf 909393))) (node (node (lf 10478164980977407000588) (lf 1035922479140667403) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526455) (lf 8412535047308448284716) (lf 12953526455) (lf 12953526455)) (node (lf 1008921229322190992) (lf 101165002874900) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023615) (lf 828759099599880230) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 7305703380186586021930) (lf 548875)) (node (lf 2080595991) (lf 918834388870463542) (lf 2080595991) (lf 2080595991)) (node (lf 846779546229620890) (lf 8412697176895033917484) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 48934106587207) (lf 909820591472197674) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 614411) (lf 3457325) (lf 614411) (lf 614411)) (node (lf 125905692565667) (lf 123154362794070) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570650179) (lf 9150449851752004452406) (lf 5570650179) (lf 5570650179)) (node (lf 15101206689) (lf 7305658325498614562824) (lf 15101206689) (lf 15101206689))) (node (node (lf 11879456909) (lf 3277145) (lf 11879456909) (lf 11879456909)) (node (lf 24741897609229) (lf 7379517370382741323804) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286981) (lf 8633977051981774651456) (lf 5973286981) (lf 5973286981)) (node (lf 8121000009) (lf 7453232280287582666764) (lf 8121000009) (lf 8121000009))) (node (node (lf 14564139157) (lf 900805696709787676) (lf 14564139157) (lf 14564139157)) (node (lf 105564995944592) (lf 1026926274868150312) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724033677) (lf 1026943867054456918) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 7453277323980437848090) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597579) (lf 3244303) (lf 7453340386469849055280) (lf 1597579)) (node (lf 35736342732817) (lf 1116994970222805003) (lf 35736342732817) (lf 35736342732817)) (node (lf 34638576148511) (lf 900822184887795764) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711885001) (lf 972891876573773904) (lf 16711885001) (lf 16711885001))) (node (node (lf 95118293082253) (lf 3359035) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952352403462) (lf 1117012563415990362) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1053942375477067830) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 972878683709308936) (lf 15504007363) (lf 15504007363))) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 9150485866255372320796) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 8486529200181396406336) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307900334283) (lf 7674539170375017906196) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 50031738707987) (lf 105562176487464) (lf 50031738707987) (lf 50031738707987)) (node (lf 1387172460461588500) (lf 1117004865827602472) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14027448519) (lf 8634112174264247173210) (lf 14027448519) (lf 14027448519)) (node (lf 16712130743) (lf 7305676353091263610912) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9463472261) (lf 3244315) (lf 936859785516154954) (lf 9463472261)) (node (lf 123705863938193) (lf 1116998268757737483) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325111) (lf 981896874993221684) (lf 12819325111) (lf 12819325111)) (node (lf 14698569931) (lf 5903624711100845686792) (lf 14698569931) (lf 14698569931))) (node (node (lf 385055) (lf 3522881) (lf 385055) (lf 385055)) (node (lf 3288670245) (lf 1053967664244621323) (lf 3288670245) (lf 3288670245)) (node (lf 8412634141899923931268) (lf 9150639002936354357302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062975421309026468) (lf 6051198665889813790732) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10537312403) (lf 3424627) (lf 10537312403) (lf 10537312403)) (node (lf 7449485359) (lf 9150638988642703196188) (lf 7449485359) (lf 7449485359)) (node (lf 99740291233317385855918090) (lf 8412697192288196706376) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 7010555464011580047382) (lf 15906480301) (lf 15906480301))) (node (node (lf 8043618172539877081226) (lf 136348770959400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642841255) (lf 1053967664244621352) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510223433) (lf 666609718516678668) (lf 6510223433) (lf 6510223433)) (node (lf 208915397509212) (lf 828759099465662500) (lf 208915397509212) (lf 208915397509212)))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 1117002666804314119) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744801) (lf 1035953265466703924) (lf 141300197744801) (lf 141300197744801)) (node (lf 1794255) (lf 6125039683181291503624) (lf 1794255) (lf 1794255))) (node (node (lf 1695903) (lf 3293515) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 918820090991149084) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035941177416278150) (lf 8265123232001670463546) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071983720075411622) (lf 828747003226963980) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 819742003734659206) (lf 3473789) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16040583343) (lf 128649974415400) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921869) (lf 8265123241897275113548) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317522141232) (lf 6493992588950267789338) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 86322065875085) (lf 1116987273641295883) (lf 86322065875085) (lf 86322065875085)) (node (lf 136352328261814) (lf 9150422824656682041388) (lf 136352328261814) (lf 136352328261814)) (node (lf 6107619411) (lf 765696607303057434) (lf 6107619411) (lf 6107619411)) (node (lf 2105569) (lf 855785095410728998) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 936849888971980842) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 1053942377691824182) (lf 10805829783) (lf 10805829783)) (node (lf 12685107357) (lf 8634085127377715462188) (lf 12685107357) (lf 12685107357)) (node (lf 12618104419557713788950) (lf 855780694075883568) (lf 12618104419557713788950) (lf 12618104419557713788950))) (node (node (lf 1663115) (lf 3244337) (lf 1663115) (lf 1663115)) (node (lf 1026915284114751620) (lf 128652189450326) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14161584323) (lf 8265042165009354391606) (lf 14161584323) (lf 14161584323)) (node (lf 141302345375905) (lf 6494019600652427411464) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14026940553) (lf 3440987) (lf 14026940553) (lf 14026940553)) (node (lf 1351104630041640972) (lf 8486322014807327686684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933703852041) (lf 8412634137495366893632) (lf 48933703852041) (lf 48933703852041)) (node (lf 991273) (lf 828759097855049740) (lf 991273) (lf 991273))) (node (node (lf 14564139145) (lf 1035913683047514123) (lf 14564139145) (lf 14564139145)) (node (lf 3557187603) (lf 109956934729768) (lf 3557187603) (lf 3557187603)) (node (lf 936861435992506508) (lf 1035953265466703958) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135255098540210) (lf 7453376403172240179226) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 891817192172601406) (lf 7158066364012550996100)) (node (lf 10625756950164884652048) (lf 918839882200645639) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11732412989545260630046) (lf 900825483422728244) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101272265) (lf 5682227753418909384712) (lf 15101272265) (lf 15101272265))) (node (node (lf 112710479093893) (lf 3506491) (lf 112710479093893) (lf 112710479093893)) (node (lf 819750800901554310) (lf 1026943867054456843) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758931139) (lf 8486484158687564480566) (lf 13758931139) (lf 13758931139)) (node (lf 8634112179769926238370) (lf 7305793433487435923464) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 12013723795) (lf 3441003) (lf 12013723795) (lf 12013723795)) (node (lf 103915460010125) (lf 9150503880653881835548) (lf 103915460010125) (lf 103915460010125)) (node (lf 972888033719779464) (lf 9150639008433912496192) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407411765419) (lf 828753600833699860) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 85232590957989897410068490) (lf 112155286634507) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 126450683002920) (lf 34638307581975) (lf 34638307581975)) (node (lf 1695947) (lf 8634103170363527299168) (lf 1695947) (lf 1695947)) (node (lf 2039929) (lf 8781442900588476366880) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 7674737355146901635140) (lf 10000375941)) (node (lf 15101075617) (lf 109960491614280) (lf 15101075617) (lf 15101075617)) (node (lf 12819292319) (lf 1117004865827602484) (lf 12819292319) (lf 12819292319)) (node (lf 120410617757850) (lf 7969660047360073564168) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1187979) (lf 3227973) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 1117018061242564708) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 900822185827434554) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927719) (lf 828743704692031500) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537312389) (lf 3375481) (lf 10537312389) (lf 10537312389)) (node (lf 4228243495) (lf 981879282806915112) (lf 4228243495) (lf 4228243495)) (node (lf 129206375243971) (lf 8412724213885960978504) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449927727) (lf 882806692101259286) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944730714125) (lf 864785690750451723) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322647) (lf 1117021358502264872) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709085573321) (lf 738667312957390860) (lf 123709085573321) (lf 123709085573321)) (node (lf 17181802684) (lf 1071957877390688292) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 9740061023700435124228) (lf 3260711) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15235113123) (lf 981896874993221643) (lf 15235113123) (lf 15235113123)) (node (lf 141300197695665) (lf 1117021358502264884) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332555800609) (lf 7969714090555602108424) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1140957193) (lf 3490125) (lf 1140957193) (lf 1140957193)) (node (lf 102816082649251) (lf 1026906483658653724) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964805) (lf 8412724206189379584058) (lf 48933166964805) (lf 48933166964805)) (node (lf 843877) (lf 7674539165976971395084) (lf 843877) (lf 843877))) (node (node (lf 14563860629) (lf 85771235328007) (lf 14563860629) (lf 14563860629)) (node (lf 3288703017) (lf 1008906378532012072) (lf 3288703017) (lf 3288703017)) (node (lf 51132727140365) (lf 8412724216084984234060) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007735) (lf 828753601236353050) (lf 1007735) (lf 1007735))) (node (node (lf 103914654638229) (lf 109960223064116) (lf 103914654638229) (lf 103914654638229)) (node (lf 11585104751532957909018) (lf 7527172396562072010796) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728659) (lf 936833393143447578) (lf 1728659) (lf 1728659)) (node (lf 17248821441) (lf 936849888703545382) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 7969885243834116915238) (lf 155653)) (node (lf 846764701413228684) (lf 128649974415371) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105015911276715) (lf 8633977040986658373676) (lf 105015911276715) (lf 105015911276715)) (node (lf 14161584277) (lf 792723702222815268) (lf 14161584277) (lf 14161584277))) (node (node (lf 13490004101) (lf 3195179) (lf 13490004101) (lf 13490004101)) (node (lf 29140078370853) (lf 1035940071326973963) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595480224) (lf 7379562420672666271798) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401323032608) (lf 7305649318299359805448) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 3288473609) (lf 3260753) (lf 3288473609) (lf 3288473609)) (node (lf 8633859947400709554314) (lf 9150359765465805717532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 9150639005135377612858) (lf 44535120453641) (lf 44535120453641)) (node (lf 843849) (lf 7453205258689818394636) (lf 843849) (lf 843849))) (node (node (lf 14563860617) (lf 136348770959367) (lf 14563860617) (lf 14563860617)) (node (lf 106114751783085) (lf 102260353220648) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 8634103159368411021388) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007667) (lf 7010528444612839030810) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1597573) (lf 3195149) (lf 7674755355251759988778) (lf 1597573)) (node (lf 1302683) (lf 900822189115768890) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 9150638997438796218412) (lf 1564735) (lf 1564735)) (node (lf 66526426882121) (lf 108864000188486) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 42334217674757) (lf 3424565) (lf 42334217674757) (lf 42334217674757)) (node (lf 30239321546787) (lf 1008926172627337306) (lf 30239321546787) (lf 30239321546787)) (node (lf 14161633475) (lf 8412634131997808754742) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 7010555456314998652936) (lf 7181492323) (lf 7181492323))) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 130304007577771) (lf 9150449837458353291292) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514274869385) (lf 8265123235300205346880) (lf 110514274869385) (lf 110514274869385)) (node (lf 58830516477995) (lf 7453340366678639755276) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 972878685320429704) (lf 1116978477548142603) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12550824099) (lf 1053952271081603112) (lf 12550824099) (lf 12550824099)) (node (lf 5436465227) (lf 8412724223781565628506) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 7969732118148251156512) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 4630585349) (lf 3211543) (lf 891820490707484740) (lf 4630585349)) (node (lf 123705863954589) (lf 1026926274868150283) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691372719) (lf 109956934729780) (lf 106115691372719) (lf 106115691372719)) (node (lf 51133398212635) (lf 6493884492663606050824) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 7527046286980976582794) (lf 3309887) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26940786663461) (lf 1053965465221333003) (lf 26940786663461) (lf 26940786663461)) (node (lf 15369576645) (lf 8634085132875273601078) (lf 15369576645) (lf 15369576645)) (node (lf 130307497681093) (lf 8781541966586139164680) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486540) (lf 9150566931048665137180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 58829174317131) (lf 9150503904843137646664) (lf 58829174317131) (lf 58829174317131)) (node (lf 1062978719843958954) (lf 7674755343157132083220) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 120409073885339) (lf 125351036780555) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107957927) (lf 1053962166686400552) (lf 101717107957927) (lf 101717107957927)) (node (lf 1712209) (lf 9150621013826612281444) (lf 1712209) (lf 1712209)) (node (lf 1153058410315055288) (lf 7305793446681575456800) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 13221798021) (lf 3178785) (lf 8781623065464292442182) (lf 13221798021)) (node (lf 2885984291) (lf 1008916277022687304) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028256) (lf 1026940568519524404) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510321693) (lf 5903651732698609958920) (lf 6510321693) (lf 6510321693))) (node (node (lf 1302667) (lf 3227975) (lf 1302667) (lf 1302667)) (node (lf 58827831894059) (lf 1117021358502264839) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217821735768226848774) (lf 8633977048683239768122) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 7674512144379207122956) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10256777031044682629126) (lf 3539321) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819243183) (lf 105557411659816) (lf 12819243183) (lf 12819243183)) (node (lf 8043708269824413548682) (lf 8634103157169387765832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 6272613645666841002010) (lf 16040911055) (lf 16040911055))) (node (node (lf 51129237020685) (lf 981879282806915083) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076626847213796245654) (lf 7379517379178834346028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229322191048) (lf 909804098797781004) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105535) (lf 828755801064947750) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 548871) (lf 3449251) (lf 828759099868315690) (lf 548871)) (node (lf 2214846491) (lf 136348770959412) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221098) (lf 1026915279752052780) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 118761350267028) (lf 936839990213214246) (lf 118761350267028) (lf 118761350267028))) (node (node (lf 106507) (lf 3375405) (lf 106507) (lf 106507)) (node (lf 55528894341157) (lf 1117004866834595916) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 8265006136212335362102) (lf 4765294659) (lf 4765294659)) (node (lf 17248821465) (lf 6494001586253917896712) (lf 17248821465) (lf 17248821465))) (node (node (lf 5436219409) (lf 3490135) (lf 5436219409) (lf 5436219409)) (node (lf 1417261) (lf 1026906483658752028) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 8265042170506912530496) (lf 48933703852101) (lf 48933703852101)) (node (lf 991333) (lf 6272640659568023879692) (lf 991333) (lf 991333))) (node (node (lf 14563942549) (lf 85771235524636) (lf 14563942549) (lf 14563942549)) (node (lf 97318457409680) (lf 900825483422728232) (lf 97318457409680) (lf 97318457409680)) (node (lf 112713566560397) (lf 1026940568519524438) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 7674611231267590848538) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597575) (lf 3326221) (lf 936849889374634032) (lf 1597575)) (node (lf 1318945) (lf 1026922976333217803) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 1026920777309929524) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272265) (lf 909831586185822270) (lf 15101272265) (lf 15101272265))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811084653856798556166) (lf 1035947767908483083) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55530505183301) (lf 1008906378532274230) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 882806691161735176) (lf 15369789635) (lf 15369789635))) (node (node (lf 5570207763) (lf 3490145) (lf 5570207763) (lf 5570207763)) (node (lf 103915460059277) (lf 8265042150715703230492) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311039013061) (lf 8412724209487914467392) (lf 119311039013061) (lf 119311039013061)) (node (lf 13355992207350703931434) (lf 7674755338759085572108) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 32437539397651) (lf 3489988619) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387172460461703204) (lf 1008918473160097832) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7449731147) (lf 8486529214475047567450) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7305658338692754096160) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483200005) (lf 3326231) (lf 936857586492899398) (lf 2483200005)) (node (lf 12953329821) (lf 1035933476740448320) (lf 12953329821) (lf 12953329821)) (node (lf 12953575583) (lf 1053952271081603124) (lf 12953575583) (lf 12953575583)) (node (lf 12765696388745191309338) (lf 7674476113383164837896) (lf 12765696388745191309338) (lf 12765696388745191309338))) (node (node (lf 385041) (lf 3440961) (lf 385041) (lf 385041)) (node (lf 3288670247) (lf 1117015860944044043) (lf 3288670247) (lf 3288670247)) (node (lf 13758931077) (lf 9150611981338590085174) (lf 13758931077) (lf 13758931077)) (node (lf 129757741859012) (lf 5534689831825006821388) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1243008891726479364) (lf 3539313) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3288719403) (lf 8634103132980131954716) (lf 3288719403) (lf 3288719403)) (node (lf 58829979639883) (lf 1053952271081717832) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726061) (lf 828753600967917590) (lf 15906726061) (lf 15906726061))) (node (node (lf 6862900449933387776138) (lf 126453166161960) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 101717107859607) (lf 1053965465221333032) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436448841) (lf 101164197568520) (lf 5436448841) (lf 5436448841)) (node (lf 1007707) (lf 6494001601647080685604) (lf 1007707) (lf 1007707)))) (node (node (node (lf 319495) (lf 3326241) (lf 319495) (lf 319495)) (node (lf 11476967587) (lf 1035937872303685643) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 1035951066443415604) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101288607) (lf 7674539163777948139528) (lf 15101288607) (lf 15101288607))) (node (node (lf 1433735) (lf 3162443) (lf 1433735) (lf 1433735)) (node (lf 90068884532267570048622602) (lf 774704900767809564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927851487757353094) (lf 9150503897146556252218) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805189808295) (lf 6125012663782550487052) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12282159251) (lf 3391869) (lf 12282159251) (lf 12282159251)) (node (lf 16040452267) (lf 123151745187880) (lf 16040452267) (lf 16040452267)) (node (lf 8634058124478159274122) (lf 9150639012831959007304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 909361) (lf 7674566195271317061658) (lf 909361) (lf 909361))) (node (node (lf 10478164982626875768844) (lf 1035922481624170540) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 136902151184567) (lf 8486322023603420708908) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008921229322158224) (lf 101165137092630) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1958079) (lf 7010555472807673069606) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 7453277332776530870314) (lf 286739)) (node (lf 4228112411) (lf 100064886964278) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 8634058105779951190060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 48934106488855) (lf 936842189236469802) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1155211) (lf 3506477) (lf 1155211) (lf 1155211)) (node (lf 125905692565637) (lf 125351037157387) (lf 125905692565637) (lf 125905692565637)) (node (lf 6644392003) (lf 7527172402059630149686) (lf 6644392003) (lf 6644392003)) (node (lf 17248821409) (lf 7674593206973476683784) (lf 17248821409) (lf 17248821409))) (node (node (lf 14026940557) (lf 3342681) (lf 14026940557) (lf 14026940557)) (node (lf 26941055082509) (lf 7527091322972686172188) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 9150485886046581620800) (lf 48933166948361) (lf 48933166948361)) (node (lf 8120999977) (lf 6494019602851450667020) (lf 8120999977) (lf 8120999977))) (node (node (lf 12416458889) (lf 918820095219302428) (lf 12416458889) (lf 12416458889)) (node (lf 1466419) (lf 1035933474257109032) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1035951066443415638) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 855785094605422618) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335443) (lf 3260687) (lf 7674737344151785357360) (lf 1335443)) (node (lf 53330676293661) (lf 1116994971498381370) (lf 53330676293661) (lf 53330676293661)) (node (lf 96111964126363120197550110) (lf 102260353220660) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1777865) (lf 972891876976427088) (lf 1777865) (lf 1777865))) (node (node (lf 112710479126669) (lf 3391803) (lf 112710479126669) (lf 112710479126669)) (node (lf 100617059360931) (lf 1117012562409111563) (lf 100617059360931) (lf 100617059360931)) (node (lf 11953940559313576148996) (lf 1116992771199778870) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007331) (lf 7305766411889671651336) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013707411) (lf 3506533) (lf 12013707411) (lf 12013707411)) (node (lf 130304007577765) (lf 8043699236229295472668) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211819716) (lf 8634103152771341254720) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130307900137643) (lf 828750302298767380) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 85231410240267290920763402) (lf 105557411561483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 119852807929896) (lf 1499191) (lf 1499191)) (node (lf 1712335) (lf 9150621008329054142554) (lf 1712335) (lf 1712335)) (node (lf 2023655) (lf 7453250305681208459296) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10000343173) (lf 3277083) (lf 1071971072872398928) (lf 10000343173)) (node (lf 123708011454621) (lf 1116998270033264704) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 1008918473160097844) (lf 12819325103) (lf 12819325103)) (node (lf 14698569883) (lf 828743704423596040) (lf 14698569883) (lf 14698569883))) (node (node (lf 647199) (lf 3547567) (lf 647199) (lf 647199)) (node (lf 2751766537) (lf 1117018059967332359) (lf 2751766537) (lf 2751766537)) (node (lf 1630279) (lf 7379562422871689527354) (lf 1630279) (lf 1630279)) (node (lf 129757741613220) (lf 6124985642184786214924) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 10537312389) (lf 3506547) (lf 10537312389) (lf 10537312389)) (node (lf 3154468903) (lf 94561490010152) (lf 3154468903) (lf 3154468903)) (node (lf 99740291233317385788735498) (lf 8486484168583169130568) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1067481769849749676) (lf 7305703369191469744150) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1286173) (lf 94561490010123) (lf 1286173) (lf 1286173)) (node (lf 105015642841239) (lf 1117018059967332392) (lf 105015642841239) (lf 105015642841239)) (node (lf 101553310987325458780586000) (lf 666609718919331852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105581) (lf 7969786163542802956324) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1368199) (lf 3162407) (lf 1368199) (lf 1368199)) (node (lf 12013854883) (lf 1117002667811340360) (lf 12013854883) (lf 12013854883)) (node (lf 106115557171377) (lf 1053967664244621364) (lf 106115557171377) (lf 106115557171377)) (node (lf 1794207) (lf 6493974564656153624584) (lf 1794207) (lf 1794207))) (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 85767678656540) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177349128326) (lf 8412697184591615311930) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108012517094375590) (lf 7231817308207136849932) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10805764245) (lf 3506557) (lf 10805764245) (lf 10805764245)) (node (lf 1450033) (lf 136347495333928) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 8412697194487219961932) (lf 42336231399437) (lf 42336231399437)) (node (lf 974965) (lf 828752501724708890) (lf 974965) (lf 974965))) (node (node (lf 103914386186389) (lf 1116987274916986924) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 7379562415175108132908) (lf 1531963) (lf 1531963)) (node (lf 5839151123) (lf 891797396467007514) (lf 5839151123) (lf 5839151123)) (node (lf 2105537) (lf 882806693175001126) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 7453367404769078444074) (lf 1106053)) (node (lf 12819112095) (lf 1116992771199516683) (lf 12819112095) (lf 12819112095)) (node (lf 12953559213) (lf 9150593961442522431532) (lf 12953559213) (lf 12953559213)) (node (lf 12618104419007622332438) (lf 909823889604427824) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 1155085) (lf 3260721) (lf 1155085) (lf 1155085)) (node (lf 125355399856260) (lf 136348502523990) (lf 125355399856260) (lf 125355399856260)) (node (lf 15235326147) (lf 8633977046484216512566) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214162190496) (lf 7010528434717234380808) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 11879587985) (lf 3473755) (lf 11879587985) (lf 11879587985)) (node (lf 1351106279510409228) (lf 9150404801462079504412) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436416009) (lf 9150503900445091135552) (lf 5436416009) (lf 5436416009)) (node (lf 598057) (lf 7453277316283856453644) (lf 598057) (lf 598057))) (node (node (lf 828750302433935496) (lf 1053928081825431563) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 3959873587) (lf 981894675969933352) (lf 3959873587) (lf 3959873587)) (node (lf 1062963875027697804) (lf 1053967664244621398) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 991349) (lf 7674737332057157451802) (lf 991349) (lf 991349)))) (node (node (node (lf 1089541) (lf 3195157) (lf 909831590682116158) (lf 1089541)) (node (lf 87046201075363972919820304) (lf 918839882200645643) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405495) (lf 1008911876090232884) (lf 106115691405495) (lf 106115691405495)) (node (lf 16711950553) (lf 5903588682303826657288) (lf 16711950553) (lf 16711950553))) (node (node (lf 112711552966797) (lf 3522875) (lf 112711552966797) (lf 112711552966797)) (node (lf 1035923583015338118) (lf 1026943869671735392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840311491) (lf 8634058111277509328950) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 3457387) (lf 14161207443) (lf 14161207443)) (node (lf 130303739076749) (lf 1026906483659030556) (lf 130303739076749) (lf 130303739076749)) (node (lf 972891882211819656) (lf 918844280918343752) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 129207851638955) (lf 7305658332095684329492) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 102815008792731) (lf 119852807553035) (lf 102815008792731) (lf 102815008792731)) (node (lf 65425170161703) (lf 136347495612456) (lf 65425170161703) (lf 65425170161703)) (node (lf 16040714443) (lf 9150612004428334268512) (lf 16040714443) (lf 16040714443)) (node (lf 8121147481) (lf 882806692772347936) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 7969885260326791331908) (lf 11074117765)) (node (lf 123708011454609) (lf 981894678989979720) (lf 123708011454609) (lf 123708011454609)) (node (lf 7084410014100092207262) (lf 125351037157428) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510321755) (lf 6051207670890045292552) (lf 6510321755) (lf 6510321755))) (node (node (lf 1187975) (lf 3260741) (lf 1187975) (lf 1187975)) (node (lf 32438747504683) (lf 1053968763756265483) (lf 32438747504683) (lf 32438747504683)) (node (lf 56630687883331) (lf 8043681238323460374586) (lf 56630687883331) (lf 56630687883331)) (node (lf 6912794663) (lf 7010429357724455305228) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 1026915279751708712) (lf 7449468967) (lf 7449468967)) (node (lf 129207314784459) (lf 8486511190180933402696) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503516619794991923246) (lf 972878684648833046) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 51129237069837) (lf 900814492534374444) (lf 51129237069837) (lf 51129237069837)) (node (lf 135801968320663) (lf 900814488306352172) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709085556937) (lf 765688910319009804) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105591) (lf 7969849213937586257956) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9740205138888510980100) (lf 3309863) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8338730055520019054755) (lf 981896878281670732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197630113) (lf 7379535399074901999670) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332555735073) (lf 6125057697579801018376) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 2214731789) (lf 3539277) (lf 2214731789) (lf 2214731789)) (node (lf 129204361715875) (lf 1035913683047612444) (lf 129204361715875) (lf 129204361715875)) (node (lf 4899528773) (lf 9150593969139103825978) (lf 4899528773) (lf 4899528773)) (node (lf 8121016421) (lf 7969687071156861091852) (lf 8121016421) (lf 8121016421))) (node (node (lf 10805764233) (lf 9060024331) (lf 10805764233) (lf 10805764233)) (node (lf 4362477613) (lf 1026920777309929512) (lf 4362477613) (lf 4362477613)) (node (lf 12249052440094493458500) (lf 8486511192379956658252) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 974947) (lf 7305658335394219212826) (lf 974947) (lf 974947))) (node (node (lf 103914654638221) (lf 119856096297012) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104749883086422042) (lf 900814489246040108) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14698569923) (lf 792721503199559712) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 972878685722574886) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 8781541983078813581350) (lf 286725)) (node (lf 846763051944411276) (lf 136347495333895) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911276699) (lf 9150485875051465343020) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564237461) (lf 792723702625468452) (lf 14564237461) (lf 14564237461))) (node (node (lf 13490069641) (lf 3244331) (lf 13490069641) (lf 13490069641)) (node (lf 55528357437477) (lf 1035940073810214988) (lf 55528357437477) (lf 55528357437477)) (node (lf 9445602264933327044768) (lf 7527136373262611120182) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401054597152) (lf 7453223270889304653832) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 5435957257) (lf 3342673) (lf 5435957257) (lf 5435957257)) (node (lf 8633913991695816810634) (lf 900805692213329948) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5973286983) (lf 7527172407557188288576) (lf 5973286983) (lf 5973286983)) (node (lf 843817) (lf 7674566187574735667212) (lf 843817) (lf 843817))) (node (node (lf 14564139159) (lf 85770966990876) (lf 14564139159) (lf 14564139159)) (node (lf 106114751766673) (lf 1008908577555300392) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323595) (lf 9150611993433217990732) (lf 130306155323595) (lf 130306155323595)) (node (lf 811091) (lf 7231889373497756303386) (lf 811091) (lf 811091)))) (node (node (node (lf 1138823) (lf 3244301) (lf 7969903260431649685546) (lf 1138823)) (node (lf 12819095703) (lf 900822184887795723) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244535) (lf 900819985864507444) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769417) (lf 114361558327376) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 42334217805837) (lf 3473717) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540153895) (lf 1026940570868416602) (lf 56628540153895) (lf 56628540153895)) (node (lf 15235375299) (lf 8486421108292781178934) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 7305703361494888349704) (lf 6913024035) (lf 6913024035))) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 103915460059301) (lf 7527172387765978988572) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311039013063) (lf 8412697187890150195264) (lf 119311039013063) (lf 119311039013063)) (node (lf 13355992209000575549514) (lf 7453376395475658784780) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 972878685320413320) (lf 1116978478823964700) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12550824083) (lf 1117002666804314152) (lf 12550824083) (lf 12550824083)) (node (lf 5436465223) (lf 8486511200076538052698) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 6272640670563140157472) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1409392645) (lf 3227927) (lf 909834889216999492) (lf 1409392645)) (node (lf 12953329823) (lf 1026926277485690944) (lf 12953329823) (lf 12953329823)) (node (lf 106115691372703) (lf 981894675969933364) (lf 106115691372703) (lf 106115691372703)) (node (lf 50033349713947) (lf 7010393326728413020168) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 22542605918217) (lf 1053965467436007520) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 9150593966940080570422) (lf 13490495621) (lf 13490495621)) (node (lf 130307497681061) (lf 7674755336560062316552) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 29139004465171) (lf 3408241) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709974640019669132) (lf 8412724189696705167388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 50032947060803) (lf 981894675970048072) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071985919098699946) (lf 6051225692985136201750) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 102815008776339) (lf 125353654517800) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107957911) (lf 1117012562409111592) (lf 101717107957911) (lf 101717107957911)) (node (lf 5436465229) (lf 9150639028225121796196) (lf 5436465229) (lf 5436465229)) (node (lf 136905708208312) (lf 7674737335355692335136) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1105927) (lf 3211553) (lf 1105927) (lf 1105927)) (node (lf 6644080675) (lf 1026930675263766600) (lf 6644080675) (lf 6644080675)) (node (lf 175926222913568) (lf 1053962166686400564) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241755165) (lf 6493947543058389352456) (lf 6241755165) (lf 6241755165))) (node (node (lf 1433739) (lf 3260743) (lf 1433739) (lf 1433739)) (node (lf 58827831861283) (lf 1117021359509012586) (lf 58827831861283) (lf 58827831861283)) (node (lf 98531217821735768159698950) (lf 9150485882748046737466) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 7969660049559096819724) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10256777044238822162438) (lf 3187075) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16040468655) (lf 109955995041832) (lf 16040468655) (lf 16040468655)) (node (lf 8634004080183119200394) (lf 9150611991234194735176) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 828750302701420570) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164982626875818004) (lf 1008900880973791243) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9076653869361651826838) (lf 819749695953223724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8265082710607389065360) (lf 936825696159399948) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023663) (lf 7305676356389798494246) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 7010555475006696325162) (lf 155659)) (node (lf 2214846487) (lf 900819990092513334) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221082) (lf 1035922479141011500) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14094467220) (lf 792727000757698602) (lf 14094467220) (lf 14094467220))) (node (node (lf 221195) (lf 3391789) (lf 221195) (lf 221195)) (node (lf 55528894275589) (lf 1117004865827602443) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 8412580088802280210486) (lf 5033730115) (lf 5033730115)) (node (lf 15101272225) (lf 828753600028393480) (lf 15101272225) (lf 15101272225))) (node (node (lf 9731940489) (lf 3178841) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131685) (lf 1035913683047710748) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416069) (lf 8412616123096857378880) (lf 5436416069) (lf 5436416069)) (node (lf 827465) (lf 828753600296828940) (lf 827465) (lf 827465))) (node (node (lf 12416360585) (lf 819740903416971292) (lf 12416360585) (lf 12416360585)) (node (lf 864788446912544912) (lf 105558888153128) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871693) (lf 1035947767908483158) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 8781415875692177211418) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1204363) (lf 3162383) (lf 1071957878195994672) (lf 1204363)) (node (lf 35736342749213) (lf 1035930175722176523) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356211743) (lf 1053942375476805684) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711950553) (lf 936857581996605510) (lf 16711950553) (lf 16711950553))) (node (node (lf 81000834017453136398098442) (lf 3424567) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 88859811120682653817520134) (lf 1053962166686400523) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940561512800755778) (lf 1026920777310191670) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15369789603) (lf 891813890416492552) (lf 15369789603) (lf 15369789603))) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 130303739125901) (lf 8486403079600620503068) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 8634085138372831739968) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407546245323) (lf 8781559983183671934988) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 50031738724379) (lf 100059182333963) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387172460461703188) (lf 1026932871938015272) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7449731143) (lf 8634103167064992415834) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 7453232291282698944544) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4630683653) (lf 3162395) (lf 972886383511928902) (lf 4630683653)) (node (lf 15100813469) (lf 1053947873035026443) (lf 15100813469) (lf 15100813469)) (node (lf 105015911309487) (lf 1117002666804314164) (lf 105015911309487) (lf 105015911309487)) (node (lf 104576584816600607743361050) (lf 7969624018563054534664) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 647185) (lf 3473729) (lf 647185) (lf 647185)) (node (lf 2751782921) (lf 1117015862219309152) (lf 2751782921) (lf 2751782921)) (node (lf 125907840311429) (lf 8634112154473037873206) (lf 125907840311429) (lf 125907840311429)) (node (lf 129757741858980) (lf 5682263784414951669772) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 10537312403) (lf 3359091) (lf 10537312403) (lf 10537312403)) (node (lf 3288719399) (lf 9150611967044938924060) (lf 3288719399) (lf 3288719399)) (node (lf 99739700883462732043010058) (lf 1117002666804428872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 7305658333195195957270) (lf 15906676941) (lf 15906676941))) (node (node (lf 8043492070650799079562) (lf 136348502523944) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802102669479) (lf 1117015860944044072) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223437) (lf 891787500862357512) (lf 6510223437) (lf 6510223437)) (node (lf 1007675) (lf 828753601907441700) (lf 1007675) (lf 1007675)))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 12013838499) (lf 1053952273028038728) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389089) (lf 1053965465221333044) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843407) (lf 7969687068957837836296) (lf 1843407) (lf 1843407))) (node (node (lf 1695879) (lf 3195211) (lf 1695879) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 85765396955164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486430125394151096454) (lf 1026922976333447226) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 6272586616372495335436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12282224791) (lf 3416479) (lf 12282224791) (lf 12282224791)) (node (lf 12819226791) (lf 125351036878888) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 1026932871938097228) (lf 1679437) (lf 1679437)) (node (lf 7449747505) (lf 6125057707475405668378) (lf 7449747505) (lf 7449747505))) (node (node (lf 88521223397525) (lf 1053936877918584843) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622839) (lf 8633895976193365557292) (lf 16711622839) (lf 16711622839)) (node (lf 1008921229187940496) (lf 936831194120192022) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140753999085758) (lf 7305703377987562766374) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 548883) (lf 3178761) (lf 7674638261661448142890) (lf 548883)) (node (lf 4228112407) (lf 981884783653765174) (lf 4228112407) (lf 4228112407)) (node (lf 12953559227) (lf 9150566939844758159404) (lf 12953559227) (lf 12953559227)) (node (lf 47834326425623) (lf 101166881873968) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 1269899) (lf 3522861) (lf 1269899) (lf 1269899)) (node (lf 94569074278532) (lf 125353654517846) (lf 94569074278532) (lf 94569074278532)) (node (lf 13356277955) (lf 900819986804178998) (lf 13356277955) (lf 13356277955)) (node (lf 141302345441489) (lf 7969741112153366380552) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10805715081) (lf 3359067) (lf 10805715081) (lf 10805715081)) (node (lf 1351106279510458404) (lf 8264961085922410414108) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 4899512329) (lf 8043699256020504772672) (lf 4899512329) (lf 4899512329)) (node (lf 6778593321) (lf 828755799320117260) (lf 6778593321) (lf 6778593321))) (node (node (lf 14563942537) (lf 981870490002604060) (lf 14563942537) (lf 14563942537)) (node (lf 3691421747) (lf 1116998268757737512) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1053965465221333078) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 909828290133966874) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597587) (lf 3293455) (lf 7969885249331675054128) (lf 1597587)) (node (lf 53330676293649) (lf 900825487650652224) (lf 53330676293649) (lf 53330676293649)) (node (lf 11732417495893935505438) (lf 1053944574500094004) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 2040025) (lf 5460866824533992112136) (lf 2040025) (lf 2040025))) (node (node (lf 112711552868493) (lf 3440955) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005875298467) (lf 1117012563684425818) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490495683) (lf 8265123229802647207990) (lf 13490495683) (lf 13490495683)) (node (lf 15772442819) (lf 7453340364479616499720) (lf 15772442819) (lf 15772442819))) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (node (lf 103915728511117) (lf 8265060165114212745244) (lf 103915728511117) (lf 103915728511117)) (node (lf 7969930299079227113608) (lf 9150611986836148224064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407411962059) (lf 7674566191972782178324) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 85232590831888008332066826) (lf 109960223064104) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307680295) (lf 123151745466408) (lf 34638307680295) (lf 34638307680295)) (node (lf 16040730831) (lf 9150639022727563657306) (lf 16040730831) (lf 16040730831)) (node (lf 2023607) (lf 7305703374689027883040) (lf 2023607) (lf 2023607)))) (node (node (node (lf 11074084997) (lf 3293467) (lf 7674737351848366751806) (lf 11074084997)) (node (lf 12953329809) (lf 918844284206678088) (lf 12953329809) (lf 12953329809)) (node (lf 12819325087) (lf 1026932871938015284) (lf 12819325087) (lf 12819325087)) (node (lf 14698504347) (lf 7305577260705321746440) (lf 14698504347) (lf 14698504347))) (node (node (lf 647215) (lf 3178821) (lf 647215) (lf 647215)) (node (lf 3288670217) (lf 1117018060974129252) (lf 3288670217) (lf 3288670217)) (node (lf 47833655337027) (lf 8412580091001303466042) (lf 47833655337027) (lf 47833655337027)) (node (lf 1892455) (lf 6272559594774731063308) (lf 1892455) (lf 1892455))) (node (node (lf 1286293) (lf 3539315) (lf 1286293) (lf 1286293)) (node (lf 4228243499) (lf 918828887084204072) (lf 4228243499) (lf 4228243499)) (node (lf 129206509478091) (lf 8634058121173113978952) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 7453277321781414592534) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236565) (lf 819749699509993516) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617327796375) (lf 1053968763756265512) (lf 100617327796375) (lf 100617327796375)) (node (lf 114912858317001) (lf 693631316683603980) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105533) (lf 891813892295540772) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 15235080355) (lf 1117002666804314123) (lf 15235080355) (lf 15235080355)) (node (lf 106115557105825) (lf 1117018059967332404) (lf 106115557105825) (lf 106115557105825)) (node (lf 123159933730974) (lf 7305631303900850290696) (lf 123159933730974) (lf 123159933730974))) (node (node (lf 7600842271574581133446) (lf 3391821) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204227498147) (lf 981870486713860124) (lf 129204227498147) (lf 129204227498147)) (node (lf 1646665) (lf 8634058113476532584506) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 7305604284502109274124) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659209) (lf 3539325) (lf 10134659209) (lf 10134659209)) (node (lf 4362477615) (lf 900819985864507432) (lf 4362477615) (lf 4362477615)) (node (lf 51132727140421) (lf 8634058123372137234508) (lf 51132727140421) (lf 51132727140421)) (node (lf 958563) (lf 7453223280784909303834) (lf 958563) (lf 958563))) (node (node (lf 103914386186381) (lf 100064886702132) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576050203) (lf 8412580083304722071596) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794259) (lf 909811794976522266) (lf 1794259) (lf 1794259)) (node (lf 17249018081) (lf 891813892429758502) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 7674737340853250474026) (lf 1138821)) (node (lf 1319071) (lf 1116992772475125814) (lf 1319071) (lf 1319071)) (node (lf 12953559197) (lf 8486529189186280128556) (lf 12953559197) (lf 12953559197)) (node (lf 1777753) (lf 1071953476592713776) (lf 1777753) (lf 1777753))) (node (node (lf 24740957921293) (lf 3309873) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026915284114751620) (lf 136347495612427) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624729795) (lf 9150485880549023481910) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 7305676339897124077576) (lf 1859683) (lf 1859683))) (node (node (lf 14027071633) (lf 3490139) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292645) (lf 7379535384781250838556) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286921) (lf 1008911876090413120) (lf 5973286921) (lf 5973286921)) (node (lf 1925227) (lf 882806691430170636) (lf 1925227) (lf 1925227))) (node (node (lf 972865490509791368) (lf 1053928084040663068) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550856883) (lf 1008916274136809512) (lf 12550856883) (lf 12550856883)) (node (lf 1062962225558880396) (lf 1117018059967332438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958565) (lf 6125057710773940551712) (lf 958565) (lf 958565)))) (node (node (node (lf 872488965) (lf 3227925) (lf 936853188446388286) (lf 872488965)) (node (lf 10625756967207516225552) (lf 981890277923356683) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691405487) (lf 1026926274868150324) (lf 106115691405487) (lf 106115691405487)) (node (lf 16711885001) (lf 6051162634893771505672) (lf 16711885001) (lf 16711885001))) (node (node (lf 6346382602072256233604) (lf 3162431) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1035927981061849222) (lf 1035951066443415563) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15369543875) (lf 9150566945342316298294) (lf 15369543875) (lf 15369543875)) (node (lf 6778806309) (lf 7969876220142187741192) (lf 6778806309) (lf 6778806309))) (node (node (lf 12013756563) (lf 3506539) (lf 12013756563) (lf 12013756563)) (node (lf 6936768500368374268044) (lf 1116978477548617756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 972891882211803272) (lf 8043699260418551283784) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1071986469458690250) (lf 7453232284685629177876) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 120407194837147) (lf 119856096297000) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512784544503578662) (lf 1008926169741606952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1695943) (lf 9150621011627589025888) (lf 1695943) (lf 1695943)) (node (lf 1693419988264583256) (lf 891813892027105312) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 8781560015069509140550) (lf 13221601413)) (node (lf 8265006124671624773776) (lf 981894675969933323) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1581121) (lf 126450683002932) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 6124994647185017716744) (lf 6241869901) (lf 6241869901))) (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 1117019159478976519) (lf 32438613270563) (lf 32438613270563)) (node (lf 98530627489893313900199942) (lf 8265042167208377647162) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365639) (lf 7231790286609372577804) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 47832446984211) (lf 3424633) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 1035922479140667432) (lf 7449600047) (lf 7449600047)) (node (lf 120410416439491) (lf 8634085142770878251080) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040943847) (lf 7305766419586253045782) (lf 16040943847) (lf 16040943847))) (node (node (lf 18143888187405) (lf 900814492802809900) (lf 18143888187405) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 94563771777068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912724066449) (lf 792710508083281932) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249001663) (lf 7674737337554715590692) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 79791760605864921497911300) (lf 3326247) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351717) (lf 1008918475777507404) (lf 1351717) (lf 1351717)) (node (lf 7121298999747529801888) (lf 8043618185729653817398) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332287299617) (lf 6272631650169745866760) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288473613) (lf 3178833) (lf 3288473613) (lf 3288473613)) (node (lf 129205167055019) (lf 1116978477548240924) (lf 129205167055019) (lf 129205167055019)) (node (lf 40136939708425) (lf 8634103149472806371386) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913040457) (lf 8781343810401557757964) (lf 6913040457) (lf 6913040457))) (node (node (lf 12416458903) (lf 94567060045835) (lf 12416458903) (lf 12416458903)) (node (lf 4362477609) (lf 1035927976698888232) (lf 4362477609) (lf 4362477609)) (node (lf 12249052440094493458444) (lf 8634085144969901506636) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 974899) (lf 7453232287984164061210) (lf 974899) (lf 974899))) (node (node (lf 103914386137229) (lf 123154631229492) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559979) (lf 8043681230626878980140) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698569875) (lf 101165808181280) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 1071957877524906022) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p42277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5c285880580d220128f0c4bd0da5477e41780d8a28b4514156495192de25443c651dd8a4e17b28edc069058e010c03d51d99036226a8ebc10305960d3c8a851d580d2011428b807ca2a301a48b9892310fa0aac00a800722a145ce034881f109645ca8b5d16b0561230e4a188c2a3a70c341c45157803603648ab88009117248c44548db92b2236a8e8c26d068923ae46388eaa39f11b41c851cd9246215a8e5c05d065247261368296906320c406c515987ee03648ac81b4a32b0104034810303ae01f48ca814aa38f044c1c4515f84d6457a8e2c0612321470e03480fb015201f48e0c81b104d46fe097816285d30fdc17451bd8cba17cc325494980ea25226c1cdad0a96360a8ddc09105d146e61bc8466a36f131436648b592de22d28dac0690206083c11c8163236745bc43451b1822646928d7c11d072146b648388c7105913b603b85b3092e13b28d5c3630721460604a8113066646028d4c25b0d39469e4af88cca34b0ccc1c651a386c60aea8d0c7d312ba25bc4b6519f89961b4a440c8a7129622024a4c363129117be2f78682923325bc48c519d8f4e0efc1668462a2470dfc23148b3a24622ca4afc96112bd20de41b80d8a3371e841cc83aea333118c40ac8151165465e1cc83aca2cb04448b25195907a25a440c51938b6e03da405c10f101546461358296a27f037c072913ea30f1e841cc9186910b03648ab88849107259c441518f84d21b84159518d92b221e28c5c8691037256440d518380da0b2c8c1518980d603648b6816aa30f0eb488d83faa30b25e44595183808201ea412c969104942563c687d3212a253a8c0c05d017d45fe4b48884a2d745ac43c517580da45d28b3c20d03b221d606c80ab105e259c411480b812a014c05f47ff90ea21f43ff880b102e23a48b3517d90660362402c0d9105e20cc3ff8805102e23948b3d16700fd45ee06c84e1106645e64ac88e4a2ef21f449188e8a2eb09a4156517380f600140b15171813616c407b5169a2d203628b7c959108d45b6423916b92b220ca8b4c83521aa058a44fc80b113d459e00484e0a2cb02540fc913e9087259c421516380d6010c081916180f6450606c9141102d457e1b7807507920aea42ac94310a945368a68874a2bb084c0b1515b92ce21d2428c96910a123864b388e0a2b321448abc96910614556432823aa2a703648a0886483a3025c0e848499092250c43d515182c601ec8a7c843229b259c40b514b92d220f2150c0990541432e04d90caa293202c43e493992de24e28a3c1130719451643e80d9101620da150c36b060d0a6614c80230541074e04b81d2a28709a415541d38272074a44cc38301b222648a0c967105d44fe02d80bea27b01d41b7894984d60aea407c80f129144ee03b849709e144e60128039052d42be02c90ae92d725ac3e95137898a1822458c09703a5204e40988b0a237446c459513584ea09dc3cd51338c661f021d5c14504fe0eaa898c0b50b4144be0d781e6914725bc451512d8bee44ae2608608a2531ea426d8618a24f17dc30551218fa61a14890896c902324b440888d108c94496867803a9193187c3054815902a2322891c81511921192456c979115944864b78926a23b092c88e511f845a44760ab8202914b188c606480d914a119440688cca23725e44505119875e43463e990d111491efe3ce87be92a7254c3c64917922e25e442c51178f5e1fba88ac0610535444e48f892f117544464bc8916a21f095434e510d8f1a246c4b08952921325e4484510b881e10441d28304a20b44143cd510990ba441e4b088a4a20b00d401b86baa20702d41298204a20309ec1b68304a1ff0dac18150fd86d20c1287dc74f0996166287cc62f0fee1f0287bc74b0aba166287ac6810bdf257c4b089288bcb179407185eea1e709bc1368412a1e3103c209809904da0dac182432784da0c9c18150ef8b7e4312876c443081d42de24f90b6a1d7026c2dc849f0ad9439e87390e98df61c346c450e79b0e1c0c6c150e5a1ca3b2c2818ec28f931fdc3e450e58a32141c76050e38832104a870c0df21bf038c33b48bf92ce22fa86ec7f521b710743ed50d980ee13b286bc009000a00042d385010c2a137c0b288e721ab250c42450d381d203bc01d50d192c225c2867c26f04e21e6a866c0770b7213b2865c5bb0ad943262e180f6a18f16d4862c21f0ced430e3d887c6a1831ebc3e250bf8d2642f62da85eca17701c408c8088a17311e41c850b7813616e42b2469b8d361f6a85ac6910fb542ce3fd87daa157026c24c90aaa16316cc03b8521092e13ba853c5b3214d42be038811b0a5e0222856c0710b6614a427750ab8b0a16c42b250a98b6614a427650a78a5217b2852c7d308c625b44b788caa1471d4c850c4210fb5427e20f87daa13b197c84dc7cd0a96426632490978fa6245c84ac97912d5424e398909186da0c1a847c273060542363e6854b0e55422e18b90898fa6224c4a58972a10f1d4c3ed50858f9a197c2a5864ea1071bac83950818bb6178c07b507f8c7a1f1283ec141039d41ee3ce87a70f7d41e62fc85fb007541de3ce87bf0efe0eb283ac7cf073a109c1fc507384e60da416150718cba41be3e685f30c9141b6331857c9a3f347c31186251a19347e68486271a3d41ae6918d310c423452834c37d062d419e2e685d31b01) (ReplayFast.packedGroup 6 0x8ea939d0cf053949c60b2884905650f9e0b290d5100d0cf608883e686770cf419d87daa4df46144b5526d892e4362935c03909a5499e4768839102e23ac93352698a36020a933c07f0012137a926c74b2499052e4a5814aa2ab23b48aa5265a1e60a5a931d1ff22f9253e4a7823aa4c308ac33b525f892e13d292ec02b052d496e867829ea4b3170424b84eea4af460c92ac0411079494e40488a0a32b46544435251891a1382927c5b309e90d0e2e080f6867f0d0c3ec833ea49b0a5c1388744a4971d2c3ed494fa3fe21a2486c90d129d492641e807ca3c702a48f18826a463206c0415221822a164c06152138e9a0d12904c82723ff20fc0a651f98fa6234c232449d893a126c3cd51ef80ba0cf42cb80c2a3d701ec8a7915ca1831fc486051e3903601ea8efc97123af24b434051c391f625c28cad18d2421463e43d88c308710f9e2f691cd0bd10f7e1ef879307cd45de8bb84e0906701d4419514580da45128b5c06d22d5459e07e9166a30f024c8f147ff80de1ffa8b1c20f22c5121e036848685d30244174506d820e4822835c09323d525e6049921292ef01bc8c74975825246524b9c08d238525be68f906a92db083c918496980ee48824b3c20f23dd258610791d692b3169c8fc4953811a47fa4a5c7cf230d2516030829680ff01a403f407b80d201ea040c069010101f6034807c810701a4041472b8f961caa396c7cb0e591ca63e587288e4f1f2c39346518f9a1942326c7cd0c9919263e686488d871e7c36141b5811e06d2155c06d055502b604680ac85d7024417541b7811e06da0ddc08f0375138e03784e289c301bc27040a9811a02a22a8c0930aa1137e03784de89cf01bc27344e580de13920dcc08f03710abe03682ae856701b415942ad80da0ab2158c06d056105ae035816a82cb01ac0b2416780d6059a0b4c06b02d1058e03581628a9f024c2a745538126154a055c08d015502be04680ae9287173c83643b18f420ec21d7c7a1075d0ece3d083b2875b1e841d642ef81220bba2aac0930aa90fe63e783f88c9f1f34327464b8f9a192a1fec7cf07f90fee3e783fa85db0244176493d92c2254a485c961121522be4b088ae92632584498492f92de25b247bc96f11ed223e4b7888e90b725bc42d480392b2200a41fc959107d23b64b391de8ffb259c3fe48d592ce23b2469c8d511a522f646a88bc91572354455489791aa225a431c8d510c524b6497892c923f24bc48f490d925e243247dc92f11f521864978860926f252c49e48f9929623e2499c94b126520264bc8808922b25e449b48c7918e2452483c8c7120d237e46388de9247248c4a24873924621ca489c943122521ae4a1886a900325a440048d992d22362438c96910e11f4e4bb87d292e325d43e9496d92da1f4a4abc9730fa525564b887d28f1b255c3c6494f92aa1e32404c94f0f19006e404801a900f201c00d48039006006a400c80100351ff63fe801aa48f0fdc10a8357086948460369210a2bb04bc035915ca47b083491e51a380ea468a8cbc7a1232d46f63e691bca48b1ec489951018132440287ec09921f943fe04c90fe864f026419350a980ee42a2853c11b214d42fe08f90be8acb026c2b240c7812a031a061c0950185420e03a9082857701d415d45678136159a2b5c09b0ad50b0e03a82c2857f01d415f42bd80ea0af2160c07505810c2e04c830a86070264181430581320c12183c099060d423e04c908e8613026418450938132424a277c07709dd05ce03981728183025406040bf812a02fa062c095018902260388088a0fb025c83e41cf812e073a0e6c097039913c603b84f089e701dc27950cd893e433285dc057217541ce03a9072a4871fcc3ed483d903225a441e814ca4831d3c3ed523f8d5a12a291ec08f0252075c0da523b8d6e00ea91cc5930bd148de18d9235914e224e4a58892a30704148c151cd8b2a1a6a8dfc351021211841c151738ff6107484351438ea61662863c21500da0eec8df4faf8d26431a79fc1d903b63ebc0c58f3e89eb01dc27a48c588321042460d17310fb248c4624879a39a21f2243c35b042a0fdc8a1843b10f22564460447f890e1f5c23f48f5918e23d2427c967109d48ce04680ff062a01240545231824e058a917c34702260e42916c3eb072148ae04b822523cd48a61b1838ca44f086c07b4885910a0bba848c0992121489603880570111191e3238645212920d62df86f881b320d406c52238c761a72910c1210b6603da90fc5f32139479e09088478b6a03da420c943108120ce03480d900d220cc4ac884723ce058a90ec4610471486e0489188a433238440b5217a1d61be290ac56f0bd146ce8d9823ea42712448f5516ba2d60362908c3552285483e47188ef92d223ba906c09906c203da2b4c09b0ad120be03480d9105e259c40b807f000e45128b6c0d922da0592472c0d9105e20cc4b38959102e239403e800909bd15b604d856ca41701d41b180f6a41314442ea520781c603d41c6520587764542901c3bb231148063d69094a3ff00fc05651fd81c60e428fdc81b110d478e08285ab23c547de2d28069092247da8fcc06923ef141427051f581b220cc40d807ea3e71a642f64839907203628f8c30d071947be0348164a3db037c078838ca3d71c8c2aa51e9884e08e28f3c3b50575479640d8902a3c7)) (q (ReplayFast.packedGroup 6 0x15cc05553a3869a0d3c78653a190aa20a40555309842604bc0da400d8b5a1c8c1ac81010ae602ac411888311aa15442a9800d00324c240d882eea73f24b44b852ab81f600fc95186930bce0754955539d809e05329cdc09906d603da9ccc74b0e814e5e8558ee2a72b0dbc15d52498a2a49229c9c127025e3b3a9c8c5950bd54e3e09f88b0a71b200440c516d80d645b28fdd1fb23754e2e188938984d246ea9c3c06500754e1635993838f721e6a8c7c35704d20eec8c782b2a7030d34132830f05d54dfe110813902e54d7e2dc935ea6fb088c204836b08b94dee20490fea6f30ce41c9c11301850e2e1c980e107154dde88388cca6eb10f41cf840ca6e702f41045371a6e22dd43888c76a6e31c6c3868b6ea6df4dbc244535b84b64d6a9b7d29d0d394db609981cca6d7130430853698f2a1b329b3c5f70c110c9e1b68326a6cb18bc8935363822a17aa9b0c3f10f894d7e24f84eea6bb218c0f5535b8d3a122494e8482a6b31d443ed53578f42255a9aac11501854d4e1cb88ab07594d4632e8682a69f17dc307534d811a02449a25347817a4cae0e28206a65317dc98bc4cb0c1d2b864b589150e552b462628610957f255c49b872c955b24544464a99916e441c8cd4a8585f2438a525c6ab0e7d28be12a8482940721844b849eb924e1a024e5c4ab0c11260e357803a911f272c3f98abf145e257445189eb15a2223c4c186630f320e5454284cb0c1e05141d78a0293d7272c3f8870d15c1266e0ad860e9307272c3fa8a4b0fe62afc517895d10b62b744cd89eb155a1f744c1808b111e198c54285f70996183c3cd815b02a629b635786ad0075223e4e587f514961fcc55f8a2f12ba216c56e899b12c624b444787f115c22a6431187d5011a024438c868114da17142e78a850986168405e934695bb199498b4a2f93961fc45708a990f4a1fcc55f86230f7d27ae4e587f115c21e743f98abf011e024c3e6865d212e19324e5ca2f124222f448e893711264cac56e932515a24ca43a889cb13d54cae517891d124222f4449932913961d344f55329811e023404887db265227ac18c837d2656292a994c08f0122106499449cb945e2474449808d01220c641bd89caa6971e943df91a7a34e11929a4c253048a03da9a1c1570c1528be5179343157d4d1e4f5934586fa0c629a1c08f012619ac5568a99268317cc328533b8ea64cde20c87daa66723f444b831aa63b24dc4ab531585f21d02517d31d011e023404893150cca266c3ed84210836280c4f58a2f07320ff499d88b8a62b4c7499b8a4b266628bc98a87daa67f064c101533d8fa61dec3df5315811a024498a841910be27ac501933b91260c6c14289caa6674ccc3e7808f01224cea99bc08f01224cdc51787cf14061e8499c533b94064ce64b58399230a0ff299bd31d266b105c3ed53338f42280a998c2f908194cbe8e19326a65b23e448e532b882e4ca65178a0326470e641fe532184da0c1298ed323263a4c849938a850e961d3c56e932515a14c9e049808d26354c86049809111f24c84568874915ba1f2c396877712ad4c8647e8897011a02449928add0e9a4c844f5532581260244987531da646024c046893f126e23ec98e874b0e9e2b7456887cb0f3e255a991c093011a02443318a850ea61d2c3a789eb15ba2b44351872d1282225c990c31b050e272a98fd1a10f7d4c76542931b8b9e15fa98cc7eb081d4c5e047808d26254c5620d93150cca266a98ac08f011a106c4cd9313846a07a2988d1bd1236257c3df530f8d461cb2986c8f910bd4c2e03688e922f245248be801105594c2604985ad11d94c1e04a811101ed4c160108296a6071f642cc5301892e148c86c52ff80be030297ec3f708754bee030829ca547047c95152f98922142c97bc4e1243201fa97ac21f023e211a979c1df01514bc61a8846108694bbe022810505ae145c03f52ed8d621cfa975c35108c220dc43e8434a5d303fc2ba804b01594b9e02284ff09c24b9690c807c9e4f3cbc3708f26a5c7014c06052e1812e19bc33580f70052073a96fc2210272073296ec7530b3d4b6e32a907ca5b30d941c6528f81524a3c11d52d7842e0eec0b152878e924a1a8cac35504d20fdc1dd9194a5ab04841c6523b8d7248ea969c6410ced4b4601b8135026e13d4371c6e30dce1e6a967c5f70cb51aee35d879aa2b3128c250879a910b02441ab915890e702441ab83f71109006e439801aa59b453415650c78776431c42482aaa5970d9423692c288fb4b2c23bc47d08ee1f6a965c1fd0d360e441c980f5017a17aa8cad19505dd4b2647d88a8a58f098c8ed914d05554b1691a8316a58704841c852c183b208e295fc073044e03da95ec4750fb54aee01f85110af24ae603e92b7a38202aa95ac74b0e894ace3a5909ea5631aac36652af8cba2552956c3670711489e0399226a55715bc05552a9824217a2238c47106ca46ba953c35922f94a9632081baa5471a4c12f52a18b5223b294fc22b08b90cf619b833ca53b0d9411591e6a53708ac94452998d621d1294bc67f0ba94a5624684dea52704c40b95291847602ac947c82510cd4a361ed83d50f354a2e2df84f4a5130dcc86452878d561d12942c497250716fc86c528187320fe293fc579015549f61da845ca4f700fc03d52798b66436293bc3ad1146232c23152758cfe) (q (ReplayFast.packedGroup 6 0x17c0634a978136026494c4a1b8f4226fa50bce8f1fea13fc7fb49b19fca3fe43918ffe933f26244cf89b11332271c50acae30e0e274a4d8c99f1362271e38d8703139926c64cf89b10f5e274a4d8c7070f5e2b8a4cfc7b5013e267c386871b0e32271c4c989b8933f26244cc809f13a61c4438e8adb14f2264e3a8898d8d5246da16fc955220e0eb204fc09f133e0b764d88a34814b131429d40a1a59a01fa04fc98901421fec04f87af20fd027e0508a19131a027c4c489f5134e0294a0389f51432269c1ce81af0cc20b74a0c8aea85bb026c04a8099250e1d2c56d859d0e8a17743588a790dfe2b8a052c095012e2a440539405142e2ada050c98d073a027c4c4809b0132267c4fa9405156e285454880a113262baa050c09f133e26244c6839d142a2a44a028ab713ea261404d80950116007c04c8031012e4a1c56d8a0d053e0a347ba8f091fb23f440d881b3014a028416e82df27fd285e0d78ef2942b2b3c07480db0136025450a8aeb0e9650d250ad405156e19744fa93fb05c2501455b87cf12ae4f646f88893084a1fd40d789a7083e1f6c240874f06ea283456d828d062d284e3d586a5212927f621287ee93ef0c5478b49998ff226624ebc6a10f3e42524cfc7af0ff226244ccc6370f89265601882ba931b26344ca942e932f4e7c34149958c82263e07480e50ced26364c4942f1432263c0d7898d13ad027e4c494371ede027c4c79405142e06bc4c6c09b012a007c04c80971f063bcc17080a70626286c509924d1ee9027e9fe8989286e027c7b787a7280a26344ca8997154a50144fe809b012a266453e859f09961c3455549998f3a1f3c3e9892f115625748cd87bf028a187c12d81a0932f1e740738031012e19840d7839d0f9e3d243e988bd07f60eec15d8f7a932b50dc9fe89891ede26341ce879d0f9e025400f8097132a19840d787d31be23bcc7a488bd06260fec7ba83bb23223dea4cac09f280a2a9412d87d90faa262407380db071a12224c6d405132e26344c4809b013227dc4ca870d13324a1c4c9899e93ef1d3ca16498da80a265c04d8095131a27dc32f89950b3e132ca1649f7873a1e9c3ce87cf0fa624bc455895d232e0ebc4fb87bf04fe05144cc861f0c161e54367499385c2152c80c44338fea490204fc095012e504ca1b809f086650143ce87cf132e19743e988ab132626644c689f7851a465a4c9d405132e19743ce87cf125e25743e988ab131a1e9c8cd87bf028a187c3138ad1132510ce33c898f083e27da04fc79d0f9e199404f896b280a444450b81af237a285204fd3fd131250dc38687a70cca1e743e7809b012a022c04c809712e224bc496895d0f7e188c04f8a9b250e2a5a04fc39d0cca0b849ec8f831ea23c5c80c84330862027c0ec93c70b4a1a12798cf351e62076476d498987e23d1c4c49427286f1c6c4d554358b3e167426085eca8670ebca18c8ab12ca1efaa17d405142d509ea13935c94fb199c3308a7ca85b1c344cc542b812a007c04c8031053a0d1aa13d42708f650a620e9358a84f1074a12c09501320d1419f875127e9508e3168608a84324cc453541f872e0ebaa0ec095012e081a4c4c3f11e8e26244d85415812a025ca06c157040d286620f8095012e50524d8c71b136127de3e7879d13ee2864a06919b11561f4ca02865d142d506e8839196a82f18b433b53ff8a86151c8ab535d8e361c344e34f71a6ba1f4a4dfd0d1232d26261f88f471ede3dc44c481af280a1c6c4df4f738e961fd43ed4f71861a007c0188f71282e506c14b8f729ee3039c18680db012a026404b8eef27fe3dc418a838d1f01506e04a809706260c3c778541985c237c24c4c71b1311505e18693e4a82b09541025413849a055c10054118a961c9aa07c54b0c91503604a8097281705141034f47946a4ff47a38f6f134e50260d79407956e501604d8097259d3dce04a8099012e3bac7b883111ee53dbe20f8095012e09341024f479e8e3dbc4e98a0d050a252a7a3cf6f143e039c0188097280a0aec4e98f47050a2832a02c30d27ff007c01882969edf287c073801f006227d420e93ff0576274c5068f6f053a500e3a890dc9edf025404c8097068e1d4456d82891e8f3dbc1dd8f46a8031c444e953ff883a025404c89d3141a252c13f8289068e1d4456d53fd81ca00bc0b94f95835e3e529fdc7a1141937c63e78099012e0ff46f8926ea7f30d149fbc0e701b60e4297cc5ab25f14fd600f803105394fce98e8728a7e3255c4078772a7df1f3c49753d98f9e4f629f6c7a707821efc4098964a7d717b42ce53e9873244628e0c03f12a701f48e08952a7cf025404b824f04093bee0ef81d71df54f9607380db07194f8e1b4827305794f868ea93dfa29e058a9eec363279d4f6e02f80c2a7b30b844b5918507f14f5e13c827b0f354f563eb83a527a71e6c13d8412a7a302441a68836a79f09ac15e53cda6aa1084060520f8b561244273920f0aa94f2e09085eaa79316b424886e109cd4f1e097916ca78b03fc0848e3ca787088c20481cca783047410e80f6a77f04749dec21f01ed4eee2e084f2a7730d841c653b786c20c7c9dac26d060541de46588cd1146257c83b53b38d461b0a9d8d39b01ee025c20953af8f3a46868d0907aa75b0df485252e5a5ca137a9d5c7470e9615929d4c11f02223b929d3c03f274b) (ReplayFast.packedGroup 6 0x392645583b293331e943df497f820a0b2c1a788ed22da205c002807a8dff01dc038850b21c90cc628b851f20b90c86134914483eb07d42858e5113323ab40fa87f300ee0c84198851b12fe4132198c07712fe413a190ce5113323ab40fa87f309ee01dc03a80730d2639248278f63200a3f24081820f0a2e0b3c82e8e390fb60c8481b834f240a41643f6876d20c90c8603b802b08ea0cc47f0804300ee01d480282cf01da037403d88171032456c438838f04c60c34190829120421bfc4a2c35522e90cc619889449c93147c0fa4e3981de0374a184987858e4b1a415c217240907d675689991ca207d441587f312ff062c34e482b80ee01c47578eb30a023ac20fac9991d5a01cc0388693034a13dc07780dd03ea17a237bc419039907d675681f500ee01c437b8ec309fa3afa37bc07700e2141c2898eba8d230b14a3241f59ca207d401584cb25f507d637b8e5113323ab42b785850b26164434880ed01ba07d41c8807700e225fa0face5113323ab42b785850b26164485a869301da03ac06e81f508364b8441541f58b263944075859113323ab485a81f50ade1614349882b80ea01c403381571056141c74b8e7b1d92393c7448e6f069e024c2d59166905701dc03a80711d2639dc7248e851cd60b140ec89868d231a4c34893351c7220ac01590db128938e603b8071216a11d44bfcea70a0e3aaa415c45f06ea20ac20e8348905751ac03893c501da01dc039806700560c0c4bf8e391d1620ac7428e5d1ce23a1c10793a30b56454a415c07500e601c402480ad105220ac435889f07060b147398e5f2747083c11f4e8b80ea01c41a7834d1d1538e603893c500ee01d403980671c9238f471f8e4b1c8238e49d1820f058a16ac44c546b81da01c4015830d060651ac71f830f1c8551ae18883151cfd50c62c885e8a0c303b406e838c9e8707141cf840e9d971edca394ead8c622662549d431233526665498e510c0e39444cc8a931d9613dc07780dd00e23d0c75684f929793d0e54981931ca13b2e303850509ee03bc06e80770bda064ca584a939332142c27b80ef01ba01dc03885ed21c926667a18e511d962a4c27b80ef01ba01dc0c9899929653d0e7288ecb00ee01c40c98eae9d972a4c07780eb291e1822549c6f7290a2b2c7288a9309961c4c55c4e5b8efe0eba72cc95d1146507a72bc3bb20ad2a4e72b86251525395e27b80ef01ba179c303807700e23b0c729c51d0a3e4182728c07700e2394472b8e530a3a3d0a729c07100e6394c72ac4f728d539462858e509ca71a2c349819e9ca301c40398e511caa1bdc7658e530332396c28086151cb21a4c5494ecb80e201cc116819f0c6201c427b946b293e396237bc4f701de037403886790ba61bdc76585ed1cb152a6473917921aa45f400781649d9719e4a4294a91d953af627e8ebc9d97174c37b84f701de03740388ecb297b17b47584ecb83261bdc03880ef01ba13dc2e985ed1d9552ee35486cea2cf01248b354b9811e459aa5bc8ef10ed416e1ad92048def1bdc2e984f701de037403b850b0a3e145c82d85ed20c1416e07780dd00ee181c2f6905a8def142c37b54b591460eca37bc5d309ee03bc06e807729691bce37b878f0de552d62f68f42a96717b4a58d04d09fe4122a57c1df29453da6a578f6903b63c0aa57c1df03ae3bdaa56c84302c552ae2ae873ea953189c3108a9ca94f1d4c05e85a0a94b12442a74e6592ba228c1d64e3b9c7638f40ed8e649c77077c0eb8e3aa947482405554a180ee01c42818eaea93f01dc03885031cad4bde00c800725ed527603b80710a0639daa4dc04500fa5266259949791b220624ccc5050a2241121f6c7b307da2662a4ac7af0f81524e1f787f10f8949de1cb9276a9230dfc23352e7891a4b9aa47c5f70ced5086a1083aca91b1234258548b891a5222a41c7af2905522640c88d90961521e1f890c0a90b1ebc31b94838fe21f02860c6372181520630a8a58a6e710849b9547f91460ebaa3ec3af220e24a2a3dc0ed01ba0e42a3cc31f071151de2219475882e1212a39c07500e6114c1cf83e8a8e30b2c1638fd2a8df01dc03a946d8d521bd2894c01d00560a72492d1290d022424492546b81de03742f65469903a239c28284df001201f2a33c73b0e7a1bba978c21125e151961a791448fff1ffc15654638f2a1e6413e546186160c141cf945f8832103aa2ecb3d0c462d1aa2dc35d05595166012802d006600e483c860ca8af236c47854558b8213baa29c6b10e8d514635886eea89f1634a26c4990ac9512e3db87eea89319544585447a26a0aeaa22c41b0fb5510e109812f02d55106253879aa87f037406d849900c600eaa1ec657216d50ee1aa82b2a87304f40b95437842e05aaa1ac10f011150be26880610da507d60fa936ca85b1084a13c205041204cc45854198b7a1cdc2538566a827255c49b8726a78f075c2335375a11a4b3649b891ca5332454450524f882e4dd2926c075057a00c407b51b78c96464648b81e8a1b71fec86d507f8a76493c29f50198c2217e42694fd9843a4e6a7bac7d9040a080c02d80c2864f1aac94383270e7d3dbe2ae859e9ea31aa4366493591f624d27a4c6ab05e61d027a3c0a71e6b255c47c85829e2f198c8e189429e131d6435287269be310843a980bd0689132625c84c900752a9631891269537)))) (q (q (ReplayFast.packedGroup 6 0xcc472a85031cc50cde0ef8eac8553205c03d41f583e20302033c2630d2100b619881f508f21bfc28c8e5109b2140c27b819900e200b400e82a909a618c42b784d70dee0cdc7638e791c9a165c033810908f5019e093807100ce11ee72e8ea880cf083c24885ab012603bc075806708f50cde27b8199055200b400e863109ae1bdc269856f024e03bc075807100ce1a6c7258e3d012616ac2488337041e3914084847b869e11ec47792d30a9d1bde03a80711d2a1a6c72044d7803a13dc01684d30ade049c03a8071008e135c7448e7289af007427b802d09a615bc07780dd00e2019c26b85ed1cf10aa60cc812700ea01c403386f7011a011c53f8ec71d2a39e42d58491041e077c07e814d1d7a20ec42187fd055225b253fc4f70996397a4c0d39f0d11135e023808d024e083c07e84d71d251bde0cc812709ee03bc075807500e2019c37b869b1cbe392c71e8e410ade024c2d58491041e0cdc7228109069e11ec477854f10071a2c96946f7833201c473c8e4d0dee3aa400e84cb26f2397237bc20f00e23b1c2d5809300ea3a54093806702120d3c8b483bb1d7218c407780eb01ba007433b87e50c02132c32d80c30dee4d6226cce510a321bfc23c819903ea051427b80ef01ba01c4016801d1e0613642b286311302200c72680c30182108432b8202930317342e98a7e9007011c32081271cf2083c0ef814d1076213c0db86571cd9136672884790b16397426c44d7904e20948b7847b02ca035c26b880289b339442c684f70dfe3c0c28c807109b2023472685d30c62260226cce5109ee1bfc781851908f2066403884d9293a39e226cce510b1a15bc27b86ff1e06146423c819903ea049c19880eb00ea01c40338029041e3a5c7268e411c8a042c2e9834f09b208ec0ea8e3b1d4f195c0e74e97841e14640fa8127066201d40388067008e077c07e8ea71d2e20942e9847b1d2a0d3c7544f038b0a397a73bc20f021245b2728c6ff1ca239da764c6970fb511ee422847b106139de28c8e769d8746ec44593d09d7f0ed49be4ebd824e498a26cc86910ca45bc476847b89b2059219bc4f7033203bc06e85e90bda418434b863d0ea603b407580dd00e200a423d87db071e108419b8419039a38ec38c89a29cbf03bc06e8e5e9d67449c33b46ff83ea051403980710dfe067a758c7f30d391bfe19886ff09ee03bc06e86930bd9395e2338689125a2342415c1450c2111e6038851908f252847584803808e0234093820f1d2603f4413882322de200c47682a902c51a6e07780dd24711466285833088f33acc27b80ef01ba47cc03881f5028a10d603981a2866311e428c8077066210d427b80ef01ba14748f9904c88f307d4039833100e205140d14331886a146403b84791d7a0cc428f903686633af421a81f50a3220ac03b84f701de037400e8e571ca60cc42f393cd0d3520ae27b80771ca63afc28f80ef01d6037403b8075200a20ac8c1846f103220949554ec1a24e42aa75fc51f1e553af60cc84349d5b0c540544e3986fa119a415c10500ee01d40398f63200a4164165834f10550cc627b80771ca638e4198447988f251ea72bce530b260cc2443c1fd0fb510d628c81f500ee395c7df8ead1f6e10d483083391cb910d603b80731e96049c03a8fad00823c0c07d8435110e209c054830d1d563e8c41e91da910f10d403b80731e96049c02091fe886b01dc78180fb00e63d2c09380751f5a010407680eb01ba00a40ea8f69039a0fd475e8fc3042e0d6c1dd92d7240a212c163887d1f4610d422f8389061a0c7c4438fb29d7b00a407581cd07ea03b406e807708da4f0c7d991d3110f01d403b8fad04d20d5407d91bb110e206c167807a9d5b07d403b80731cae3d2c09380751f5a1464075802923060d3c40b888310864b5c7e18ead03aa3af47818f69278607347d983f527153af60fa85191cae01dc75681d501ba0074060851d0a2e3f1c2c98fc49d5b01dc0398f4b024e01d492b8fac9caf146403b80731d5a3af472b8ebf041e14747b04ebf8a3207d403b807500e63b048018f61206a3afc8c14ec18a3207d4081804100ee01d403985d3047621a440d883f1d86460c7608f4e9d8701dc0398f551d83049c0a64e578a32147475e8ead0a3207d403b807500e641348018f61024e51ec22f846d1cae46d275fc12724a93af6756851903ea040c07580dd00ee01d40398029003a07540ef81d71d7e400c7b08f291f3a083c05f81cd061a0fd475e918106463f7c80f91db04c60d548fd4ebd805203ac0e683f500e601dc7b08075200640d475e91830596481440b905711064f0c9c4901e9d7f147428c4ebd80ee00a41a7835b06aa40c49e190129d7718c434e4eb383ea0514757c07300e2067237bc0eb01ba00a400e81f70dee02fa756c4f701de03742f681f5028a01cc0388631033d3aae00e925c9d27077c7494ea7808e3a4e07e80aa9cf7187c893451980e201dc7498ec11cf614647614e7b8c6239ea74bc1df25213a4e73d81f5028a3a4c31e87190e3a273a749c69300e201cc0cf4e8b808e3a2607e94ae9cf713dc07780dd0bda39ea743c6cd1d0b1e543074e7b80e201dc76094850ba61c645654e7780ee01c473b8ebb0a1e3b0273bc5031d7925861dd89609cdf0c540564e5f8c62179a72ed47b08f711ec95e4e518c623952727c41b039d) (q (ReplayFast.packedGroup 6 0x11c9794e9388364d1a709c10125750ba61ab82e892f316ac4bc497786b225da4b9c03f12e52bb62d28aec9be708947534de5808e3a4a6ebc74d1e912b8608c9228958b04549e64abb843e4a8a557c41721d929ee3fa8fb294971d245254a69844a3932527c053286928c611292da945b1ce488049ef8fe2445a4f3c369211d276e32e866314f526ee2b485670bee126430749a98dc21ffa4cec7870c9d262e0478091264524ae2e1836d01ed23f62df93008dff26b437f89ef11f224ac47e88631376023c049898b13b6193455789e7133a3f2449589bb135215bc3d0808f011a173c3428957045a28b45188dd71eea04546fd49e7937626a4047808d03d605142fb860b154a187c4f38a3f8b9e1a024f7c9bb011e024c4c589db0c9a2abc52789a893b726ec4d487d5011e024c046891d124223e443193270afe279c2e28a690d3a08b412a8aba8dff26b44f787cd0dfe26b44f78a3f0e9a262c4dd89a90ade1f643ea8093011a024432b8a311c2637944ed80c5158a0444089840909091bfe3a4874d011a02444f28aa9051a4ccc37f4a31937626a40e2866b158a4c9c4f349ef935a1e848e189db935a1bfe049808d135215fc2e28581095626ec99389e70e9a1f54047809114d21a743088609043e45942fb86ff1df21cd4777498b93521e844ed8a310e9a262c3e98971112e4d347df498b937626a44ed89ef14621d344c589e7012602343e68a3f15c237cc2c04df9828a183a6f9c4ab044a4b6c33581cf0266183a570c8fd112e4d34570498ba64e23f4431889715ba4d344c54a3193de276c4dd89a9133a28c43e68aaf0cd63f1a518c9bb13521e843ea808f012602343e9895710c623e40f48add0afe08b44f385c514d21a724f7c9bb13521e840478093011a27bc3a68a2d12ae25ac47c9111264e160432689e7095637e45574a2d8e9a023c04680910f9a1f3c5578a31038a37cc1978dd693df276c4dd89a9145a27bc9a68895112623ec7e28a4fa64e3f22516c9db137626a43d0808f01260234527934d145a255c4b588f922224c9c2c0864d13ce12ac4f28df994d24d9a516c7490f9a1f3c51f89e5038a28b2527c749137626a43ea808f0126223444a911111f6193499389e70cd62aa43868a69292a2ad251fc08f012602446fc87351be5276e4dd89a9011e024c527874d0e92276c4468895222223ec3269327147e3f2633589e6958b23f447c88971589276e046809113b629c45224fc793ce4c9c9868adc9f8b1e8455787cd12ad2b167e18ac50e9a28c27e1c7a10f9e255a562c7a112ae1f3c5188749145b02340488a2d14e2276255dc1e9133929c6146831a94d326ec316862f14e21d24534870f0e1a29da534ca690e322b62538ca710e322ba24f3c9a9012602340488ac50e9a1d244f38abb051a0c6c448888d112a441c88888fb0b0212ac7e1860f028a0eca7e1c08f012617c42fb864f15453efe047809311f6247c993864d13ce2b8633589e4937726a44dd87a10126024457093250e5a1e1c7df87cb12ae427447c8aa9264e19ac55d4fbf8f961d444ab909d11f22794993866b13cd3e8e3e187c10de21bbc1b783c90b7e4c043688f9d84d60aea570c7cb15a71e8498e49bb8f961e84049809115c2024c046809121120c643b7895711f215fa4d4c7a10faa024c046809113521d243a8874f151227843e5931d0e563c243968757111e1e243da87ef137627568448318937710941be8a3d27b227524d4c9a90f421f54046809115061d4c3a589e915a61f2c4dd831906fa291498e87cb011e024c048872b1e121cb43ab888f0f1225ac3da91850fde0ff42218a2c93771f2c84449a99f3a26a43a9871113753e76048808d051a0c6c4489107112e1e841d687850fa526a638889a894030e7c1f049d5888628aa4d6c9ad14020dec4ea4a058f962b82500c9ad1f3a28143a48a009f3b26b47d189d59f3a27527d1cfbf14163e8c8604fbf8e3626b27d1c9ad1f461c6c5054fb788861fba7d9c44928953e8e3ea8093011a02441f889f906323e8c4468893122a233c7848463111e10943d887ee9f4726b4049808d01221d5c7ce89d50632223448a872b140a1cc4397838b20293e763a88a018e2228027b4c36305813d8e01a802105392396472800300264b927b0c40f082a10648804f5584d60afa7a7c7970de93d2e35587490d9d3cae9d587409e531e641f24f03891a138a763d293034d3af618791be9d7316f41b6873b0ed11ffe97b87fe9d5b09a4a1d4e978e1a1c0c6e14e558e1e395274ac70f0e0a1c646e24e898f721aa43774e6d9cda39e6381871b174539b65d387071ad5394e72990e49cc704641c84e538a16394a72fce551ace1c6c5d04e558e3a1c645ea4e518df61c3c3868d6a9ac7359c3818d6292db00fc4b64e4d82825122725c071021e4a22157c5070dba0abc43d887f21aa23ac0b480d509c9390608792e29c7b09b414d4e3b844a4db2580c661225d2bbe35a803a95db123c2b8854e94ff09cc87e496d81f6478a37fc1ef20f91bde028850f0d8212ca34dc74b0d6e156c39f46918d221a6c580828916051a6e142828716191a465768afb051a2bba1eec6f30dde0f740b9451985f20d0226cc24d083e1fd424144d786c60af223dc08f025e084c8ab4479872e4252198c6e128b500b637f83310a1601c401680730c62) (ReplayFast.packedGroup 6 0x1e44206840f044a19dc07a85c322ea32de3ea87ee80cf1f2c3d0842504561fb42218677196e168c2df957527da1e9ca93820f263e1efca7a895d12b625944518951115a234c1d686a5077e118c151810925a2223c033557d8f321e5420d874f2a8e467c3f290f1081a08948ba957b81ea19daabcc7990f22106c229840d14fe0fa450081872a3955de2068a2d0f3536a64b59111210935fe3d08d7f1b5233143e6865f2341549e3d3911729ea4c7a65bccb72a8a328c5f49527191955d63d0877f072e551498f55739afe36a46af8d970cbe1f34aab55718e9e055c743556f8b9e55b633191deaad7132cab4c4990acd559e1d286af0f3555963d095151b0255646b055638a963c5aab0c9eb20e1557e31186271a7955760ab86350c21556e1288484a9a7055ca69555992ae152c47c85cd0af9555e3d2862528d155561ca83acaa4f1f2c3d0896b22220df4a9390a50be21e6421290852aa706a420754d98f2218043e0443d887a5362aa8c2850759553e15b954d8dea1bc4aa5c5c121b15526078822b221549763a7925caa8f1d3ca225545996e197c6515543a19e0a5aaa0c41b112223342318467084a08b4206820905b654fe04e8318aa7b18dca8e540b8f4225544ab910711260ec418d809d281554ee0d49539873e114c2075537873e114c20650c38c7e430aa9ac285296954ce3d39468aa6324bc4658466aa5f21740f6552d8b9e029c2bf552b8f461e9c6675529893215aa6b2c70d0e323592a93c60f0c12051430f90ecaa4b1e94a3450eda1da1dec3c29432aa471fd499a552180b602fa8f1d1e32969547e3d08da9183636ec6bf8cc50f9a0a3432f93529aef198c32e8d76aa3b055c308485d8f42217443191070fa61e141d750658cca4192a8dc6230c4e3532a8cc6630cba35d2a8bc08903495456a8a865f0cba3602a8acdab0cc635e2a89c1570c1d54462c68610aa1f1ee4a86c6b50f35542e6d8865d1b795426146828916c5541e2f98da0aa0b54146d586611691541632e86651689318e8388d9e98ab315432f8c62aa0729fc2065501899a1682a7fc413081e0dac18254fd98ca197463550ed8f3a43b2a7dccc10cba32e2a7cc79d263d53de2e58680a9eb345c68c865f1a49345e32e86631a2d2d6e1468b5aa9e7187c0a291faa8ff1efc307895d028a51fa72dc79d12aa441c304860f0c3e051472d9468a9e31e5c20654ef8bde1efa6fcd10712620ec46fc86c2a9db17dc30491270932018c26950eda8d225543bf90ec9bf312ac6fc54eba9d22cec3318b48a9d3199c3328d80968f187c5a3941ea9cf18d43054b0b9616198c3328b38968f05148934b0b9af6199c5a34b09961231543338b0a9613198c3328b08a9cb17dca71c06500c2183aa70c7a126a5537e1bc90a4a9bb441ca5a5175a2ea0c12a6dc7930de953661f58a00a8931974a2454d7873e1052a60c375298153561bc9276a9a7093410451758d5e45d2a68c2bb0de9533e0ed8580a99b044405f54cb8f420b7aa64c3970f5620224c1c6d50d9e133c4c146598cb21e6aa63ccc7297a3072a62c28d286350c483d4e65872e39943df54c394fe2802a60c22d08cd24d62c089350d8552fe02e80c6a97b0a34a5ac3970759510625294409c9339243e954b3814e16029a9d3530fa552c62de80f6a95f105c1cf843d081d5286844831aa93f029c4b888fb0b01527602e80c0a92b0e5ca39548f846a47e2a3dd2990e5951ce13f83aca8d716c42b354698f424c7aa2dc49f0b72159aa24c3970be64252a1dd0e3286b103411181ce94c300b45305431872e3992a09c7cb0d46504a9f4c5850b6218249e8c5f90bee15b29e6c5b10bd94f16071856ca783466c1d78397190147ee8fd87bea757026c83c86090c1612640a9803aa74715b42d885a0a73f1c343878d6c933713344cd49cb8c3e272a9c8c79d0f3e31da9c5c6270c4a365a9c4c02d14e928de0168a36a68f00b453753398c6a44aa999d11307f940de3d29036a63b00d401b830b01ea15b2944c0f101e64a224f5c91913d54c360d49322a5fb081c0a283aea5ef177c07b52f38fee1f6a971c24101ed4b8608f8204a5a31ed435486f8a58f446c94052bd8f9e1e849f452bb8b7a0db4944499d933a1ddc3bc872d25574b34327499d92d62afc888899ca5471ed437c529189321b32947c27b04da1b3a944c30b007215b293fc39724a6507a92ec4c31ea1495e1108139039d495613f86d2a4532034a0f51ff846a07b28fdd4b512b9478e1448bdaa3b7507c8e9d37708cd470e012829ca36f0864242518f9d8e06928c1d3232236465a8bac26d0da5459e076803aa2a7057430d512f89861b4a72cce5920f5445e8d3907aa203133c87ec2950da543b688383aea1cb441ca0f50c7899e168255fc7cb157d27ee01689faa11f0d841c84991805a2642826c79f2099419611a81e6a0bb09cc1b4830aa0b3149c37950578432097a826c7cb2099413e3e79338a09b1a8c55f4c378f9e1f2c61b50378c464c7a81ac235130140c633091b69e8f199c7a3502181fa4a3a80fc22902e5221610a888490e70854439433782120cda802c10728d13f86081823a9fbf085c8c74fc986ae4bf27e3c35b218d3f162e092d09ec31e5c7b04e4b812a392a28cc74d0a3139be0248e6e864f1f641934fbf822a4e427d9c10124fd3dd61b293c09e93))) (q (ReplayFast.packedGroup 6 0x324287ac26d1919437e35486d087830e5c1e048078252201a863c7cb2a65201e0da8855100d3fc687a87be9f4b080c10381110185396e9278a7f0f6e10f26d3c6a927051dfe99e88ab075a1e143bf931e9aff48dc1d64d7d8e9e02ec8634d778e9e009405d84cf2745351e1bd83169a530e5c3d383be98ab106c207841118aa0e943904d2586f2118a650c0e52a91316604a809b01b603a49f54c55812e009c4574c099faa1032390cc590e412f9e04b803129fd254608f91308c8719746924067a90a315426584c512a2019c6508d290c86346420d8c53035230246978be718f631a4ac08c60994329846384be797ce1c646504d2f8b9e174c6214c5382ae314688e93db040d30266298c510be63022694cd290c4e18846304d29989e188c6224c098c86316c604879d212d3156a9e8c549a4b27ac8de4d1f8b7615a262ad5752ae255e40338d7f18aa190c68f957900ce30a43218d1929f1315668c8c549a3f31ec6348c5b2b1a3182656c6a50eb21ca262acc5518e232b4a7c4d198f9a1f2c6334c298f4e1e946144ca18c86310c622958d188d31660768304981331646048c52990f08741014c4d881a12141b09146981346f48428c5097d31c6438d8b6697cf1c646264a618e323122321c6630cba314a033c0670c8625462fb81c50ce655ac32d464380ce134425f84cb0836190c3f887af0fb61b14a4194d90f36181cab383a72216434c86248af881e104404c8fd48ca3025c04c84108c87190c03384cb098a12ac3d0815712a234a44b788af0ca234ac69d95631a3919464a88651190d254620d87f508860934104848502264f6a457c7a129ea34a46978d251a325564686464380ce134425f84cb0c861fc43d790c12906536430395670332442a390c41b1faa00ec0e094fe8c87106c03384cb098a1e840ab864312a208b412593db040e06a4390861f0c1617c445795152b0a1f4c4b588d32222119c1be9116915f557ca8d86230c4e42746a3472180ce132c0ab8951045a190c3d087212a2a56144cb472180ce12fc268841b02ae50742658951218a03bc7ea822d0ca2190c3d08721115e1f2c4cb8c090f4e32824a8c41b0412080c9ed81bd21bd22be03384cb02ae194420d941d09a2131425f8d77268e3f54ac5840d037a29fc33b80e30b8616fc9ed92d1041254ac11694ee8e4310941158be70cee1e9c0778e5a8ca3106c1cf9539223206f4104867701c64f6a321c41b02ae507403384cb09a2131425f84ab14c2347c7ea87cb2b1606a40de81c10cee00ec07185c30b7e4f6c1049119115e103416d8a7f25a21c84321861f0c161e447f887ee8c8732b43e587a117d23e946be907b0c86257439689190eb21e1c3288da68e4355946d546438e420e5c3e587a120f651a44ae89510eb2190c6d3511988a61edca8e840d02fe530a88bcc17237a3042604c7bf28d2257c331865d18120df4aa0510b88365074104820327b6070406e803a9fe31f549474d7d8f961e847d287290efa35f27eac3a5074e00ea6bec6a51b7e369c6be865f28d13e9649d893712be255c83d95149eaf3d5c1dd8ff097d3331caa28cad28d122be03384cb098a106c22f8d1f0f9629840ab84d1097e1e8421284572a4e32b45f483971cb6187c30587990bf6562c0b98097081241e47d293db041208b423288cb119a228c45794b5077e0a8c13f94629f4b092c104810f033d396e1cb842508361efc88b895d12b608b445188ad0412080ca5a83bf012a0704203840904fe0a8c01d86af04f9347eab98dc09a2f3e942308fd480cf55d40334a3f8cc628fa3c5c6631921019ea9e80671a2e1e2a644c411081e02643c9910a80cf345cabc8067083617c43cc9175084a08ac3f284430cee1f6c2d18c891cb6557468f8c869cb71e8469d8d2b213a3472644d11902ae184430f8e5b19121e840ea958b0352498ca8a95850fa625ac46991112b0d498e5f387a720f64fb488b895d12b625940358127046e08c445188ad11a652d41df8463009a0d3c931511993b61bfa5f3cca12afe2f9a72dc7a10f0a0e5c6508be72b05345e20d95470fca45d4a894c918f4244623c5d57900ce183c0a286090c3e1e2c644c7a1075e322445591070ef625944aa951520f63282645c44309051e2e3d087850f160e5c6508e5b2b0532263d083af2866441ca8a958512a9321e3d08d17190e1e9c694931e990f345c6458c8719123244ac6c5cf2b01562e0ab841b040e53fc88e95898046030aac3c4632b0e56241be8c16ab1342148de8d70ab0f0df461255858f9a1f2c6db5583997e32a484e8cd29a531f343e58d28ab03152cab04be78f4251a485287a506fa2f9aabfc7cd0f9632f299ec96526793286331865d19414e8e9d1859eaafb1d3c366557988360e7c22987b72a7210340de957b060a55e49eb406780ce55d62fb951280cf019ca894c8d86c20c12033c41b22ea110c212957d00ce54f4a934be9aa8a2fa49d68c8caa4f1e846d58c1d1a6254548b3c7cd2759019e20d80670bee50140e286090c1e19cc32d95390c3e05140a9815b22ce159c01c94ff072a32b4a19510b8fea110c885841127ab0db43f74cad8f4a1e9c6565167838a106caa385590fba1f949ea91672215019e0339512aa3b0e7c22987b72a060fa2033c41b0be255e4abe917500ce35fe30f951c80cf019c6bf51758f32) (q (ReplayFast.packedGroup 6 0x50cc83d814512bd30565ad878b00ce1c4c4f8879d0f961f4c4558c15183632bcad883970c3e189c1d78d49028a558c305958b1ade17c40d48da898371e7481b4c159b1a2fbe31195b096b71e2c38980670e362dba563c62318b927c620d85f71fb91e2e0338713290a31dc3d087cb08361e2c64481a9038a36c4a8595ae8f17019c38994851b3e27c43cc80670e26521463b87cb0f16542c1ca8c91028a182c30f87a112d644446d891bd132e06a411695ac93e31c4ca4280670f9630843c5950b1b6231dc20d89f095873334504c145221527c63e587a112d64444ad591171b3d1e2e0338713290a31dc56b8adb083617dc0e295b90cb60e543c986731cca557c0a2878b1b0d1c4ea428b5b0f320e941d3839f13e228246378dc1183633141468ac7158650c430f87130c161824a248d5e94131c34a4289f118e2282460e49f196b61e644f8861f268527c64f88b5b073e30bc6268cb317de197465e94c518292fbe5ad89f1185e3134659839f072a1e7c99e88ab075a0a34abf8bee99670e7c1ca87990836071432d85bb1cca0514a1987a50f4e32ca633c5590075313661789f1290a30945ad8799258a56146db865d189930be4f88b5b290a31ec1cf8c2f0f321e7c9008d1918ce19748d054c78c3e5086a10860aa893056c25b803aa7db568c6cbc7f51b2d27c638689f085bf1e7c16f538b8e4e4b343264d978836110c64493ed0fdd28265ad8799072a0a346cb49f1a90a282435187cb16b60e7c3cf938b17e230443d689f12892305a4f8d48513ea27c43c983950f32106c0e2865b0ce6557c7328c0b028a1e2a9c5d48514121a8c3e58b5b074e0e941ca87990f3e0a346fc89550cba4b1455b8ab32a2a266c01d84bb2a254b165ad87992403106c7eec1c50cb619cc0ab8e658c1e081c2c689ba9b2f0eb44538933276635fe255951294132d6c3c98799290a283450492c518d2071432d86732abe055c4dd4b5ba4022d6c7ee8c1b051a52146e095b900ce35fc6cb87a5198a547c732938b2ac6357a6d4c7cb0cbe36a2a39c65f284305146484fdd8e1a3f72577c6b315dd3f765ad94852b7236ac9008c1d0d461f2c6cc85f31afe3f729e9c1c5081d48069008b5b2b5148065ad948518e1445eaa991bc97df54cc5f74d91ab3246f26bfc28d0836114ca9b951d0f6e055c88c82db2a0608240c3809d0c2229c46bf84ab11221e24ada4d17a8424eca5adc70d16b531363cf828d12aa24c6498910707660eb40a287892b22183a5adcb5b08361fd42218157049a31341044b5b96b648046c881a9290a106c9e9865d0f9a19043cf895512d624c488891bd222e368c691828d1a2e4ecc0ab861f281712ac30853d38cba1e7c63d8c6128e6247ca9d91bca4032d6ca4292c527a606a490053d38cba1f34320879f28164f4c1468c110be6531aa05c7870d4655cc6d153d38cba1f34320879f12aa5374ab55201a90a2d6c962865d0f9a1e7c20d841305b6502c35193d3051a2fc49008c10a8173094a058cd2a7a74b1432e87cd290a1a8c3cf895512d6441c48a872927a652d45f853d38f3e1f4c44b876d062d4b16a42879f18f631842f9909d18b6558c3878c4e96b72d6ca4295b9182e106c9e9828d155e1fd42218e5b081a32fc1cb824d25892d6e0ab8b5aa7a75214adc8c6896b72d6ca428d91038a56ca6c8c41b2a712d6ea4293d3038a31a4ac28c171b6e34ac5e38cbf1b222d6c35183792b3a55029e9d4850836103c9e9842518d2305c6958bc7197e2d6ca6a55b9838a4f4a5adcb5b18d14f4e20d840f0bee1fac9e953118c464c42adbd1110c9956d649886c2ab671c445e352c585b610242428375258a0eb2ad8c79d0f9646846169525195d56be84b91bd1b3d56b620d8202ab5734dc3e58425214a0de45ea495f92be5502761c34d1d8556a638a8b6cab3f0b6c3ab8728aae756143cf94c70d4655cc6db54c792aa25c449e891f237a32fa7eec79f198e567ca634d17a90a019c20d839f08a61edca9c951d2232540c0d48187222e0a641c5828d1a2e3f72ad3c6232a6555ae6698cb52ad632faad2d33f1141494e92983b0aab7556c07b532da65a15f2ac3c5b50ced557e0e285f72abe196c4cd9586ab47106c0e28c88ab4306f4ad05503873e540c5004bad975a197c5df55a1aaca19daacfc7ad072e494aacec3970f3e24f42f88df896b70a245ad540b851a0e5ca05493d872e1eb449e559b82ae56660d482028f870fbc3e149818b9e2602acbc09d2b0556564979593919638e2ac8c4ab0d85563e0ab86370c1535fe1468d7eab1b1a8c39453d3a7a653faac3c5591fa9560e1be89d4ab03266c25d8fd4aaff1f343e58c14aaf31f343e58daeaae7425c8de556ba37a247ca3955658b8627baab1c4c12ab9557e20d94ff082617dc9eb55598b7619daaa4c5bd288215b297bc5d725ed55169668726868701dc1a142df851a0b7a967c1c5259d54f62a5857caa570a145d055278b96343a900c3970be64802a8dc7550fb553be8ac84f4a9b30dc4a2354c38c7e520aa39c7cb12e14c463d293109f471aa47d153f18e362dda9f6c1bd27d7170c33b53838f6a1fba4f5c65d13d619229a3c37d27e14cfe888864aa63f173c71352d180be081a947c5cf0ee5498e1ca9472a46f066499f4c89888632228bac5bb0acd451e1428bc6a23b0dc415d510b872e) (ReplayFast.packedGroup 6 0x45de370917706614016288804500f9259e802850521aa259c00b800525c9577e02b9124a3a7474c8cd55dd870e0e1407b55db8cbe2552aecc443090a0e1c6445123884a448aaebc7b50ece1fbaaeac7f31d75464e08f9192aba719844974b01960244248cd55d18fde0db43898411027e073aae7c1452b9b18c430555cb890257261b393beab8f113422580f69917105c64555c5846a199434155c3aabe0e32ae0c0950136167aadfc0970136196aadec7910f26050aaddc10f018556e635684bf0d9956d63cb878f07c556ce4288818ab631ba43cd55af883e095410455ad8f721bd2a63cfd5298d56ae3318c1aa98f41e4a63803aab531abc14986ceab4f04dc10355a3843222c2acec3a31161565e01d81c1115d56460ab824f0c620804ac5ca690c150c5e1708316a5334a64394558182ae2a92ab0c663137d33ce32e956099d712fc2fc860e99d333a4679865f19d533a632e866319d155fe16d9280aae7025c04c84129fa31f5c10449f7a01a27dc7e8553b813654eaab5c22b081d557e1b083670e81554e17083f8a7ab1aac36793d52a8301943664fb380963eca982c035260954ee24c803aaa4b049c0b253eda7da2f8aa8fc72305d554762528564aa3718c430855038f2a1b4a406c80d075953fe1f0818707d153f61b782bca9f715642cc54dd8bfe070ca6ad1750cb5531e9628153083653160e081430302080aa3fc7912a9951c63dc93ab0f355126020807c9d473a8c74194711f9d50ce1cc93d8a85b0a148cb5421a7560f829f6cc3905c231ea9eac6ab0e8a472436753ab87424eaa910c05f24414b3611481a49d474b3475153ab874600ea9b0c02d136d4cfe1b882bc92ff01b44bf52e38cc6172c34452cd85a20b1474752c5a0f200ec0a9860aa523082410382411161488e05e859ca4031e641f0504f8f42413a751cfeb28e23a8a8d0c3a90939239603788e4a23304d409b879aa22f092c97151039b5e3fac1678ea2a06f08140c682069fbb09a44394ecb81660812732d34901ee02cca164e5b884e49da6d7c2cd05ae3a3a637c4210d561d3417c874118de07143f6841098df1aac3a682f90e821d142de8c6f252215926cec74d1a9310849214ca198820dfc5ba4c6f8e421aac3a682f90e8a026c3a08421017a44046f8855b068e0d9c149839101ba047401d81c104092f9e3f4879a8e431d3486e46698e9a436a2c8c3670fdd07be0f7861f00ce106c3f987db02ae093c2c8861083df07bc3cc8c6f268507be6378be70cd231bc0f7806708361fccadc87db0eaa1c846ce8d4897cf019c20d87f31d961c84a8d466980ce106c6cb8c6f00ce19a46ce89fb0e43106c5f38067154e1c8422a8ca09b3b13042ee912b0c2217e43f9869d03f2432c2cd4d978eaa490a6a4c02d141e53144ee4d19838a196a662c31512d9304e3c886088cd3019c20d81c5081e53fc2099103182619a4015939a997b17e4659c4bb0c1116462c8869c98ab36242a58db4985f308c1468c7883df31bc033841b0fe61f6c3aa8cb30e421e643058609133612ec2c88c5503de1a72390c0670fe6106c5f38aa7081a30bc17d836d0fde1e44304899b09761c82617cc2f194132ce033841b0fe61f6c3aa8c6f19661e649a14cb388ae1154033841b0fe62f9c650802b29fe32f40f7860b0c221e442608cb2997b1fcc34e87eb0bba32ce3e0938899431fcc2ec8c758d3a19bc9a44c6f8c62019a626c6a30e4d30be0158304982b197ca994c13883606f46504befa67e25aa55ec7b10fee18e43e04ab98fee18f49b04aa78836115c0de840e9273093c34e478b8bba488a389c45527aa10322ecc5e10bb203da033c067290a1c4c3c58dbd157224e455e861f154e35ec32f8da50bee0714adc91270cb60e940ad93aa954f364c3128aa6957b1c4c3c5806712722af455c8bef0f3252146de839f19821e9c1ca8c6b286605143078c151af6197c6098da4982b1e64ac04c1397de1e640338713290a1e2c6de839f19821e9c1ca8c6b28660514307879315722af420d81c52abe314a5f7c78b00ce1c4c49c95b91b4a197c6bd94851b7a558c38c8d5a927324e430f871300ce1e2c6dd87cb17de1e641ca942118d52fbe389878b00ce56e46d289391b761f2c60c94851b7a1e7420d8c6b17de330472d95372232055c69682db2b2e08225f7c79d0f962d6c2f88d93213a18946bd8aa7aac6356a4afd2cd210924e638980670f1636ec3e594851b7a31aca928d928f171c4ca4280670f16371c4f8895f0cba24e46d749f18c4636724afc0670e261e2c6ce8067290a1c4c3c58dc70f4a31d449c957928d124e603394850e261e2c6e38c75196656e23c5c95f0f161e4c9f6478b92be1c4cadc806713e219743c58e5b19711e2e3c589f10e26019c4af95b90f4e19746c686230f7e257449c871300ce106c2218d97081a1ed416d8cad1b5927c64af8e5b1829257e3c5871300ce27c44af839f072a1e645f794fd2a3253ec32e899b0f4e2aac5538d8d1faa188c25d947e97df1f2c5f78c1b16b632ba5f7cbef18b9257e03389f10f161f2c38994850836257ca8e87b708a6540c0c381570c22304ca8c84c11cbd304e60d871b17712d6e1cb94c72a65257e033871316b627c43c587cb12be304c5f58c0d0cba569a4afcb5b0f16019c38989f1182a53ec32e87a7072e349c6c6862306fa))))) (q (q (q (ReplayFast.packedGroup 6 0x535ab77c1d904755bb604c809728015baea428e7e918b026404b88c4a803105c2084e7fa8022b6a721ce431cfe0c5474d56a18f6a1ac4b504eb587ee3ad2b74c09b012a19ac55b854b152217742ce54078a96501a4c1c74f13055b9e01c80370751319e2fb860f02b2055cb52815118cd5aa635496a89d0b132c742919eadcb1f2c333892eadc71ed4a8656e1806e17f4b6fd64d0cb5540605b84190ea60d1c1a482f50242540401d555b8842556ab6ec4192db60bd460456db8076072c45756d98976156496e56d78d5600dc17c83a7262a4a1c87185bd03961592b6ac09901364a1a87ec75109a243f2b69c2f908321464b68c34702260302b67c6af0526467a81bc751099602f4a5395a927d240dc9d1815719d540de05e8419038a40dab66c7cb29f10e6e1cd8147075d5b2e332892ead93155c39f4c738e1a1c0c63956c78cae43120b3c12702cd556eaee955aa4334864b0a565d8b120454b2e56c58b264bfab61c2172a495b060839004ad7f178cb5ec2590d39582e027960aad771ee41f452aba716152c846878725554e2e2a5865f27155ae61cc96b785c20ff2b5ac74d2b971ac43a05565888655944f784170fea572ab59c40b146255daae5d5cb19155ac635896af8ebe1d02b56c7cb0d4611e2b55c7cf21495aa61b486f8ad4f0dbca2356a59c76196a4fec75713f90f4e3cd86f9226a0f4ab51c2f521c55a863af86eead3f1d5c53d526b804649aa1e9c36f07a60aeab4ec6a92d371d3c26586ccad331d7c53d56978fe24912b4ac7510d9d3e8e3f88fa313dd5a4e2658608ab93170cae4556b8b8616ec9765007844a55aa7f7c7b50ebe1bc2006d003200e3fbc0068f10ad231f64102568f807200c40158023083630228ecd65b05a24762b46c70d1695253e093820f129d515e247855128ae12caaddc0532b755a260318608a81f17cca0746598cb2104a7b3c74d05f210442068797027e37cc3a24ef3ad123d9c779568b8e9e1b52b44c1df1de540ee81d86dd1fe55a1e1ad82b0a4031e4490049a98b5e26a2a4cc045091e15d4a4c80fb00fd5a16108810b10715a0e2e18768a3330db4185505fa0ea109c8cc5009a0120b4c1648feaa0133f4c1668fcea003417c80086d92011417e36e86db20bd45de01280889e0316bc24684fb22ed3bce78081d71de53d9e0ed8f66acf72f44b3d8bd50df62f62b40cbd516ea0a345b1567f850a0a1c63b4bd18e361c343818bd0acfb015caa1567b8e221c1c6e2567995b627d41468a0c932b265407b565b8086596ab3bc2d7010559d6021807c913b08f4435889cace700fc0545671825e0592b37d0cf25f559b609781b6acd7107c1025669a7ae0c0ab33c5bb0cae5132b32c5bb2899598e10795eaacc319040e7565fa7ae43fa8ecd1d9070559762d885e8acb70b4403d56598c2a18a2b2bc4910b561382b2ac03f00f9594e3d387a5192d594606f80f30bd1593e31881a7033e182c1f58229287155a62d89568ac8f0084b2343fb873a0feab26c22503990a7e032803b097e0a7ab25c091011e3bbab24c6c9053d591e01b84d2a32b3b747668ecf1daa465476b51a1807200dc8d051b3841e46cc0b1564581220d341878898ac8742bc34e56419fee0eec81d48df91be20b2b1fc057053a0a5cb1ec7510d9958ee210874d25e558e63fb869ca4eb042c93a5637a3020c8c13e436984e60da415d51ab823246aab1ac5b9093e13d2b19d30b09c258c60098019228915ee2bd831ca52f140494b562fac46196c368962d893245d2b04c7492c1158ae2ae865aac530dc41604b5798161c6c5ab56278c3e50c214fc065053d58963328996ac471e5432d84a722e958862dd8564ac3f41e4304561d848e111c23f561b8516465ab0cc0652a754d8e2c49362ac2f444c32548f380f2440a2a9c073115e04e401d42ff85fe0bc403340af892216ac0378093042620e441888f522fe20942a791bb035e02ba006c72306a616b42b9800d06220024003855105d6222c479400d8ae60c443918353021a16b400680ad1046220c46a82ed035e154a8fac06923e956ce020812903ae040c0db95b300f91bde2b886f6908f046c038822b108d58562d5849109bd584e2909284ac2304a410681b6a57314542ba92b884f70c1c181827b0e7d583e09c8df2a4930104924560d88e611ac3ed560b891a13ec25856098d561d02b03c5cf224157c6af888caac0b041403f56038f4a2a4ab00c145269d57fe2148462abfb1ac498a55fb838a1e642075109a83e44240f353198f26071420d9318abf3198c49755f792ca234c4b1892d046e1a1c08684668beb049c2fa861aabeb0714af9c41b081d57c645a95ecabdf06bc8de54e782ae539aaf6c39907f557ae0818239231601f2af1c6352bc52b2e9c6807e93832b2c4e055e9873a109c1df4acba90a1c6c565533188324cc2af3c7511d0a1b4aaf2d31505f253c298ac74d2629578e2629366abc31bac99f4337808e0cda7e4c2151f91322e3fa8c8aab5302f496e51018ea6440295dc73b2575467e3a7919e9c9708ac725451988321462737c0ff1cdd3dbe3a58f6e9e9303f47a453278cc64c9aa54c7512b514e463d0939088f31e8423c4a138f96284a9ffc09327fd191e3e68646855f1854157516980d645a29adc7fb26b54bae10892ea88fb045423e52e580d652a27d1c7b11f45) (q (ReplayFast.packedGroup 6 0x273604d8097146a26240d78f968e4b025cb768a3513123e52013caeb14aa287c3d680e7004e036c04d8033003e025c3da87f30cd62adc4e687ef0dd61c942138a35118a22bc4fa838f0fb20df4b748f568e4b295407380db0136026404b89ed13ea0e3c1be8f53201e3e448198fed1c360ee4392864693db026c4628a3508f6198432f89a715221304ad449cd94aa1f2c50f80e701ca109422e8a0d0f42273420c89ed214a0dd4a1249ed8cbe4cdc4efc7531521273650687a113ea0df49d692770cbe59e492e8a90937f29e438e89d2932b0034074803309e9254e04d809928a523ce3c987970ddd11ee50687cf0f42025404c96ab137e0dd41c4c27f067d0b9e053858285cb1994a4741dd883a105c04f400da90a00320d6c3ef2181028e16782d705aa3f32006c0e901ce039401380db0132025c4e980af014606b450c841f001a28d4033888121c626547a78a14801b028c0d68a19159e274c0578aeb0f96003416a80e70062077415e87110e3a2b6c53c925d141a2a443d0956083bb00344e982cf015e2bac0d681dd13a628543dc871128da2b6a0eec3f500d203a407380e5004e036c04d80950132025c4ca93fd13123fe47878f7b1fee3f947a680fb007e16ac24882e705ca11ea0d6c00d13a6077452a80a313a602bc575800d05ae0b3c03480e701b6026c04a808b013200c404b81ad29ae28d4479838913ea0b847f1901520263c5480782bd0a1616ac24880fb085610a436b917a91e7039c06d8391084223ca0d6c0a313a602bc575800d05ae0b3c04a809900625bc451a81ad08424fdc19f8345283a1d4497d48f3812a02641a287511cfd06b607380db01320e244fa82e11fc60f2480640a3801a274c16a82d7059e039c06d801f013200c404b80a3146a06b447994d705b20e2414b8fcd07923f4a479c00d13a6028c51a81ad03bb03a407380e5004e036c4ca83f3072223ca0d6c4432dd9028e4d389d3015e2bac00682d505ae0b3c073803101460af415d8e7f1d1206b44a9898513ea0c5c448910703b926163a890da92a7295450691971142228c88888cb12a626143358aa1156e19844d5c5f30c9526161fb846292a7460c0d7866b156d06b64d389d3035a2b3a0eed197141906b633293fb0eae1f3c38e8a7912ae4974407928f152106ae33287cf046a54c2057d6d50e222b6a051c9a7001a028c0d581ad015e025404c80971ef23c340ec81db1f4e062c79c41ad8136025404b8f131e7e3dfa0d5c095012e3c447be81d903b63eb40c58f3c815f003404a80970a1602bca048eec815f0b8407d803f280e254a051c069013602540458099012e3fe47878f7b1fee3f9407d803f035606b42d5849105ca0b9c8ab400d815e077405196eb142a1ecc87c949307da03a407396d50ed20034300c74f1309003601880e7057a03a406d85eb001a27345268ac1150e0dfc2e78ea8801b00343008e98930b316426195c091030e7cab9400d8132220404d9001012a025c36d86d9001a3df2440c8810db61b647f34881a0461b747f446018dba3b120eec0af03ba028a16cc099012e0e7c87141dd81ce036c1c883ed142902be05196eb01ce036c04b86a92b5a0a8c0578375071a0e443a883ed295e52ec4e98a0d146a09fc16c8881232d02be05796d501325bc40ee860115d6274c51a89f506f60b8474d4601803e00c48609483078a0a5c6d3860121bd0776b7887b90d525b5404a80990ea20cfc1a286cd21ba09fc3eb842103ba43043e083c50c02369a0eec095012e2bac4e98a35141a29544d387cb0f420dfc7228e6703ba26fa057d6d501b6025400f80990112524c92e8aeb13a62a443e580af2de228d44c289f50ea20cfc1a28a0d04fe10843d089a70cce26fa4c2c09b012a02641bd82e11e2a40542ba8573202242bc80b40af81ce036c1c694030721028e05193e5015e267c22188c4815f4fdc051d6eb014626140578dcb1356039c01882c301b6007c04482970886530c4e983f3201102beb7580a3130a372c05789ab812a02643a896f6815f007c0188297015e27d44f689ab0fe21ebc899870b13bd372e07380e5133e11724c2d6fb2dd502be04a80991c8602bc71f830f1c8902be18883131d01028eb7596d5013602540458099012e5bfcb798dcf130a287c5758a551b963ad49fe8a351cd6109c7348e9d1c8e3adc7528e6105ca0b8417380ff0b561244109812f015e03648ab854b10aa028c0db4eb5adaa039c04c80970822536c748c7d92df9372eb7596d515d61f2c52a8a1f01ce0264018809715c60b0c6e58e91146a10542088a0d0f321e5c3ec841b2b7e1b3c4d38ab704fe19849a94e919cd6109c36e8e909b9f5bac07380310f5e373c35494d09b9f27bcb6a80e901ce1da26e5cdcf0dba372a74fc665206939ae04c80971d3e3ad473556fd9f3a52eab79d6f32df95be61be96f8adfb5bfcb7e8a54adff025404c96ed013e1d4420e8344adfb274c50f845f2dfe28d421396fcadff009c07280e901b6039c4ca8099012e105446283f30f321e4cb3e9008adfb117c01380e501d2036c07389952df62b8c1f9903aadf7036c01380e501d2039c4ca86a90f6a1bd2b7cc2e1201d5bde20c83449e9f1e4c7a754db8de6026404b84151ec2536ab7aced30d823b7aa49c7b301b6007c044863f29255bcea41819b21815bc604c809708a6) (ReplayFast.packedGroup 6 0x53bc40b86d71fd92e3e768816f00e63b9c7f480db01c2048408d8ed91c6e069c23083cd07d60fbc76a82cb172e2e3c3118625172242045c64fe982de01cc1da80cf0b463b9c6fb8e37034e0f341e883c71daa3fa477094ef22b21b5c93c85211dbe475416788171fdb456cb434fe9819e035c2d185090b5616bc7718ee9013603dc1b683671dae3b6413482cb1fcf0aac7f1d14d0105021e2d1809b0b4e16a47708ee9093e4364043929a9fbf3b6c1e68ed49f9b12749c34fad8ede3e9e3f68ee89f2f37dc7664f95a5a62bb27bec1851dcd3cf63b78ed8946b0b5402192f890df09cc135833f1dca169c037830d1e7a3b44085886f083a082451a8f5788da3b6a788c1731d9928d61398ed7012209d413080351dba10347888357039a20c451a8ece95c316a4774486f84e609ac8d5833e806300c41358ed31efa09cc011808904ee149436896f51f22482c76f80510a5200e47ab8ed704c22b84186829110de220c7ca821d04323b741748ece9f2b3b947738ed10cfe19c45e44ae184d609cc0118ed31efa022413b85250da25bd45708f919dae3b4c76c833f061e3e427bec27704e63b5c13f80e302323b6419f830f1efa149436896f51f230b4c5ae4f7d807243627abc52b1ea7436407180889e9f1dbc7744f458ee23b6279fc10700fd3cf676d8f3906ce045c85c4f398ed63ba2798c1951db53c5628285011c6e065c7734f118422085c768817d1d993c361e68eda9d8b16ec9e84eb782de0f8a75ac3c91db53aa68ae8ece9d4b12442478ee11dbe3a7629280e89d37038c1b59478864302441904e999dae4df47674e0f80ca082c108820f041a3b747668ecf0b6a1a2c0398097027219dc9bf87eb0caa0f548678e0e85530ac48b5915b00060aa2746c19b1db53a0e086835d059614144d44e819dbe39fe2c29568908f16ac2d38ee31dca026c4234e698cae43aa050c00300220282730c6d7043e16fc03b86eb1daa0d3c166800d0ece4bd407b8ee5022e38dc28e8e691cc23b8a734c0930b4a20ba730cee5022e38dc28e86eb1daa0b3436b821f0fda3b747308ecd1cd20eec76f9687229a4bba730c2cd0dae39841da968722b6205cb3b4e7d8196085c766817d1cd7020c71b4e69892e1bac76a8077001a572476c82cd1cd245d4a1e871f0e761fb48ca4e6980ee0034ae48ed90b0a399e3b88ee49cc305cca1c813b0dc5395e9028ecc9c8f106c1044e459c363b6a721d3e31dad38fe76d8e2d8306061c71b85091dcd386e0bf8ed1041a4dfc7674e0f893a00ea6fbc1831db5373e006876b0eda3b9476c836512d1372e370848d0b5e139a44ed1bf08c2084444e4cf7884202cc1044c5982ae4db2560c60b26864db254bc7cb152d2af67798f309543040c11c49b9883226e254bc7cd0f9e33da543ca871e8a15d47724a878af215c47714a7d87ee0bba52ac5c12bc21bac01c84f4949b083c30a8168946b45fc1744a1f81f6470250ac5c109e927b63328e5693a745b4972801709bd271e4e382cf05923a0a4e3cfcf05aa3a3a4dcd0e3044610324c7c13f0399028e4dc80a3131e26e40518e8093730b4c16a82c91d19263e1668e7c8f871ecc3e141b5825e209c411882922de213c435915d23d206d2074c05901110036006935d01d2274c006871b003e00c414b89c7131e26e2074c75113da191431a80e893db00344e9871b1371277e3e58c1a9303198c4c049d38e3200324e6c5cf0d1126fe04d8099012e10543cc865a932b0df482f498f898a437a30ec74f0c39246e04a80972cd519162629369284503a626280e901b600cc30e85eb1ea213d429a461d8996570223dc62d15a110ae3ce9530871f18b4305400d801a50144c740278a965514324400d801a03a4019802721b22af427a40af882e55ca013c9950dae003426a809b0132025c01380af08be493c50c8a35134e0e3c4fa842b15d629ec33584490c8a26fc3ab86eb156e29f45508a9113be06bca0785f31f163e647bf938b12363f7c3be890b0c3910ae3a68a96871f009c0578995001a28644d38099249e28d4074809b0066025c53d866b0eae1d7c55b90d915422bac0d786610be60b847c5864b25565ba448e8a910e9e24dcac68ada815f10ac2128995004e02bc5758a5501ce036c04d80992de228d41c789d30cd62adc3228a910cbe11ea392c79f28251916006809b012a1d4c96e859d0a4226fa1c7c66b156e009cb788a35085610944ca80af15d60e3c4ef89be871f295407380db0132025c4fa838f06fa0b847078f810c8a4f641cc8a0c885700344ca8027015e2bac52a87b9076a1b5c07480e701b6025404580330132025ca6b8a350fe619ac3f78ab721b22a8437585f30e4a10ac21489cd13be152c2a689f5071e2a441be82e10bba497480b8f151fc62b6c080871122d5273652a80e701b6026c04c89cd13a727d41c7837d05c240524e6c09b012a025c4e68df71b522a4426092dc939b026c04c83f7035e38444e64725954219ac55b85f30fe6026c04b872513be3e6471681af139b42744d390a315211c9652a80e701b602644fa838f2df102be3af8952804f009c05789d2804f265400680e901ca00cc0178aeb21b22a840b980271432269c3358ab70e4a1094b76809f13be2732392ca19134e19842f98a1f0e4a110c51a809f035e0fec4ef91130c9d277eb74854b13bd))) (q (ReplayFast.packedGroup 6 0x20061dd8edc87af0c2c2b683f5254909deb1a8ee284eb042408282279da23cc471b417180f6020408385170a163b9476f90b11dc1014610d82191d523b32018c03100a238dc786827480a305c4018821b1da2040c1108ecf044e3b7402880df01e201ec40b881f1106227c13b82bb06d209841358ed71da63af417491f11db109de786803082e300c407880eb01ca010c0228ed31dbe09ac15e82bb0f720f5c0b88fcc806300c49e841699d6a3b72018ce8d04ea01440798277006205a477493d9255509de79881a11dce3b34770861504ea0f3c1e283c900a203c4112827704e64f8ca30816928a109de1128ecf1dba09dc76b427580a203cc07882bb06d209d40188ed71dc208a47668edb03363b9c30a822b044a3b747678277882a0fdc5c2405180a23b346fb827680a3014485c827680a303c415d80230582037c13b808900a21bac29492fb1dd1014607882bb0046037c13b808909ee3cc476883691dae024416086d704163b8476d819b1dce18540288ee50216169c27289d311ce0d5c86a8edd02ca088c9c9405181e20aec01180df03363b9c30a82c1011213dc1b48ed7012209ac76982610dae01ac8578edf091a014478188e3100208949c950b9a1720adc9ec8ed905a63b4c02b829d0d5258fc8578e66a17303c49e782c11da60b4c76d922d1db1138e1c68ed884ef38dc06f80f105aa0b5c7698edb1db23e741e683c91d9a09dc85c8ed082d3138c0b453d1845208ac10f8ecd04ee3b42271c0f1057605bc766822b043e3b44746827682d303c415e95e11dc20aec1da86d704163b9c283816f1d9a18540b4884d21aa23ac40e84e31e0613940048edf0b4e020477290af1c6d4e5e16a8ed294fb149c8664805811e45a213bce370206082c07880eb01ca09dc774948f14fa0b547698edb04d63e749ee8805079e0f141da86d70dca3b843cd850b044a3b3c9c9915d27c2213486a8edf11d620747e6807d0bfe00244ac84e11dca16ac9cb4a7da91e09dc7748e3702063b7407980f129a20ed44a48ed3008658a415d836900f61b5c37486eb04c23b5c40b91351dc20d5c44192f91dc64f44112871f14fa3b3aa68ce3702065344769804323d6514aa68c2771dd238dc08188051dc2142c0418817044a524e4218ea8a91f09dc7748e371dba082c0788ed906a247641da8438a3b338dc16b8edd08c20d440818f9d1da6010c8ec830d061e3b5c139908320e60c1477086d70e764be477142779c6e040c13b9453844a3b3a8b1d16311830da40488ed68873040c23082d7118210e2402c0f10dd64f3a376c31f071909dea29820b1c6e023c13b8ee10db216bc285880529260b541358ed284ef023ca2980f30eae38dca47803904ee09ac1398ed309ea0b543769163226a16b4a108ee2a91f04bca2980f11c6e524c2d485ad1dca3b8ca47849f041603cc0788e371f3a0ed49f08edf0a424362a49c12f011e082c0788832a8a703c471b80cd06b20d7c1a98ed71dba3b64139822704463b347679453291f3b4c02182d523d651e61da82baa8a7252422893b6a88701dc00680f706ca4aaaa12c10723e950863298f2b27a1504e7468e36a8131bac50a517b86b23ba41a68ed910e245ea51aca350dae58a2a03c22702e528d606694071db2252451a8ed2a80f0d349fb53fda7b20da29fdc35106be3b6477481210b6e482a9fbc3691dad4f9630a81631dce083c0cc8ed0a45b04641b1922ca7b304641b1922d1db5489e08e9226a70f41e43cd535d8b4a123c2a85177a5563ba2856c52922ee42b297dc76b1dc94aae3b68ed8a4e30eec908887f11d6185478152058a523b92277c4f70a2e13bc24b8edea3d3123c37b51c186c63b641b891bf8eda3ba28d5c3631db20dc47a7518987ee06ea8afc21700d60eec8af917d2312463400a82b2a2bf003c008927090930d2c1b183651daa3b7413483bb05662124a2143d9841e084476683d91db921c607180df01c2036c4388e370236403c7a28ee490e3099413f86eb1dc21b5c07c80e30086142c16a807f25f2205c40c8ee31106457c4388ed9061e4e04148871f2dea1dc424c8ee50b0a159a8afc1211dca457c2d385a91dc21bac774515f823a3b4407c809123560d5c8af51ab80d2458c4768ecd041a08447678edd07b24dfa8bdc1211dca46ac07c81191c6e0484772811d1da245ec76a80e123823b848df82bca383047476881191c6e083c048806902423b9407c85052cea205c40d88ed1cc2457e1ac915ea37f00e407184f4a35716942d391959dc658d4770517b8122083c1aa82c722c6416c2d4915f9f4e3b72889c4f701f23b9408d96771c6d40d62d48ee4a0673b6c8af8ed2a047046c77281191e89405e00b801902ca2124156501391ce23a486a914902ca00541565011a1523b92807c071023203da806c31f0715400628285091dca1a2c7734fed87ea07540e64fe984220d444764e6181220d5c8be4b91810a061c5c88b8f82fe3b6a423c0cf01aa169c2d285a91dc23b8c774809b2c6a57247308ed8830f061c76d4085830a05f40428ee5171e3b741ea83db010e3b842d7884706e63ba2043d159215102160c180730b4e16942d48ee11dc63ba404d849f2c6a433404387b90dd60214a104b919c6e069c1e68ed5059e38dc1da80cf0b463b9c0d383d1078e0f2c76e8b8f1dca169c28d8ee10106) (q (ReplayFast.packedGroup 6 0x444a1dbcf7d1dd2386c01780290062006407b80f910e23b5409c8ecf02d216b41db8ee10dc2444e8c48ed1041a444a8c4c0f91e624ea478a89a91c6d0ede7be8ee900620edc6e7cdcf1db9444e71f96329efb0edc7abc7ed1db9386e017801910e2191c76a43bd87963b6a00cc3bd003120062dd8ee2877b089c4444331a5963b6a00cc3b71dba006476d83cb1c3500662d180e3076e3b744388ed500da04e4767808f02d220dc8be914922f2170c77483bd0b7216c47708ee50dc2200400c8331059a3b647ab83909003168c27089590a023df471b43bd82723b3c04781690b4621c476a806d0b863ba48be91791dc616fc77086e1092238fc27043b79002170c88988551002534409c8ecf084a21c476a813d027600bc01a83b70dae1b8c77086471fba0ef476b4fdd842a05a4092803704d20fdc1908945037616ac43b86411dc645fc2b6871f05dd191e01882cd059e3b648078e36877b504c39c94da876f444c42a880129a204e47678215084a21c476a813d0276049401b80352a620edc77195612826432c76b864123110ede01b880129a204e4767821510e23b5409d813d2a62444c4618855084a049401a8dd31fba504c76b87e707ee3f243cd81bb077a0edc34f86469fbb01b438f87e70f361ce47ee556180da1c7c39d8fdd9fba3b5aaa2ca151dc154c650a8ee12a6216ac77151139002534409c8ecf042a21c476a806d011e04f409d816901b2444c2d385a51dc23b8c3719634a22700dc09d813d1002207409c8ecf042a023c0b488711daa01b4a6880d9005e00a401885a301ee21ec21280351dca479c08d8ed91c6e0b2c8898ee10b563b8ca9886d7128a3b5c39d9412aa631da4a8fc73729b71f9c3cd51138dc6444ca2a54d1805200bc01880f9044e03dc2db8ee4900300a401780311002523e07c822701ee22262da8ee490033ba44449195006e4a2c7708edb10e23b54370806d02723b3c0478169042a45f440d9179030638b44008e36a32b16bc2d6919491131ed477481391d9e085421288711daa01b4047813d027605a40928037006a1e6c35894131dae09a41fb888905de1c8c771945301b221540dd86412195514e01b8029005e00c42d185a90b5e159c7728ee125ee49e2444c08f02d20494444917f10aa20c40dd85af0b5a190477090eb1dc5504e185945f060921c67868870a0673b94090811b1db238dc285967682d340cc77481690ebe504c1a58035057940cea09834b006a0aec1af90331db9502601b9408a0673ad4a094871806a0aea0b4d413069600d415d941310e23ba41af816890e3170ca09834b005200bc01a803101ee514c1858ed706ae3b7415e88712065514e017834b0052504c01b8021006a3f54a2982bd28c31b94ad85453806e00bc01480211faa504c0a087ed28a3517c53f8414a8273b549f0c35b1dba0d747d353d18b863ba29c9cb8f1da14b963dc82b70de14a962d485af0b5a3b947708ee3013625a221cced1041e0ed406d8ed9006201e40918edb07923b749fd8438a45b085c40d806b044e398476b881711c2003c00b88ed06b60d4476a8ed927fa38dc9f186d70dd625647704e43842e01ac11390bb245a205c40d88e11086058c00780171f8e3ba452a8ee10b4e256473086d71c8548b611391b38a3a01f285dc21700d6089c0018009000a010c0b18ed3109a45bc9ee88eb0dae256477086eb1dd23f1e2d4835f22f92e860bf8ed0970b0b2cb024a4d8b8200c41b3800d201d201608c91ce8def040c03e44df90fe456c475881709c20024040427786b2547a10cd2e509bd05c6018834b06a6403c76c40e585920b3476990bb1db101468a48eac8063014471b803109ee039477280df1db6066c77380e90a1a3b7a018c0e51dca089c0188ed502e22e1471b417181ca3b940b885a51dc6086477082771dce14ac866427780623b540728ee504563b741148ecd0776087c76882252726089c33f8805236505c695280e51dca089c13b86f702e1201606f80f108be11841c88ed88def00c476a806d01ca3b9411386f704160d6c8be918d07760acc00a91688def023ca294227820e042c11342778dae086477080e51dca48b471b8f311da22014292852b1dbe3b9c33f827704323b84b1a80e51dca00c476a806d041603c47718a87091e1754481890111fe236c47788ed0dee15441aa834f1da61c7c76b8ed904da0c7c182480584323b8407984f284ef024c13b480180fa0024270421d89f24a5210cc17101ca3b942d380311daa082c10f8ed1021608ac1128edd1d9e4e4c1ad83bb100903960188ed501be014471b8f311da203941648edb1da6066c91281831dce14a410c8ecd1dc2239c86a880081cb014471b8f311da22e84773821d109a3f1c76688011dc214a4072480180623b54526822b10013f1e0288f039bee38da5d0c0512825087647580e50433014471b80311daa13dc29985290a5e3b9c7708edf0dba3c0c30a817081cb014471b80df011200940109225215e5bd476f80f301d603942f6965113062e842898e550c7a3b9a0b8c2291d9901460188ed5059e48b40818ed10436086410e8ecd1d9e3b741dd80511f8e212c86a8007229220740b886d72d0d4a961158edca45b00c476a8b85859e2e128f8d3d7061542e6358873b0de13aa640b8082970b00c476a820b045208ac766905b1db9) (ReplayFast.packedGroup 6 0x1cec18581cb0ad905fe985963109cd03660bf80d889af066c71b417f89ae3ba40bf8ed500323b34109808f00fe3b840b48125005200bc018836729a2200c07b81211dca169c5d091689007135c9e840d980323b340bf8ed501b20eec40140d99db20364401cedd09ae3e9a06cc0d904ea05fc76a885500fe3b8400c8ecd005200bc01885a30b4e03dc772811b275238dc4b08ed081b309d426b8ee902fe3b5400c8ecd042601fc7708169024a00dc07a837306da3b7476b83bb07ee036442a81bb0b56190477187630ad9135e95584d701ea01fc770817f1daa1b8400c8ecd04260494018836106ca3b5c76e884907ee0eec30a897710f23b9c43b822710a23b9440181ba89af0ba426b92aa8ebb001c8b044d780323b340bf8ed510f23b6c1dd8edd00fe3b842d7821302d2023c035883911d620dc491883110a2135c3708125006e00c4236845d07ea1d740dd871f0c82398c71b83912586038c772856d23ee3b8a26bc07f1dc216bc00c8ecd0426023c0b48125076a45a4174c029005e00c4a47417f806a0ba40bf827509ae3b620bfc2e91c3600d40bf88549c5b16d434586769c3701fc77080191d9a00a401780350062168c2d785a71dd23b941b8919323ce0b0c07b811b087238da174c03505d20dbc45fceb5057521e603f8ee10b5e215600c8ecd011e084c417c12502d245a2174cedd035201fc77080191d9a00a40178031105e0dc4a6882e90b46169c07b8ee5275240cc090811b1da2205c76c884322ba0ed48ec42e9803201fc0d4882f06e2534436b8ecd0426023c770806b02d200a40178031106e20e4476887d11d6205c17485c301ee40cc28184e109223b8c7e4843b1dae0fd439d905c905f56f447986ef0f2a050a1dbc5b31dc901fe45f8e3710f21b5c03f83b500323b340b48037005200bc70d8ed507763b7476d882f0196083c1098ed11d9e16fc237937d1eea3b5c76c826905960ab48ad8817076d20be70d8ed5117e38dc1678037005e0064766807f07763b740b488790dae215445f8e371c5a0ed40188edb1d663b6423689691dca089c1908ed726fa3b3c0479145105e098c27b8ed31d364362759c8bf1c6e215443c86d702d200dc13a82cb237e170486c84f7014220ba716c36506d63b6476b827505960c8270dc87900fe0ed401a86eb234645da45fc07f076a006476680351c363b741dd8ed5117e0aec29491ab1dc9386e45f8879005200bc01884eb204603dc1b9836522ed22fe01b80211ea5215642a88bf1db9215642a8e3700fe0ed400c8ecd006e00d41dd8ed5057646ac80848bf90aa38dc2d18037005200bc018902301ee0dcc77490a92069215642a85a300fe0ed40178035006222fc07082d7059e3b649058ed4917f0aec1678ed490ab215406785a3006e0eda42ac07f00323b3445f8ee50b523ba442a8ed517430eec7ab48bf806e168c86c807f0062149c21b8ed905ae22fc2f18eb2917f205c8ad85a310f222fc76a86eb237d22fe43c86d700fe0064766802900620eec4a28edd27363b5a21bc0191d9a00a40178031086d21e601b928a886f4a740908edd24160eec76a407f8b7e00dc86c84f710f2435440e88bf1c6e01fc76a84371db209d4b3b4ae18a42475476f48558b5250247744437806a00c442a8363086d01fe45f8e3710f2435440e884b229213dc0b48ba100fe3b640678854917f14a477287711db221545268ae080ff13dc0b482cf117e01fa5d0c2cb170a22fe00382aa90f300647668037006221e476e88bf01aa083c1098ed11d9e04fc0a084f517421b8c9d494431dd12e8642a8ed9006e13d43718f4e917f0064766812502c521e600c8ecd024a085c0b14871859e02848b5485580323b34092885506ce0d8c1b283611dd23b5476e8ed70db63ab48a4884b25ad215600c8ecd02d20494014802f006203dc4b4900f01f204747728e371da2083c0b1916921aa000c40e91b2886f4a9477486eb05790ba601a947882ff0ed415f40d990ae21f44458853231a09a41dd82e905560de49234019806e215477488712a8a006442a8ee906ce3b641b88ed510f204e476783731dba0db476b83f704ea03640b48edb030638dc716817f01063b4440b8461117e10da43cc2cb1e0521c600c88551dd20dc476a836d1dae09a41b38ed904ea0dcc76e80f502723b3c09e813b02d21b5c3718ee1059a3f7443c82ac90ab00643b68ed906c20d8c76b8ed510aa21dc43886d7128a37dc1678e3690e3215400c876d1db20d8c76a806d02723b3c06c808f02d246544188df71db638dc0818ba090ab04e476780190eda3b641b28edd06c23b5c1fb83631daa09a406c80f502d2049401b917f10a20bbc0dd871f0e4619042b68ee2876f020c27b90d881b3006407a80e102723b3c0b48029005e032c10682151da23b7494d8f311eea0dbc7748e371db23b5416580d91dc226a474184f7200217b477240d98062510a00cc02f005200c400c80f701b23b449d48f7d1dd2489c79e40d9876e3b8c7be8ee910e203648ca945307af1ac47f740d982723b3c1069113076e3b8c7be8ee91c3600bc0148031003203dc07c88711daa01b40478169024a00dc01a80d9106e215449183210eba3b5c38f83d6a227444c77083b723133b8c36b9634a2273df47748e1b005e00a4018801901ee03e44388ed502723b3c0b486e10b5e)))) (q (q (ReplayFast.packedGroup 6 0x45fc08d800d00623b5c7c8826524160d8c2d88ee3071a0c3413b406d80da16cc97d406d801a01c400c843b00da3b6416682d31daa3b4c02b826b0076125c251963e80db10ec00681711e623b44038803102324834807920b1dae0d9476a809104d237dc76e806d01ca3b34108852907763b941598227231a3f1a21dc00d006210ec76a876d1db20464905443b9e623b44018843b0422373a21dd2ab001a05c40388031023248348078ed706ca3b7421d83bb1f2d060e0c18ecc8877251443d88c310ee23bc08c80190062121c21d8ecf07ea22c432086571dc616b4752906a87930f240e64085810a05ca273c5bd06ce403a26fc5a709f2494226bc76f27a10cd619a85c11e710cd619a8031249910e601885bf08720d8c19a924c887316fc76c84f500724cfc7a7443780620cd490543c987ea4bc219acf6902423b94198cedb05d30ed41e683c91d9a390c76e42c3859609d491842639d9a085c72b417f8d561b4a0b5c1032725033600682751db2089c772803100f205a44b48ee102063b4476680cd0c2a3b9c067c1991db50336766800d04ea3b641138ee5006201e40b489691dc2142c06780cb019a479c2da80751daa191c36e9017202613820b4ce3704ea3b64067836706c60d847748ed51dae1b6c167894502d23b8428584de82d338dc0818ed1171e3b3413a8ed906c63b541b28edd07760b3c1b38ee90db60d8476b894522b6205c43d90d5044e3b940658163000a020427b851709da3b7a06cc363117d0146006803112d24aaa014ced11c6e00a40288ed90662033c06b80751daa3b6c07680dd0776261c769838d066a3972014c00d006200a403fc36723cd014603a80511da900a67688e371db200a42d1803101ee014476a87ed087238dc01491d880a325847ab402986e20dcc76a89611db9006601b807f1dc20364767813f028200642d185af0b563ba477186572a3e15b200cc0d91d9e00647668169024a00a4017803104c601440b58ee909ce170c07b817f1dca4ea49158ed11cee3b620bfc2c302fe3b42161c07f1dc23c540b58ee905863cc471b80191d9a05a4035826300a20ba4273883324cd0b0e0b58ee905863b54014802f02fe3b4479895c91c6e0b2c76c417f80a205ac77484e705d2098c00c8ecd02d20494107916c82d70144174826301b23b3c03f8ee100323b340b48125005200bc018816b1db248ac772817f1da2083c4b38e37201e16ec771809322d905fe028816b1db2098c00c8ecd05863b54174816900fe3b84370880282d701fc77082c31daa1b8402882e904c600647668169005200bc166817f041e3b4479892f51c6e3a0c772405184c60b0c76a807f1dc20064766816909ae01444178ee90dc2457c76e836506d63b6476b82cd0ede2514772887f11d64f246e58ee321563b7a028c0f504c60b0c76a807f1dc2006476681250196089c13a8ee51db210dc1b3836102d63ba476b884b0dc20142417c26305863b5400c8ecd02d204941b9836d1dba3b5c10b83bb2435135e13182c31daa036476780191d9a05a409286571dc6024c26b882f1dd20dcc76e8217240520be26b80d91d9e195c771864104c60b0c76a807f1dc2006476681690dc2457c9078edd0e460dac76b44d781ea098c00c8ecd024a032c11382751dca3b6421b836706c205ac7748ed7108a23bc424426385863b5403f8ee100323b3401886151dce098c113827505d23b9476c80f50d1610dc1b383610cee3ba476b86e11d5a52dc424426380fe3b8400c8ecd0c2a3b9c1618ed501b23b3c0928029005e098c107821702c23b4476e8f310d1e1fb471b88551dd23b8c370849109ae4bd4772895911ce43549f28eda89af1a3c07080f5218a112c0e1905684c70b0c76a807f1dc220bc76e826306ca0dac1b98ed91dae3ba404882690dc20b34a32426384c6139c4288ee884c7006476682c31daa21e476d83b5105e3b7403f8ee10c2a3b9c06c8ecf00d605a4018883122fe239413182a509ae3b64236937d08ba3b5c1fa91bb061a0e2a26bc2cb09ad098e1618ed501b23b3c00c8ecd00d605a401a8321228a3b5c131840926f64df476993b7061a117c44c8ed891cb1b847d34879905e3b7443c8fa6905f006476682c31daa05a409283bb105e21e477484e722d121e600c8ecd02d204948b4885180fe3b841618ed50dc21d5c06c8ecf006e0244049888f1dae3b8c2dd86570ada1cf4951482f85863b5406c8ecf00fe3b8401b80f5105e02440498ed71dc60db432b856d1dd21cf437092a3111d20be00c882f1d990b0e8e082c290930364767807f1dc2190432b89791dc520ce10b8f568587212417480d91d9e050409f80191d9a05a40928035106638dc7988ed1041e2144774946109ce0b0c1da916890a300d415d93d91e7920ce00c8ecd10920ba40b48125006a214441982171dba00d445f48558b765b1a428c07f1dc2141406c8ecf006e00c404980031dc601f42dd86570aca208433b856f120e19e42ea484985d20364767807f1dc200647668169024a00a4017803500623b9497a85b51da203dc107811b1c6e212430a8ee70d1619dc32b8ee3012620ca424c0d91d9e01fc77080191d9a05a4092916d11ca024c27f8ee31dbe195c8554837a3820aea198c3311db9200e8af8edd1db611b48d744e781b23b3c01b80350122024c76b8ee30b7a) (q (ReplayFast.packedGroup 6 0x125c159917d01263b8c2dc80f706da3ba418786d701420c8627b90cc861f060c76a86db111d0ace0678ee1056643640b48ee5019e3b8404285c11e9d0b0e0b48ee502d6033c770808503063b541a7806d1c6e0b2c13a806901220c848be86d71036098c76f8497056651547a742b380da38dc04281831daa13dc1614263808a144479f416982d6033c7708077010a060c76a834f00da38dc165827500d200c42d982b3001a03dc1b68ed7012205a48be832110361b5c97790b11dbd05a615980cf1dc201dc2d98031001a03dc1b98edd06da3b5c0368e37010a060c76a82cb04c608440b484f71da248448a68e7c84d3083c76842639dba08441a1416b819e3b8403b808503063b541a7806d1c6e0b2c13a80310b4605ac1318edd27363b5c1b18ee504d20c3c77490b11dbe011403d881722b61b6c4a24363810a060c76a834f04ea01b471b82cb02d6098c76e80cf1dc201dc2d485a51dd23b8c04d929a861f00c40678ee100ee09a477485ad1dc6168c04281831daa0d3c13a806d1c6e0b2c0b582631dba4e6c76b86d7128a43348ad881715c109a604281831daa0d3c13a806d1c6e0b2c0b582631dba033c7708077001a4a6a0b5c019006209a2067c0190062033c06a816b04d32e440b940cf803200c413483b51e220c3c0368e37010a060c76a82cb069e1b7413a87ff0a123b9c10780cf1da109a60c18ed504d23b9436e806d1c6e0214165834f061e09d43ff84ff1dbe142477384f7130e3b4c7078343a17e3b42187c1831daa1b74042834f00da38dc1658275003200c40b58173076a0aa20b5c2691dca02140c18ed5069e01b471b82cb04ea3b3476d830f0dae0d0c774850b02d600a41b18f5705960eecb43887b22b6435440b9437000a2e121b1c61503323b9a1a1c06d1c6e02140c18ed504d23b941a782cb04ea26a427b85091dce0cd634590bc861f02140c18ed5069e01b471b82cb04ea01a41878ee90dc216bc447875d22890c3e04281831daa0d3c0368e37059609d436e850b230e3b8c75c8ed71fc62512134c08503063b541a7806d1c6e0b2c13a80311d06135c28285a71dd209a476b809906da03dc0398ecd106625f4187426983063b540368e37010a3a0c77482691ead0c3e034833484d3060c76a82690122169c0368e370a0a02141a782cb04ea01a4187833591da3aa2187c06d1c6e141404281831daa0d3c16582751fce05a610b816885931a4c42a418383060dc4159cee90eda02120c1c1831dca01d401885b5001a03da0c1c08506ea3d12042c0851db105a61da8e451d9903962e28511150e123c79f8759102e23542a8408580da38dc00680850dae039476a843702d23b8436c93d082d30d8c0368e37066a0eda072c085001a00c436d86dd1dd23b84066c3670685021676d8085019a03b48e740cd80da38dc03a8ed5059e01cc0668edd06b6098a042c00d00da38dc00c8031010a0b3c16a8ed51da63b6c905894904d60f3c1e685a3078a03347e68edf0b7e4b9c7704085810a3ba4006806d1c6e00c407281831daa1bcc159920d01ee3b5c0b4894522b6205c041806d1c6e145c28f8edf044f23f4773418381ca0214774800d0062482c0c18ee111e622240368e370a16003400c8227061e3b4c4a4826b0f723f3476f84df008a23ac4108f3e83070d8c006803103050396006806d1c6e00c41648ed5086e0d8c9ee8ed301ca0c3c7708969066a3b921aed13505790c3e0368e3700864be440042c9810a3ba4006806d1c6e00c41ae82b3241a03dc76b8169128a456c40b82c91dc216bc0b542c980da38dc277806d1cd50ace1ae800d00da38dc01880f50b4603940b58ee1030725a497d416b8a161ffa072c06d1c6e05ac0664085801a0b22036d02300da0c3c76c406da046060c36b80e51dc201b4774800d1e623b440388019006209d43b88ee50b6e42bc07b8edf06960dc41b6837309fa3b5476b8edd1d1a0b34048826904223b9c8a29271010a3b320c1d02301ca3b841598ed50dba01b4774800d1e623b440388031061e3b643b882cd1dca16dc85780f71dbe0db41b984fd1dae3b7474684611dce2e54938818308fd0c3e0368ee9001a01c4164c03106ce4322159c0e51dc201b4774800d00e200c41b8933f204603dc2db8ee510de1dc427140e580da3ba45268ed901ca046c73340e580da3ba45268ed90b8200347988ed100e200c407b834b06e20db41b98ed51dae3b74166826901ca1b5c156918d11363af47698771240a4892072c06d1dd2293476c80e51ccd01b603686d70db23b8497d80e5823642b2036c76b1dca01b477085af215e3b7c27e848d09c223a48a480e51daa0d74159876d1db237dc76d8ecd07763b741b288048567046c1588ead059a0b2476b8ed91da60d8437640e58566223c0368ee10b5e1dac77290af1dbe13f424684e111d6046c0378f311da24f8c76b8359061e0f6441c82751db20d8c9ee82bd01ca52a41c6430fa7c63b5c7b48f551db20cfc76982d3061e2d7a159c06d1dc216bc3b58ee5215e3b7c27e848d09c245e40378757001a3cc47688071003200c437982b300ae09ac01d86b30dde0f743dc8ecd12920da489e820f1db23b5c76e82751cc10ace3ab806d0de61dac77290af21be03949fe92aa82e30d4c8be40e58ed63b9485796f51da601b477085af1dbe13f424684e111c6) (ReplayFast.packedGroup 6 0x38dc028800301ae021407c8ed902460d4c1a680291dd23b5c7709073146a1b5c3748ee325ce519c740400580623b540508ecd00da38dc0288003010a03e400c80051db20d341a880291dae3b7477082730a1659dc0679493102d00160188ed500060284766808500f63b740028ed722f63b4c13580d8800b01ec76e80311daa00140508ecd00da38dc028808501f2006413980cf1d9e47ac01e80431da60c7c14b407b810a048477280311daa00140508ecd00da38dc00180d701a603e41af90bb1dd201ec40b922d2959033e9e18cf726f500c69f08002800b000c0368e37000a3b541a7835b06aa0b1c76c8edd1dae3b4c76d846d20190016001808501b601b471b8031000a3b741a893fb1db23b94198818280a3000c042811d1db20d4476e83531f4d00a600183511dba0d3476b83531dd20d3c76a8eb52105000e04280dd000600a442393a88053000c03680d5010a048c0678ee101423b3407080510051035600180d501423b3404280f901c6038406d806d1c6e00c409092a51dca3ba40728ed50fda3b74323905a81cb033c770806d1c6e16a477486eb0871033e0508ecd010a01b42d385af1dca4ea4014c0291dd1000e06781691daa000c002ceb500da38dc89e939680070284766800504d2033c0b48ed50006039476c80851f5a4ea2002c0cf02d23b5400180a11d9a021407c806d1c6e01a48b08005008645a476983b5030d000e0508ecd010a03e4070806d1c6e00640188091011e0344001800f1dae3b3c03d827308124f0c40b937b20ba210c3a6816319ee583493e4169819e0284766808501f201b471b80691ba6375413a845f02d2205c40e82a910d63b441078aa1047e23b4332808f1ee105a60b4808501f201b471b807b044e000c15542a988de3b6a13ac2751db205a406782a9055602140508ecd041e3b449d48fad019d089e04280a11d9a083c76893a901f201b471b900501063b7c78a851b044e3b82155c2751db205a40508ecd010a03e4071806d1c6e01a4476917d22c225fc40b918d000e020c15684f709b61b5c2798ee085530284766808501f201b471b8091011e034476b8ecf1d7e454213ac169019e0284766808501f201b471b811d1da2083c8a88edb076a11b40728091011e3a62072c0a11d9a021408e8ed1041e048477280f901c601b471b806911da458440b8045010649a40728ede82d3021407180e101b6191a072c5051dce4c0477040cf81423b3404280f900da38dc76e821701ca033c76a40e581423b340368e37010a05a476c811d1da203944a48ed322c6060e0368e3712924e5a0b4c0e500da38dc0b482d10596060c769826b1da905a604280f900da38dc0508ecd1dba085c0b4905b1da905a6072806d1c6e05a40218ed3030f09ac41b416b81c20aea0b4c0a11d9a3b7410b806d1c6e01a404280f922c2039476e80a11d9a021407080910006004476b81691da609b40c1816b102e456c0c38f9d1da9061e1dd82aa83070214070806d1c6e0b2c15d8ed482d7021407c806d00f638da0b4c0e501423b3476e806d1c6e0b440b48ed5077626ba0b4c8c101cb02847668edd042e021407c80dd00da38dc00c83b501ca3b540b580910126003c76b8ee304e6060c76f96191da605a47728121030d05a600c80911dae09cc0498ee3010a0374b0c8ed3001e0ed40508ecd042e03e40368e3702d2061e0c38ed884c71a3c42a418782c6453cb2d418382d6003c00183b501423b3410b808501f201b471b81831db20484772851127be01f20c1c16b011e3b3c00783b501423b3410b808500da38dc00c80310ee24ea4768846102c646d442581d510fa0f220b5c3b501423b3410b808501f201b471b806911da45f440b886522de060c0b4816b1db24bbc76f418381423b3410b808501f201b471b8069003200c477293a902423b4476c915d08c24bac7678fed154105ae0508ecd042e01b471b808501f2037406d801902d23b6476d83c5079e05ac769804305a214748fa416b84d63f320b4c06d066238da072c0a11d9a3b7410b808501f201b471b80cf859e416a050c019006205cc7ef80a11dc21b740678ed9069e01b471b82cb01423b8400c803102e62e4404280f91c7e1ffa067c019006205cc06783bd1db9033e0508ee1003200c40b98b91076a033c76a86dd010a03e40368e3706b60474768821102423b942828870819f00640188f0d02e502860c38019006205cc5c883b5010a03e4071806d1c6e028477293a902423b440d38ed9079a0f2c1e883c71daa3b74a7782cb069e084436b82a881433b9c00c803102e62e441da808501f2038c0368e370a36028476c811d1da2069c17483cb07a20f1c76a8edd29de0d6c10886d710e1028603685c5010a0dd45c78122810b033c77085bf014205a477280cf1dc201dc04280e51d9a085c1098edd1d9e025c94d8f4e81cb05a4772816b019e3b8403b808503063b541a7806d1c6e0b2c00c803102e60ed4131881722b6484415582b11dae001c36b80992c6a497c07b8ee31dbe0db40728ee884c705a477280cf1dc201b471b808503063b54165827504c6020c76f84f724d902860b48ee502d6033c770808503063b541a7806d1c6e0b2c13a82b31dbe011428891f50142024c8c442b385863b5c04c816b019e3b8403b808503063b541a7806d1c6e0b2c13a80690062))) (q (ReplayFast.packedGroup 6 0x3912794c4431e2b105c206416b82d60222788c189032e449a786c6b70ac61d1a399c7950e66196a1a6c091069a45f249cc7d512713c0e3fa844300613ba617c9608940741943328a029dcf29a471d860a9dc702f43a993a2934f17cc472c1af1005172e4d3842111ca2cec2e58b1108322c841cc87cf1dc62ccc31693670c2251cc5a24ee388423b8c3878b4e9dc710842e587d915fe1c743228b32934f108457f8711169e131438e8b32934716f4a2648e5884223945a784211dc523962e584211346269cb6788e5052a41e4318969291cb108426589a3134e467c3ca88e49d7f5a4c3ca919e93af06a475f49258f52275a2e5c9250b961084772cb4f1dc71c4457f4c678c6a4daa2e5c4211692268c4d3841916422c4459f87d9131a2ccc31085cb168a319ca758b3b1dc2249ca7b4ee18f9e1e8449745cb88422cfc3ec898d1666106459087cf16221e847708b3b0b96191a770c421167e17cc3ec898d1666188435487d70996467c19d859f0ba615044f54c678832319a472c60f02e205644724edd85ee1ae413e4925884210645888925167d3b6e31a912c98cf132cb678c66924b2d443d48b4916420e643e78edb028a3b745a295050be6275c5a789691666174c31089249dbb2d4477191269db72d4459083990f9e3b6c76e8ee126ce3b8e31a870516653b862658edf8982006276ed4eb19213b6e59083990f9e54146484ed98f3e4fba76bc22503a13b56a0f911b1ced22ce21388b31ced0e2604e83889da7130c5d04ed18ebe4bb2767c11724493ae634f8eb89d9b1aa40b84ebfabe2119275ec33f013a37da75cc4ab02e13ad62e98e9e9d6712ac13f81709d5b0fcc0d04ea98b7a1592752d41f18653a6e0d795a523353a66b0b83fa9d1b1eec1f94e8381f649ea740c7cf084e47e273eccfd0cca2c8273bc42707f539d673a8fb90eda3f2a73ac7710ed63eea739d03f20521dbc8214e71846a5892735d33f07d1399e6358b0d046a30fa1adc35b06ae3f9272ec13b280d395e3af8f2a9ca318d49414e4f8a9633ca722c15102b200ea4d7c20d135d20de358883692bf20044af4e43841a56ca2acc5592dc138fe20c8f669c6f197ca074e1b84b6593a0f7c6bd03dd383e078957a9bef19949894dd58b5652926e9c57126b916de09085b6876f0fbc1db421d8b4e0872273c09b09cd373e09092ac9b9709c4b244d6381f65952644c5b126c531ee0eb961087a30facb0e41f983f20f425d0c74925612e46046964a83a708840e94b8f822a5b125c2c4552ba12dce03895de933b1f344ce4b5f8836565a3bfc7a10efd2cbe3ce933c95c31994a964ab98f621bc2550c63126b524f63d0893c950f198c98d4a4d882e322251ac3a12a1d28be08892fe93ef1e743d08c6883eb04440fa42b38cae0aca4f6c061224926be07e96ee9353084cb3849998d3a1f542cc4987862259ca4bfc05f09321634269497d86da1cec99049798f223ca24bbc36f058125a631a8ad092cf08d44f6486fa90a21bc63d49618cc627324afc06712a31d4ca22494987e255924a2c7990caa2aba491c7f5082e5762474c96b230a0fea472c15114d917be2f7899891bf224c18e48c38352196a460c3ef218522fe2fb94e691370adc13e48998f5e2ae2444c58f22e921fea1c92930c150aae3fd841f26de0aaa43ec4b70c1121ee318934290f319840d78bee90ef0514acc48718d52467a437c71b16e521462fb94e524b5212e5788707165d21263a78559097a167a2dbc5b70bd9211e2ae87d50fc21d0a41cc0a70cce422418e48378ebe4bb43a3874d13cd20ce35886b5061520be30892210d3920167f283f71fe5200e2a5895f0e4d20063a594448fff110c27e417f8e9205fa3c6c04b0962237c055475d81aa1e54b1546ed8c462662375c20f04751ba635087a90f19191e32e863f8c42477a2e0c5f70aba5a9430740d38d5603543a7817f1ede09b402e832901a5168e261968a89fb1fd424184812b921fba279c09d062227da277d15921b113b61b7929e89c7044406244d78ff64cd216ac2d50d820204a4b84b4894716c42b244878252492221dc20500b6080a21cc06100ba081a21bc2e119590f7620c82f92dae31bca1d43d98266073a1e8c111079f016c06043cd8e8a0d1c2de944e80333a5400c42d18e9652aa165c6b901a90b1e16582d11cea0b1c7d442d185a20b1473942cb9f4239c41658f9e8797012c07e81d9274206da1e4c40914d10f1e01a802105350f163a682f908320d1a1dec7a121490ede31f87b30f8d0d8e266860e8687199c3e943318842080a187ce4f08190ba63d287a31b1d0b3e60e85cf18150b0e04d807506e252c215dc09b0b764ef2159c2252ab10ac61cf959c855b4cfc3a042ab8ff6107c51742a9883e105c0e642758ea617a2134c65f0a964cb4a07422787320a34b5c82e114e2076c1d84187814e199ca504183a46a0eb20b8c7510da505a63c8913681cb3d2cb1740d9a1a254d206bc74d05f21d1206ac55d2569034e05f80e1022a43dc18240cf81ba254408f96190b3902ee3a5875300cd02863ea80858b32167c03dc115017d01b605d84cd0b3d01463a99222807b04240b84031883e1212014c58926aa0094a3540199ca2358a002c05f2a75000e00283b500623b540508ecd0006021400c89491da645ec9fb4019800a0ed40188ed500da) (q (ReplayFast.packedGroup 6 0x2cbc3bf895b12c6234c409804d121224b434095c50d06186430d85f52bee08c42d3814d1076210c4768163085a118c1a78d2881d71f343e7866b19b903764088688814b0bd405e80a50936129496e40a5803a106c5af803b0812569a051d5a3041101de3308bee80eb1f3484c4073803a025401d9079196501c608e908e805b0484905401da90a00744e79361014a1c344e1402b898a05fa00ec01d0e364e2200ec01d0c6a03bc06e807700e214ec29e84c10bd50076016807500e20074015807301d611b423480ed24861d4414b80a281db03ac016807308da01d4038801d00560a7405140eb8cd600b403980ef01d62774830847501da3a243da92430ea259ea4eec02d0ff6096c03a8071090a107475580a281db00b4039906108ea03b4134c74d248503b607696830c7600b43fd825b0d3a1c6c13440738c7600b4039807104b606924e4c7490fb509a67f685dd151a1714573807700e214ec25582691539270620d8f42932319042b244358ea24282134c66b04d22aca1dcc74d21410e461018ac5040100b61dc843507de26440168391139e270c37e89c8872300ac00e802d053a03b406e807500e20e424dbc635226d00b6052802c932310d43dc946f077210d41f7899115ae1c6c4e149918e220ee421a83ef0e1a273a016c3b9086a0fbc9c4802d136e26443848a6a932300b43dc946f0e2a299a21ac991005a10d4a428a7487230e4405149b38f9a576a4c8c0a5225226422f7c6230bdd26464c880a580ee01c431a80a493230ee407680dd00ea01c41c880a313861bec1f996971391216e3e68c909013108405e87530691032e065807c8c2f1fcc9c144359d1a0ee630b83b901d6037403980710c6a10d40d2815704bd185e0388073077218ec0d2824f077201dc0388abb0a790ee64d983b921824e2430b89c11d5e00b40398071034a055c30f899114b2199411a85ee8c2f01cc038863103490ee611683b9095643049c4802d10b6283c40484350c3e18c483d89c10c2e258c2fb892d26a2297242dc3b9095601d403989790c2e18c4304461781d6037452443b9936643049c4802d00ea01cc1dc83df12f21094521822d10b6299c52c86171382469c3764617845a57340a289fb08ca232c45186170765216e4d990c10772290c116807300ea0f7c212897927121e740168a5910b610d430f934a90b708b401689b3028a06340ab969313f6264452b84650cce232c42d88a32dca07b40f3919b075e29bc05381a9144a0e5454289dc948701cc0388eaf034a18c4303815713823ef411a8990877301cc03883b9034a00b4507822d00e601c40d18809828a26cc03a807113f6476c6d79360877300b41dc8a6721824e2450787a70c3e1efc4b1892d101208b40c6863113824d4452e85f70c1e132c4b08a56901343049c4802d141e1e9c30f87bf12ba228c7578145283e27ea1dcc02d141e43049c483b90c3e27ec3d387bf12ba228c1cb83ad0c2f0a249b043b9805a0ee450789b300e601c430b8425034606944fd8145045a48a230bc02d14b243049c4807300e2185c6f68f5d0c4627040d181570cd627ec302899114ba19845ad46178c2e01dc03a9641077618547fe461780e6290c7ac861520810ee60168a5921824e240168a0f0f4e01d47fa80731eb60eec81c8a510c3e1efc4ad83b900ee4114711879d0c2e202437e87ed0fd61a7c37c8a6a94a301cc7ad8077208a00b4a40904a9493544c12f4a37946e3f5a521c07700ea01ccb208f5e946f1b847ed46398c72520a4d9ca3714921c1c4d94a37946e290cb4b8a5094871c0c52487b514853fb603b80750d621d7c9514a4380ee01d4386946d14853b2e1288eca9fcf0c042094fe380c64b427efc74d05f22a1420887970fb61f8c98a4fdda5be10f49bf4fcb8f36102cb3447ff882e110c32887fe9f93571c27e48f38f2e1e4c3cc86f529b223ca21ac07108693f1e39f874506da59a27ddc75f1f453a1e3a784cb1d0d3e5e261957c9e6f446430289ec9e0f1abc13586ce80ab01540444e759cea076c0ec8f369ceb000c0eb8f069cbf390472ad143101535960d7904e93a735949cf8dc68dcb1b943868e5e8dcb395472f8711174d086686692ec82d7015c13580e70112038407193cf02d649b47cb416b80e2015c13580e702d6022406d80e1279e1ee410c86e51f2e0a7436593872b724eaa10cc26b00ae039c0b5808901c239d49e7401393a6004c10c42b18266195c1584ef9811a024c77c4fb98ca616eca8e42b185620c3c4584fad883210327d4c5a50ae617548d680ac9f4f024404680931e313e7631686109ecf41e43074b5986fa2d62073cf6704d63e747cb826b00ae01c47aa82bd02da0a740738a6d2c7d3e767b3826b1f3a3d54a7e8fa9031e3e9a7d4cf9d1eaa09aca7e8f671f4e066cb1f860d8f2a18327d3d5b52c7d3e86722860c9d133a2433b44b5809e12d27cfc7f32bad3e767b3826b1f2f015c14e86a92c7d3a263f987ee9ceb09ac744829c9ce739d47398461205a1dac8174f918eda40b27becb6306fa2e5a7b8c04703b64e927b3c05704d6131414e4f57843e1a727a9c7d90faa114ca9b959f0fdd3d3e06b85bd26293d1602e829c9e7f4c5417c874d081a1f8c3ed4f3d8e9a1ae417b87409e73106417c9212861f0c3c20a4143839617fc0a1492b813224aa798c6b70d72) (ReplayFast.packedGroup 6 0xc2c8cc836b0fdd0f4607880df071a0f422f4c74b2d5d13763a58ed089b31d4c05e8346880706bc05381ea87ff1ac43af8746877f1ed43af8cb71da10eee08a85e886ab10647ef434f85f253c406b42ef803a106c0e292cf0ac622ba166c4d1285e183a163c01d21fa5b72063c0c71536016c30742af818e2a6c02e817e8433106cafd8d188377557c8e3416182c21024b1541618e9615743f6874281bb08d42e780dc8287106c99540eb81d608642fb940502c2183c0dd82af058e050c893863700310b1e00e87b50d621d7c3cd83a5074e3f54a9d8f0d0816196a157c143037608640b091270c6e17dc30780eb099a539402f83c5055e35146278d67180e0a346ed80a71666106c0e28c52855f08642fb81610c1e017c07581bb29ca0f140a191270c3e1f443868c03189654ac3bf423182f21e6a0a1c01d0376058410c85f72b9a449c31b861f0c1e501407586ab19d613447ea879b0f6e08c40a18d6120f6326a0a1c23104320584893861f0ef61efc00e80eb069e0864a028161224e18dc0dd8ceb0bee183c26886ab1faa1e6c3db83f30f6a44ec98c84cb1a2a29dc5398d4f1ad62ccc6278e251bd608d426e8149028e37fc0c08197145e050c6e68de30076358c130938c8463058410c91270c6e0b1c15782311a9d0b1e1a782311a110abe00e80eb069e0864a028161224e18dc0dd8ceb0bee183c26886ab1faa1e6c3db83f32632132c3a495cd0c3e1f441578b2d189235043bf827f2da62a6c26c8c00855f00744b1892d01d608640b085f703761aaca02860f09a233ac7ea879b2632132c893861f04622ca469e82a5846a2582118c01d12b6242410c94050bee058430784d101d633ac7ea81bb224e187c3c1877b04620c0401d9153028508c600e80eb043250140b081bb19d617dc30784d10d563f543cd87490fce1d020ddc161043217dcae691270c6e187c307834f01d61f443e58d131ada35346af86ed12c608c449681bb09964c646a18b31046a27320ddc1bb01d508c63e589d2837700742fb860f280a3a1c67584d12ace3f5401d879b0396588a0b0d48502c105e600e923a82c308643358145043217dc0bc823102c206ec32d4231803a0864a02814502f23cc42fb80eb0fb208c432d84030e8908c600e80eb043219d420c87d9280a0d3c0a281791e6205642fb90cd0ac639147ea96e306021e6c3a087b70fd24a4c00c82611e0e2e841f9838b1c16181c7148e251c4237b470c83bb059a0aba0ddc01d043250140a281791e6203ac2fb816103761e6c2058747250e1d7c00c41bb82c21ed43f3823082c3007410c94051e6205642fb80eb0aba158c7228fd506021e6c20687e902c258240c994ec82f31f443e5886f1ada357c6a6862321d905860bc861f0376058421287d1165e234c231821901d61f2c3bd87e50fda19ac715876f1c4e3fc42f282c71abd06ee3e58d6d043203ac3f287ed0cd60b1c6b08d450bca4c7a0bcc17902c2109410c87850fda38ac8938145075e228c465876d08c505e67148219189e3114311866b189105861a78c3b02c206ec0bc8145054905e61a780eb08a6321421287850ef60ebc45088ad077e0a8c1aa90c11a2905861a78c3b01d6114c64287cb1a26109410c87850ef60bbc0a28179075e228445683bf05460d5468a87af07fe1d7c35892a30ce6058427743ff990a34441538b8c86ab1f2c1a78d130e060f5c68842ef83760a9610c85f70ef60d3c68a82191cf61efc4b1892d0f960d3c689821901d6573468682a508021f9451f83fe854b58ac51f8d0683770d3c61d80eb08a60a94a03813b03750a961a78c3b02c206ee5c6834f01d6114c64287cb1a2610943c2877b03760a941d688a1115a1c441df8d0f054e3eec68842a5850a2fd420c8f3e83771f2c68986ab0d62343c37d8d1082c30d3c68487af01d6114c64287cb1a26115410c87cf0f9a1e6420384052c5619ac6838d0d0bca173c6f78dfb1c2a057c0b081bb10ae2e34a23888b1c1a0a941aa82ee8c371d7cafe4469871638621ffd24b1a0d0b1e2ae874b0e860ffc3ed42198f9a08646ac871b173908663e6834f1a160b1c30d8bff06fa08646a887d113de520c212861f08d2118c3b591d711a1186e3e687cb1aae03acafe8ee91aaa1bec6a94469858e1f341a78d0b061a0df41c58e1e858f1f343e58d570ebe11a210cc7cd04321ebc6ac87b5058d13660538de288eb11543b187ee84331f3410c90f91ab108663e687cb1aae1c343818d531aaa1d243af82192d4111a66aa870717390d3e00e80eb08860d3c3e587f50f6a1fbc3af87ff174a1c6c1f88d6c869f007407584432dda252407584170fea1f2c1a78d6d139200621a7c0eb082e1fd43e5801913921c0c6b442c78e063552118ca4b003103ae3e7823119ce03aca438cd484631f3c118870d19c108c63e787cb19ca1d240758cd50fea1f6c3818f4b19c60c9c86696a081db112426c40eb8f9e30cc07580ec81df1d343ed40ed803a1f343e78cdd0bee03b467387af0fe228a466f80ef1196563c3e18637163e1f149b39127046a063c0c591a102a239142338b8313da44d41ba82c681df1f343e78cdd01da339c3f888a30f8618dc63e9127028a3a92076c7cd0f9e33743e880ed21da336c311866b19bd03b63e687cf19ba288c51387d10f061dec0a28aa5224e336c66f861f0dda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a42f596bb14aa039a856c27f0efd42663db8c34986f2a7412e841d090930d61f583e096cb1c6c5b24bdf80ba0184104477d8f3a1dfc4378c3729f21df43d293f3186a0b845ef508f94de0822844c66f1bfd420e354946d092e55325b8c71b16e10dc63db8e150fde0dc41f44d3f8cc6197438c8d3ea08312fc820507784fe41da840c74f0b463a1c767907b84fe53ca83cc00d0da21e5435686af17ea183a1f2c7fb213d05ae4848f4682d305ac262863507ca05a4b3e896902ee25e2839c03920e541de36887950c112dc63818b7087cb1d4414a83e50d9941ce01b802522721d44264506b81c203d42f54e798e3239e2073c0e70da1401635487b9001a437c26884bf2a9e4012830c7191bdd416eaa682b720831aa426890049fbf132c2f24f4797ea5732621c02109a23f7c8204b0797ba310c7a38b069fbf56e400686cd0f2a1e3c7ef42ada7c60ab2264c00d099229b43665057898a5572825c4c50c6a410a824c193031e41fa1f2c00d07ca05b45365047846a4b8a822cb9b0c462e7a821d5b9001a1b343ca86af18050f963cb83e4a083003436a86cf207f13445364ecf89964da4b4943e58f1e0f926e1c1a31d9e06821f2c3e51b860f8a81cc00d2b72132c74386cd206b1abc5fa4dc39e0e53f229dc16b0a75360e6c18dc29f4318d48938fa126cd40ce25b8a669a6734cc3848b92853700e4012829a99ff1f3c67f502d883e534a814c5bb202d0f7e0ba83de84f709ec3a150238c6246a280bc5f72d49404e02f8208a02343c403392daa01f17dc3cd500d835e36a2802c90915cd039e073853888a3116407b444f889e114407b500187c20f9422792be9fe33fbc305860909762fd27f7c5f912122fd426686109e8b0d047a283449fdb5a243054fdf93da183a7edc5b309dd3f6611580f69c531c347144fd78cde34f46ff4fd58b8629ea7e6c5c306ce03da7e4c65d0bdd03b61f580ec9d37198474d4e2997a2350c7148d3d0cde00346ffc63b0fe619c44a48dfe9f7b0df42154fa1896e2fd2790c63b0f8a19c44a44e299c523c827bac45313812cc62e18b309ecf1d9c3b280f69ebf266c0a9803a9c3f112470f4f538cc6558c5d74e299ea638a43dd86e50e362ee438d8b890f9e558cad58bae9ebb054c6194f5ba0ee118a7a9ce290e363d4a7acc62317713d4e20d84532a7227040d48bc126222ee2714cf210e362bec3dd86e50e363d4c1f58e289ea71c6c3328b93046a17bc5dc4e298cca18d45dc86231c52306a7a1cc1b17713cfe3818db899ff1f2c67f4f3782da00ea223c44701ed3cc652e879a9e471d7cb3d4f218e362f2278fc4192bc937ee589866719292cae0f1831c964f37ec5938b2a9e1b173c7a34f038ac61cfa757c4211d5702f410240a3814602f46e64ea58ff6095401842ab84aa28641554e458cc20b847224e8da4ae0fa273dd6471865230e2a088c29ccb03ac5ee8bff0bee2d6a6a0c65f1a8139162a585f3035e4ccc327482f883620ba715c0eb1892306c6224e25a322193a711c2e12b1938862248a7b07d601fc23f4e1f8f6e0fac27e4e15ad061fba706c66b1ab137feb5e80f69a5319bc3da8b5b0f2a1e642fc954d09de0a8cb508d29084a28c4a284dfb8cc2199c69f4b278cbe2c9a597c665046a1e745978e9f11a61dc42334def9bde199c3328d409bdf2cb43318b269bb73c0c22196ed1bb659ac6f6c1bd153909461288243218a24ac0e294009bd71edc7a94ddb88860ce41978f0303e250026e6d1270c1617ec9484d13a5b2120a269c4d31a2615cc2b88f1e9a27411c2bc8f2089a73c8c82985752091028e893860b0c2217ec2fc84d31a26017c0514dafa6aa1a726b4c7f50721359e9bb8e389abf53b49674d5d8f42425a417c1570fe6093c318882f0411311e6248c452622311a6abc55d259d3556a5a941f04fe354e0a28d109a87521437248cd851a38e449888cc9a7b11647cf4d139fc6134a26ec55d09b934469b994c1101134363af909099cb0bdc3a244d988421362671d22f068133866ae86231a95335637a954d2dce13ba659c7f30721321e1118c868723564443d81570c62093c308869d00be164c534839098eb110c3fa93eb0fdd314e51881cf074e55da625c113018930ee21283bc803b007479b4c33803a3d9a495c01d1255302600e8fc88fff00743ff4c03803a3e824f6c01d13d92fd600e8e448557007415544fd803a13f215dc01d05752bbe00e8aee974b00748b84005803a00125afc01d1f9901fe00e807e96630074aad4b1f803a5b72573c01d28e12b5e00e96da94db00745364ac5803a540214fc01d053d2ace00e961e954300746044a9d803a5772546c01d2b8d29d600e95c894e700745af4a6f803a445a535c01d298d299e00e92c48bb300742ec4a5d803a4eaa52cc01d1cc9295e00e92f694a300747ea48af803a22ba4c1c01d1305132600e84c8949300747ec4a43803a4832514c01d277d289600e939a944700749d84a0f803a3dd2501c01d154127ee00e930693bb00749a449cf803a4bd24e6c01d2535270e00e929c92b7007491540f7803a03da4a4c01d210100ee00e803a9213007483c488b8352280a42bc7532485204e11a94909023114ca9b873113dd1f460bc93148f8b00743f98c748f074cec40081ee8d071d4c86e463d88c60b6c1ba8df08c6f18f412796388617) (q (ReplayFast.packedGroup 6 0x363457bc54b15c122964528c18854b00b45a6870d01ce1e7400682a515ee33fca998ca52ade33025a6c4c5215a437a57bc417169915fe053854b0afd2bce5d88af715e52f7632e8b3695ef197c57b4bb18cce19845d54b2f8f3a1f4ca9983971156187c83b83ac96332c64586866518d52c6658c863526d644b40a28e591762517258cccc10cca2c623bdd5330c3e2cbc88545e395f6199c5d745a3805a168c3bd8bdc8b4700b45ee85a30f760034b3d85db8bb6178c54686711f3e25225eec5a328061c3438d877d17ba1a0c2d14bdd8e1a2c2c2d1841d01ce2f749d789de97bb1c340068b4d19fd277e6608ccb13be32ba5a6c7f520d6110c4e785b527961212597c14526d5168e01685a30de61dee3a886448de700b45e8836f8fe6003433889490ece575c1b7887d0de61e54b0994228b4700b4073877b0ea62cbc92e85a31d0e3b3c5b883a920f52cbe016877b01ce1c34597861f28ba44b45a68bb18cca19846d24b4d8ef61c3401680e7165e187c896957926d6051438d879d1eb2255463590e519812cbe2608b4d176231ac6608b2f1cb12ec632e866516862c3458b8b18969b2d345cac86f18525b325a6d0ed165f05146334b17a69e051472c477b805a1dec3a8904a8ef7039c38d870d054a187c58585c50f3a51747ac8c6b1b2633046bd8dbb072e1f2c6488971028a23ec8938da50be6152c5978da8854b1c3407382a50ef62c5a152c70d161653e43df87cb12c636ec69a8b4d1b0a24b41524b2f83b615fa58bc7a71982323c5978b188f4b1e943d38cae962b4b6c8714b13834e04c40d24b078982168243ec6f320b21bc4b098c128f47242438ac6350c1618d443e8bf4838f106401b8021154222bc17881c701ed0ea63d183a88dfb34cc37e871517292bf620d8a5127a52bc657886650cce328a578cb150cc62c5a563c4eb0ced25be31a9366927318b4896480d958e31aa3becf5917911b1e5b6862316d1154e57e866717610ea63d287a7196100b60168e7886331084a6242c7899655c2016c02d0e3200341638d430d521d44a548c432d2a56e413f8a6717d2589c3be42c78e32064cb4e8af1005a064c07386a92952003487e89090ea256e416387b50cde1e6c86c88f2858f00b40c987bb01ce0ea41f987190d5243f4a54800d0ea256e401d969504fe242436682c706321ed45f4801d0f3650c409d8938858f1eec1f986a921fa00ec13f8419101a1b1c21282c7115e154c0d48133188e50c449cc61f1b8520360758c9b1836325a363ce2b0f760e5ca5a94311142228c4b79045115a232c8ce43a98e3200b40c987510d525a5486d827f17d21df4a18871b20890c660758c27143631f2016c319005a24e46a143198e3200b46a1969d001a300460285f72a26134425f94dd00761ed489a9082805b1c646a1969d101a2fec01683190e322034075879d12d622b46948be8805b1c646a1969d101a2fec18c871901ce00346a1969d005a2034b2980eb29f2187c5ee87b50cde1fcc841867109da21fc7cf80f7095603ac3ce82590d3a171408d8b07033e18145ad43198e32039c0068d432d3a00b4b2980eb0f3a32745f28c85162637ec64a83a906fa5b340538957084a20e430f889304fe2f7418c94bb09a212fc16d82e10fb22a8463e43a981d62f949d68c84805b00b46a189390d8e00b438c80e71a865a7435480670f6a30142fb900f2dce53741d491352a99301669f8d411aa11b1e38c80eb18021fec82187a7005a350ca7c861f17ba055c3634c01a0861e9c38c80eb0e364114a7c4af18e362bc2016c80d0e32350cb4e802d17f719ac593402d901a1fec38c90430f4e039c6a186a901d600343da866f1eb63354a7c861f17ba12fc33890d90dde1d9c3f680f704ba1a740168e9109092f7635490df0c2218248e2913928fd203638c8d432d3a37bc82180eb0f3a25c43e988fb115634bc7328bfb17ba3014600854b296a20344a14d2f8f4e1c646a1969d1bde03aca7c879d0fa622ac697827f1fad34be6a1969d1bde03ac3ce90df095641245308d2f160d4126075879d0fa622aca9a9044a0871c643be5005a02e449a7ebd4b51c552bc65788667173124e6354800d0c6224e443d95b92976310c3c88a6704d6553249cc63102ae24e43084f5b882e1fec3da8443149a19ac3f78c53844a314a714c115293933a60d796b896cb2d0c32f8b3896b319846ba4b558e9e490a49cc7d9049e24e49108208901b09fc25590de8efb039c9f846c7a21e4884ad741938f761b920b4c18d0326120a073ce290f6e039c3a48ba1098a39e4354800d2b72416c36640e7a00a38a483084c50c6a410c3a889692272039c824816920fd039e7149061098a18d49b390430fb21d44802896900c24724a9b8a97227200345fa81450c121e6470f955d0d8e1d3c13f8fd701ce4b9421287570efa2d545848ce929ea1c6c1cc8bad0cf620325aac79d12aa441c1d98b650e364eb45aa477d8efa2c24a7a91fb1eb61e9438d8b58a0c338a40068e790d52418483cc7512952410436650619c5239e4354969b17d2401413f87b7001a4c1489c954d056e471453f9041052e1b349a7805d0fb21844a9b92910c3e18c4830877ea00b38a483c84c5200a39e2858c4bd2af93ade22d8eb694ab582494387610ac914ee29d946c81cf1aa43db87d50d961fbc3b2867701be) (ReplayFast.packedGroup 6 0x17c6b94e598e96490a6e1c4131b860f62715cd6d1a8a152c6ac4dfb80c6016c6994def8cce029c4ea4dc3881a088c2094dbba6be496439f463b8c761f5cb5f4db3a59a463a6cac0a71841361668082e11841360e9e6859e9ae74a4406180df116135060e285fd0ac6196a69fd6d1068134d69d989d29977419c65d4d338bba34be3a585a09a5319946b94cff8f9a1f3c67a43df87be11fa2adc55b2569335627586b11e55333e19f83490e9a47c2343c5d30d0d332e053831c998716cc2f64cbb9a8a173c6b04ca78e96167a651d0cd2776292a64dcc9b1d1d327664e86db0dba414264ecff70db23ffa64dcff70a0a3fea64ac11d2b85323e1b68302990b1d043a1809b02f131fe8d1939509090c4e7e78f0f06263f9263ec31f21e9000e020803f0005311e081823e988741548298723203530a604d859a96cb2d947424b418cc6197c3338b4096cb1874265874f19d64e8c02e8c332d9e02fc07181150ada43ea3c5c7f309822d949b590870f152f160ab8bc4965746e41bc828516552d962608b64966f17dc5d884990cb52bbe330865f166d2b9e9c28aef15cd309e40484d906c247c260fc69f24a9306e13f831a9833459405f85e10d39305630e8e85233e05440ac8a6c9827465c63f4bed97da579a602c4ab1e69300604c809527f1183631a84c50c1a1b4a5fdce8509965b3c5f6c29518652fa604c8095068d2f761258cf68f1717743f9878b22ca06243358bdd0b35189e31386251b2920be4178cb297af055c20c957317ae2fd25f2c61d2d9e3fbcb494537ac6a14da5eed0eb0a6d2f5e1d282f5082626e41ec4bd38fae2f3620d8390978b093c210820901724dcc43d863120312ec62fb94d49753018471e4b9584fe05147424b858ea2490a5bfc15b02a629b25b8c0b301ed2d962ee94231d8a4c0a59acbdd16692d66250860895af03ec56b45e38c62178a0e3c02f038d2bf64df8afc969b1e84b7248118fb220425a5c41d1d952cbe0808f70930f03ec4c344a58b7612924f8c10b13e1260e57d8982963f1fec8874b1ba80a3e8258cc7fb20450d3e20c834e962f1f2c4374b0f806e537257dc6ad21612be60478ef887ab0f5472e4af788125aca43cc7cf10f12bd63e593f2879b0f343a046478f9a191a565c06922c1033e05a80ce958b036c56242d580d22b2a021c04305a92bce333949e836b08540da4af181e22e1256bc04b25711ba63cf86e889e70dd42794ac182123fa2252c4a528412276084889c9543393456040278cbe009a54bc9bf15ad288e3a696d294371e84a6449f18b4e4a5a4efc7cf143526663a493d4914b231458f487f8ca22a82406d0172052159a3dec9dd04051dfe22b845514451df600684c52b72310c7ae803a8de71fd42218e148c8b055c198402d8de600b438d870d054b039c5be402d8e1a00b437986452af222fc15246458de61e9c386802d0c8a0a94ab188bf0efa1dfca8c94f88eff31ac6bd8c151b491df637986450e361c343be4645805a039c3dd862d054a055caae824f0c891dee7a98bc88b471ed42d1436f8c5a00341b787670f891bce1529057005919162f18ead045221fa2f1c1570ff6443c29dd0af1c350e4e1998392854b178c29d82a5005a1eec32293708d8f1c0cb46457f8c7615fa2f1c6c70a7600b415286f30e361c3432285e28de718b4260936b225a14fc29a90eb03122662378cb650cce2d62363c53b0e3600b4363870d054a039c3ce864516fa2f4c57d910b16b61dec4b58971028a17c42fb8baf222223ec7ce8bc10956152ca6790848c8b18b4322847b098a1f5429f81890d391b1e3e687cb0cd62f122d1c7670de115fe3fd91a88aa71fec12d878a8a7714ec43787cb0b460ea4584871b16da306c5b4453b8e361c0c01680e70a76168c1d485530afd14ee2d1802d098a1aa4368827f24ba1c6c363802d098a1c6c07386f316f614ec5e646f3805a131438d863512d24d9c0a2879d0efe0ecc3119107175226cc5da45a381ce00b438685a30e362f4c5e487cb1e850ea63a79038854b00b415283a90bba0dbc381871b0aa50ea6152802d01ce1c0c38d870d0b460ea4584925d18da199458743a981ce1b1c1d490810aa51b1e26280e724ba437c578827f2862187c9b38af28b472c6458542a5805a0a941b78b71005a0a941b780e70e061c6c379857f898a2dfc5eb853b8f962cba152c2a516e20a942d1802d01ce14ec30f87bd0e0615fc262908126ce1b1c3e687cb1b651b1e3ce8b2f12e22c6c6618ca717da333c65d88fb15ed15fe381870d005a039c3dd879d1d2e33246dc8b4b183e1f2c3bd910b12e2439c0a288fb15c2449c6c1453b854a00b407387030e3614ec262857f165e2dfa2bfc7cd0f96333c58b8db28a771c3438180e71d2e431c66442a5805a0a9492e857f0a761c34406453b8a7615fe01682a524ba039c2bf861f225a1c344ef95790ef515fe01682a524ba1c342bf8edb2af115fe01682a524ba1c34073953313bd0a96152857f0e361b1a2bfc2a50a77039c5ca42a58b4600b407382a50e361c3429d8af90c462bd229dc61f0f6a1e742bf84c5131a437c89b93670fb209fc29d87990c2213ac0a285eb0766037c4559011152e1f4a2bfcb7d0afe1f2c4f8457f8c3e17143ce8971221623ec0a29127114a15fc4f8c9f11b7515fe5a68d7b0afe36925a6c6231ade))) (q (ReplayFast.packedGroup 6 0x3f8c9a7495d853245da461c74b20c25b2237ec55d20091bbeb58836907ad1bb631a8fef0e291b1e3cf828d211518963af86b10ddd14661808dc2871f1774260862d28463e7434e8ec522ca166a0b4d34f02d24d9a1a7c8c3261d05862ae80d7069e1e540b042e7806e073a0c9d17721e21c340c98d1b16720b9c6bd8235161617bc6b742e78e1a43c483b80e7032643c43868c57194a19ac6ba87cd071d064e073870d21e21b1c17385190dfa064c31287cd1b4a2d0c11a862312c61bb2312d0f10e1a1e940168b0b2aae56ac6ad8cc11b4a17cc23c869f0e0636e4b50875f206d064e37e851921e21c343d286c7161625743e794050bee064c30f86230c4a33ec7f680eb0f460e94b718f3e832743b40a291270c6a064a4aec79d12aa56aca7c9107168e330237ec51921e245dc38686c718d6399c8c9862312c51466878870d05ce00b43638b0b0f3a364c59e8caf18ba08d437e8d8d0f9a0b94215842706ea33bc28c8fbd18191bf6878870d167a2c2c2fb8b5b0f9e33bc5118c0d014e54bc0a29127269e2a6c6ec81991bc50b9e8bb90f10e1a00b43638b0b1646348461f8d2d2b56188c37687cd0f9e43b44ae8d2719ae051447b85f71446182c9a78bf70c6a12aca9382e68d8f039c37e870d21e21b1c3338a47160619ac1c787cd0e362f021c7c00d005a1e94a34910b0c3e05146a1838f0c221e542fc84c7121219bc844876305fa3caa581d177005a1c34878879d166a3ab4742866b17d610948b38cb8948f1b1c33390f122ee1c3437e802d0f3a31cc7568e8517c219ac212916718c91b1e878870d0dfa41dc38690f122ee00b43ce86c71d5a3a14581866b084a459c5a146fd81ce45dc878870d005a291c5fb8ead0df9291e8bb90f10e1a00b4523830d232a1bf438c8e850cde343c22a8dfea32b00b465b86fca32731743768c6a99f733ec3118ceea3231fcc228c67120c2512c3378450a31f17dc51a8b1aa31b1064646945f15e25a0c83e9460a3130a1c18d51878c8242da756c61b1d5940de37790b70faa3b42664d0f11a852cd60738cc895df2d0459a489b98de40da35ac6b5113517a635885e88d6f197457744a58f2a12922adc6b70ab509462e18250a2f71e8493f40778f9a01da61bc0db186d423ea0e908e814710840514e258cc23892039c05b00e542662249098814b026405242b1844a0ac272bc6b11cad010e28b8042879708341e55177a1e241ea8b8c33907c945b63a69116963f107c58f81692b5d45ae3aa9116a0f71fd43dd80e7005a59ec83d87b50ebe0da43f790c32d4d45a620e82d91c3d2bde53d87b7082e493c57b94aea2c70dec41c51618332449a8afc5f310f141de33586f0804f17cc0134e858ebe185a511c2f91446443c7428021004a4d3c8ad879720ee2a128adc0d71e9e15924b1c963125a25826f6c2f9069e500478f85bd1bd9454e386871b16b90aae31882aaa2a30dec18e514da15e063c30842ab82ae0aac8a68e1aa29f0934018514dab76063cad75013adce51027d4c41b2a6d0dc60808fa886db0554809430f8f6e0e7c229944b06e238540b6836d061d40d63cd90350c1545265fa934e8e7f3ee439f50298c5a40a25bfc79516fe183a8a2d5030c112036802912726ce1264406513d8042056c948489b8742226a89bd62d26cd44b622487b709f90c665288a67121200ec3038318a2530714b118b3702e1449620d9242a2371d2488bc7f5213d300e31a8c0291bf237c4534247848e095c85843cd88320be41e651138ce203da887ca2300be0f1287dc67501ed43de3338580a1eb069c0d1821b02e53a3633394b2991b3a34a2f446d991a11b420650f19e9600b2873c0b325c114e629c8d42a0a70bdc1e64f7da0a63df2872cd9f1b62371c71b8d86a1c7295c2d050c98b8a1dca863d0c70f353a267448308a18f09f448450c39f720ffa85dc75f2c1142c6b6a906088b7116c228506ba0d64b0a856c1952c85420657f8bb3014e2d8a829c37f20a541fe6c38db10a96371a83dc3d717a141de4dc81cea0cf1c4461046bba19e1aea830c7630ec203da82dc39d2d6d40e6ad58bb8975b1c445d943938e222f6a02ec05d07252eae3da875f0fde40e49304ac797562eb2377c7b50fde1bbc1158ac686174f5c18550598fea112caeb505386f62fe2828c2db20931504943504597161c446805043a0862d1432f8b3aa087199c3308d78a0731d7c35890388f1718b43c5503989d616ec41b92a299ab13a466a48e58d4a2392814c9490d39408eb1587950fc20b42459c23511651eae3d58cb50f5233423d5c7ab0f5a368280dd6350a692d969948b64a03330440538d70a02f1d2478382be975719743318baaa02336f45a782351a6d3fa68938fd78c3e5712079c0f303993e865d0802c9f3f383c9da4d73a52235cc6284f718eda0c5a7aecb530cca3702756c75f2d6a185c1798eac996f32dc1eb46478ba6191a7a9c75915e93ade3db8eb68b3f51042cf4f43969e19946de4f03a22241ba77cc023017d3b3e5a886671b1126762a5899c9b0b36146e34ecb8e8a1cfc3b193b49d5b19c422e4e978f9e1f2c68242a1a1220a843f74e89860643fc07880f50ec63a22748c7610e7d3a16511805b07893996642809902f23c0c01d45378a6e166265bc6b10ebe1ed44f3874109da32da664c703199139762e78e9e9ae7) (q (ReplayFast.packedGroup 6 0x340c63c839921310fe66da8e371b410b2e6e2871117b1034e165841d18f2034c6e2910f0e962d4421e8d03220234a44ef42cb887a340c63c839901a637148878b51185e465c450918505960b6c4f3918307f206a40d784251b6a58ac3c8879918690b2e887874b087a340c25e8db505961d7406a855d03524b7c3cb878f0e86252c2128e6a897b10f46818b510cc2277a069d10f0e962d4421e8d0318f212f420e91011b42132c5a8817f01a609fc6da9197035e17cc4509183222244b616d90490c9d12f621e910f18462f645a88d0315c631e4142942d1142461489682db27c6460c94081a9035e36d4069962b097a1e442128c34a25b2f646118c79285a228488886ab250e03542a08db50cc206bca83864e9a8f0a146a3510f887a340c6e49105184631e45948bd8a20b2b8c1f58ce0a20319948598dbea1fb0a145ec443d8f6e10f257ac7a10f962bd43c48c90887b493c9f1843ca1f331e43fd841f24963724aa38d030732237c45b9107213355445ec48df87320b84b5c83f90352109446f50898ff64aca83cd54703de371246fcea504aa107c1018145040a044c04e843b06ea1fec83c8c23018649046e2828d11be0eca83ccea504aa107c8b88204a0ef040c8aa4c0b9766316c1428c0a9ee7195cb104f578b6a3f625f0cbe118ed3b7604892a69bf729b4abe4d77853245dc6a7c4171ee534266849680852f2f7c14b4d4d882e0e7c0578e1e9a97542464b4d09992e59fca848be299b747b48db4c9797aa59fc6104433883e10ca267c41b16aa114ca9c95371eea07042678c9706020bd403344cf899e05fc6bb4c978e9e29b48f08a72988b4b1c8cd43cd8ea21aac63782f902fe0f3406a910e97fb0b8494c919a97370de45fb47658eca352c3838b9a965709fc7a54a5b8d7a350a3fcc96322b51d966a18c450ff21ee43548dfb0eca1d7c52d8b2b073e114c2778da70dea29fca288fa914612cae5fe8dfb0ebe353466d8b9b16530dec5fb4a5b8ff21aa452d90788ff33d5c5fe8b9b1dba353c5948d09188a0a1464b9535114e224c6a382db0f621fe43e0837b0d5237ec3b2875f1a9a2fdc66d8f2911e6552c98091390da12ca65fe8b9b06f61ec464b8dfb01d6311487c87a1050a54d472d88a71156228c66d88930fa6232c3af806716562ca27abcb9b0ea21aa46fd86cd29521c6c6a787b1223a420a76ec71b173537ee5cd8d431f461c6c6a74d3d8f360bd47324bf7850a0c5c91a942c800714140014b5d96ba2fda401c65f10052fde5c9837b17ed0cb633786711a7a03da0fdc62d0fe6130489585dd0d3a1e2c9b5924b1a661e647ab8dfb260607ec211811106760cb448484a505863b7282ac295052600ea001c00300f9414e5288414a07f040c041503780de024c2d5917c89bf137c37d84b29ae7449c30586110bf635ca573c88115cd40d60338306a067552490b502380ca131471e4fe39b6a32fc1538bc68d37110c34d8e3e968f1e843328b471bfd200e35190851006247447c876b2a7937f6391877289c737f42718dde9ebf3f8c8344ee98e9e44ba385cb8119a21c2c64f4849817a21242fb8bfb2d9e3d7a5f3c41902c21aac77482f92202156c43f8a51150a26e483e8be6850f0a1c5c0501b84fe277a7f7d08b1fc709fc3674e498f4239227dec1572a353ec6316936a9f4b038406f845c9edb09fc8784f3f8b4a15c48364f39808a01f4b6081031f613cde8ac928a9e6703d48fe4f2b86d23da419f4565a882159277dc3a322093b7e3b89054906b170c41a4ead8f4250ca5aec37f06fa2d72743c6af1cca508a73ac2f50d6901c61a3807106912dfe2628b7f0d9939c673a8f6d1cea3bec7994e678c1212fc5fa46d58ea20a5426886d48d5f1d4435782930da539963ca90fd12112f4e8678bd2861f1fcc338866b061d37fe3e6912082d718c40b58909097e18226f6d2db07b2573249cc6610cce36c449c8d869bc71d241f24dd98f9a55ba6e1c7cd1ce1194e32986769b731574b6f4d839b061abcb4d4d8395f62fd47434d6f8bee5394aa14d5b8bee4d9c7f684bf14ba40d269fd03f16fd0ab613582ac897b12f42678a5c8aff19c412d8e210afd34b620c95389a530a245ec4d278be2573a68dc79f2bf1343e405853699f7558ca8a4cefaa0a3b6ca754ce1883a44b266bcd830bc932e60d78c68994b06bcaf64c658d7a3b7a62bc7d50fb2122261fcfd50ced30360ad8fe30c1d2fae6df86631b11299e65e8a67099a056c3084be18df631e2500c7b714012f76a31860897a74f5c69f4b41873e114c99846b796821ada5adcbd327cd2d1e0eb91bc95df0e843db913521311ade57786b71a512b9e1cf8ae696871ee452e94ff07c60adc79b46278c4e338259ec2f52d1d22fe80d914286531d340ab84212aba22fca7384c7096e1e542fd89090652414a59cc0b922792cc604b8099012a5a441a34b2382ae2f72585c7991fd928062298a00956740cc559414f8042070c0a78fa4908f0704209406d8aba1d2c850806d2046211c3f081c305ee3992168c74b0bee355c2ae899b2c56070c0bc82d10fce3f1a581c9090461291e20f8157205a080c2cb8e4d0c1d1c4e3fa841f08862a9c3898b310fdd1a6e6f68f388b7b1a6c9cc830100750ca63a6915b25220ca43a287410b7a54724b1c039238521de8cd88772bd90bbe0e282ef02b6) (ReplayFast.packedGroup 6 0x33442138c7916a20e3c6df8235116611940d788cb11a236d4451892d233605147f4438f96a2034c69c806d19a20b2c45b8e77035e1d72165cb510cc21d72036c3f916a20e3c1fc8b5100da372463c83990f421f3c1658d891922051421e8dbf0cd657346da84518be2403221ecc7907f21f3c03682cb1b12034c69c8b510f420fd411a8743130236d430f880c85970fe40368c7907321f3c648814516ca0b2a1fcc2b118f20e643d080d31a721f3c1fc843d13be1f4c648827f11a6354a21ec2b107f20fd43a980bd084201b43db8ae3248636fc32e8db510925b642fb899b184e297435d43f99b1231940698d390562108463c87a10f9e1f4c45588bd07f2252c8fc43f98f9e01b46e48d8918f21e844b59111087a19ac1fc443d80da37246c48c790f9e034c69c87a127de251c3e988d30f6e36fc2e7863d087a114231ec4250fde1d5c89084610ee5114663c83990f9e32440a28fc311f20ac43ea8fd1066202740d48a87209e1c8c16d8aa0887b08b4a488bd880db114421e842518f21e843e7806d13be1f4c13f88bd2afe2d1a2bdc57b028a466c45088a3230a232c31e92808af702f42109373040e08b44eb445196a210f42128c790f42034c69c87cf15c60b946df87f32322096475d866b0bc236846da8ecf11bd10f663c87a101a634e43e7845128961fcc6df873916a210f416d82e507ee15ea39cc45128961fcc6df80d31a720ac463c83990f421f3c1fa806d13be1f4c648827f11a605146888d890b9e55bc890861f045a562c198445188a210f403682b108421d8c3b0875701a634e43a68c7907321e843e78ae313be1f4c82793ef192209fc46981a9128e051468887bd1b1236fc2e78aa10ee61ce41ba96950692371404e86c11e6910f663c83990f9e2d4421e88b7264606a40d78db51f86324447c814503b617dc9a7865b2c5612ac2a090f71b1122de63c87a10f9e49ba228c0d31a7231e43d087cf05b611446178b51116e0b946df48b798f219ac6d08db50be619840d788b6985f31e45a3827f00da277a5a3c2b108421d3463c87a101a634e43e78ae309b20d1c1a080b306ea46445f590a488a30b6c3ab82b10e9a31e457183f7087a15ec21089df154209fc6df83470fe602cc2284aa18562108463c87a113be4fbc13f894709b20d046c48375251d15ee21e80d31a720ac463c87a10f9e2d442bd8dbf13be25c40d5827f10c20dd475e474381a634e411a8c790f421f3c58087431b1225ac2e79111168e36823a1cc7901a634e411a8b01028a1e843e78c671b4235ac31096248af72d4463c87a10cd636d46d085f300ed10f60368b51071f1994330875d1b7d01b6158874d0842490c6df8beb00da0e3a158cc7901a634e41fa8ae3184610f46e28c2f232e229c4518893101e232c1be90691c72277c18b831d1cb6118c16d822d03c6372404e8cd1084a2d4415887570ee600642bd867d1b1207ec6df42b1a8961f543eb8fd10e860ac4102443d9542308c21e8c7895432a846c48c6597d630d632f875c9543034c1fa874f058e2d442118665248636fa4cbc5f71b71252e1168876926b22ac43b48df835e17cc45bd6172bd9191e8438d8881a71fd4069942905950e3e32e8db4855717cc49e41ed8c3e2a82069c2ab16a2308c0698cd103da36240538c7908da2f620f6c1ed05562d446df80d319a20e3c6e286470f9e1f2c6818d4f1b91191e63c8397185e1e7c3328c6512aa441c1d88145269e319c6d08db50c8e35aa1c7cc2303da0aac5a88dbf0cca034c668874f0fea31e499a87a1116e340a1a7c7a118f107b60f6834f0ff6237c1c78e951ad5237e1a78dc503da372435187cb185e034c6688c79072e1e8461182ab16a2362476780a70cd636d42a58935095612b46b58da10f563e742f9814524a507b60f6875d8cd636d20f6c2ab16a231e40f68d030f42457c6d041ed8ff6105c0f6924b1b1107b620b87fb15c607b40a286311406386c856951a83db0aac6118b5118f2034c6688397069e371461780a70cce105c3fd8ae30762229c454889310c229c40f581ed05b606a41168411087e11048148018869f0d3c26b866b1b6a36842f982ab16a231e43d088791a0511b6a9a8285114e224c8a8434f8cd636d46d085f301a6334463c83970ff6308c1558b510fb21d243a78dc91b12152c05386711c8a340c1a78a4d045a06a4712434f9916293422181cf090a00d41d3846c855731e41a78c2305561d74450918521120d3c3fd8c231b9241e446f8d028ebb43e46e280d3297a3342155c2ab069f308c63c87a1069e36240698cd10eba252c68189971b8a52f420f9107136636d422182ee932f446c3ae494b984631e43d0834f17d6034c66888b78f9e2554883953517b11d766118c790f420d3c6c48beb1b7e107c0698cd11b92019c3e58d0305c2413c0d4910b028a35cc101861f045a26021a7cc23069e1d740698cd118f21e842198dc5185e52f44ef88ab1a061f4c6ab87cd1b691d761a78c231b9231e43d080d319a21f2c4aa9107086652f46e2434f9b7e2b8c32e8db505a236fc32e8db501a633446e480671a060d3c2198dc4869f308c1708c79072e17dc3518c2f1bf222dc49d834f20b5034e07680d28abb1d4488b44bd8cba25c44cb891f045a364221ed0fd13bd034e21e8d0318f21e840698ecf0f9e43448828c23087a)))) (q (q (ReplayFast.packedGroup 6 0x5ee56080ad8fda3fca00ec11b1d1e0454787803f01f200740bd8a1700fa05ec7fb85af02423fac1a9811b1d1e01a408a8f0f011a047c7d580f9102e02b4476820d1ef505ee0bd8ffd003a3fd40908feb06a6046c7478069022a3c3c01f811f1f56038c06f852721b238b4866848b0c823fe42d685752972153c7bd88f5015a20b4741837b25d105ee07c812102360454787811f1f5600747fa8e8f007e145437b817b103220947f580e1015a3dec0ec8ad7130e02a42438ff91fca0c3479d932100c21cf439a86cd1c7902b640c8825102e00747fa81211fd60d4c08d8e8f00d20454787803f011a047c7d580f907062b044768ff3041e3d3409c80ad0aea3fe432b960f03a607544c384091fc902b605680ab062207549e18fe48707037c07080db0b5e16b47fb8ff9287a195c2ec90e082f720644128feb1f9e0cdc73792331e7615d40ea81d91ff23dec0998df2803b04847f5835302363a3c03481151e1e00fc046811f1f5603e4b098ff70b5e05ec7fe85090dee205c40c881f158223b4412889f1fe608341078f7b1e9a00747e79233062a08bc7518382803b046c08f81a70272046c08f80df01b63b1c1ea83db16be1274138801c82f7584c7fb85af02423fac1a9875702363a3c08a8f0f007e023407c817b05ae2b2a279c6071e7505ee08f8fab022a3c3c0908feb0236037c0708211041a083c7f98f7b1e9a1a2c71682b326fe19541ed928d02f6114c96f820919ee1f64b348dcb04f613cc4d88ea316c115ee783911c8ab71e7c4b544cf8fe2257a21ec31728362242028c2bb139e01421c7c20705b64c321bcd19b114246141cc842109b2202416d837507fa474c0d4822d1d550d3e213857a85f7355c03342ef8f621f02165c6a51ea5099e133937308423aac09980971306099c9b984211d5604cc04b8afb20a9099e12786011b0503760168d3b19a6109c68240d3842223b2036c06d1a060b2c20c826716a231e43d080dd1b6a1f3433080d30fe6490c99d80ef26b236846c48dc91b8a26cc4b585f30d46245449e8deb19a1034e0698d3904ce2d4463c87a11b7e03746da82ef0c3e370a177c2ef1b12034c6df826716a203746da86610f9a31e43d082cb1a7201b4681896b05ca444421282fb035246f46d042fb997a1064a2f8b0b115d0bbe0698d3904ce2d446df823501ba36d43308c790f42173c6ff40dd98f20b2c0698d3904ce2d440368d0305de3b3c06e861f224e4d9c33581451b7e217483281a906aa2cda06ec2ef1b120b2c0368d0318f21e841338b5101a634e417d80dd29ca288c6e487cb1cba0d3a17dc2ef1b12099c0698d3918f21e845a8866b1b7e08d42e78e9f1c062aec71a40dd84ce0bbc7678d8916a2034c69c82fb084a03741a7c6311b7d0bee165806d1a060bbc6c48c790f42099c5a880d31a722b8c45280390f4635ac2e6866b1b7e179411a8e9f1c4e066470042ef81a634e4165806d1a0617dc63c87a10832099c5a8875302c2490c6e48dbf0f960b9421282ef0c3e3ad499c8d6a85df17dc65e8fed11490b2e1338b5105de19941658dbe85df2f6463c87a11846099c5a8806d1a06034c69c8ae306f20a1417791b91a4a08b411a84251b7e18c43f986710cd63aec6f68db50f9a20e46c48cbd1fe2176401182fb20a50bbe6118c790f42232c45195510f0a24ba158c1c506a9099eb3d82671b7e133c6c485cf087a0e3c0368d030562019c17782db069e37242ad91291b69156e3e5897111f6152ca9e8eb9157d133e21e838f00da340c13382b100ce0d3c6e487cb01a634e45718c79125e1f4c26788cb11563554668443d80da340c13382b100ce226c5f5438f81a634e40368d0304ce0ac40338bd906fe31e413f82ef05b60d3c6e487cb077a24bc3e9896b084a232c455891508ce52d41d983ad045a33440a2878913824dcc62a872c85df01b468182670562019c44d80d304ce0ac463c838f1b921f2c69c8beb18760bba1c7c0d3087a34e2177c26717d636240368d030562019c1a78dc90f9636fc20d840d082231e43cb839f038a25c43e98cd11b6a23ec45594b50a963acc4a142b181a6099c6df806d1a06106c69c8c6f0e921aac611837d05de0ac494396090a821d5c1c78d890b9e1dcc4a3894d114623dc469894308c612ac21286d3081a09fcaaa8c78871f0bbc15896090eae01b46818c6f1846106c0698d391aae551c2ad8db518f21f343d087e3268e21fc2e28d7c85df099c6df806d1a062fac32e8d571b690ac616d8c790f42034c69c806d1a0631bc611837d0d561d2420d82b1119e255c23187cd084a0bbc6da42b191263d7a133cc790cd636d43e687a100da340c20d8da10be60ac4133953903522fba158c7f300da340c20d865f0c8e0e3a133c2b101a634e4668842f0f5619ac6da8da10be601b4681841b03aa2b7c447924304ce197c1c787531b11099e1cb87cd0f4211e43e9896b192201d424a88ab22220eb43258267009a201a158c75d0f9a034c69c82b1077a10f61bf8bd885630ac41c7c38f186a36221c7c7f300da340c20d924b20f10ac60368d03083618f442b8d8880db034c69c8c79056201b46688427071e108421e8dbf0af636241fc863d8cbe56046da443d8cf2034c69c8c7905620e3c0368cd1084e15ec5f5842107f31e843e7896b23f21f4c8c2822d12690e3e0698d3900da) (q (ReplayFast.packedGroup 6 0x3ce40228e13102e2074af58f0f109e21ac089823b1fd619e423090e11fe619041ea81b7025e3d32002c1d500023fd40af81b91f56048c3cb87930f32047c00e8ffb01f203840028e8f00d23ce4709881b1e1e044c08880b3016a3fac7e5943d1fca3fe42d2834c800b07540008ff502be06e47d58123003a3fec07c8119021e3fac7878fb3105221ac3b78fff0fda48747f9400182be06e47d58123023e00747fd80f9000a3a3c08c810f1fd63c3c04680011ffa23f42988ff700de169c003804903223cec10080470a0602a441183e111da3fcc1a983a0809306e47d580051d1e043c78780011ffa001c29888fd02be1e5c3c9811f0dea212a003c1df09e500060028e8f021e3c3c08c8feb02be06e47d58123023e00747fd80f901be19fc02481d503b200f47bd8ff90a06263c2d2837107ea102c00080071d863f92024c0051d1e043c787815f03723eac091801d1ff649d44368907026a012424b84991fee3fe42b989f0826b00747fd81b91f56057c091927510ce209433f80051d1e043c78781191fd603e481080ab04de15cc24c8ff8824708441078ff301b70f547a64049821e3c3c0af87930f32036c02480471f9e3cec09a8b72800b06e403c813b000a069201ec1df070500160dc8fab02763d34107807900d2057c00e8ffb01f223f47fb85a70246044c7f582d710360d347f28279007a024c0478ff91ef604fc002403d80f206e47d588fd1fee048c0898feb00d204ec7a6820f003a3fec2d382d710360c0c7f9803d07431fb47ff42d780f20b5a181c07903723eac47e8ff70246044c7f5801d1ff6169c0348ac1102e0b5a09dc07900d206e47d5815f023e00747fd80f901be0f5409d81731fe60e841818f3b034e010447e807d1fee205c2d38123022600147f58ff901262b02181c15f01be04ec0b980db00c6297425b84bf1a8506e606d80e301c206e2137c15f01c2036c186831506223f3c7f2826f00ca2944181464b8c82192a281c15f0f2e1e4c3cc80e1061a0c44281464b95da3fe2281cfcb1fc90b5e747811f1ac640fc78781132205057e32580db01c603840af850282f716947fc415f8f123a3c01f815f1ffa047c00e8ffb0cfe1bdc40c881d104220944358907135e3dec16b8ff502f6143e2b785730a1d05ee08f801d1ff603e406f8de50156175479d85a502f50b5e3c48e8f02be3ff401f811f0dee20844838819104a00747fd867f01be15e47d98f3f1bca0b5a1c1c3831e75180630a81771e99145e52d84b282bf1e24300815f1fee038c07080db0246140e7d581b99452145a091cf0f1d1e00fc00e8ffb0b4e047c07c822d0e72048c413885310d223c448183751ac6205c2818ff5037217544d7856f0ae63dec287d6671ff106e6046801d1ff6169c03780f91c1219e433e90e10c82143c2b98ff90cae3dec0ec820d047206e447684292d55143e07c80df1bca02ac6ea82d68a07358c40c88d9007e15e4a4643e1884a1184560847f147104460888fab02263fac0878e8f003a3fec7fb85a700de047c07c80e301c20114973807d0dae205c40d88d50ede3ffc3f687691fe61c7c1088e611ba63f9439d8ff882bf00747fd850f01c623f400e8ffb0a063fac08e81191f563a3c3a1876b1ffe057c3f394ee82bf3fd400e8ffb0af2027408f80f901be1b8c37387ab1ff2166c2d285d50cf24384860875f0fda190432a802d07c23dec6b8943919520f2c0af8f4c8f573ee46978ec48f13046428b475d8c0e3fd23a1c73912051cf6320944c8e73047c39ac81b1ac5192e78786018226145e2818fea8a1f3c3c08983368a0700743b88ffa866f1dc47f5411f803a3fec07184f7023e3ff428685011fea49b47fb42d79e7605ee1c18ff8823f00747fd80e3023e143c9808ff4823f00747fd85031fed046e418820f022b06147a6401d8242045408d8feb1e1e3a3c00e82d71d05007600e8fff02363a3c08f8fab022a3c3c2e280f902f616bc28f8ffd0c023cec28b9613066d145e3038a168a17142c7fb43378a2e3fd20bdc01d1ffe047c7d585af103a21ac40c8825102e213c08d8e8f023e3eac08a8f0f02423fac07c80e102f63cec0ef83371e9208e44c38fcf061a11847f293b504da3fcc1fa937b247a3dea1c1c1d503b23dec0998ea682f704847f581151e1e046c747801d1ffe2064412817b0c7a0e0c08f8fab1626192c7f2898703aa076435dcdf31ef5192e2b7801d1ffe038c39d85691cfe4d9a31eca1f1cde0c341888fcf12fa3f920bdc819104a046c74781151e1e04847f58ff902f63fdc31e852122063fd42ba92e9293239bc18683110d7a3f3c5d48fe48c7b3fe40bd863d1fed05ee40b801d1ffe046c7478069022a3c3c046811f1f5604847f585ab02f518f67fc8383103a21ac40c882502363a3c08f8fab022a3c3c0908feb05ae18f433c8c4706fa4ba4323d6131fe918f67fe801d1ffe4eec3b286e70f8e2e7c3118ba6870700747ff811b023e3eac08a8f0f0242171407c80db0c3e16bc3008f3b0706149c31e8ff911fa3fd4aa58fc50aea440c0128d431bf62e6231ec11f1f5600747ff85af14fa0e0a300c81d10d620644128e091c16077c6f2956d047516be10880ac87073fdc40e886b003a3ffc08d8e8f00d2047c7d581151e1e04847f580f9070616ac7fc868b0fda0acc7f98f7b08c24b021c1c817011a) (ReplayFast.packedGroup 6 0x19e4b2c8f4d026205d46f98054807f00bc01f40559ef626bc7d5403f8276055c0008055006e126465e8ff925fe3c3c2b98063007e3a3a02acff702763ff4280803f1d1e041c02a800912050156083813b1ffa14042d3804b0cf201542ea8f0f0ade063201fcff702763ff428085a7009619e430087650c52130448788e10ee258542728feb1ff23274273866d134500be24b802f1d1e1494941402f805e584c7fd402f807e3c3c017804b00c615bc2b98ff9013616e485b804900021dc47f583670cda03da031c13b1ffa146c6b18821120e20744358819104a03ec0ab804b0cf217542d485a51ffe3fe46f9809b0c7a3dec7f589af000e3eaa01fc13b1ffa055c5c78ffb007e3a3c083851b00aa240c40d967501063f3c8c09102807f018c0008525011100be24b8157009619e4000813102663d347bd806b011e084c0178f0f079e2e3c7fd803f250501560ab8b8f1ff600041e7813b1ffa012c33c81070a3605ea01fc58d1ff2169427b85251d1e041c0bd890311fe206c476808306960154881402f82623d340998f7b0426023c035802f092e000494184f70a4a14847478ffb01f6358c01f881703b23eac10f85bf1f8a03dc7ff834b254104ee3ae804b07aa0e0c09d83a087ab1a2c7fd43a183223a3c7fb83a11ff6169c1b8875c87431a2c02543838c5a012a1b8c157009619e409796c123ca41b21a6d0af1d1d05ee2b7858d02f61752181cfe5130e3faa16bc2131086213c476915d26120d2c21883b507ea11747f9403f842600fc28e823d1ac615bc2b988171ff2213cb36864113460122137c525250908f66b180fb256d082e2da80451fee003403580010206083cb3191d525ce205c64e884f11da1fb41a58ff301ee10a411293091ef506e674780811ac6440c4e391811e1d05962e180f6827f16fc15982251f2a3fe2004c4d51d1e45e440d8d6300fa020c78780092206271c4ac8c9d06ce46c2097c0010ade15e4087c3cf1e1d01568d889c6809706e47fb8055092e012c941405580aa3a3c0878ffb025e3ff402581b91fee3fd49b3813f2d8220844838f3f02c90156025800100a906e60978ffd021e3fec280804b028a1d9430a86131e9a055c0ba822925263eac33f8a6518922cb40dc8d430f6e356a0dccd5114023a6c66f418d9ac62074410886b120e063430a8f4d02ea3eac33f89af13e23dec2b98f731ff106366b1881d1226205c421815f0c523fe433f8fab02ea3dcc0c68f4c809704bc7fe810f1ff6012c7fb85350a7a13140c481771f563d3433f86151b261c445db404ba986055c006812f021e05140008e0b0096360caf184c517420f3c85b86b70a7e182401684d302ee25e462d910b1951012e0ab800d025e3ff40878ffb009614fc9b381891f5619fcb3d84e917ea06e48958791041643ac3a590b90b42518c8c08336841739542cd41b99c8242dc2698d810e1a35ea025c157025e043c7fd8605096e1494025800d0e2a00042758a351b66087c07b905904bd04fe33f90ef1f5504be31a813f0ade04ba09fc10f1ff6181c7fa813f03223a3c02296c110322364a4684b11fee123c0b2d0cd1ff104fe28881911d1d04be3038ff5021e3fec0978ff7027706448668e8f1ff214440228135ad8215c42479488825f181c7fa810f1ff6000427c848d02ae06441e78e8f1e1e0114b6085792911043e0878111800216d42f5410f821e04bc7fb96131fea18249b387910f323f6c0438e8f008a13dc3c887990f2a15bc7d78fab0dee044440c858711b23fe424784b0825f043c65e8ffd0ade04d47fa936709f6123409d85d70cee082c11282291ef63d34097861502ca211442688d9118e04fa0afc50902bd06364d48f7a82bf48646b1410f8ade06340878faa827f12bc386862a827749e47fb84fb0eca18547a682292b0d04d626084cb1a85047e30a87648223175c27b856f008a1bdc40c88d9291a12c47fb848f29de3fe443e93e90e765ac2087c0010322181c7478ff50206043c0888cc3142d0446081810f008a01f440c88d9291a12c47fb848b24f1043e02284f70a4e01f4a458ff681f3584c7fb40db88be3a3c083808f01b6583423b8ff31fd60d44881942481b7017c00091ef0b2e3f3c9ed9379065e3fac75196451fc902b63ad8ffe80972854024c76b1ffd00f61868370803b06047a640078b5229d47ff40058af21e32000c15f023e00747fd80f903723eac09180011fea1e247478f39008a205c40c881d109e209443580051ef6001c7d995eb04763c3c33c811321c23fac3208461036e3fcc09780da800f00047fa811f003a06e43c48e8f1e722074435815f1f56048c7fd80f9000e3c3c0898feb007a438433c876f047e3ffc23080ac807b001c78781b900023fd43c48111023e00747478f39102e23547fd864115da3fe424f8e5126cd00160008ff5023e00740dc87891d1e3ce440b88d5000a057c7fd80df027e073c6f9864a800f00047fa811f003a06e43c48e8f1e72205c46a80051f56057c7fd80df03b200f47bd8ff9027e073c3208aec800b00047fa815f03723eac091811f003a3fec07c81d5000a3dec0038119021e3fac7879691009615e47d99131105221ac3b78fff0fda3fcc23f846106a228ec11e8d07297219fc2d38ffd0a563fda003c0051ef607540008ff502be06e47d58123023e00747fd80f91d1e))) (q (ReplayFast.packedGroup 6 0x27402380051f5603f40ef80131ef600f47a6894f0cf20aca01ec657025e583a009c0051f5600bc79d81df00063ff40418229002620fc031401390d20332002cffd013600bc79d80131d1e03ec01e8ff70a12358c0028f7b03b6121c0988003010e3fd2002c6571f5e004c32b8e8f1ffa00f47fb85090b7603ec7fd800303aa583c86280051e9900f60098e8f005e00f47bd82c900060754b0781a2807b127c0178f3b03b60c840c640138026127c8548013002e16e404e802f1e76000c0ed8f7b219a50f473486571a66431200bc0011d39004e7fe802f1fee005c7fa8ec11ff6140400940179fee3ff400b84fb217e004a00bc02f09ee004c760861080273fdc7fe802f1e763fec001810103aa076c7bd817d1e9a2154002c6150b4e000432b82bb0d2a37cc76b834b006e004cb1090cb042e492c2008ff28007001400b8065007a3a3c0018feb220625b418681d2800700f400280ab061a000c27b8c9b092e481c86c4003807a3a3c002802f1e76000c0948f7b1ff6011c287823c807b001400b8065005e3cec00181271e9a04a47bd82211ff6011c000808902fa13dc2988fab1ffa19fc3b587711ffe3fac27383671ff200f41c64017813a00047e78017061a0c4c18a93b91fd5005e7fd8101005e3cec02380a9104e45e4002811500b2000c0948f7b012e049c7a68017000202240be84f70a6214947d58ffd1fee19fc81085a709c2084464e89cd1fe504560ba81b501573a3c0178f3b0006049c7a681291ef600147fd809d12e613dc64d851b092e3ff427890d926fe06043dc92071e663f74210820880073fec0178f3b008e000c7fe80ab022a0694747883d1ac5074e18891c91fc906d6186809d000205d49dc8312834b0014055802f1e76011c0d2856f029a20ec4278499005e3cec7b996651ef6190463d8f111f5506967fd8101005e3cec02394a2822b14041908ff681573fec080802f1e76011c7fc85732945000e7fd8101005e3cec02380ab1d1e000c7fc9209274d000e0558e8f000a3fec080802f1e76011c04e81891fee20f400140ab9ff604040178f3b032e3eac0c28f4d022a3fdc2d381a51ff202ac023894e8157026c7fd81010cf216ec1598f7b0b9e01ac0178f3b008e000405594b9036a0d2c7ec8ff2834b15cc745411591fa00167fd802f1e76011c7fa8e131f663a3c413883f000a14347fe8115029900167fd8ff5005e001479d4115805e3cec0938114800b3ecc413883f02024e7400b8004831b026c0178f3b008e358c11e856f216e3dcc32081311ef5062629190cc82eb3a3c7e78feb1d4633120afc585023d04c60178f3b03b604a440b8819109e209409881b6827700bc79d8f7b03b63a3c07d80011fea384c2438ffb1ffa16c409bc6990bd504c60178f3b03b6000410a8ff30b7629245078302825f391c0e9410f8ade15042c28589021e3fd47878827105245bc4358131025e3dea098c02f1e76187c2e28129135e0f2c67989a9022904be11286571c59047e2d880010d1617aa031c02f1e76075c094939d00c5043e0178f3b0ade1624069cde51e1d03360008ba50b6200bc79d8853247a03347f58a4306ca2012066c02f1e7604a41068853036e1904084823b0cf216c433b40878c8242aa041c22d005e187c0d0407982124872031cec11fe9015600680010ee21dac7f580cd1ffd012e0178f3b0452087c1128f4d1f563dec0eb86ea808b5b048f28f3e807f58d41eb8e68805f012c09d80551e9a00bc0ba8eb0805f00fc7fb802f1fea04ec0ab85b300c618243c88799010e13bc74784f7008a06e2031c03f1fee16cc03190d9007e3fdc017813b16b1018e40c88d9007e3fdc0178ff50276055c025800109ee14a42ee8e8f079e1f240228f0f00c6122c24f84e91ff215d487484b280c700fc7fb800d0276012c3e485dd0a5201547a68131005e3fd40ab80630f321e4c3cb89ed1f9e271c36881930d822f52031c03f1fee00040ab804b0bba0f3c787800d103a21ac2d980551e9a19e40ba8fab135e3dec96f937f25161ee48004055807e3fdc0178ff502ae012c33c800100aa00dc0998f7b00c601e4747804501063fec0dc881d10d64a0c2ee8693079e3eac4d78f0e810701e47478055007e3fdc0178ff506e216a47e28ffe80f3015401f8ff700f23fec7e2804880f3015401b803f21523fda031c02f1fea04ec2898ffc80ab057401f8ff7005e04ec025805500c63a3c30487910f32021caea4063827601e40d24055805e3fd409d81570096000434a821f0d263fec09781891d1e018c1b88f0f0b5254841e78fff067624ac5ee8072807f00bc7fa813b1ffa055c025867909f6182409b803f1e9a1854b2c890f11c2210cb0a89a90d763fe201fc04b005e04ec9b38ff51ffa13ec0ab8679000205d492b8fab1ef605dc7478045020601f440c881d11b221aca4689af0ade043a017c13b1ffa055c0258679000200bc7fb806f007e3fec5c78f0f011a01547fc85ab0106047c7478d6301f6057c40b881d0c2a21ac7a685b50d2608a47d58db3135e3dec04b936d01ee113c1a580d31fe5047e041802f1fee00fc7fd813b1ffa14bc0bb811f1e99020e0178ff7007e3fec09d8ffd0a120d3202ac03f1ff600bc7fb813b1ffa42bc7478509007e3fec8578e8f02ae2e3c787802f1fee358c40e886b122604ec7fe81570096) (q (ReplayFast.packedGroup 6 0x8b40028ff906b201944e18097012a3dec1008abd1e1e25ec2ba94b880cb1db47f5404980260d3400980071ffa012428480f88093040c0178f3b008208ac00080130b6a28947f286f7103220940248f0f03be02a44c3830d1fd60d9496a40499032452c40b88831036040c0178f3b008201a411580010b6a28947f28425000a3fe404a9221171e27347ab89c3061a07547ff89b106963fac13b8edd05da4e0400a820d0295004e7fd8001007e3c3c04a89cd009100267fe84f70a1a14047fa92851fed001e00380090026020c01f80651935020e0048001066901965278f0e802700240178f3b0002004c0328e8f0082040c03e8819104a020c2da868b0bce15bc2c980d2810700bc79d80651d1e0104081807d102e213c42180051ff2001c7fb85ab00de024c01f8f0f010e3d34093820f02c623b4041822504563dec7f984312479021e009803f1e1e017c04a80090eca001c7fb80051ff216ac248802f1e7601947478041020601f440b88e109c21ea4037861f012600047048e0b0452020c106812304223dec7f9813926fe27341ed8fff093a1b7c01d82610ffa04ac096890d0be9020e04a80051ff216ac24888e109c201bc049800111da0d2c07b85c3015901960098009000203a201fc02f1e76077c00140138002004c2da800900ca17b2009c0051ff2001c7fb85ab092200247fa80650026206401f84e100de08b40498ffb1e72042c2b88e8f02361b5c0178f3b009e00147fc834b0eb63ffc2e187690e3e350c35e945680cb3fd40028ff9000e3fdc2d5802f1e7619e43458ffb021615c402285d51d1e2404482882510d637947878e5f03aa06143758f4c807f00240028ff9000e3fdc24885ab11c645e448180130cf21a2c7fd810b0ae21752009c8d9005e3cec02780051ff200040098ffb0b6a179c2b78516802723642b885168013004c27b80051ff2001c7fb84910b5601bc049802f1e76000429685311ff63a3c085804100fa0034004881710a6238442184e1193a27347f98211158239847f2892b044a08a47bd8f4d0252075c91e966320be058a009c4f7000a3fe40038ff70b5601bc049802f1e7600047fa80130b6a14cc747810325ce47540068c9d102e16bc476834b01ee08941148f7b1e9a075c1054013800e3fd47fd84f71fee004c7bd8225001a00043b8876b1fd63f347ff4013801a00147fc8ffb0ae2042c0178f3b009e12442d5806f0126000409481d700063c3c3b8876b00263fac7ff8fcf06ce27348f486c11fe6235ca2b88850ffa1c7c7f2826106460c12009c0010ee21dac7f58fff06ce4692003c0051ff2024c0178f3b000223f47fa804f091e001c7fd810b0b4a15c400984f70a563a3c02296c1293619e440b86c1109e23547e78551027e1dc438f8f7b0e223fac63e8129041a48f456582d505c63f92009c5bf21b2128401788fd0c1d001e2df868b23b900160178f3b000a001c7d580131e1e077c0018a7d00263c3c0038fab005e3cec0ef800300ca3fd40278005023e15bc0878e8f142e08f2009c0131fee001c7d58005005e3cec866803f09ee14acb1a8f7b1d1e390c32083d721d5004e0038fab002616247fd856f005e3cec0328ff501063dec047820d010e02ac2dd809b00020d2c07b822b1fe60d7c1ad83511ffe3fac39d83231df20c12055c02f1e76001c7d580831ef6083404785bb002616247fd856f00ca3fd404d8001294e080c20d8087069603dc1158ff306be0d6c7ff873b2121021e27c85a7091a01bc085804f11da45f446b917909bd020e009858f000a020c0fb87db0d1a0aca041c5bb0002026c11280f70cae37cc76b8021017e11540e340138b76020c7fd80071f5600140178f3b010e004c7fb90b7219a50f4320852b1ef6390c7474013800e001401780131d1e3904add842101561a3419880ef0cae347a055c0131d1e56ec7208007005e0acc198401381063fec2d380651fea12340378087000e3eac085802f1e76013c2a08e091c165b04973881711c2213c10e87a9002619e433e82b31ef6023c094820d03ae25d40db923d0ffa41bc2f983990d4e4432009c0831ff601947fa96c1103a21ac2d3806f000e3eac085809b005e3cec000804b01ee0d2c0558f7b0cae3dcc2b48037004a129c00940ab811e08340eb9076810f01947fa84f709f243347fb4083823e0012003c0050002020c78780070b62162409b40078002001c15d401d8c8215b2003c09b000a3fec043801d1fee16e40c08f4d00ca3fd474796c1103603c47fd8e8f020e01a400080ab1fe6085c0668007148639847f240cd866e3fea055cffb06e6012200ec005003a169c00280651fea021c74796c11036041c03480010d1e0acc15d8f7b0696023c109917c810f065c002408380ca00140cb808309ee433450b4083805e00140328f3b01063dec0ed81971d1e3fd4027823d0ade04ea041c26300090196002802f1e76019478780830006077c0ed8fab04c63dea041c15f00090196002863500be00042c680c127b600144bf843500ca3fec2d886970bcd0196000858d27b6017c060849912fe00bc79d80651d1e01040ea800503123fdc04d8505020e01f440c914b029a0494a54803a80cb017c00080050a620222002c02f000a3c3ca888fb900c700bc30540598d2617aa01ed0610fa1004e45880c320c24c52002c02f1e76) (ReplayFast.packedGroup 6 0x147fc848f026a3fec2d980431f9e000440c8d63010206e4787910303fa11f402e91cd1f7d00060178f3b002e3a3c0028ff9091e002c02084f700863f3c0038fab000223648a584b10ade15d4787949d03aa07c4032939c8017002c0228ffb007e007c7fa80171d1e001c7d580010a2a47cc7fe400b808a3fec001803f21b200940178f3b002e3a3c0038fab0002002ca248d63020a3c3c7f5801308fa0cf4a66400b800a3fe4005801f1fea123c0178f3b002e3a3c020881911b2145a005c0451ff6000c000800a808b00147fc801f1fea123c00b8e8f020e14442b88a5b293500fe2df8002803f4a1400140178006005c00f802f0c21007e00381971f55000e0038fab005e007c0018ffb224e3eba001c01f007e001c7d5802f0436000ca1c860a80073fdc00f8ffd007e001c7d58003008a05f47478509005e3cec020810700fa205c40c882511aa01647fa80010436097c0b680471e1e28bc02f859721ba5332023c0071f5600fc10d8ff7000a3fe40178f3b165e15cc7bd96611ba901167fb801f1ffa000c0038fab007e00147fc85ab0cf21a4c7fd8501008a05f47474045800e3eac0028ff9005e3cec0208107008a01f47fa8821120e17542b78573145e3c3a00fc0071f56060401f4003800e3eac01f8181008e3a3c0ea80071f563fdc0178ffd0a12012c01090f5049e000c90080628007007c0038fab1fee000c0248f0f1ff6017c02c8ff48097011c74780071f56093c7fb8ffd0a12001c7d5803f0436018ca1c803f027a00bc79d804103aa001c7d580051ff23fdc248806f012648040018f0f012a07c40248f7b1ff604a4083805900fa3fd440b849b0ffa098401d404988b2273a001c0071f5600147fc8ff7092216ac00080031ac616d47d78817149219043f688d513621552023c0071f5605f401fcff7000e3eac7a68047007e18540cb8ffc807f011c01f8f4d000a3fe47fb80492c2a001c7d581970a0e3ff2024c02f1e7600147fc84910b56001c7d5800111c6239c47790d50aa2059c4d496c30e3e0ed47bd8ff3012e27344d883c926fa102423987eb0615011e7a68ff7000a3fe40178f3b1d1e0104024804b008e5852025c50b1d1d01260248e8f007e3d347fb80071f5618547fe804b09ee42fc64d404b800e3eac347821f005e3cec02080051ff23fdc24885ab00963fec083807d102e238446a96571baa014c2a8404b9fee001c7d580051ff23ebc02586410b263754787873511e101260178f3b1d1e010401f8f4d000a3fe47fb84910b56001c7d58ff5142e012430a8ffd0d1e01647fd8faf0c82375447891791036236cb2b80810e0212ca02cc0071f56087c0028ff90b565b04083881725ce23546e98aed00a71d6432093eb1ffd012e0038fab0d1e044201fcf4d000e3eac000856f007e3fec2da80588093013c94a804791ce23ac86a88210196549201fc56f005e3cec09380051ff23fdc248806f000e3eac04980010ae615c47878ff500be28bc9ed81f503aa3dec109803f020e04347478feb032e0c8c1998ffd1fca3f3c30a90d704ca0f9a01fc2131fee001c7d580051ff200fc8b790370696087c4fd85c31ffe0d4c1ac8feb06463f9201fc2130b8a00bc79d80051ff23fdc2d5806f000e3eac04995250c2a3ff410f81971d1e326c020807d01b60b5c40b40138b2a09d49aa400b8b664852004c0410dee462c7f04007800a3fe400385ab0b4a3fdc7fd80830c8d001e003800b002600247fd4013800e3ff4005851f1d1e004c8578ff48027001c7fe85130017011c7ff80131fe608440038ffd000a3fe4049802f1e7600040058e8f0082040c37b8069103220741a8835b104a21ac7f5892b007e012c1128f0f0cfe3dec1918ffb03ae121c9108ff48017011c7ff80131fe6001c116802f000201e4005804906b6014c495400b800e00147fc806b001601bc7a68ff700fe3fec1378ff50ae2021a03fc06f1fee00bcb09852928b249e203cc007045a00bc08580fd02123fec7878feb012a01fc029c229034101260238fff0b86004c7f98211000e3ff40028ff9012600bc79d800122fa20c447688db104a219401f8f0f012a014c02481d503ae03047bd856f044a03dc1b38feb08c208fc33c867f01123fec853852f1fee582c7fa4049842200147fc8093106220944768865007e3c3c8be88db22aa01e493a86791fd63fec2db852f00923fd201fc211005e3cec0ef803f1e9201e411c830d1fd6117c6e7404780263fcc10880051ff2024c0178f3b06be020c7fa80a91e1e011c07e803f015a0d34034c069015502b60548f0f007e020c7fa80071ffa584c2838ff68153020c7fa8007000202a427b80091ff616d491c40a980263fcc1af8211000a3fe4049802f1e7602a474780690082040c055d1410ded02a60418ff500263fcc1af80071ffa00041378ff700de02a47fd85b524422e3c2c9852f084209d485a85e6815308440028ff901260004085867f2d0a455448381d502f64bfa043c0051ff2123c0178f3b009e12c446b88dd11aa21042a7814d0c8207540eb92571ef5020e003802f281501260028ff9091e00bc79d804f096a12c4360856f00ba3f3a009c007045a00bc0d3802f1e7601247fa80051ff200040098fff1c96273478780970aea3a2c032c1291ef5004e0178f3b00923fd4027822b0002004c2da8a251fca))))) (q (q (q (ReplayFast.packedGroup 6 0x19940f586ff028a4d3c13090dd13e509862558093011a02445388ad91d1a132c5474259941604d4519898b117223e4449808d0122096456c8a7113e61a0c9938a8e84b3107c3fa84330fb62a3c33186fe826b1fd420b8443128a09644d281c51a324c6433a84110fde24ac09a873b12450966332825884bb521c56642598dfe1f6a0bac7950bf617dc2fc821322b605d401d42518352447a124cc0d14a106060c0934e847f079c11ec917135508e680d81928453111422341b98372040205fc0bf0201087659d8d1d046a36020bcc179043a0842110c0bd19ae529a10ec49901ad086e43f82e70821085e65c8c38842b47441a4421380721d3435c82f70415084601d8a512d45083ea71829c841b28a4102420b8e823aa43a2410382061fba0fec7d3192222ac1cc83b317160a145f941f7967a019a0fac2430061059610f816480df47b403741e58ca226220f1c05317710786310868683b7159cb6f41d986f6332a0e9c9771ed212020e3c2590bc23aea02cccbd16ca132c3a7815926ce01620dcd19b01b106de89091df045a187c1048611036b027460241a78e1a01b20d2c77f1f59068e3e7897083434b6c305419b8cc625aa0cbd0f1031b441ca4a4189a806350a066c1c501990616355969a819b03349b3418188364b3c0e28181093245d41aa8c5080e31f540388fd083033a4c17d4063adaa018a0becf551e5505ee2628e8682eb108459c41678cbe54f20b1c42121cd049e3fd812682bf41cc4b1415d8c3a2fea0a5c421166104fe2f490c2827b314c76b413b8d7a34d209cc05b183104deae090e2826b0954128413183364532097c7fb163d04ae331897082531abc5f6412781be30da092ca4b007d048e2f18fbc823f52140884115ac120b6c8344111822200b45d34111974e044413f8cc882232d9c5d380e716ee52d4a1888a1114622b446586e5174e039c0888b8321e21aac3a4807f1cda186c8e490ba8223187c5d38b770f4e04541f98b8d07ea109caf48d430782119415186ab0e920574116811100fe3e94a8b411596ce2e9c08a917704fe047c5c19197220e2e643ce89df1366198c5ce866b173d047e5d3802d0fea01946a141158dca5a7473641119f4243c401686c90d960f5c5d18dbb2075043e68a837d180d043620d840c820f0e947a241058d4a5042080c10f18d6041ca01810d18da041c3da81050fe204540808110822b2db408a810d18da041c4ff875129763d441499040820b04140168c70820b047c61e810d18da041c3a681231612049406c87cf2d620b6c0828c710f3a1f4c45e907501ce30aa082c12501b2047c0918b09187a04346368fbb020a31ac76c88ca824b0434636861b020d048e0918c6b012e312438e8b6c8247048c3878c488247041c08f89ff0651047e5b6810d18da1c743888c4924ba31aa08dc26717cd04363838b6c820f2db40868c710e3a041a08ac71118d50436086870318d90436086811198d6043e3888b6c821b00b43a496b121e23e848118a6080971d7c3da80070095042e25c8f50821317dc9a78f6f0b8207ccb154107a9863122082c75f13de448c5b6410388a60e7cabb92db2a7104063548fa30ea215ec89990830d9903fe2a581af233656dc45040fd8f4225c207dc0fb051a0df418e87a101fa0ecc0ef81e52b2903f645588a30fa6232c0f18e3881f70a343d08891112e224c88388cf07660eb471c878503c21f4a027c28d0d460e6417091972306345c45388a1009e224c49b918514e20c5c394872d250203fc0ed857506be16b410a887481f30aec41b883481e34dd471b40e99c4627f4aa9406380c60f3206dcf332551036606c80db298633f206dc71b170d03665c3871d19bd034e1f98000819b17dc32d858b166d032e80c8b3e8183182430887990bf214645fa406980d2176c34e40bfa216331a035c06b17e102b620e80ee815717cc03a40a9898a3e8204bc4c5174102263fa9476810f19a414c40838f3e2552040c3891bed01feaa086ce80fb0e7c64640798d5a1b4a037c44128e901ae1438ccc80d3097412490590cde03da032c7492669012e82c804a80c71aac06b8293052a5b5c2b1803a80bf105c178843f082101765b284cb0e9e18c40ac8cbd17ca01669d180bf278a021202ac4cb1f41014e153800080971aa43a490bb276a1b3a024c41d2856387a00bd207002d011e21080bd071e1362022cc7317c1010e3a68e9080831e8406c403f807e4e44b3d86e526e2039c1f9915307161c6c3868b9316ba386438680e70e362df41cb802d00824ebc9d6842b1922187c212822d028a5a843af81a70a5239ca020c2991fa601043bd82991fa620bc020c29903261a443308edb178100fe01f906716c500fe1c58f7d05323424b3d86e51fa60fcc7038043008200fa021d37127221f4c84589df003e234c44b88ab05b641149d68e39063a0ecc1cf842503be103420d8ee4808301043888043105e2bfa021c661231e2f1a020c939105e2d3a01fccef231e33ea017cbcf1a62370460e8cfd173631c200fcb970e2234da005c00b222d005e3fa838d151a1642009c2c10f6a511a005c6750fea002c1268a46801719ac4af40078fea3eda002c7d90faa344c62b4003a0161b748314001800e3eac0008ff50006002c2908ffb043e0152000c00b09ee00bc79d80171d1e010400180071f56) (q (ReplayFast.packedGroup 6 0x23c0488a0b005228cc8c1828513a100a6004800f1eea2872007c00914160024566808b001e27cc0148a330192198c32e8a8f156a02f474996d9038a056c0a98210819300243d080930122032457487cb209a2b64133932f151d03260048029146631bc56c861b0df6223a014c009026a294c3d0808f0f9e0d3c21383fb151e46140cd400f801204d4529808d0122098c13088a6801304d40048029001e1fc426780cd1546276c06440cd8052133c3f880cd0cba0322066ca810cbe032637f9444818740f47e084612055003e01481c5001e019c6a0841b01161ebc3f887db0e6617dc124900e80530334064800f0fe21ebc047809101a200a44f7815501860fbc7c141558122023c7c28b910e5e1cdc4438c8903763d947c68f8108c2288452089f90cfa413a061d01317223b1444491750fb616340ff860e8053023c04880cd001e03240688b91018600a47c687ed1f1e08ac2dd87af011619dc0aa9623016a03dc1b2876f1f010556252808f01221e6c0aa83c31f050556048808f1f1e13b47bc8ab9111e58d43708f888187032400780cd01a21fb42528091011e3e3c1158b910b761ebc04586772c56158c0aa87410f361f6460680c314ba3e920aac08f01221ac435c888f2c6a3e2437094fd1ef103462dd87f10f5e0a8439d89ef0456194cb2f40cd8566032606680c904463934ac740c9819a003c06487f10f5e023c04980911f160a8487f965f06d6008c068827b0e96030c2fb90e081a3024c04780911f16003c06690ff04f2279c7bf8d0d111e1ebc04780931e6e1b747cd40cd801e03243f887af011e024c04889ef019a3e2c7cc89e70542323c8498a2d1efe09b444381bb1eee3dac7c982c508c226d2066ca692b1d03263f887af012602340488f1915f20a8406489ef14d2424c5168fc681931ebc046809301223c6457c83c92cbd003e06880c9001e023c0468091019a08941158af91dde4aec4f740cd8192034400795590f5e2be4458938f14d200d43cd8677011a024c0488f1901ea170c2df8833019a223a068c4cf0192003c06887af0b76347c2b282f902aa101c5c84155878a31bc78f94190ff10346007808d0192024c0488f1915f21024ad040cd9e4e0af478940c9801e1084045808f011a024406481c502860ac457c82051dde0bd417884cf161e29bc0aa855f21a5032600784210bee1ebc3f880ef06162e441598fa6801f10840478093012202f400787f1019203343ed80ef065e1bfc4d68f8b191216ec59b8f8d13763e1c0a2857704b228aa066c7f1001e02f4210808f0126024485080ef065e347c7c540c98116003c3f880c90166108433a9445065e19cc208845501ed03260458421017202cc00887f1017a023c04980911a3e3e2c19790a080232a1417c83a70822115c01e400f8fe207c40f980bd08420ee421a87db065e003c008897f0c1e4d3c2fc856a8023179404980911f6a409437f867d15021734531400f8c660cbc0078611224e54a2007c09301223ed481386ff0cf6449c540865f154500260ea81350192003c068808f0126024433c87f7019a108485192f300220cbc1228f8b03e607c47a08fb50c5e09d434e84f7001208ec75088690a5e20fc9ce901c848b58ec3fb90a31f7258b4a11965d0c6d00463fb963b214600447d3866b1a3d0046046809300222be421092f306563c2c1928f1d061a19e40ea8225048a3c94169889d1e0a094c349892b1e5a1dbc797424587920dac9be84090f66333a008c4212c764bcc19583250fee428c008808f011a516c13b8ef1040a3bac77b824504a60a1c82e8eed058a1a3c495962d1dfa3bfc7808ef4850f094c17882ba84ef58ec3fb90a304ee071468f4277ac76195c944931d1161033609a80cc84eb07c4b1c866f077507e60fc8dae819b18e43fb80cd135a2f3497940cd8c5e0a8c97986ff04ea4bcc3fb808d01220a1c13b92410e920bbc066888f053a28f45449345155a32b214ec65f0e0a297a13bc277148a2a5414e856f0cbe357c554429d8fee023c049808d01222a0c9259345019a22345549111268109de3fb808d01221af413b8a710f0622446af9107053a2a24a5e881114210a7632f8a5f0e2e26f2143c29d13d21e0c4f08d5f050d0a76920874913c20334143c65f13c909d6317828704ea289c3fb870505390a8e3fb8bcc853b0bbc4474287811e024c4f189d91316096445d8145123e4d949a089e484eb023c04680911316460c45c828511264d144da426191264d1209ac135113209d44d282c913e60a1c5748135053a2b64151808f0126023404884d7141628ccb5c88b9112623e449b82610636307c39642c98546436c09a425d84ba193a14ec2a3050e2ba409a829d21b627ca14ed3251282225c14e89d085470a1c5748275134a04d43fd87d914161bfc3338a8f210e49044f9827715b10a76046809123110a1e5058275134a0a1c4f9808d01220a8c14e84171466262c45c889311f229c456c8261183605fa151c6ff0e96199c547429da16604d2143c669026909de0468091264a2ab45384275824604d2137c98b141509762f98a9e826b097409a9487156a024c1379071153d09be09a825d290e1fd455a865d0dfe282c49088bd13164cd45194263aa6a274212cca99131504d6047808d04ba521c50581351466262c45c88bb112623e44308259134a) (ReplayFast.packedGroup 6 0x33e478484192a6e32fc1cb94b50e0e442c509804d04ca0a4409684930035078e55b81972b0a1d441cc89df192209fc0a2860c832f1d440cb84212486099ca8a419782f654120afc26f290a27dc0cb827502be2adc60b8d591a5609e412980972b0a0a1c0f1925d0c2e109422b8455275a252482186350f89094e12981e383c601b20c1c18320d1094e6958c1713ee49743af8253050f561460b8dab00ce04d45a242538ebe36dc6bc8767156e1fcc3388f67050e08b41298e39168a2d344654287956e40a213cd485007d057e0cb948502be097638d811082bf0e2c01f80e7005a43c47d0815f13320fcc26184a31346097213ad48504de09d401f827921e209e460b8cf91a560df48a3843d005636da13cc27f0152305c67c8d2b232e0df4453843d112636dc83482db178e42ec1214275a90a09bc6ac8bff1a1633741be827504fe396c0738c9884eb52146648d58832f09bca4282751ab2350c0cb8cdd04f23db44ef8055164d09e66a1808d8fea107c04687da832f09bc6a194851ab203ac3fa89f70886105c6a68c99032e25543ed874f0e9243c4593825500cd09d613a828704f1095620b8de31d4a095463e968f052d0a1e016871b0e06012c5e1427b87a230fa13ccc17178e09e46a68cf9165236dc025824284f32f1c60b837b156e32fc0f1846d00da012c82c925d1b6e35e45fb80a719f22d14790806684eb09d413bcbc70e2236c213ac70d005a1c0c6d687b50fea1d7c1eb96a10fde335422189e684df5214634871b16d5098e7ea83eb0afe33841e88676826b08d409a4261893e129c37c425d84ba3b7c817425d8ed63e4212cc86f0512371a124c1cf05520392122c7b50f5e090e383806c84771d24921422b8e0e2bfa111c7071779078e3838bc6839b361c6cf8db12bde247c09540e5839a1edc01b82230fea19cc0728385070e43ea0e9c23b039b073401687f5249645dc4e48298839b1ed43d7806d0e0e1c1408f86fb2bc62f52072c4850316458201bc22b03c61fd43da87b703a6120c240811d0f5e1e4c3c894030fb60e3490391ed06c20d9c78a824d0e9e1d240ed9177048600dc0e680e4848701b427a8c9c83b744e498281da83c71fd4241825b0f5e092412c8b750f6e2e043fa848309021ed40e9823b16c608b40f1824500023f8c12e94bd17aa17cc920824321022bfc81881af218a1f9c2dd81a91716292c526425d8f5e2dd43db8b81072e17cc3e6878f114222ac50d86e90d4a2f545ed8749192909663da87b70f5e1fd40e980010492120c116823b03c609141538c3117e20a1412c8299218a1f9c2df8a3684b31ebc12487b70fea120c24087b503a608ec5f8822d03c600047f185f3248232a41218b1d014e40c486287e70b7606a40d78a4b149a320a121c243240e19da124c71b0f6e1c343da87af0fea120c116823b03c609245bd81010fea120c3da87b7047608b43d781e30e1a09245e48bbf0f9a1e7492090f1158e09fc9a942499f9217bc5e09241158d09163d787b500da09145e58fc9178509163da87af0e3601b20f1c1d3048a078c0368bbb181e317c658870d050a366ca1880a90c4d078e3e682490f3a1c340f18709176e2da45bc865d032e2552124ccb500a62ef20f1c1e3195d09166c78cab00a62ed211dd40304571ebc3da967a84475bb44cf421b98ea105c80342138cd636f20ffc1d1039e008410d41f193be3b844a382d30ee5068e0d188fb150d07a6033903506120384ac441bb9ee22ff2027c009009d066e221841f0d360be478f80b308220894830410d872a04320aac8f91f85054e13f8a22826b5b2cac940d198b62c440538be2819b018c1ee40c9873e3ea4049ca310829024635482b90b45023e3e5892e80130024386871b138a1c64054811e811b1d24016408b9cca369a004d485001100a63cf87d2801f199c4b540098012269400780290cca022a014c00f026a294c00489a5011e0234048802913e64d1444a8861019100a60148ae9001e024c04680cd10be216447c918504de28cc0b0866b151e2a1c56640cd801e04d45298009134a023c04680c983d62b740a28aa5159900a6007813514a600244d287cb005225c44308add011719ac56640298f42282a007c009134a04d4529808f011a2ad4330802903d22b74566822d03d605143f9800e805300244d28661011e024c42c911104b9003e75d951b2b9a2e3c8558a3115f10026004808b111a44440668ab5230a09bc519841b005227cc007813514a6032432f8a8f0fe62d543c18ad881931f34047809301921de432740cd8cd6003a045c009005227cc09a934d14a500a6007866b0012034454780cd001e022c049808d156a00a432f891d11f224dc0aa8ae918de0be41098ad902a602e42c084ad14ee18b45594155801207542e5800f264a2e1456c41538052444400480d1151e197c3e6808d012237744b540d18012099c56c871113a103360048a330012003c13788bb123e00a43358ab48053003c004808f01262a7c2f9864f0fe6197c8518a8e801f00245058acd001e2ad432e87cd0f42425c04791bd153d003e004800f143a00a47ba8a32805304d40048a5314161e8401489f3159a023c04887cf131609648c188b5230a051413f88cb1a22066c54740298012282c0048acd00522ad432e87cd026a294c3d080c9811a0244ac140298012))) (q (ReplayFast.packedGroup 6 0x199c05390a513aa109416d866b0ce237b42084277823e34540758d430f4204d46b0883916aa3512124cd4308321d441058247a4863582105c11f1a2a1e8407596cb1196065e409811083130b6c165411f9a8609243558277048e339c627811f2036467a08fc24719ce0624603820b1666313c6a2811f285a48d40cb4249989e091c6738189180e09246b64277841609d4599424784162ccc12382758cc21994137cd590cd63582123c189180e313c0759357112609bc1238c9e84df06246038c4f249e0b6c6a3811e84af406c7a5420b8416350a129c7a1297a441c129420b84ae339c0918d61189e1e84075826f1ada353464f8397031a35146ab8d590cba094c6489107041509be12b8ce702461c7c2ae806684af048c627811f0312358453c8c07165207ec6b6865d0cc635641688d4484932ca4088412f822604ba123c0410221082e5ca94b483ff2cdca89409ba19a5aa204cc09901364ad201ec3a51fcd004620d8095016602e400881c1037a00f20fac101250203620edc7492249033608d80cc839f0e5c0c14195806e02220c2c78f0f2606120c5c0371915061699887e9262905a65c08bdb031a2eca0b2c3f31efa11a207cc707170100de0b484432dda105c12b824d04b6087ca43803101f21ed40368e0f01ee16fc2da803703320654729853d0e0e047a07cc4432dda105c3fa87ef15e20592001c00304ae1ed43fa875f0fde11bc235844312a61ac482c80f91811057e17e8c84813f1f345f7408d96224af45904061828a4af2001c0032cf61ebc03083f10ffd01861f68061043e267c12b906080c327bc23790c080071fd4001824713de11ac4e4400384b601842f286ab0e9200c40368cbb1e961b34156913b048e000a043c06d19761794001406184ae091c525960904b6018415d82fd163501865258e0f057500c60439403010e00c460a809f010e00c4219808d16ca01843018058827b1f34ae9409f806206140434031811a021c01890f1013e039c01687490d563b2c7dc9013219e3a2452a409f8fea023404390f1013e04f40338475088600c48a790e1071904f604390f1011a1fd422187ef2dda105c018813d155e293487983a7053e2e8204fc08d0fea110c3f78087082e00c40af813d149a1d2426b408d810e1fd43c990f1039e023420b8443155e076c66d80210491023604687b70f22027c0c58023004a3d1a0c5c087031643c43c78031005a1d2489c91c90415073e0e78087031643c40468031083e490c0af8bdf0ce2509c9bc87eb1d49076e8e48f28839f096c046418b810e1d3c3c786cd0996021a046c0870f6a00b47a5808d00623e7c3c7913914aa3e5c73c408d811a021c01687930fea105c2218aaf1e964c1466d8248811b0234043c02d010e107c3fa924b20f5052e2e187ee816b3a9450c85d9016a0e32093c7f5089a47b40fa40b5816a04ba043c7f50062350c093802d010e2eac5e84087805a350c2a980870325049e0938443082e350c018814b149a25740c581ff039e0f6401a83051f62383a0c5c1270296293422184170fea336a0a5cd77024f110c71f802c821312742cf40f38cde416422196ed024e444a018c7f50212107484381090062062c07987f503263d8c4b1964d015a2ec2084c0f30062062c335895d02961c34084814518ce350a0a5c031031603cc4ae85590f6e112453d94050bee2bbc0a583eb1fe22fd41b1803b16863bea0a5c5f70f6e13743b1899706ba05b41d183e882131e9408493c1115625943df802d0c3e1bf2084c7a502022c3462e86650c465b344378d4309820422018c6750ce603cc12680310296002c4ae414b82962a72018c7f501e603b4126841f0ce6062c018848913122a34591895d016a40b20e9c4c10b35062e22187f5082e074c3f780f30f763c8c0164169882e110c4df8169128a06640c5860a82d3074c27e40f3a1e203cc3fa841708864cd4365816881e7500c1d487f521e209bc13a85f722724c140ed80f3176109d6af19403009639e2137c5f7213e1b2ca89400380061b6c36c90028187152c061425d899655d212ac5f303b1094e3e692ae83f70a144ef4079897e01e2030c0612a8503262fc923e81231aa43dc839f0f3607ec229809126420322121c2931ce907ee3af87490d520e7c39f8da683e318d430440098012455a0f1c6630b9e07c20ecc661230a44440d7912d2645045633185cf268e255c7a58757112609fc08a418d8cc625540c68f4a83373994733860a82974fd40a54197850a07620afc4430fea10d412a401ba90a057c00d819b032e078c12e90f10ea21064600829505261e8a03ed3e300f9078e13781fb290a0974878827f0486039c12988ab12ca1c6c3df81e3177d094ea5a8c128487264c17441fba90a097401696d502f5065e0af801b033609bc6a181970e1a07ea11cc0e101c629620fdc24319ea07ec65986f1047107ee55581fa84871064134802c832f350c137870d048600b430d81968487369467a8cff1b1a188cb0181452b56319c6ba41e38c462ed20cdc19b2806350c3fa802d0e1a1c0c3128dac833719a401641978e0636b2096c443033638fa00dd4851ab2057c00d874d178e1c446d8898d0485011e02388151a21006ea428d5902be09bc13b80091b6e56145588ab7061a27dc35e899300da065c3e9896b059622ac16d81e3122a) (q (ReplayFast.packedGroup 6 0x1abc86e801f00f6024ca8286350c1217c43e6809919065ab48bd8d050d420bdcb58806c81333b6c00d805b2ac6012463381450dda1304357801f00f654141cc885a81272d3c8088c771602340203dc70d001a1e946408cc1195e30b43118a9280931304a118795009101ce03d87da80b7558c000c4c100e60004018870d005a1d2cae0805b0236186c0068b3480b713040398001005a1d2cae0805b0fae0354376407b8fbe1e6a02dc073000200b431a874b098218243c8879908ea016c653813708ae1fbc39d809280b7130430485fb0f2a4dac3a595c100b601ec40585bd0ebe14da039c4c10c5a3ec43c58e590fe634cc20c8138800301cc76d801b0f9a007c260950501421d2cae0863518ce03047f88145082e10640c9875f013201b400f901707e6047c00082a701f1028676d950500e6006c3e6801f0c6a319c02c8145013331dc8858ccc80e73b6c26086bd0c6a319c3048cbd0f221e543cc8bd70092086c01f40498f1602640af401f898218d4aae8c6702a218240ac87910f2a1e6400f874b01322c0c0248b070b3201cc8e5873b05ee09cc774880b0a6e2ae4b4c803e80e7007c3a58049160e18d4260955d00e6202c29f4073803e1d2c63384c1009216642ab8b070c6a18243ca80990f221e6405b813f0a6e063c0bb845b07c501266338151098218d43048795003e02640ac87910f322c0c3a5955d0bbe0124a90858919c90126024801f0e96319c0a88159098218d4304879501321e443cc8b0304da321413585d70bbe41840b7845b07d1012600f84c1194e177c63381510c6a18243ca809902b21e443cc8b030e9625bc774804905fa0bdc1398a5707a205bc01f83ef12f101265818c85218e0ad4161826325863adc19f83ef007d007e260863518ce05644b7955d00b2007c3c5804927d202843e1827b007d012631a84c12aba016400f82990c121e643ca879118ce05644b7804900e60adc35a903303a60284a90913f248a038483e803f295e0c1a039ccbd02a22fd40398c288093007c31a84c12aba016402487d50f8659ea024c635197a13044b7955d1a1e4e8a00fc1b9003e130431a88be803f039c2608635197a25bc3a993a3013a557463386090f322f5c02c81450bba0edc024801e8373039c2608635197a25bc3a993a3016e0274ae08ff118ce18243cc8bd72aba01643ca8791028a0adc81996370b32175c2ee81bb1182007e00d87cd272233bc046895512e2007c883886123fe06e20ddc3eb04520f7a087c39f00ce02f43db8f75021d05ae3c287cb10de309469d8d67075d00e6351919b114e224c14681ba806700e4019816a80b32f9402c4197832e405a0b0c16100c5065e3a4857b032d09de25f84d114b9006ea42801a848f1c14075401b848e1c6400d4275931a03aa137c82f00cd011e023837884bf442c69396ac8493173407541a1834200fa123cbc70e3a006a121c631033506867f88035004632f45eb82f5042226e40d0408188323eb42088395035202041d6408b8486022a105c71d01d507fe38c80a901d5071ea5a88ab0685069e38c80ea81ab1ae401a8301074a00f406a943483271ae401a80231e7a16f4211415f8c623fc435c803500461d2c3f98671038e230c830815f01ed00361da802d17a200343da875f07ae5a840d387d50e961d343f78193196e16fc22b83c7053609ac428829f1cae44542028611282e13ba0d3c3b5005a1bbc5e840cd8bee069c1cf80cd2c46072c36a8a6c834f4c5cb6781650d5a2fd20b2c419073e1edc69e9536823f047c3a4871f1da605945e781db21020abc26b816987163df41f98f1a82cb2dd43d081692a46059208fc0eb0e921bbc08f40fd8f96059c32f88fb01f9065e1b495ca823f1c1438c806c823b1bec0d34111823a097a023c145008d043e0848ee281d75214075410d82ae423a075c1110e36313c6a1820b1a8a065c59987a101d604342108751021e255c47c8937023e339c95e89df028a09fc9218d611976095cab7861f224e35b46a28d591c56059c78484ab1d9a01b208fc7a1032e2ccc075810f12ae24dc08687510842082c6a28c6f1ada047c7158f0900da1aa41238f17095658f208fc19716660434637820b038a17dc0ff410f841635143318d61021a1d440cb8d491665043608f810f180e09240cb8b33023e34543d080eb04de1f4c4ef93ad211622ac673842505b604341d6426f84163514331865f04dd092614281108417065c59982c71a85065e12487a101d6350c13a81971ada082c6b0866b1ab21d942f981d912d5065e13a811f1a2a1e84075892f119609dc0cb8d6084ef09241cc80eb0e3e350c0ea8275192205145b28d450f4219acae684511ab109263d08ce70492327c13b8c0708322d0422987b72a6e35b416d82f104f201b470a82cb0fe619946b0427999ce350c1248c9f04ee301c20c953705ea0e7c53c808a84ef092464f81d50f42047c68a80eb061a04d46b0827702071fcc22986710f6e040a13bc7d904f209fc075811f0f42345409a8d6106fa1d943358d590cc204f42f98e4911964f1c03b42498f42047c68a80eb0492301c09a8d6104ee1f6413c827f26a619847064279823e03ac3d08d15026a35843188d431d7e45146a284ab15e63d2c3358e2a84ef047c07587a11a2a092460381351ac2043c3188d4303aa09dc13f8ebf1a8a) (ReplayFast.packedGroup 6 0x18d482380ea80bf002c02c90111b7a00646c39391011203ac2f2805f0b9e26047008e27033238d2044c0191b0e01646de85cf001640445a7866318ee34dc9c88adb0c6a37fc00d85f71636449c7f68035074a0514118885d030a36548ff405980b22d3c335801b0032361c0058d3718ee4e4456a8d9f0be6022461080998f9a197c4aa910707361f4c44b813d1196029c1be93ad268a38e441c835704ca08cc117828b27fe01d2044c66b00b2006c6cf85f3169e00649c8808910f23402044cd870cd6006c32f87cd0fe64e4420c896b01de444483f864880b319ac00d8c7703aa028c417401980321fcc02c90a3105d016600c866b0036367c2f980591a022d3c335801b272221e202cc0190cd618c456d8ff100160e940d04019801636f402c804720223d0c00f80eb0032017e3108d9e8033007c07593910ba61a24493808f1b8e137400c405980361f34a858dbd272202d2005cc770fea022402f8d01013201645a7800b083e492c6c2824d105e542cacd904e80b3367c0608213003617cc02f8d01035e19846de81d50132022456d815f2c2e0162060c09900be34043e793910cca02d600f80eb0ba618fc6cf4099811202646e3805f02a90266044805f1a024e440018099169e02d422483eb018211fc6258ef301f2084c76b40b59b0e02246108099169e029c0668c768133000c044805f184231dc005841f01da33345ea846d024e0274a13405f8112308422f8c77016a35346c38ccd17aa11b4053805e81132b6c20e81310886026433a80370142022204cc7f502620264a858adb025a371c3e58dbd083a4e444b591110036421c06a4131883a31dc56d8d01027236f4109917302ea006c6c38b4f2086280c3348b190262371c70d814501fd04e668093910272011c34180f9169d04e6680801b02722d3c33c950b0f9e4e444b591112bde367a09cc01b1a021f3c3fa93912146361c095891f22da035683f8c62819b33342368bd48183361c3338c771a9a035202fcb4f002204e2023c0471b0e017c680821327220332023c0c100be34040058d3718ee428c02387dd0bee266c93940c180be34040058d3718ee3084060821300be340409f8adb05a103066e38b9b17a9017e02f845708aa00446e387cb15b619ac0608f75199a084c63b86730fca03dc85180b31b0e050c3318a0880bf00446e387cb15b6106c33580c11eea33340e2821318ee57d410c81f708220e9c17f86750ce603dc059816302860514a1f910b294e198c6c3400b8246002c02f841f15b636f409f8d01038a019c6a0803d049a053c21d803a80bf1a0c9c881751b7a361c56d80cd1a02071402f8b4b0ce643ea051c0a30c5a03ac38e8bd4823f00d473d40a38b962d3c56d81770c16047c3a9801f017a299c9b980a3042a0bd4238968e82ef055c5a7411f8f9a361c08f865f1ab905d604c8d6882ab34046108bd5165231da09fcd870cc631dc64b89de827345ac69b41378f4225aa087cb4f0c3e172c0ab810e823f2b6c0ba85f721c9043e56d83f50ade31dc893860b0c22373400d81750956027432f907f02aa1602066c6630f9e046c2fb80cd0c1503e66c387cf07ea075407c810f0a82401408dc61f2add043e63b87cf0cc63c5c2558061269d03e63e781cc81ab4af468040cd828a4af463b40c18022019a04cc0f3013102d63fa8417249631dc05a87f512be3d0c6108d4d199a371c3e5804117a902d604c84171cb2110c82c8f5b0ce202d2050c7f5153a03940a5401198ee004461080a11a6e030400d866b1a823dd466680cd1196228ca0f8145030103361be81c5083638e4231822d084a10ec57e40c1802230840508d371b3e106c9c886410f9a03043f9950b0fa625c4469891f1356094471c401195b6186c0088b410d3601b40be8ccd07e6014c5ea40c1814234dc6cf88011b0e31dc32f87cd08364e444b5892f2222232c71c822d135606a4a9c8ac30405028605087b5013102863fa84430fde1d7c04cc06d0e0e2f52049c75305b20e7c05e810f0212022e2668318810b0b64066816480d70b641cf808a80b717e435983d280ab521402a81a71a45015669180550e1a348202ac0a91a450126335801a803f530c024956300b63b6c00d801f098218d46338609028a17c402a874f0ea61d2c016950527221f344b8896b0fa6255448f91851156016403d83b300d60a3435f893d182101ee0808b11187257bc63040599b8e31dc5a78d0119d2308202ac05918ce0514024956300b6007c042805500f50216018805980b6319cab18093098218d430487910be205140248edb0036007ca82805902022c4461c8c3118c202645f182172bde0e7448e89211d321fd44078863117a10940f583fd0fde0274188875721922c1a02cc0591db6558c02495050982319c0ac8093010a150431a86090be2051400d8d4b07662284888864880b31304ab18c6702b2024c042854100b618d430487950be205140248edb0036497402c919f00da088c13f822b0766228488881d920e20362049c4c12b821bb431a86090be2319c0a280492ac6016c76d801b003e1abc86e807b2a0a026404980c10142320c3d68cf081832c743d68b3e814306bc0508cb5198e324c11a823e81431eb476a8d228133541400d8b11188230e46188217084e3a62049cedb0036016cab1804918ce051426095c10dda)))) (q (q (ReplayFast.packedGroup 6 0x2a2a0c7c00d15fd06060068b3a82fb00345a44177801a2c120bac00d188105ae0068c3882cb00346184163801a324a0afc00d179d05560068c1c829f00345fc4147801a27d20a1c00d198d04fe0068cec827b00345f94139801a320a098c00d17e104b60068b24824f00345904121801a2e2a07dc00d176503e60068c1081bb00345de40b5801a2f8a04cc00d16c502160068b10810700345ba4081801a2e5a03ec00d170101ae0068b3e80bb003458e4019801a07bcaa3800a800300340008d3b0272500c006805d1a0a000469d87f50272105c9208d8b00322d4c4378c2515ee029c0a1405d801a01ac66987cf003201747ae8139000234ec437940302be3092035c00d10de006402e8f5d000234ec5758e1f083a04f202ec00d0272000469d8985001a2f6c61280011a76096c09c866b00322d4c4378aeb163201743388d8b1c42029c2368cd28003003409880dd0002114c1cf80811f5a00643db806b00fa020406e808500010206006801916a6020c6e0823508be21bc3d08c25026a56140b5814502420202041c00d0cd6006c000886f01ba368c2f9801916a61984229805f2b0a0e7c3d08029184a040c1be80fb0fb201dc00581a9082a3d8416d8fee8053114c02f86710fe619ac1cf87b723190006006886f19a60e5c06e801916a61e8404c8dc11eba08d46d1802901065614b038d8b00022d94075814528fa0782041c00d1b4600645a98dc12bc603ac2e9862112ce0dfc5ed4029801a03e443780dd072e368c00c8b53046a2b94575800b005256142fb8081028a05440ac83af10ba079c8ff88a903520274496865b2b8a187c10896d9226d0206893863513a500a63d68235072e1e84041802926a6156c1728c91220e234c4318283051e4444212842f085a05140a3846706ea0e0404082f5024e006c8938b1b0c3e02d2093c5f31bfe41c484a85c9092a002207cc00d10de00645a98c2501f204860068c2500322d4c11a845f024256140b58e39028a23445b29127125a02246c540f9801a0e5c00582df051a52f43c09585114e22a4499892d0d8612ac7eb9366813300346698099001619ac00d801916a61984ac2886f0f421f4c45591e281330034335801b1b4617cc00c8b530cc256143f9886f01ba1e8457280f91b1602646128751266d03e65048b6481bb003407c80dd0752003400c80dd1d2e368c5a9866510de34141cc87a11b163974648861f0c42051456880ea8243003400c8b5310de1e8409a40dd801a037407ccdc1001a19ac00d8da30be6003400c8b530cd6006c682886f0f4221e206ec00d001621bc68283991d2e00645a987a10cca368c2ad8c9122220514af7801b224e187c31a80b59d6a03aa00cc00d016a34ec43781211a0a0e6474b812d01f2532c06e8127003102d6006813f016a37040a78d8b0cc61fd40908d0510de2f6c21a825913bd04fe00680b51b82053c6c58663024204fc682414f801a1fd405a8dc10242341443784332146002c612828d232e277c453865d1266007c00d813b0bee35fa0a1ccd308da2f6a05ac82f001a19ac00d87f310de048468283991d2e2bac0918421016a10d48518d3b0016362c32f83f901ba0cb46d1806d0be62492090c1210fe6053c0068c2502aa34ec43781210286561400d841b02722d540938d8b19a6197c0afc04117b5055609181218242019c0a7c4350271048600681430036370432e80672b0a21bc3d087f5027234ec0938267026e334c6c59111072e048464841438cd6055c0c04139801a04c6005800d0725049e098801b024e04e2098c00d10de19ac7ba81311a0a04f40068d051d2e19ac0988dc110de10841338d8b0b9e4af40a2800d0cd6370443787a1036d04e6006814304ce362c6828e97025a04e46e0886f0f4204ac95e891f0243051409081a9066208b4b034143801a3414096813f90de04f661281fb17b504e6006886f0f4219ac3f98435003630941be93ad257a24bc09b87d3028a232c88888971c72043c11681a907ee54fc100412d801a04b4098866b0036197c1638d8a826300346e0865d0cc6006c12e8d8a825b00340988dc10cc604b2098c00d0cd6006c32f812d9b16007c4e94127801a106c7ba801b024e197c32e8d8b1b821fcc5aa87830015049e0068f752b0a006c20d9539035221bc09b9111021d04868de8da2821f00344d58da281f300346828e970f424eb48fc81370fa6309411691851156108443b40e78bee006a06fc39f0f3503561b482bf12ee5a3a006c71b001902a60e4841080631e6c7a780d72a3a106406b82f90cb100b61cf84532de257cc0e08d3f02ca09ba006c1a701520034016870d01aa2ebc33180310cf2037c5b790ed028a060400d87cd2a660a9206fc02d0e1a3d62018c70d03fe2e243e7802d01aa40e45d7400d8e1a00c400682a481ab007c0d340cd883610e4932402d81ce00c40ff802d0e1a1eec5e48b7d007e367400640c1a69e006a05ac0df0471028e40487530832136417a8a670116529c76481210441022e25d808a80bf1fcca25405986ee57fa023c7312895006612c8bda8023117c01f400ba72200646c380591b7a002c0ea804702ae006c6cf87cd0be642746e380111a0204fc210810f0979002e5a780591b7a4e4400c800b01f23402005c00b00b2404400c8d8700be371c9c88dbd0f96198cb0340898c3e) (q (ReplayFast.packedGroup 6 0x516cb1682072d5205c40a2806d04fe0ec4352947a84371d643e58ad3020901fe13380fb00fe042e383806c80ff1aa4133821b0ea2082ca54807f0216132452881c10836104c15a87b50f350ad617a826704363992158c5f11b52039a156d0552d290aa64c2967a854b152c00042a38262029c0dd4069824601a4042428b85160eba14fc71100150a7612481b8822716ec130400589121f6c089833900090a6e0a2951b0a762c62034c04911321a0c0344299898a3f7a13cc0e70c1502b62da92d28143197432f8198801f02840dc8085004605ac3e780ad02ea003c888803504b6040402481af1356074a056c0a10372008c0b580350fea09e4024810127de249c056829781ce28fc30f8ee70c1258b400d4279814202140348278852b19bc768828fa0262642034c02302d606bc3fa81b9043202b44c2886f00161a8c0e989a70be61d64401806d052a18b40344279804605ac3e7803512d6444403d40a18ea64374011816b006a09e404293ef119604040ba8235014109e6011816b010a01248af81d283ff13dc0ff40eb89fe03aa13ac4db01d509c631080ea84c319042b441d18c82074212ec6411161006e32d801a8453158400d41bf837e006a111c5630035079633a801a83bb19cc00d41cb8396006a0e2c1c5003506962fe801a81e717fc00d40a3803e028a014cb41005101ce079807280670094019419b83ba0792064c41b04f102be32e8dfe815702bc389407382a23d6a02dc7cf11d1008e20c805b10ae008c03940a1a922020a039c01b0832016c42b81010cba007c0e980eb0be618842e987050d0227ac321806d125215040d487b5121634b40b287ad0c32135405084cb019201ca050c05b00c7007c372405b834a00040dc816103364e4402d801b0a9602ac0e9405b814208a43da825d0eae001c111810103364e440dc81a5162e17dc02d8175010a39744e58f1680b717dc3da80070002106468c8f7522ea516c130805b06d2018a12ec1b9044604040d280010336002c351870f01d60284626893f11f6250c25581d3004e25bc00d40a183720694000854b00361504111810103364e440b08b1704324b3c04280a102ea096e11a96068453066c0224223834a00040cd81b90cd6006c9c8921f03a5066e0cd806d0106083e3a8871d04e9069630d806d03371c1c0414179a0e2074a0b9c6a90f72037a0b0c65f0cc6006c335810082a7173c0dc41518ebe1ed400341198cbe2672054c7a101a2379a031c0a9137e018c0a887e11ece4d64b3d41118df6002a031c40d074a018c3a8800b0e1e2c6c075406388224cdc3f081c5081a0e9c6f98063074a54dc4df811106820d14a728e290f4609641f98c428223038420683a72a6e02a40b98411038a37cc1d28799137e044c088895b02320d1c1f9819d041e134c303819a82a31064a9b815100021f2c0a98fad08221e4c1d383a5038a1fbc01a80631be619cc3fa85eb07e6310c12c85cf017e580426387a282a7106405484550ce603da054c457015105460b080e58016186c08e40b7850a057a047c1a1033206044458d2c80c706e410d808f00c6028620b87f50cea110c01b80a10909018e01a8063011e2d5c0dd84170fea110c07d80e50e0e01043f7806d0f961d7c000408f8bee060403181bb034200d4335821d0436023c89393671fda05140a8910923b606a41be8b3702f22d5a047c19903021e8401a861f0c6a09643448967124e0df4451808f16ae52d40a9800080c719ac6a681a1016e002c1cf81810332018c5ab87a10f6e04d43e580010d56403a031cd4d043a068405b800b0f4200d40318001011e232c0aed49101f502de6a6866b043a06843d080350bee23345ab8b4100021f2c4aa8931051203ea01ac0b7003e03ac01a83a900161c5c0c74035806a198402440b7806a19ac12e407390e21aa430e90552232057201ac22900da088c00f8246804702dc3a985f70ce64cdc20c8297004600d41d282f5114a06940398271158908a6111822904b60a64147800a85331ed46b78870851f088c00f8a5a84b7088c1148299051e096a14cc0b70ea61ed42fb933708320a5c1d2950c816f1d4c00f96d9097602dc85e94fa852f50148a484cd0fca2a5a147c22304520fd42ac87b5003e0a3c43886e4851f17dca02828f219e132c8a44295895a03aa149c7950e7d0a465ab813f01d206e2147d0cf041d03a61469197114e228449b9185073203a2145c399072e04e2143c0b5221604c213dd0a5034109e61d38846820f106408341c38386006a006c00d1759002e006800a80f7003403d4169801a05a2046c00d0119021e006808681a300340684245801a0912115c00d04550876006821c83fb00340fe40bf801a02fa065c00d019500be006802e80db00340364273801a3422137c00d181509b6006870a84d700348404265801a4fb2131c00d20890976006904284b7003473e4259801a32ea128c00d1d2d08fe0068f7c847300342e54233801a0b3a118c00d2cfd08be0068ca084530034a824223801a53aa110c00d29d1086e0068a90843300345064217801a281a10ac00d1341084e0068ac88423003456741ff801a18aa0f7c00d1969079e0068cf083c300346cc41d3801a31820e6c00d19b107260068d308377003465441b9801a316a0d3c00d1ae106860068d1c833300346c04193801a) (ReplayFast.packedGroup 6 0x1acc366896281eb41543728a311805035669687b7004205040b9927281a745d400d40cf81ce2322066d0df00d90326151805c818704c4142807c817b2fa45e9803a814f029c1c5823f1bc220e205dc0490cbe1d5c05e829b017601b430b804b084a00042a58399188a0ebc17088a11e0603e205ec0490cbe15bc3ab87f30f420fd405e80010a961d6403687b50c2e0a840898425071608fcb55901505c2053a05ec7f307ea1d243ed8391084502ee3ab87590002582416d80491bc608ac32f8d6480231af400840b38e22020a058c7b500d902b600c8749005502ae0ba825b0109029601481028147255c7a588f904fe2b84828818680631aac01892630799026e0cc881301f5025e3db8f308127054c080408ba97601b203fc7571ece41840368105000101465ab80fb03722ca409f4045828601040af4019808a006420d801d1a9a09340ab902d040656ec372937f0c6a067a00cc0190fea257a00cc01d0836014400c8d97007e0544b3d405187ca011200cc7d5003a1d2c00c403d80a2007401e841b00fe2d5c5aa803e80ff01fc036856f003a0264028814f007a051c1bf838b011602d401f83f31c32024c0d481c50cbe04dc1de9111084a1fcc0ed866f021e575c4ee82610185024e20d80cd01260e94804819714fe4e54208409388260da4804408b873e0074028807f00da00f405a803f0f42369c2f8804903b64274000407f803a014401e86d700fe04c401f81db061d01fe36b801d013201441da82a701aa034a028c1230079011e1388642807b0074033802b0faa00f47d48453008d00f600e8155005602ec5ab866300ce08cc05a87a1083600f43e68287028a06da022c01d007d00ae028801d0836490c033911700565ac43da8ed10ebe011404b809a808b150400e8067007a1f349c88045020219744b8891f02f1011600e800b05b6019c01e8045051a01fc0e481cf028501fe3e6865d0d8e0df41298162808b0074005854100ce00f43e681550cba156c888907101f100ae20d9243003a019c01e87cd00a201b4022802b026204440aa87a1058e06345ab402b808a1e8420d9243003a019c88b803d0f9a014408e800b00ae0b1c0158163022a06ea015c41b2486011408e800b00ae0074033803d0f9a197403694e104fe00ac123405780da1c1c0af403d883650540e280e7003600f4606822314d50116a2287e50836490c08081d300ae011420d9243282a0074033803d081e1e646068a73019a01e202bc1a9038a1f3432e91bd123e24644b8892702ae4e444b482c7053a09c43404051803a106c9218fa905fe22046a68067060254e40e087b7073e2c0c553805105660492028c76120c202c4086401d883600743db839f1f520bd4a9c888108a6014405c81f314e612746194051803a1edc1cf841b1f52014417a888100ae009424e82b480a3014400e841b2a7207140d487b708a601fc00582670d461f5407a40578836007444084531f520bd45399539038207141cf8aa70f6e01fc92192d30b7e022c0568b5f00ae14e2045c01d0f6e0e7c055841b0fb6056c0384051803a3ea417a841b0f6e099c38f885701250076133871f00a2110c22a808b0ea602f485187df0146071420484071be2042479992c3003a1672051c08b083602f4a06408b81461914052807f0016099c35187cb00461e7c0d481c50142022c0d381370a9656da051c0a500a2115c133802300fe002c20d80a325a6071405940a383ba055c05140b38836505422a89cf08ae099c38f807f25a603dc0738117003658b4a2d8538812b02545b840a580a201fc22a84570fca093c5ad82aa81471a8c3e5879f0142022c0d381e10b9e06da045c0a10f9617cc84d81bb0f5a11e2028c2670e3e106c02887f5024607dc01b8c7f0fea254401b82670e3e048c0fb88c50116376c88b408b8296170c2df87910f6a1c540434051918a106c06482db05e20144192831f0646490c0458267004601fc005841b037a07140ee820c811723140514051819202cc40480cf0836215c17888c50116014410f80e325a5022e404841b05ea23145ef80a50116544a067c75305ea0bc4462841b038a103c75783a7019e0142059c0c905e20b6c4628267004601fc005841b020e0adc0e2840f0f320e543c9801b0fde07740f285410faa03dc98780b312760d24103910707550ade00582db037a1fcc338866f13ba0aae8148bc4837b02840cec6a30f961e7c4aa904d0a960672083c0c905b601fc00582670d461f2c011879f0eae1ca449d8915020e07140ce865f12d506760dd82ab034d041e3f0807f0016099c35180c905b61d5c394893b220e008c20d840f072a1f6c19792fc819301fc20d8411081a06f40e287990f2603240ce87d5020d06760a5887b25a5032620d840d0f2610440e281a900fe002c13386a301921f543a980f58fde1d5c9c5800c8193106c921840d0f261e6420881c5037a032403f80f507e6338c73191af2cde407c0ce40f581ea4b4a133c07f01ca00020b8c71102bd01fe03f8170843706841bf80fa80ff106ca0a807f08361d449218c6f2142134425f87e503ee29aa03fcc6f04ce106c3a892430046000403f80a10ea2086c7a8806c856b2424a894171804631bc000826708360714696935903ba07943f287e10fba2314208840f05b60bc43cc83950f2e03dc00d80b30a82))) (q (ReplayFast.packedGroup 6 0x5144b4820a802f008c0ca9207016a005c03381012796024c625808501a237a405491631e1a09fc11884ab0e0e033200bc0231a9a062c221819b032a005c0854023804620bc03340238716008401a802307e6386470b87d31156009404180990102063c135807d026a507c0b48045028a2a6ca8d402587160fcc70c80351c2e1f4c45588d3007e00940b480d1004e52d40644027806a030c142910b029e05dc0ef8466804b202c0628a9b297e038486f82c11d45008e0108035007e0e2c2298023004a02d40ba81d30106085c04280d1050200ac0138101015608d42714027805600d4024805f0be61d5c01887771bbe009c0144031a9be37bc9a38077213a17442e38872804b008c2298021007e0e2c3d08025050a020406e818f04d600ac09a8def02be0b6c02494d70be606a403b402b8f963784014c2af00010096011827f007e053c04c80250f963d2c000402582ee1e84b788453006a255c3e9893711a6082c4098155009219c4052805f0c7601fa011c021006a00fc1c580231c0e38143e988d3004a39240a28029029e02640bb820b102611ec0aa40298716381c702803508a60e7c01f908b10720b6c0c7840d0e0e1f640454025816a20e40424023807e0e2c0108091297e01b401180b5010a03446ef80a680471e843838099014e063a00bc4430f6a4164039801725aa04ba010c375032a08fa00ec007027e0484085802302d604f4090828506f61e8400e875f04c6582402582db039a060c3c2908a803b048414f816b02421e840118251041607f40a286a9003a173c23d80d8803b09440b5813d02420a141bd801d0956008c0b5813d02420a141bd87a122c6255c3e981fd0042049c44988d3028a073418e8e390d9a027411687d90411008e32f866300920362010c37b02d61e844ab8041101e04e4b4f8772803b0944000816b0f42007401180d90cc60082011c0490536059c96483b2804325c44ab908b11f6203c6fe857c803b0944000816b0f42073407e804901b2198c78b93470e46422a003c02100021f2c003813f05ba05ac3d0801d039a008c06c86630fa6234c09087111026002c10581270ea22dfa011c16b0f421f2c024865f0a9625ac48a8f0900da0484388820f001500760108007083a1fd4090871126b2002a003c001004600743d08035004a06541c28029000e01b4379879303123ca2003c1450062008c015801d22d2062c0ca83870886066c01b87f5006a1ed4003814b1ece4f2c11281e528020b6c191819d1ce2002c4c982588053009401480008063007403982a8805700748b4818b032a0e141c3844303361fd40c0806b031e0914003814b0eae03dc11281e528020b6c0784029832a45a400e803500461f2c648910b072a01f4794871104160c94825800a804b007401a80230f42106400087cb011200c40148d2d2a6e023c0d482db004a0ac457a8133005605645734031803a008c01a87cb013e008c00e87a1006a1f2c3e988ab006225c448f809b283e06ec71b804904b602fa04dc023003a00d43e5910b02c5022600080bd028a007401180350f421f2c4b888fb125a026c06b80df03c201ac02a85cf011209e4a05816681bf007401180350f961e844b8809b01ae247c06f80f30a9617cc8388da903ae05f2079c035028a039c13c860f0c3e18d425582591e6a077cab7817c81bf007401180350f961e844b8892d0136035c3e988ab11a6247c47d81450832033c10981c902fa050ca70846508ce05241cd827f085a10bc1ba83811c6e039c13c860f0c6a12ac12c8f350afa02742a28549069200243a882830015033e2e78961015e033a06bc145003a00d420c80492486152c3a8800b209a0b6cae686710f322c5204dc01d004600d420c87cb034e06ec3d6809b2486097c3a8800a8137007401a81a103021e843e988d3013502f60a2801d004600d43d080010f9600a43e988d3004a08740ae81a0804b007401187a1006a00043e5802912ae24dc49984192a6e0b6c69681a9004a0e7c3db82b10232037c0e5869f0c16183c6f5861f0956127405e84d1098e002c09d82590512477c0af409fa21607ba018d41f00b900ae3ac806c8043008404f874d0056008c30d806d0f4200d40c287cd0df61f4c00588ab0061027e010874d027e027c06b40e58e0e1bbc036409f883a05ac3d0865f05ba445c86d81e7024e03642f989b30b9e02bc883809f03ae387c14540d782d61e84010813f0cbe1f340e68971123e079c06b80d90b9e46f4057825b035208b4322812681af008409f865f0f9a05ac3d0897111f626cc88382dd01ae002c0bd824901ca2cac1d940e5828a04a425582430afa0bdc82440d78e220482010c02101ca098a010c74d01ae048401082231da2042a010c0d702d61e8402480d9027e173c09096d50d56040c01080f3012e04e439081cd07e606341bf8e2720d63862081d6d520aa3d2a06bd6d50d56035cb6b82230559035621080d4808708a402140f58496090453790b11bad03561988cf70412070c0df90b10172292c79e82230075011e12c804680c3088403094030c6a1b92030c0e700c2182a033c0ad003a019a012c1ad01aa1064a9b82f5003a114c69687b711020e7c9f183e902de05b4b308b5f01ea00944b191592882069453684a881ab1064a9b832b05ea007469687b711020e7c06a8b5f01ea) (q (ReplayFast.packedGroup 6 0x249c0f68a3e804b039c0088003001a001c3e78d1b136e002a010c0110006003400380e70f9e008478b84ab03e1008607389b727210046001800d0cf2001c3e785e50022074c138801d004215048668025124e28fa012c5cf0cc623dc49789431c6638bc25580eb018206446e840218006001c1fa800d0022074c00e80e704e205d410c87cf003607940d48a3f2ade249c49487750ef24e4445a890b1cee186462c816504ea030413b806d2dc6410200ec2710b9e376472785f319e61dd49c88001147e15043a489291da2242c03682750c3100460018007001a1f3c3d080110236000c003800d0cc61f3c1cc882b192100460018007001a198c3e78399192205141fa87a11f8623e42e784ab1e2e1504008827902ce000412b800b24d61bec03683bf1da21d3487f83fe80231e843e7811a801b003410580fa801b0044006800a802306e400180070f42068410d81ab20ae0602001c0210022500c0088021003a000c000800b0e22057c00380490536048c07d818f006a03fa010c011000600040038021004a002c9c8800d004e0154000802500164e4402485f3001a427402440278092197c2a587f30f9e25ac39291110046109471b864d03a606bc11c83f900d5009602487f3000e1f3c21a8035004a06e40c081af026e44444d581a6804b1fcc21a80350092001c000854b004a01b43378261004e003c3a8901b2975009e3d0822f1326387414e80db1c610096024854b006a001c3e787591e1224dc7e18957010a1de44724021800e0044080802113be09fc0b8800b0ea252ec02b4021802200d40af871100161d4410594a90ef90046001800707ea0044017800707ea00043f9804900421e840128b5701f217cc806839102ed009601080490fe60004012800700920fd432f8050804b001c17087a10f9e3f0c770904f1d5a1f4c4498937119610944558023211a1cac0c981a10a9a10a49a28e392c3652e2010c175009200040dc854b000e0fd41328161016a1fcc3e7899502ca1edc150802102263842010ca05275a109401140118022000c0008007004204040aa8b2902bd008e3ab875901621fba010c0070002012401082e1004606e40918085035e0462011c00705c20a6c02483f5233631144538425126e10dc03686170eae423402840218536012400380b516ae02ec8cd854b0cbe229c450893722221c9c3c3864880231fd400383f50006000400587550022012414d967b07ca1ed401a8291004202d407f817680431fd407480b2802304041098155009e00e2002c01102e9000e001802104220094002803502ae008c35580d5008603d2011c00b004205c2002c021004600840808007257a0514012821100061aac021800501ea0352002c0050d5600840038101257a00943d081c904220664001874d0f9e03ccadc80e7059a3a0401440258006001401080070f9e04043d080a112d6461495e814513be09fc02b80a1000e04041cc83f50e9a1ed43af95cb05b60bcc0fa83fd1aca10940d4823902fa1fbc198821f2ad627ec038402180061d3402480210f6a1d7c74286b11da20a4c8c383d280431fcc00183b90092001c1fa806d0042003c10c8085272206bc0bd81d3053a328c13a8df51c5e59440e8402180060014134806d00421bec00596d52322038c024800707ea00cc7a58991064d00860038049047206bc3d087f3077200d41f98021010201f4213805a804301b437d800b2daa065c0bd805304d900760348100800b1c84001c01d00060014010802382e2002a010c01d000600140258056800b001c14d919b114222a4430800500da59ec6f18049000e008c115802103b217cc07c4023830209540d34021806a0a6c02484030455001614d804907ea1ed43af866f1d0a1ac4b4c8425188a0b6c14787468007000c3fa800707ea06e410c816102020124010967b0f6a19bc74290592d3210940e98165052a17cc74c87d9035206bc04287bd040a10ec002923703f1008614d8049037205840038de3010a03440d781eb047a074a00ec01d020205d4008800b000e0fd4011401d8042072401f815506fa00940aa8007004e028400e402782fe1d24355815500f20df405b80268053025c0a140278422001c72d814309a2039c04b40258e921aac1088199000e0fd413f8ecb13be396c32f814301ce088c1668096804320bc01040238e921aac0248f4b17423b2c337873c8043001c1fa8423004208ec01f4021806a055400ec1fb02bd006601a8971125a0514013401781460a945704007800e007400b8b57037203ec00c87cd0f0a1f2c02495510002019c0cc88a30302232c3888813001606843a48d4d01c9006600b80fb037209bc010802300ce00ac0d0801903761c1c93b806d084a185c1b7820a80330064056802c8047005c0dc87a116ae03ec1378021006a008c01f827b00821c1c8458425037601b416d839f1b4e28c4a6b4023802e03ec0dc8b571a9a01040dd4017804635343fa8037032a01bc903802b006a312c00b808304d601f43d0802512e2442c49681450536057c969802781e6033a012c7cd0092057c9e585cf1bd1005e011802b0fea008400b80250f9600040a8806d0df6019400540259a9a00a4013802504e500a63d08285107200a2015c12300cd00a601a804100b9009e3d0803d02ee071c098402581860a1401e80352216) (ReplayFast.packedGroup 5 0x290a000400f8003048e5a74036400380c6000600180070f9e0fd400481d3034e1e84331812b1f8625544b588fb1126441c8c2800d00d6001406580f9150e1504007800b14e21bec11382db00da0ffc000400f825624b447d8663002e028c14b400580120034035800703a61e843e78003034e198c4b59185000a1fd433c80dd03c61c44030800b194a095c007400d801200143fa800d086a002c38880dc801b001c3e780030012069c33181d30f42255488380f9285a0372004c0050fea000c33c8009083e445c076824d02ae40b448d8203001a039c06081bf0386539c1b69379229e112c009801127b6038c93680150d9633ac3a486c5007607a413e88f30ed2021a00ac009001a039ca7386e48023077404a400d8012055c002841f049a080c48d902d222e1fd4001800707ea003421a80b90672453c6438e4d04ba539c08f400d82ae107c1268203035219e46b98635008d0026008800d0be600243d08007006a21e40bb81fb031d004600685f3000e00243d08035000a21e403a81810a961c84000400d800e00143fa83f5001a10740778011000a1fd420e93590dc90046073863504f2182425b8e3b01a5003600487a1000e00d400186790f9e00345ab80192579003600387cf006a00243d0800d12aa441ca16826a801f10940118000801b00243d08007006a000c3e78955220e00345ab942d01f5003601a8fc311f219e495e814504f2030431a84ab04b2160a004c007006a000c33c87cf0372021400480e7001a003c095801901a221840f581a30352150400d400d800619e404980052722500c06880c71bce179414c81f08013021400186790372001c1fa85f3003a01ec0d788790c6a24849c88863010a00d40028ad12806051406881ea800b000c33c80070f9e0fd400686630022008400289271232346c770807b20ae002a002c003001a001c00280210022002402a801503fe28fa00ac6631dc2232c02c87cf0f4204ac48f8911002a096c0354015a29645fc33192bd13be013431a83990f9e07549a19057029a17c400580150366421416f82eb209d0026001800d000e1f3c3d0812b123e008400885cf0cc602bc8de822d035200240ab80248013000c00680070f9e1e84095891f004238dc00095ef0cc6095c005800902590096aae81b504010026001800d0b9e001c1fa87a1004202bc11b87cf0256247c8de81b1036641c42a385432bde198c77088cb042a02344ef8059009a0a0c00440058022000c00685cf0cc6001c3e781750d0a08d4042815720ae002c9c88005084206da010c003001a001c1fa80e70042150400d81e5004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42277 : (runProg 6 (evenMask 217) (s42277,get4 s42277 0) p42277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h54 h56 h64 h76 h84 h90 h106 h107 h110 h111 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z7612,(R u1 Z3 1)⟩,⟨(R Z700 u110 110),(R Z4291 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1476,Z5251,Z1476,Z1476⟩,⟨(R u106 Z2164 106),Z6331,(R u106 Z2164 106),(R u106 Z2164 106)⟩⟩,⟨⟨(R Z165 u12 12),Z3512,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z865,Z4527,Z865,Z865⟩,⟨Z1654,Z5425,Z1654,Z1654⟩,⟨(R (R Z2475 u47 47) u64 64),Z6795,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3690,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1067,(R Z4921 u90 90),Z1067,Z1067⟩,⟨Z1823,Z5575,Z1823,Z1823⟩,⟨(R u52 Z2670 52),(R Z6936 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u76 Z579 76),Z3947,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u56 Z1202 56),(R Z5100 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z1949 u54 54),Z5736,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2942 57),Z7332,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3359,Z7669,(R u65 Z21 65)⟩,⟨(R u71 Z742 71),Z4371,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1546 126),Z5301,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2247,(R Z6535 u28 28),Z2247,Z2247⟩⟩,⟨⟨Z263,Z3563,Z263,Z263⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4616 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u65 Z1700 65),Z5456,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6823,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z370 71),Z3741,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1104,Z4977,Z1104,Z1104⟩,⟨Z1845,(R Z5619 u107 107),Z1845,Z1845⟩,⟨Z2731,(R Z6995 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z595 76),Z4113,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u121 Z1276 121),(R Z5132 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1976 u110 110),(R Z5809 u107 107),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7400,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R Z7737 u28 28),(R u1 Z37 1)⟩,⟨(R u76 Z785 76),Z4443,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1582,(R Z5350 u90 90),Z1582,Z1582⟩,⟨Z2295,Z6718,Z2295,Z2295⟩⟩,⟨⟨Z295,Z3609,Z295,Z295⟩,⟨(R Z968 u84 84),Z4656,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u106 Z1749 106),Z5488,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u52 Z2576 52),Z6864,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u65 Z431 65),Z3809,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1124,Z5029,Z1124,Z1124⟩,⟨Z1871,Z5656,Z1871,Z1871⟩,⟨(R Z2767 u125 125),Z7112,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z631,(R Z4162 u84 84),Z631,Z631⟩,⟨(R Z1364 u28 28),(R Z5166 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u71 Z2022 71),Z5848,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7447 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,Z7823,(R u65 Z69 65)⟩,⟨Z811,Z4486,Z811,Z811⟩,⟨Z1614,(R (R Z5388 u90 90) u107 107),Z1614,Z1614⟩,⟨(R u62 Z2358 62),Z6755,(R u62 Z2358 62),(R u62 Z2358 62)⟩⟩,⟨⟨(R u71 Z321 71),Z3642,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1032,Z4703,Z1032,Z1032⟩,⟨Z1788,Z5526,Z1788,Z1788⟩,⟨Z2632,Z6894,Z2632,Z2632⟩⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨(R u71 Z1158 71),(R Z5069 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1911,Z5691,Z1911,Z1911⟩,⟨(R u127 Z2865 127),Z7273,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z665,Z4211,Z665,Z665⟩,⟨Z1389,(R Z5202 u90 90),Z1389,Z1389⟩,⟨Z2071,Z6059,Z2071,Z2071⟩,⟨(R u127 (R u111 Z3245 111) 127),Z7548,(R u127 (R u111 Z3245 111) 127),(R u127 (R u111 Z3245 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3325,Z7622,(R u1 Z7 1)⟩,⟨(R Z704 u110 110),(R Z4306 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1487,Z5260,Z1487,Z1487⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6409 u28 28),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩⟩,⟨⟨(R Z190 u84 84),Z3522,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z879,Z4539,Z879,Z879⟩,⟨Z1658,(R Z5434 u107 107),Z1658,Z1658⟩,⟨(R Z2480 u64 64),Z6802,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z3716,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1074,(R Z4941 u90 90),Z1074,Z1074⟩,⟨Z1827,(R Z5589 u107 107),Z1827,Z1827⟩,⟨(R u52 Z2675 52),(R Z6949 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4052 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1229 u84 84),(R Z5109 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1954,Z5745,Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z7336,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨(R u111 (R u71 Z749 71) 111),Z4376,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1555,(R (R Z5318 u90 90) u107 107),Z1555,Z1555⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6555 u28 28),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩⟩,⟨⟨Z268,Z3569,Z268,Z268⟩,⟨Z928,Z4627,Z928,Z928⟩,⟨Z1706,Z5462,Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6834,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3760,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1108,(R Z4993 u107 107),Z1108,Z1108⟩,⟨Z1851,Z5628,Z1851,Z1851⟩,⟨(R Z2741 u54 54),Z7017,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z599,(R Z4123 u84 84),Z599,Z599⟩,⟨(R Z1282 u90 90),(R (R Z5139 u84 84) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u7 Z1987 7),Z5819,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),Z7412,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R Z7743 u28 28),(R u1 Z41 1)⟩,⟨Z794,Z4450,Z794,Z794⟩,⟨(R u127 Z1586 127),(R Z5356 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2316 u47 47),Z6724,(R Z2316 u47 47),(R Z2316 u47 47)⟩⟩,⟨⟨(R u7 Z302 7),Z3614,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u52 Z974 52),Z4665,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1754,Z5494,Z1754,Z1754⟩,⟨Z2596,Z6870,Z2596,Z2596⟩⟩,⟨⟨Z457,Z3829,Z457,Z457⟩,⟨Z1128,Z5040,Z1128,Z1128⟩,⟨Z1877,(R Z5674 u107 107),Z1877,Z1877⟩,⟨(R u126 Z2803 126),(R Z7178 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z641,(R Z4170 u84 84),Z641,Z641⟩,⟨Z1372,(R Z5172 u84 84),Z1372,Z1372⟩,⟨(R u56 Z2038 56),Z5864,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7470,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3471,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),Z4491,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1633,(R Z5395 u90 90),Z1633,Z1633⟩,⟨(R u111 Z2429 111),Z6770,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u71 Z326 71),Z3649,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1044,Z4715,Z1044,Z1044⟩,⟨Z1794,Z5534,Z1794,Z1794⟩,⟨Z2657,Z6900,Z2657,Z2657⟩⟩,⟨⟨(R Z518 u12 12),Z3868,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u71 Z1167 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1921,Z5698,Z1921,Z1921⟩,⟨(R Z2874 u120 120),Z7300,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z676 u30 30),Z4231,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1393,Z5215,Z1393,Z1393⟩,⟨(R Z2079 u120 120),Z6083,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 Z3255 127),Z7577,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3337,Z7635,(R u1 Z13 1)⟩,⟨(R u7 Z713 7),Z4327,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1497 u125 125),(R Z5283 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6469,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3530,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z887,Z4548,Z887,Z887⟩,⟨(R u1 Z1672 1),Z5439,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2488 111),Z6809,(R u111 Z2488 111),(R u111 Z2488 111)⟩⟩,⟨⟨(R u71 Z362 71),Z3726,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1079,(R Z4950 u90 90),Z1079,Z1079⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6964,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R u76 Z587 76),Z4074,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5120 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1962,(R Z5794 u107 107),Z1962,Z1962⟩,⟨(R u121 Z2956 121),Z7344,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,Z7698,(R u65 Z29 65)⟩,⟨Z768,Z4407,Z768,Z768⟩,⟨Z1564,(R Z5325 u90 90),Z1564,Z1564⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6653,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩⟩,⟨⟨Z284,Z3579,Z284,Z284⟩,⟨Z942,Z4641,Z942,Z942⟩,⟨(R Z1734 u42 42),(R Z5476 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2544 121),(R Z6843 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3778,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1113,Z4998,Z1113,Z1113⟩,⟨Z1859,Z5636,Z1859,Z1859⟩,⟨Z2749,(R Z7058 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z615,(R Z4136 u84 84),Z615,Z615⟩,⟨(R Z1312 u28 28),(R Z5143 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u71 Z2007 71),Z5826,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),Z7418,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3443,(R Z7753 u28 28),(R u1 Z45 1)⟩,⟨Z798,Z4462,Z798,Z798⟩,⟨Z1591,(R (R Z5364 u90 90) u107 107),Z1591,Z1591⟩,⟨(R Z2321 u47 47),Z6731,(R Z2321 u47 47),(R Z2321 u47 47)⟩⟩,⟨⟨(R u7 Z308 7),Z3618,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z982,Z4675,Z982,Z982⟩,⟨(R u106 Z1758 106),Z5501,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6886,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z3835,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u7 Z1137 7),Z5049,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1894,Z5680,Z1894,Z1894⟩,⟨(R u126 Z2816 126),(R Z7228 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z649,(R Z4183 u84 84),Z649,Z649⟩,⟨Z1377,(R Z5178 u84 84),Z1377,Z1377⟩,⟨(R u56 Z2046 56),Z6009,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 Z3182 62),(R Z7502 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),Z4499,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1640,(R Z5401 u90 90),Z1640,Z1640⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6779,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨(R u71 Z330 71),Z3665,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1051,(R Z4909 u84 84),Z1051,Z1051⟩,⟨(R Z1815 u107 107),(R Z5557 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2661 u116 116),Z6921,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z531,Z3876,Z531,Z531⟩,⟨(R u71 Z1174 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1925,(R Z5723 u107 107),Z1925,Z1925⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7308,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨Z680,Z4246,Z680,Z680⟩,⟨(R u76 Z1439 76),Z5220,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2083,Z6245,Z2083,Z2083⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7582,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3352,(R Z7646 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z733 71),Z4344,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1535 126),Z5292,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2210 u47 47),(R Z6495 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3545,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4603 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u65 Z1692 65),Z5446,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z6817,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z366 71),Z3735,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4960,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u52 Z1835 52),Z5601,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6976,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u76 Z591 76),Z4100,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u57 Z1242 57),(R Z5127 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1971 u110 110),(R Z5800 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2963 121),Z7364,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,(R Z7733 u28 28),(R u65 Z33 65)⟩,⟨(R Z779 u12 12),Z4423,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1578 u63 63),(R Z5338 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2285,Z6714,Z2285,Z2285⟩⟩,⟨⟨Z290,Z3594,Z290,Z290⟩,⟨Z961,Z4650,Z961,Z961⟩,⟨Z1741,Z5482,Z1741,Z1741⟩,⟨(R u121 Z2551 121),Z6851,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3803,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1118,Z5006,Z1118,Z1118⟩,⟨(R Z1867 u116 116),Z5645,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2758,Z7095,Z2758,Z2758⟩⟩,⟨⟨Z623,(R Z4144 u84 84),Z623,Z623⟩,⟨Z1355,(R (R Z5159 u84 84) u107 107),Z1355,Z1355⟩,⟨(R u71 Z2016 71),Z5838,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),Z7439,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z7778,(R u65 Z65 65)⟩,⟨(R u76 Z802 76),(R Z4478 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u127 Z1597 127),(R Z5369 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2339,Z6743,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z317 7),Z3633,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z991 u28 28),Z4687,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1770,Z5519,Z1770,Z1770⟩,⟨(R u52 Z2619 52),Z6890,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z3854,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u7 Z1145 7),(R (R Z5064 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1902,Z5685,Z1902,Z1902⟩,⟨(R u56 Z2826 56),(R Z7248 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z654,Z4199,Z654,Z654⟩,⟨Z1384,(R Z5185 u84 84),Z1384,Z1384⟩,⟨Z2058,Z6043,Z2058,Z2058⟩,⟨(R u126 Z3208 126),(R Z7525 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨(R u65 Z854 65),Z4508,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1649,(R Z5410 u90 90),Z1649,Z1649⟩,⟨Z2454,Z6788,Z2454,Z2454⟩⟩,⟨⟨Z334,Z3675,Z334,Z334⟩,⟨Z1058,(R Z4914 u84 84),Z1058,Z1058⟩,⟨Z1819,Z5564,Z1819,Z1819⟩,⟨Z2665,Z6926,Z2665,Z2665⟩⟩,⟨⟨(R u76 Z575 76),Z3881,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1193,(R (R Z5093 u84 84) u107 107),Z1193,Z1193⟩,⟨Z1937,Z5730,Z1937,Z1937⟩,⟨(R u57 Z2936 57),Z7320,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z689,(R Z4263 u90 90),Z689,Z689⟩,⟨(R Z1469 u30 30),Z5245,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6271,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3303 126),(R Z7591 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,Z7613,(R u1 Z4 1)⟩,⟨(R Z701 u110 110),(R Z4295 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1481,Z5252,Z1481,Z1481⟩,⟨(R u106 Z2166 106),Z6335,(R u106 Z2166 106),(R u106 Z2166 106)⟩⟩,⟨⟨(R Z166 u12 12),Z3517,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z873,Z4531,Z873,Z873⟩,⟨Z1655,Z5429,Z1655,Z1655⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6796 u28 28),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z3691,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1070,Z4931,Z1070,Z1070⟩,⟨(R u52 Z1824 52),Z5579,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6939,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u76 Z580 76),Z3955,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1203,(R Z5103 u84 84),Z1203,Z1203⟩,⟨(R Z1950 u54 54),Z5738,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u57 Z2943 57),(R Z7333 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3372,Z7672,(R u65 Z22 65)⟩,⟨(R u71 Z745 71),Z4373,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1547 u90 90),Z5305,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2248,(R Z6539 u28 28),Z2248,Z2248⟩⟩,⟨⟨Z265,Z3564,Z265,Z265⟩,⟨Z917,Z4623,Z917,Z917⟩,⟨(R u65 Z1701 65),Z5457,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R Z6829 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,⟨Z1105,Z4985,Z1105,Z1105⟩,⟨Z1846,(R Z5623 u107 107),Z1846,Z1846⟩,⟨Z2735,(R Z6996 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z596 76),Z4114,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u121 Z1277 121),(R Z5133 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1977,(R Z5812 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z7404,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3422,(R Z7740 u28 28),(R u1 Z38 1)⟩,⟨Z787,Z4446,Z787,Z787⟩,⟨(R u127 Z1583 127),(R Z5352 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2300,Z6719,Z2300,Z2300⟩⟩,⟨⟨Z296,Z3610,Z296,Z296⟩,⟨Z969,Z4658,Z969,Z969⟩,⟨Z1750,Z5489,Z1750,Z1750⟩,⟨(R Z2585 u54 54),Z6865,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z436,Z3823,Z436,Z436⟩,⟨Z1125,Z5030,Z1125,Z1125⟩,⟨Z1873,Z5659,Z1873,Z1873⟩,⟨(R Z2769 u125 125),Z7153,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z632,(R Z4166 u84 84),Z632,Z632⟩,⟨Z1368,(R Z5167 u84 84),Z1368,Z1368⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5853,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7454,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,Z7826,(R u65 Z70 65)⟩,⟨(R u1 Z814 1),Z4487,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5390 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2362 62),Z6759,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u71 Z322 71),Z3644,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1034,Z4704,Z1034,Z1034⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨Z2651,Z6895,Z2651,Z2651⟩⟩,⟨⟨(R Z514 u12 12),Z3863,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u71 Z1161 71),(R Z5071 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1914,Z5693,Z1914,Z1914⟩,⟨(R u127 Z2866 127),Z7274,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z667,(R Z4219 u107 107),Z667,Z667⟩,⟨Z1390,(R Z5206 u90 90),Z1390,Z1390⟩,⟨Z2074,(R Z6063 u28 28),Z2074,Z2074⟩,⟨(R u127 Z3246 127),Z7567,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,Z7626,(R u1 Z9 1)⟩,⟨Z705,(R Z4307 u90 90),Z705,Z705⟩,⟨Z1490,Z5266,Z1490,Z1490⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6411 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩⟩,⟨⟨Z194,Z3524,Z194,Z194⟩,⟨Z881,Z4545,Z881,Z881⟩,⟨Z1659,Z5435,Z1659,Z1659⟩,⟨(R u111 Z2485 111),Z6806,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u7 Z343 7),Z3719,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1075,(R Z4945 u90 90),Z1075,Z1075⟩,⟨(R u52 Z1828 52),Z5590,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2676 52),Z6953,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u76 Z584 76),Z4055,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5113 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1956,Z5748,Z1956,Z1956⟩,⟨(R u57 Z2947 57),Z7337,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3378,(R Z7691 u28 28),(R u65 Z26 65)⟩,⟨(R u111 (R u71 Z751 71) 111),Z4379,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1556,(R Z5320 u90 90),Z1556,Z1556⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6567 u28 28),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩⟩,⟨⟨Z269,Z3570,Z269,Z269⟩,⟨Z938,Z4628,Z938,Z938⟩,⟨Z1712,(R Z5473 u107 107),Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6835,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u1 Z395 1),Z3761,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1109,Z4994,Z1109,Z1109⟩,⟨Z1853,Z5630,Z1853,Z1853⟩,⟨(R Z2743 u54 54),Z7018,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z602,(R Z4124 u84 84),Z602,Z602⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5140 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u7 Z1990 7),Z5821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R Z7413 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3428,(R Z7744 u28 28),(R u1 Z42 1)⟩,⟨(R u76 Z795 76),Z4451,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u127 Z1588 127),(R Z5357 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2318 u47 47),Z6725,(R Z2318 u47 47),(R Z2318 u47 47)⟩⟩,⟨⟨(R u7 Z304 7),Z3615,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z976,Z4666,Z976,Z976⟩,⟨(R u106 Z1755 106),Z5495,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2605,Z6874,Z2605,Z2605⟩⟩,⟨⟨(R Z461 u12 12),Z3830,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1129,Z5042,Z1129,Z1129⟩,⟨Z1879,(R Z5675 u107 107),Z1879,Z1879⟩,⟨(R u126 Z2806 126),Z7195,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z644,(R Z4171 u84 84),Z644,Z644⟩,⟨Z1373,(R Z5173 u84 84),Z1373,Z1373⟩,⟨Z2041,Z5977,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7482,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3472,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z840 65),Z4494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1635,(R Z5397 u90 90),Z1635,Z1635⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6772,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3651,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1046,Z4716,Z1046,Z1046⟩,⟨Z1797,Z5535,Z1797,Z1797⟩,⟨Z2658,Z6918,Z2658,Z2658⟩⟩,⟨⟨Z519,Z3873,Z519,Z519⟩,⟨(R u71 Z1169 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1922,Z5700,Z1922,Z1922⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7301,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R Z677 u30 30),Z4235,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u76 Z1426 76),Z5216,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2080 u120 120),(R Z6131 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z7578 u28 28),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3339,Z7636,(R u1 Z14 1)⟩,⟨(R u7 Z716 7),Z4328,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1498 u125 125),Z5286,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2191,Z6471,Z2191,Z2191⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3531,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z897,(R Z4594 u107 107),Z897,Z897⟩,⟨(R u1 Z1677 1),Z5441,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u111 Z2489 111),Z6811,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u71 Z363 71),Z3729,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1082,Z4954,Z1082,Z1082⟩,⟨(R u52 Z1832 52),Z5594,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2680 52),Z6965,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u76 Z588 76),Z4076,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5121 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1963,(R Z5796 u107 107),Z1963,Z1963⟩,⟨(R u121 Z2957 121),Z7347,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,Z7699,(R u65 Z30 65)⟩,⟨Z772,Z4415,Z772,Z772⟩,⟨Z1565,(R Z5328 u90 90),Z1565,Z1565⟩,⟨(R u106 Z2282 106),Z6673,(R u106 Z2282 106),(R u106 Z2282 106)⟩⟩,⟨⟨Z287,Z3589,Z287,Z287⟩,⟨Z943,Z4642,Z943,Z943⟩,⟨Z1735,(R Z5477 u107 107),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z6844 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3780,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,Z5000,Z1114,Z1114⟩,⟨Z1862,Z5638,Z1862,Z1862⟩,⟨Z2751,Z7063,Z2751,Z2751⟩⟩,⟨⟨Z618,(R Z4138 u84 84),Z618,Z618⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5146 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u71 Z2010 71),Z5828,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3048 121),Z7427,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3445,(R Z7754 u28 28),(R u65 Z62 65)⟩,⟨Z799,Z4463,Z799,Z799⟩,⟨(R u127 Z1592 127),(R Z5365 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u111 Z2332 111),Z6733,(R u111 Z2332 111),(R u111 Z2332 111)⟩⟩,⟨⟨(R u7 Z314 7),Z3619,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u52 Z983 52),Z4679,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1761,Z5504,Z1761,Z1761⟩,⟨(R Z2611 u122 122),Z6887,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u106 Z473 106),Z3837,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u7 Z1139 7),Z5052,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1895,Z5681,Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z7239,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z651,(R Z4184 u84 84),Z651,Z651⟩,⟨Z1378,(R Z5179 u84 84),Z1378,Z1378⟩,⟨(R u56 Z2047 56),Z6029,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z7512 u28 28),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3495,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),Z4505,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1642,(R Z5403 u90 90),Z1642,Z1642⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6780,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3668,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1053,(R Z4910 u84 84),Z1053,Z1053⟩,⟨(R Z1816 u107 107),Z5559,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2662 u116 116),(R Z6922 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z545 u107 107),Z3877,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u71 Z1175 71),(R (R Z5084 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1928,Z5725,Z1928,Z1928⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7309,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z683,Z4247,Z683,Z683⟩,⟨(R (R Z1442 u84 84) u90 90),Z5233,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z6247,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7588 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R Z7647 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z736 71),Z4356,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1536 126),Z5294,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2212 u47 47),Z6497,(R Z2212 u47 47),(R Z2212 u47 47)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3547,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z913 u84 84),(R Z4608 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1694 65),Z5447,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2500,Z6818,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z367 71),Z3737,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4961,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1836,Z5602,Z1836,Z1836⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z6982 u28 28),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u76 Z592 76),Z4103,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u57 Z1245 57),(R (R Z5129 u84 84) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1972 u110 110),(R Z5802 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7377,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R Z7734 u28 28),(R u65 Z34 65)⟩,⟨(R Z780 u12 12),Z4425,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1579 u63 63),(R Z5340 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u76 Z2286 76),Z6715,(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩,⟨⟨Z291,Z3595,Z291,Z291⟩,⟨(R Z964 u84 84),Z4651,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z1743 106),Z5483,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2556,Z6856,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z427 65),Z3805,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1119,Z5010,Z1119,Z1119⟩,⟨(R Z1868 u116 116),Z5648,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2761,(R Z7097 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z625,(R Z4147 u84 84),Z625,Z625⟩,⟨Z1358,(R (R Z5160 u84 84) u107 107),Z1358,Z1358⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5839,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3071,Z7443,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z7798,(R u65 Z66 65)⟩,⟨(R u76 Z803 76),(R Z4480 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u127 Z1598 127),(R Z5371 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6744,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z3635,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,Z4688,Z1023,Z1023⟩,⟨Z1773,(R Z5523 u107 107),Z1773,Z1773⟩,⟨(R u52 Z2620 52),(R Z6891 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u106 Z484 106),Z3858,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u7 Z1146 7),(R Z5065 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1903,Z5687,Z1903,Z1903⟩,⟨(R u56 Z2832 56),(R Z7249 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z657,Z4203,Z657,Z657⟩,⟨Z1386,(R Z5188 u84 84),Z1386,Z1386⟩,⟨Z2061,Z6047,Z2061,Z2061⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7530 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3503,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u65 Z856 65),Z4523,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1650,(R Z5413 u90 90),Z1650,Z1650⟩,⟨Z2467,Z6789,Z2467,Z2467⟩⟩,⟨⟨(R u7 Z335 7),Z3677,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1060,(R Z4915 u84 84),Z1060,Z1060⟩,⟨Z1820,Z5566,Z1820,Z1820⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6927,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u76 Z576 76),Z3898,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u56 Z1195 56),(R Z5095 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1939,Z5732,Z1939,Z1939⟩,⟨(R u57 Z2938 57),(R Z7322 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z690,(R Z4266 u90 90),Z690,Z690⟩,⟨(R Z1470 u30 30),Z5247,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6275,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3306 126),(R Z7592 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,Z7614,(R u1 Z5 1)⟩,⟨(R Z702 u110 110),(R Z4299 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1484,Z5254,Z1484,Z1484⟩,⟨(R u106 Z2171 106),Z6357,(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨(R u76 Z182 76),Z3519,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z875,Z4535,Z875,Z875⟩,⟨Z1656,Z5431,Z1656,Z1656⟩,⟨(R (R Z2478 u47 47) u64 64),Z6799,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z3692,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1072,Z4935,Z1072,Z1072⟩,⟨Z1825,Z5582,Z1825,Z1825⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6940,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u76 Z581 76),Z3966,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1210,(R (R Z5106 u84 84) u107 107),Z1210,Z1210⟩,⟨Z1951,Z5739,Z1951,Z1951⟩,⟨(R u57 Z2944 57),Z7334,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3373,Z7673,(R u65 Z23 65)⟩,⟨(R u111 (R u71 Z746 71) 111),Z4374,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨Z2250,(R Z6543 u28 28),Z2250,Z2250⟩⟩,⟨⟨Z266,Z3566,Z266,Z266⟩,⟨Z919,Z4624,Z919,Z919⟩,⟨(R u65 Z1703 65),Z5458,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6830,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z387,Z3758,Z387,Z387⟩,⟨Z1106,Z4989,Z1106,Z1106⟩,⟨Z1848,Z5625,Z1848,Z1848⟩,⟨Z2738,Z7003,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z597 76),Z4115,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u121 Z1279 121),(R Z5134 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1981 7),Z5817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),Z7407,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3424,(R Z7741 u28 28),(R u1 Z39 1)⟩,⟨Z788,Z4447,Z788,Z788⟩,⟨Z1584,(R (R Z5354 u90 90) u107 107),Z1584,Z1584⟩,⟨Z2304,Z6720,Z2304,Z2304⟩⟩,⟨⟨Z297,Z3611,Z297,Z297⟩,⟨Z971,Z4659,Z971,Z971⟩,⟨(R u106 Z1752 106),Z5490,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2592,Z6868,Z2592,Z2592⟩⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,⟨Z1126,Z5034,Z1126,Z1126⟩,⟨Z1874,Z5661,Z1874,Z1874⟩,⟨(R Z2770 u125 125),Z7158,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z635,(R Z4167 u84 84),Z635,Z635⟩,⟨Z1369,(R Z5168 u84 84),Z1369,Z1369⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨(R Z3120 u122 122),Z7461,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3469,Z7829,(R u65 Z71 65)⟩,⟨(R u1 Z817 1),Z4488,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5391 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2364 62),Z6764,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u71 Z324 71),Z3645,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1038,Z4713,Z1038,Z1038⟩,⟨Z1790,Z5528,Z1790,Z1790⟩,⟨Z2652,Z6896,Z2652,Z2652⟩⟩,⟨⟨(R Z515 u12 12),Z3864,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u71 Z1163 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1919,Z5694,Z1919,Z1919⟩,⟨(R u127 Z2868 127),Z7295,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z670,Z4223,Z670,Z670⟩,⟨Z1391,Z5210,Z1391,Z1391⟩,⟨(R Z2077 u120 120),Z6079,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u127 (R u111 Z3247 111) 127),(R Z7568 u28 28),(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R Z7633 u28 28),(R u1 Z11 1)⟩,⟨(R u7 Z707 7),(R Z4308 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1495 u125 125),(R Z5279 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6431,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3527,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z882,Z4546,Z882,Z882⟩,⟨(R u1 Z1663 1),Z5436,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2486 111),Z6807,(R u111 Z2486 111),(R u111 Z2486 111)⟩⟩,⟨⟨(R u7 Z344 7),Z3722,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1076,(R Z4946 u90 90),Z1076,Z1076⟩,⟨Z1829,Z5591,Z1829,Z1829⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6959,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4060 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5115 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1957,(R Z5790 u107 107),Z1957,Z1957⟩,⟨(R u57 Z2948 57),Z7338,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,(R Z7692 u28 28),(R u65 Z27 65)⟩,⟨Z758,Z4399,Z758,Z758⟩,⟨Z1558,(R Z5321 u90 90),Z1558,Z1558⟩,⟨(R u106 Z2279 106),Z6577,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z270,Z3572,Z270,Z270⟩,⟨Z940,Z4631,Z940,Z940⟩,⟨Z1724,(R Z5474 u107 107),Z1724,Z1724⟩,⟨(R u121 Z2541 121),(R Z6840 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z396 1),Z3762,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1110,Z4995,Z1110,Z1110⟩,⟨Z1855,Z5632,Z1855,Z1855⟩,⟨(R Z2744 u54 54),Z7022,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z605,(R (R Z4127 u84 84) u90 90),Z605,Z605⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5141 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u7 Z1993 7),Z5823,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7416,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3430,(R Z7749 u28 28),(R u1 Z43 1)⟩,⟨(R u76 Z796 76),Z4452,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1589 127),(R Z5359 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2319 u47 47),Z6726,(R Z2319 u47 47),(R Z2319 u47 47)⟩⟩,⟨⟨(R u7 Z305 7),Z3616,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u52 Z977 52),Z4667,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u106 Z1756 106),Z5497,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6884,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z3832,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u7 Z1132 7),Z5043,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1885,(R Z5676 u107 107),Z1885,Z1885⟩,⟨(R u126 Z2807 126),(R Z7217 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z646,(R Z4172 u84 84),Z646,Z646⟩,⟨Z1375,(R Z5174 u84 84),Z1375,Z1375⟩,⟨(R u56 Z2042 56),(R Z5991 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7490,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3475,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),Z4495,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,(R Z5398 u90 90),Z1637,Z1637⟩,⟨(R u111 Z2431 111),Z6774,(R u111 Z2431 111),(R u111 Z2431 111)⟩⟩,⟨⟨(R u71 Z328 71),Z3661,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1047,(R Z4904 u84 84),Z1047,Z1047⟩,⟨(R Z1813 u107 107),Z5540,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2659,Z6919,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z522 76),Z3874,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u71 Z1171 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1923,Z5703,Z1923,Z1923⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7302,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R Z678 u30 30),Z4236,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1427,Z5217,Z1427,Z1427⟩,⟨(R Z2081 u120 120),(R Z6195 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7579,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z7637,(R u1 Z15 1)⟩,⟨(R u7 Z719 7),(R Z4336 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z5288,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2198,Z6475,Z2198,Z2198⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3533,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z909,(R Z4599 u107 107),Z909,Z909⟩,⟨(R u1 Z1678 1),Z5443,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u111 Z2490 111),Z6813,(R u111 Z2490 111),(R u111 Z2490 111)⟩⟩,⟨⟨(R u71 Z364 71),Z3732,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1088,Z4955,Z1088,Z1088⟩,⟨Z1833,Z5596,Z1833,Z1833⟩,⟨(R u52 Z2681 52),Z6971,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u76 Z589 76),Z4080,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1235,(R Z5122 u84 84),Z1235,Z1235⟩,⟨Z1966,(R Z5797 u107 107),Z1966,Z1966⟩,⟨(R u121 Z2961 121),(R Z7353 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,Z7713,(R u65 Z31 65)⟩,⟨Z774,Z4416,Z774,Z774⟩,⟨Z1574,(R (R Z5331 u90 90) u107 107),Z1574,Z1574⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6675,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩⟩,⟨⟨Z288,Z3591,Z288,Z288⟩,⟨Z954,Z4643,Z954,Z954⟩,⟨(R Z1736 u42 42),(R Z5479 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2548 121),Z6849,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3782,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1115,Z5004,Z1115,Z1115⟩,⟨(R Z1865 u116 116),Z5639,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2755,(R Z7072 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z620,(R Z4139 u84 84),Z620,Z620⟩,⟨Z1341,(R (R Z5157 u84 84) u107 107),Z1341,Z1341⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5830,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7428,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3446,(R Z7762 u28 28),(R u65 Z63 65)⟩,⟨Z800,Z4464,Z800,Z800⟩,⟨(R u127 Z1594 127),(R Z5366 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u111 Z2334 111),(R Z6738 u28 28),(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u7 Z315 7),Z3620,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u52 Z986 52),Z4685,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨(R (R Z2612 u116 116) u122 122),Z6888,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z477 76),Z3840,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u7 Z1141 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1897,Z5682,Z1897,Z1897⟩,⟨(R Z2821 u120 120),Z7241,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z652,(R Z4191 u90 90),Z652,Z652⟩,⟨Z1379,(R Z5181 u84 84),Z1379,Z1379⟩,⟨Z2052,Z6031,Z2052,Z2052⟩,⟨(R u126 Z3201 126),Z7518,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3498,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),Z4506,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1643,(R Z5404 u90 90),Z1643,Z1643⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6782,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨(R u71 Z332 71),Z3670,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1054,(R (R Z4912 u84 84) u107 107),Z1054,Z1054⟩,⟨(R Z1817 u107 107),Z5560,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2663 u116 116),Z6924,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u76 Z573 76),Z3878,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1182,(R (R Z5086 u84 84) u90 90),Z1182,Z1182⟩,⟨Z1931,Z5726,Z1931,Z1931⟩,⟨(R u57 Z2933 57),(R Z7310 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z684,Z4248,Z684,Z684⟩,⟨Z1447,Z5235,Z1447,Z1447⟩,⟨(R u57 Z2099 57),Z6265,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7589 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,Z7661,(R u65 Z19 65)⟩,⟨(R u71 Z739 71),Z4363,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1541 126),Z5296,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2215 u47 47),Z6509,(R Z2215 u47 47),(R Z2215 u47 47)⟩⟩,⟨⟨Z247,Z3548,Z247,Z247⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4614 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u65 Z1695 65),Z5450,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2506 u110 110),Z6820,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u71 Z368 71),Z3738,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4964,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u52 Z1837 52),Z5606,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6986,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u76 Z593 76),Z4107,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u57 Z1248 57),(R Z5130 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1974 u110 110),(R Z5803 u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7378,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3413,(R Z7735 u28 28),Z35⟩,⟨Z782,Z4427,Z782,Z782⟩,⟨Z1580,(R Z5345 u90 90),Z1580,Z1580⟩,⟨(R u76 Z2287 76),Z6716,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨Z293,Z3596,Z293,Z293⟩,⟨(R Z966 u84 84),Z4652,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1744,Z5484,Z1744,Z1744⟩,⟨Z2560,Z6858,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z428 65),Z3806,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1121,(R Z5023 u107 107),Z1121,Z1121⟩,⟨(R Z1869 u116 116),(R Z5654 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2764,Z7100,Z2764,Z2764⟩⟩,⟨⟨Z628,(R Z4159 u84 84),Z628,Z628⟩,⟨Z1359,(R (R Z5163 u84 84) u107 107),Z1359,Z1359⟩,⟨(R u71 Z2019 71),Z5841,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z3079 52),(R Z7445 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,Z7799,(R u65 Z67 65)⟩,⟨Z804,Z4482,Z804,Z804⟩,⟨Z1600,(R (R Z5384 u90 90) u107 107),Z1600,Z1600⟩,⟨(R u62 Z2351 62),Z6750,(R u62 Z2351 62),(R u62 Z2351 62)⟩⟩,⟨⟨(R u71 Z319 71),Z3637,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1025,Z4695,Z1025,Z1025⟩,⟨Z1779,Z5524,Z1779,Z1779⟩,⟨(R u52 Z2623 52),Z6892,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z493,Z3859,Z493,Z493⟩,⟨(R u7 Z1148 7),(R Z5067 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1905,Z5688,Z1905,Z1905⟩,⟨(R Z2851 u63 63),(R Z7253 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z661,Z4206,Z661,Z661⟩,⟨Z1387,(R Z5196 u90 90),Z1387,Z1387⟩,⟨Z2067,Z6053,Z2067,Z2067⟩,⟨(R u127 (R u111 Z3243 111) 127),Z7535,(R u127 (R u111 Z3243 111) 127),(R u127 (R u111 Z3243 111) 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3505,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z859,Z4524,Z859,Z859⟩,⟨Z1652,Z5419,Z1652,Z1652⟩,⟨Z2469,Z6793,Z2469,Z2469⟩⟩,⟨⟨(R u7 Z336 7),Z3679,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1062,(R Z4916 u84 84),Z1062,Z1062⟩,⟨(R u52 Z1821 52),Z5570,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2668 52),Z6928,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u76 Z577 76),(R Z3903 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u56 Z1197 56),(R Z5096 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z1945 u54 54),Z5733,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z2939 57),Z7325,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z692,(R Z4284 u90 90),Z692,Z692⟩,⟨(R Z1472 u30 30),(R Z5249 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2126 121),Z6305,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z7593 u28 28),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,Z7617,(R u1 Z6 1)⟩,⟨(R Z703 u110 110),(R Z4305 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1485,Z5256,Z1485,Z1485⟩,⟨(R u106 Z2177 106),Z6359,(R u106 Z2177 106),(R u106 Z2177 106)⟩⟩,⟨⟨(R u76 Z185 76),Z3521,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z877,Z4536,Z877,Z877⟩,⟨Z1657,Z5432,Z1657,Z1657⟩,⟨(R (R Z2479 u47 47) u64 64),Z6800,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z3696,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1073,(R Z4940 u90 90),Z1073,Z1073⟩,⟨(R u52 Z1826 52),Z5587,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6941,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4050 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1222,(R Z5108 u84 84),Z1222,Z1222⟩,⟨Z1953,Z5741,Z1953,Z1953⟩,⟨(R u57 Z2945 57),Z7335,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3375,Z7674,(R u65 Z24 65)⟩,⟨(R u71 Z748 71),Z4375,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1554,(R Z5315 u90 90),Z1554,Z1554⟩,⟨Z2259,(R Z6551 u28 28),Z2259,Z2259⟩⟩,⟨⟨Z267,Z3568,Z267,Z267⟩,⟨Z926,Z4626,Z926,Z926⟩,⟨(R u65 Z1704 65),Z5459,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),Z6832,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3759,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1107,Z4991,Z1107,Z1107⟩,⟨Z1849,Z5626,Z1849,Z1849⟩,⟨(R Z2740 u54 54),Z7016,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u76 Z598 76),Z4116,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u121 Z1280 121),(R Z5136 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1984 7),Z5818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z7411,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3425,(R Z7742 u28 28),(R u1 Z40 1)⟩,⟨(R u76 Z790 76),Z4448,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1585,(R Z5355 u90 90),Z1585,Z1585⟩,⟨Z2313,Z6722,Z2313,Z2313⟩⟩,⟨⟨Z298,Z3613,Z298,Z298⟩,⟨Z973,Z4660,Z973,Z973⟩,⟨(R u106 Z1753 106),Z5492,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2593,Z6869,Z2593,Z2593⟩⟩,⟨⟨Z446,Z3827,Z446,Z446⟩,⟨Z1127,Z5036,Z1127,Z1127⟩,⟨Z1876,(R Z5672 u107 107),Z1876,Z1876⟩,⟨(R Z2771 u125 125),Z7174,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z637,(R Z4168 u84 84),Z637,Z637⟩,⟨Z1370,(R Z5170 u84 84),Z1370,Z1370⟩,⟨(R u56 Z2033 56),Z5858,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7469,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z88,Z88⟩,⟨(R u1 Z821 1),Z4490,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5393 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2368 62),Z6768,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 Z325 71),Z3647,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1041,Z4714,Z1041,Z1041⟩,⟨Z1791,Z5530,Z1791,Z1791⟩,⟨Z2656,Z6897,Z2656,Z2656⟩⟩,⟨⟨(R Z517 u12 12),Z3866,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u71 Z1165 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1920,Z5696,Z1920,Z1920⟩,⟨(R u127 Z2869 127),(R Z7297 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z675 u30 30),Z4227,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1392,(R Z5213 u107 107),Z1392,Z1392⟩,⟨Z2078,Z6081,Z2078,Z2078⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7571,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3335,Z7634,(R u1 Z12 1)⟩,⟨(R u7 Z710 7),Z4322,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1496 u125 125),(R Z5280 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6449,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3528,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z884,Z4547,Z884,Z884⟩,⟨(R u1 Z1666 1),Z5437,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2487 111),(R Z6808 u28 28),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u71 Z361 71),Z3725,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1077,(R Z4947 u90 90),Z1077,Z1077⟩,⟨(R u52 Z1830 52),Z5592,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R Z6961 u28 28),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u76 Z586 76),Z4064,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1232 u120 120),(R (R Z5118 u84 84) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1960,(R Z5791 u107 107),Z1960,Z1960⟩,⟨(R u121 Z2955 121),Z7342,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,(R Z7696 u28 28),(R u65 Z28 65)⟩,⟨Z761,Z4403,Z761,Z761⟩,⟨Z1559,(R Z5323 u90 90),Z1559,Z1559⟩,⟨(R u106 Z2280 106),Z6633,(R u106 Z2280 106),(R u106 Z2280 106)⟩⟩,⟨⟨Z271,Z3575,Z271,Z271⟩,⟨Z941,Z4635,Z941,Z941⟩,⟨(R Z1733 u42 42),(R Z5475 u107 107),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u121 Z2542 121),(R Z6841 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3763,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1112,Z4997,Z1112,Z1112⟩,⟨Z1857,Z5634,Z1857,Z1857⟩,⟨Z2748,Z7026,Z2748,Z2748⟩⟩,⟨⟨Z609,(R Z4131 u84 84),Z609,Z609⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5142 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u7 Z1996 7),Z5824,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7417,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3441,(R Z7750 u28 28),(R u1 Z44 1)⟩,⟨(R u76 Z797 76),Z4455,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1590,(R Z5361 u90 90),Z1590,Z1590⟩,⟨Z2320,Z6727,Z2320,Z2320⟩⟩,⟨⟨(R u7 Z306 7),Z3617,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u52 Z980 52),Z4668,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1757,Z5499,Z1757,Z1757⟩,⟨(R (R Z2608 u116 116) u122 122),Z6885,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z467 76),Z3833,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u7 Z1135 7),Z5045,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1893,(R Z5678 u107 107),Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z7220,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z647,(R Z4182 u84 84),Z647,Z647⟩,⟨Z1376,(R Z5176 u84 84),Z1376,Z1376⟩,⟨(R u56 Z2044 56),Z6001,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),Z4498,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1638,(R Z5399 u90 90),Z1638,Z1638⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6775,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨(R u71 Z329 71),Z3663,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1049,(R (R Z4905 u84 84) u90 90),Z1049,Z1049⟩,⟨Z1814,(R Z5553 u107 107),Z1814,Z1814⟩,⟨(R Z2660 u116 116),Z6920,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z525 76),Z3875,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u71 Z1172 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1924,(R Z5719 u107 107),Z1924,Z1924⟩,⟨(R u56 Z2888 56),Z7307,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z679,Z4239,Z679,Z679⟩,⟨(R u76 Z1430 76),Z5218,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2082 u120 120),Z6215,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7581,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,Z7638,(R u1 Z16 1)⟩,⟨(R u7 Z722 7),Z4340,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1530 126),Z5290,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2204,(R Z6493 u28 28),Z2204,Z2204⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3534,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4600 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u65 Z1689 65),(R Z5445 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2497,Z6814,Z2497,Z2497⟩⟩,⟨⟨(R u71 Z365 71),Z3733,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4959,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u52 Z1834 52),Z5600,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2682 52),(R Z6972 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u76 Z590 76),Z4092,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u57 Z1239 57),(R Z5125 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1969,(R Z5798 u107 107),Z1969,Z1969⟩,⟨(R u121 Z2962 121),(R Z7356 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,Z7714,(R u65 Z32 65)⟩,⟨Z778,Z4422,Z778,Z778⟩,⟨(R Z1577 u63 63),(R Z5336 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6713,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩⟩,⟨⟨Z289,Z3593,Z289,Z289⟩,⟨Z958,Z4644,Z958,Z958⟩,⟨(R u106 Z1740 106),Z5481,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2550 121),Z6850,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3801,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1116,Z5005,Z1116,Z1116⟩,⟨Z1866,Z5641,Z1866,Z1866⟩,⟨Z2757,Z7077,Z2757,Z2757⟩⟩,⟨⟨Z621,(R Z4142 u84 84),Z621,Z621⟩,⟨Z1352,(R (R Z5158 u84 84) u107 107),Z1352,Z1352⟩,⟨(R u71 Z2013 71),Z5833,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7437,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3447,Z7777,(R u65 Z64 65)⟩,⟨(R u76 Z801 76),Z4470,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u127 Z1595 127),(R Z5367 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u111 Z2336 111),Z6741,(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u7 Z316 7),Z3632,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u52 Z989 52),Z4686,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1767,Z5515,Z1767,Z1767⟩,⟨Z2613,Z6889,Z2613,Z2613⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z3841,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u7 Z1143 7),(R Z5062 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1900,Z5683,Z1900,Z1900⟩,⟨Z2825,Z7242,Z2825,Z2825⟩⟩,⟨⟨Z653,Z4196,Z653,Z653⟩,⟨Z1381,(R Z5183 u84 84),Z1381,Z1381⟩,⟨Z2057,Z6039,Z2057,Z2057⟩,⟨(R u126 Z3203 126),(R Z7524 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),Z4507,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1646,(R Z5406 u90 90),Z1646,Z1646⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6786,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩⟩,⟨⟨(R u71 Z333 71),Z3672,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1056,(R Z4913 u84 84),Z1056,Z1056⟩,⟨Z1818,Z5562,Z1818,Z1818⟩,⟨(R Z2664 u116 116),Z6925,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u76 Z574 76),Z3879,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u56 Z1191 56),(R Z5090 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1935,Z5728,Z1935,Z1935⟩,⟨(R u57 Z2935 57),Z7314,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z686,(R Z4256 u90 90),Z686,Z686⟩,⟨Z1461,Z5241,Z1461,Z1461⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6269,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3302 126),(R Z7590 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7668,(R u65 Z20 65)⟩,⟨(R u111 (R u71 Z740 71) 111),Z4364,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u126 Z1542 126),Z5298,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2242,Z6531,Z2242,Z2242⟩⟩,⟨⟨Z261,Z3550,Z261,Z261⟩,⟨(R Z915 u90 90),(R Z4615 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u65 Z1698 65),Z5452,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6822,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z369 71),Z3739,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1103,Z4967,Z1103,Z1103⟩,⟨(R u52 Z1838 52),(R Z5618 u107 107),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2719,(R Z6993 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u76 Z594 76),Z4108,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u121 Z1274 121),(R Z5131 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1975 u110 110),(R Z5805 u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7398,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3415,(R Z7736 u28 28),(R u1 Z36 1)⟩,⟨(R Z783 u12 12),Z4439,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1581,(R Z5346 u90 90),Z1581,Z1581⟩,⟨(R u76 Z2288 76),Z6717,(R u76 Z2288 76),(R u76 Z2288 76)⟩⟩,⟨⟨Z294,Z3606,Z294,Z294⟩,⟨(R Z967 u84 84),Z4655,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z1746 106),Z5486,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 Z2564 52),Z6859,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u65 Z430 65),Z3808,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1123,(R Z5027 u107 107),Z1123,Z1123⟩,⟨(R Z1870 u116 116),Z5655,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2766 u125 125),Z7101,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z629,(R Z4160 u84 84),Z629,Z629⟩,⟨(R Z1363 u28 28),(R Z5165 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5845,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7446 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7822,(R u65 Z68 65)⟩,⟨Z808,Z4483,Z808,Z808⟩,⟨Z1606,(R (R Z5385 u90 90) u107 107),Z1606,Z1606⟩,⟨(R u62 Z2356 62),Z6751,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u71 Z320 71),Z3641,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1028,Z4701,Z1028,Z1028⟩,⟨Z1787,Z5525,Z1787,Z1787⟩,⟨Z2625,Z6893,Z2625,Z2625⟩⟩,⟨⟨Z509,Z3860,Z509,Z509⟩,⟨(R u7 Z1149 7),(R Z5068 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1908,Z5689,Z1908,Z1908⟩,⟨(R u127 Z2862 127),Z7258,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z663,Z4208,Z663,Z663⟩,⟨Z1388,(R (R Z5199 u90 90) u107 107),Z1388,Z1388⟩,⟨Z2069,Z6057,Z2069,Z2069⟩,⟨(R u127 Z3244 127),Z7547,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z164,Z3506,Z164,Z164⟩,⟨Z864,Z4526,Z864,Z864⟩,⟨Z1653,Z5423,Z1653,Z1653⟩,⟨Z2472,Z6794,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z337 7),Z3689,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1064,(R Z4919 u84 84),Z1064,Z1064⟩,⟨Z1822,Z5573,Z1822,Z1822⟩,⟨(R u52 Z2669 52),Z6931,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u76 Z578 76),Z3907,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u56 Z1200 56),(R Z5097 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z1948 u54 54),Z5734,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2941 57),Z7326,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z695,(R Z4288 u90 90),Z695,Z695⟩,⟨Z1475,Z5250,Z1475,Z1475⟩,⟨(R u121 Z2128 121),(R Z6311 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z7596 u28 28),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42277 ok42277)
