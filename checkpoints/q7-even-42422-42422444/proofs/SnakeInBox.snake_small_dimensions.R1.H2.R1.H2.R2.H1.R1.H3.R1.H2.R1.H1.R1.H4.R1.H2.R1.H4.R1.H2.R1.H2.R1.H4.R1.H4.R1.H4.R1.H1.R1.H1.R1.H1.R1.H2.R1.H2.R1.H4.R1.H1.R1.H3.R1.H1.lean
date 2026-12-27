import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s32479 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83566373568519) (lf 90117) (lf 90117)) (node (lf 106113677893785) (lf 900805692213329948) (lf 106113677893785) (lf 106113677893785)) (node (lf 117111747289283) (lf 954863183674900534) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835915977) (lf 7674521151578461880332) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155211) (lf 1035922479140667403) (lf 1155211) (lf 1155211)) (node (lf 1333091880732491784) (lf 1116987273641295912) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436448837) (lf 8412634141893413404744) (lf 5436448837) (lf 5436448837)) (node (lf 140753864851644) (lf 7305766418486741418004) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 3422724115) (lf 125353386082400) (lf 3422724115) (lf 3422724115)) (node (lf 4362477613) (lf 864785690750517292) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 134705744805900) (lf 14698569923) (lf 14698569923)) (node (lf 3211553) (lf 7674737332057157451802) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 819738702179123224) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 6442926132) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070927) (lf 909815090625380360) (lf 14967070927) (lf 14967070927)) (node (lf 3457353) (lf 7305793449980110340134) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204359) (lf 1116976279532273688) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 85769020981276) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 1026930672914726970) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307430383788) (lf 1044925282898968588) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 6346382602072256233604) (lf 100064886734902) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458404) (lf 1026920777309929512) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 1117002666804592712) (lf 1695823) (lf 1695823)) (node (lf 3252619) (lf 7674566193072293806102) (lf 3252619) (lf 3252619))) (node (node (lf 29139004497941) (lf 6715317487938654404632) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 981879282807029804) (lf 3959873587) (lf 3959873587)) (node (lf 1630359) (lf 720652908340805640) (lf 1630359) (lf 1630359)) (node (lf 3457321) (lf 936849888300892192) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397525) (lf 864774698452910104) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 1035937872303685684) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 936839987327189000) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 127555698294832) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 94567328481320) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 7822338307344378200092) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 125351037239354) (lf 44535120453641) (lf 44535120453641)) (node (lf 974899) (lf 5903633724897170210836) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 9328918586) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 1116998268757737512) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 981901273442500692) (lf 14966972619) (lf 14966972619)) (node (lf 3326217) (lf 127555698081814) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 918817891967893528) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 7822338316140471222316) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 855765297221763080) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 7010510435711887654948) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 9150566928849641881624) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 1026940568519524404) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307766132933) (lf 891817184522125320) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375473) (lf 936857586492899398) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1237127) (lf 125353654517800) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1035913683048071196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 8043735284817523802176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 7453205263087864905748) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 981896878281670732) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 116555346772008) (lf 4228243495) (lf 4228243495)) (node (lf 114912724066449) (lf 1117012562409160794) (lf 114912724066449) (lf 114912724066449)) (node (lf 3277077) (lf 7305631313796454940698) (lf 3277077) (lf 3277077))) (node (node (lf 18143619751945) (lf 83566776451096) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565532897432) (lf 94565114314796) (lf 105565532897432) (lf 105565532897432)) (node (lf 745501) (lf 891795194289242120) (lf 745501) (lf 745501)) (node (lf 3375425) (lf 127555698196516) (lf 3375425) (lf 3375425))) (node (node (lf 14966841503) (lf 85768349745180) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1116992771199549494) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 6124985642184786214924) (lf 128108608643271) (lf 128108608643271)) (node (lf 3187075) (lf 1044949476047454278) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 819738704125280280) (lf 155659) (lf 155659)) (node (lf 864779649745649816) (lf 85768349843484) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 125907840344261) (lf 1035927976699232310) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542600) (lf 6493947545257412608012) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 109960491499572) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 109955995041832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 8412670170690432434248) (lf 114912724082829) (lf 114912724082829)) (node (lf 17181819102) (lf 7453376399873705295892) (lf 17181819102) (lf 17181819102))) (node (node (lf 5570224147) (lf 7114326023) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 981879282806980652) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933397) (lf 1103490771094913056) (lf 5704933397) (lf 5704933397)) (node (lf 3195173) (lf 828753601639006240) (lf 3195173) (lf 3195173))) (node (node (lf 711654513434574986) (lf 954846689523875864) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96111964126363120197550110) (lf 918839882200645684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338129) (lf 1071944679626637320) (lf 6510338129) (lf 6510338129)) (node (lf 3244363) (lf 1044943976341749798) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 819740903416971292) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 8043645193033766928412) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 981896874993221690) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7449960495) (lf 7010528436916257636364) (lf 7449960495) (lf 7449960495))) (node (node (lf 253969) (lf 100062001020935) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 116553870164008) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 8486457149184428113996) (lf 7449747535) (lf 7449747535)) (node (lf 3326211) (lf 7305658333195195957270) (lf 3326211) (lf 3326211))) (node (node (lf 83418980732527781374738436) (lf 8043483061248158040088) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328347856932) (lf 7822284272944942678060) (lf 169328347856932) (lf 169328347856932)) (node (lf 14966907031) (lf 101164465094664) (lf 14966907031) (lf 14966907031)) (node (lf 3244331) (lf 7305766425083811184672) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 8043681219631762702360) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 981896874993221684) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 882802288551657480) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424613) (lf 7674737344151785357360) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 100059182333963) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 918820093004709916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 1117018059967332410) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007267) (lf 6125012668180596998164) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 136348770959418) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 109957605818408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 1026937269984690260) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 7674728322658879438870) (lf 3260685) (lf 3260685))) (node (node (lf 10256524826167014998022) (lf 1026904284635398168) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101717107859607) (lf 8043735273822407524396) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 936830091722391560) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522869) (lf 7010528450110397169700) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 1116976278525444120) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 126450683084852) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9003074085041039229124) (lf 936857579513495560) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3482023) (lf 127556906319946) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666230281) (lf 136348502523944) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875364007) (lf 1116978477548781596) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 9150539929242110165056) (lf 120410416455883) (lf 120410416455883)) (node (lf 25233924214) (lf 7674584206371291693076) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436088337) (lf 1035940071326973963) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 119853881704488) (lf 11879702695) (lf 11879702695)) (node (lf 114912791199888) (lf 125351439925344) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227927) (lf 6493992588950267789338) (lf 3227927) (lf 3227927))) (node (node (lf 101715631349911) (lf 981868287690702872) (lf 101715631349911) (lf 101715631349911)) (node (lf 1116998273120780440) (lf 864791188308672564) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 696397) (lf 720660604922314760) (lf 696397) (lf 696397)) (node (lf 3522881) (lf 8191291207615796346916) (lf 3522881) (lf 3522881))) (node (node (lf 35736342732825) (lf 774704901707366428) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 864791190456238134) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 7010429357724455305228) (lf 128108608413863) (lf 128108608413863)) (lf 83571943604235)))) (node (node (node (node (lf 548883) (lf 900803497418096664) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 7527091322972686172188) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1026920777712959542) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 7674539165976971395084) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 6442876935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95669055742090) (lf 6442876968) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724033677) (lf 8412697192288196706376) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973728446) (lf 1044949472692011028) (lf 15973728446) (lf 15973728446))) (node (node (lf 14161191059) (lf 136348770959456) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 7084369473998944649260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916693) (lf 134703329247300) (lf 14295916693) (lf 14295916693)) (node (lf 3162407) (lf 7305676353091263610912) (lf 3162407) (lf 3162407))) (node (node (lf 981871590588432522) (lf 1035911484024504344) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575583) (lf 1026926274868150324) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457250336) (lf 936838887815544840) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277139) (lf 1044931881982099498) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597603) (lf 954848892238331932) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 864776897476165660) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106338197510) (lf 981901273039798330) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 882806691430170636) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 100064887128118) (lf 385055) (lf 385055)) (node (lf 103915460059301) (lf 136347495383080) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 8412697194487219961932) (lf 6375989319) (lf 6375989319)) (node (lf 3514795) (lf 828759098526138390) (lf 3514795) (lf 3514795))) (node (node (lf 117108525703317) (lf 702645111867277336) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 864785693569187884) (lf 1499191) (lf 1499191)) (node (lf 1745049) (lf 909804095508938760) (lf 1745049) (lf 1745049)) (node (lf 3391789) (lf 7674737335355692335136) (lf 3391789) (lf 3391789))) (node (node (lf 846764701413228692) (lf 900803495471939608) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197744817) (lf 1117004865827602484) (lf 141300197744817) (lf 141300197744817)) (node (lf 195719848542244) (lf 104465953177608) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457383) (lf 1071984266475061296) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 112159246352424) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8412670146501176623132) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 900825485033406528) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859763) (lf 7305604288900155785236) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 954873081225707592) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 954875276826345512) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 8486529211176512684116) (lf 53331750412361) (lf 53331750412361)) (node (lf 3211535) (lf 1044943975268007958) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 6715389545532692463640) (lf 100615985488019) (lf 100615985488019)) (node (lf 855785096552530086) (lf 954857686116761644) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122060489244874) (lf 693636807732150280) (lf 122060489244874) (lf 122060489244874)) (node (lf 3359035) (lf 828759099465662500) (lf 3359035) (lf 3359035))) (node (node (lf 10805829783) (lf 85765396955164) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 136347495776308) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041038983332) (lf 999913472794427400) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3252619) (lf 127558248497246) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79790579942186610048679940) (lf 900814492802809900) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981531652230) (lf 864785690750451752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981897982156300426) (lf 1026926274868412480) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712016057) (lf 1044926382947483668) (lf 16712016057) (lf 16712016057))) (node (node (lf 14026940557) (lf 116557561462868) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 7114326056) (lf 12819226795) (lf 12819226795)) (node (lf 12470404363979179180050) (lf 1117018059967381604) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3424537) (lf 1044928582373425178) (lf 3424537) (lf 3424537))) (node (node (lf 12416393365) (lf 83569997676568) (lf 12416393365) (lf 12416393365)) (node (lf 1414164371814629402) (lf 981884780365135924) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 936833390257324040) (lf 1826911) (lf 1826911)) (node (lf 3227973) (lf 7305703377987562766374) (lf 3227973) (lf 3227973))) (node (node (lf 87045020344130017658339344) (lf 7822194192156302082076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 900819987475267638) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 7674512144379207122956) (lf 131407143297191) (lf 131407143297191)) (lf 109960223064075)))) (node (node (node (node (lf 1138821) (lf 954846693215076376) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 819740901202378780) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 918844280247222330) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630361895557480490) (lf 7453205258689818394636) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293049477) (lf 125353654517812) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 864791188308672552) (lf 26941055131685) (lf 26941055131685)) (node (lf 936861435992506508) (lf 109958277103688) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3162371) (lf 7305604289999667413014) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 1117019159478976523) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 819749697295401004) (lf 3691421747) (lf 3691421747)) (node (lf 1728711) (lf 134705745281094) (lf 1728711) (lf 1728711)) (node (lf 3309863) (lf 1044931881311010848) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 7527136356769936703512) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 954873077803057204) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806339) (lf 855775192826560520) (lf 6778806339) (lf 6778806339)) (node (lf 3277151) (lf 7674737340853250474026) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 1026906486276390940) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338053) (lf 8043681221830785957916) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486430125394151096454) (lf 116555346772026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 24696963120) (lf 7674728317161321299980) (lf 24696963120) (lf 24696963120))) (node (node (lf 1187979) (lf 112159514787898) (lf 1187979) (lf 1187979)) (node (lf 103915728511141) (lf 981890277923356712) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 1035940071327137868) (lf 14027448519) (lf 14027448519)) (node (lf 3211529) (lf 882806692101259286) (lf 3211529) (lf 3211529))) (node (node (lf 954848893111279762) (lf 819738698689347608) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11437512784544503578662) (lf 8043681230626878980140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711852233) (lf 720657306387382280) (lf 16711852233) (lf 16711852233)) (node (lf 3178801) (lf 1071984265401319456) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 9150503878454858579992) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 1035944469373550644) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474425541) (lf 114361557975048) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457387) (lf 891820490707484740) (lf 3457387) (lf 3457387)))) (node (node (node (lf 73735) (lf 119856096297000) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 981870487116922908) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 8043699256020504772672) (lf 15638077641) (lf 15638077641)) (node (lf 2007269) (lf 6493974571253223391252) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 1026930675263766600) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 981901273039798312) (lf 7449485359) (lf 7449485359)) (node (lf 6510223437) (lf 1117009263874359380) (lf 6510223437) (lf 6510223437)) (node (lf 3326223) (lf 6125039693076896153626) (lf 3326223) (lf 3326223))) (node (node (lf 1253401) (lf 774702705234247704) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 981879283881033772) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999919527894007962) (lf 765694402843820040) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162431) (lf 1044931881579446308) (lf 3162431) (lf 3162431))) (node (node (lf 12819095707) (lf 900805692213231644) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 981884780365168694) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 5534689831825006821388) (lf 65427854647335) (lf 65427854647335)) (node (lf 3449251) (lf 1044949475510583358) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106507) (lf 94567060471852) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 981879282806915112) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 1116998268758081600) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105533) (lf 1044931880505704468) (lf 2105533) (lf 2105533))) (node (node (lf 936845490254913676) (lf 1026940571136852058) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16040583343) (lf 1117019159478976552) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 134704133701640) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 999900282681540634) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 7379517368183718068248) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 109955995090996) (lf 12684992669) (lf 12684992669)) (node (lf 1576312102422429726) (lf 101165807435784) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227975) (lf 891813892429758502) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972785569808) (lf 9150359765465805717532) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 97926681079912863791333380) (lf 918834386655871030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071984270166769830) (lf 5682272791614206427148) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 702645113813434392))))) (node (node (node (node (node (lf 155653) (lf 83566373568523) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 918820090991247388) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 981884780768084022) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 6051225687487578062860) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 100059182432296) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9150503904843137646664) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936127) (lf 1044939577087213588) (lf 17248936127) (lf 17248936127))) (node (node (lf 5570207763) (lf 125353654517856) (lf 5570207763) (lf 5570207763)) (node (lf 4362477609) (lf 900814488306352172) (lf 4362477609) (lf 4362477609)) (node (lf 14698569875) (lf 1103489670912180246) (lf 14698569875) (lf 14698569875)) (node (lf 3244321) (lf 7305649331493499338784) (lf 3244321) (lf 3244321))) (node (node (lf 120407194837147) (lf 864774695634288664) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244511) (lf 7114014772) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070879) (lf 936836688792256520) (lf 14967070879) (lf 14967070879)) (node (lf 3490121) (lf 7674728331454972461094) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335431) (lf 85771235426332) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 1116978477548388380) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 109958276907066) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 6272640659568023879692) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 900819990092513334) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 100062672109608) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 8043735291414593568844) (lf 5436465227) (lf 5436465227)) (node (lf 3260675) (lf 6272631657866327261206) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 702645108646051864) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 94564442914860) (lf 12282388643) (lf 12282388643)) (node (lf 14967005383) (lf 738667307118723080) (lf 14967005383) (lf 14967005383)) (node (lf 3522857) (lf 999900283084193824) (lf 3522857) (lf 3522857))) (node (node (lf 88521223397517) (lf 9150449835259330035736) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421881) (lf 109958276907060) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 127554489204744) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 7305766433879904206896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 9060122664) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 8043699236229295472668) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 126450683084858) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 828744804740546580) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 125353654517818) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 918844280247222312) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 8412697198885266473044) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 7305766419586253045782) (lf 3178765) (lf 3178765))) (node (node (lf 30238247673875) (lf 954846689523728408) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957911) (lf 8043699245025388494892) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107586635) (lf 882786895388639240) (lf 6107586635) (lf 6107586635)) (node (lf 3391797) (lf 7305658340891777351716) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 1026904284635856920) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 119853881704500) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307766132901) (lf 936853181466918920) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408241) (lf 999907981276201030) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1368199) (lf 126450682626059) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 85769021292572) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291179273090748661770) (lf 954868680561950784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2039929) (lf 7674566191972782178324) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 112159246516300) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 1117009263874179112) (lf 7449468967) (lf 7449468967)) (node (lf 114912791199944) (lf 9150612001129799385178) (lf 114912791199944) (lf 114912791199944)) (node (lf 3293461) (lf 7674566195271317061658) (lf 3293461) (lf 3293461))) (node (node (lf 1261025489527668744) (lf 864774695634239512) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136352328261814) (lf 1116987273641721900) (lf 136352328261814) (lf 136352328261814)) (node (lf 794709) (lf 909809593067159560) (lf 794709) (lf 794709)) (node (lf 3408193) (lf 7305766427282834440228) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 85769020833820) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 7527136373262611120182) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 6272559594774731063308) (lf 128108608643239) (lf 128108608643239)) (node (lf 3219847) (lf 1044949476315889738) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 819738698689216523) (lf 286731) (lf 286731)) (node (lf 864779649745649808) (lf 1026906483658752028) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377215173) (lf 100062672453686) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129425608) (lf 828747003226963980) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42334217805837) (lf 112159514787892) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 112155286732840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 8486457146985404858440) (lf 130305886871749) (lf 130305886871749)) (node (lf 17181819070) (lf 7674737328758622568468) (lf 17181819070) (lf 17181819070))) (node (node (lf 10134659219) (lf 9060565088) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 94564442865708) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704818709) (lf 134705745002532) (lf 5704818709) (lf 5704818709)) (node (lf 3227941) (lf 7305658338692754096160) (lf 3227941) (lf 3227941))) (node (node (lf 8043492070650799079562) (lf 981868287690752024) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 954868679756480564) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338081) (lf 792723697592205320) (lf 6510338081) (lf 6510338081)) (node (lf 3342667) (lf 1044949473899970598) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 85771235573788) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 864776896805077020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 112156629106746) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 1044928581433901068) (lf 7449927759) (lf 7449927759))) (node (node (lf 647185) (lf 100064618610742) (lf 647185) (lf 647185)) (node (lf 103915728511147) (lf 6442926120) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 954875278302806092) (lf 5302214727) (lf 5302214727)) (node (lf 3350935) (lf 7674593214670058078230) (lf 3350935) (lf 3350935))) (node (node (lf 86321931657363) (lf 702645111196188696) (lf 86321931657363) (lf 86321931657363)) (node (lf 169328347856916) (lf 8043645201829859950636) (lf 169328347856916) (lf 169328347856916)) (node (lf 122059885166742) (lf 855760899175186440) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260715) (lf 7305793446681575456800) (lf 3260715) (lf 3260715))) (node (node (lf 88521223348365) (lf 900803494800850968) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 112156629106740) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 891809487940616200) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 1044943977012838448) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 9328607272) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 9150503880653881835548) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512069) (lf 136347495776314) (lf 13490512069) (lf 13490512069)) (node (lf 2007251) (lf 6272586620770541846548) (lf 2007251) (lf 2007251))) (node (node (lf 1433735) (lf 900825487650652224) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 1026930672914726952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 1035944469373648980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3293453) (lf 7453376400973216923670) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856673923078) (lf 83569997578264) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015642841239) (lf 954857685445673004) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 999880487445102600) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359031) (lf 7453250307880231714852) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 9150611964845915668504) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 7114326068) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 127556636950536) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539313) (lf 999913478834339920) (lf 3539313) (lf 3539313)))) (node (node (node (lf 40133852274697) (lf 136348770959400) (lf 40133852274697) (lf 40133852274697)) (node (lf 819750800901554310) (lf 94561490010152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 981890278326222912) (lf 120410282221763) (lf 120410282221763)) (node (lf 3080313) (lf 1044925283435839508) (lf 3080313) (lf 3080313))) (node (node (lf 5436219409) (lf 981901276059746388) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1117012562409111592) (lf 12819243183) (lf 12819243183)) (node (lf 114912791167120) (lf 1117018059967332448) (lf 114912791167120) (lf 114912791167120)) (node (lf 3277079) (lf 7305658335394219212826) (lf 3277079) (lf 3277079))) (node (node (lf 10805780631) (lf 83569326587928) (lf 10805780631) (lf 10805780631)) (node (lf 136352328261784) (lf 900819985864507444) (lf 136352328261784) (lf 136352328261784)) (node (lf 696349) (lf 747682203089190920) (lf 696349) (lf 696349)) (node (lf 3547567) (lf 1044949473765752868) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777241) (lf 7084324429206577840156) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 8412580088802280210486) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599)) (lf 85770966892555)))) (node (node (node (node (lf 548899) (lf 900803497686532120) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 954868679756480570) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 6272613637970259607564) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293082253) (lf 9060483124) (lf 95118293082253) (lf 95118293082253)) (node (lf 94569476931722) (lf 125351036878888) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323533) (lf 981894677043822664) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105593) (lf 5903651740395191353366) (lf 2105593) (lf 2105593))) (node (node (lf 10403111059) (lf 1035953265466703883) (lf 10403111059) (lf 10403111059)) (node (lf 105564995960976) (lf 7527091331768779194412) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295802005) (lf 134704134553680) (lf 14295802005) (lf 14295802005)) (node (lf 3211559) (lf 828759099197227040) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 83569997725720) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 1035933474257109044) (lf 12819292335) (lf 12819292335)) (node (lf 1859683) (lf 127554354970632) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 909828291207708714) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 981870490002604060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741763391493) (lf 9150449837458353291292) (lf 24741763391493) (lf 24741763391493)) (node (lf 15503794375) (lf 116554675683386) (lf 15503794375) (lf 15503794375)) (node (lf 131407076245678) (lf 909828289194442764) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 1116992772475125814) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 900825483422728232) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 981896876067078220) (lf 7449731143) (lf 7449731143)) (node (lf 3547567) (lf 7305703369191469744150) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235077) (lf 9150287705672744402968) (lf 117108257235077) (lf 117108257235077)) (node (lf 30239992635415) (lf 9150449846254446313516) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040009) (lf 936825693675814920) (lf 2040009) (lf 2040009)) (node (lf 3440941) (lf 1044943975939096608) (lf 3440941) (lf 3440941))) (node (node (lf 846764701413228684) (lf 9150485864056349065240) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197744801) (lf 981901273039798324) (lf 141300197744801) (lf 141300197744801)) (node (lf 1603336999258325028) (lf 107764488110088) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359083) (lf 891817192172601406) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 112159514787880) (lf 13221666949) (lf 13221666949)) (node (lf 56628003282983) (lf 8486457122796149047324) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012103) (lf 8412616123096857378880) (lf 15638012103) (lf 15638012103)) (node (lf 1728691) (lf 7674539170375017906196) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 981894678989979720) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 981896874993221672) (lf 3288719403) (lf 3288719403)) (node (lf 5436465225) (lf 1026937270387376212) (lf 5436465225) (lf 5436465225)) (node (lf 3244303) (lf 7674755344256643710998) (lf 3244303) (lf 3244303))) (node (node (lf 12282159251) (lf 774702702684110872) (lf 12282159251) (lf 12282159251)) (node (lf 855785096552530070) (lf 9150539918246993887276) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122060489244826) (lf 720658405899026440) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391803) (lf 7010555471708161441828) (lf 3391803) (lf 3391803))) (node (node (lf 12819112095) (lf 819740897712603164) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 864791188308705334) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 127557308121096) (lf 1892455) (lf 1892455)) (node (lf 3375481) (lf 7305793463174249873470) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760533807327459983364) (lf 918828891043889196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 900814488306286632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981896882577490058) (lf 105560230592576) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1153058410180968632) (lf 828759098391920660) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11879587985) (lf 1035944469373550603) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 136347495694376) (lf 16040452267) (lf 16040452267)) (node (lf 1745107) (lf 134700106678280) (lf 1745107) (lf 1745107)) (node (lf 3490073) (lf 7305703371390492999706) (lf 3490073) (lf 3490073))) (node (node (lf 12416458905) (lf 1116976278525083672) (lf 12416458905) (lf 12416458905)) (node (lf 1414162721943142426) (lf 100062001020980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393756454942) (lf 738678302235164680) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342661) (lf 7674638259462424887334) (lf 3342661) (lf 3342661))) (node (node (lf 87046200935750735069642768) (lf 8043555121041219354652) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 7822338321638029361206) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071984270166999238) (lf 8191020978444014092300) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 112159246352395)))) (node (node (node (node (lf 1204357) (lf 83571944194072) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 954848888547131420) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 954873077803057210) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676941) (lf 7674566187574735667212) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 126450682724363) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 918834384642424872) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697804) (lf 1117002666804510792) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3187075) (lf 7674539171474529533974) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 136348770959466) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 900814488306401324) (lf 3959857203) (lf 3959857203)) (node (lf 1728663) (lf 134705745363024) (lf 1728663) (lf 1728663)) (node (lf 3326247) (lf 855785095008075808) (lf 3326247) (lf 3326247))) (node (node (lf 18143888187405) (lf 7822284261949826400280) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 981894675969933364) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806307) (lf 882796790993436680) (lf 6778806307) (lf 6778806307)) (node (lf 3318163) (lf 882806693846089776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 1035913683047514123) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 900805693824106524) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1117009263874179130) (lf 1646665) (lf 1646665)) (node (lf 202317522141232) (lf 7674737324360576057356) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1187975) (lf 116557561364538) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 105559559241768) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 112157300359244) (lf 14966989007) (lf 14966989007)) (node (lf 3227913) (lf 891813891356016662) (lf 3227913) (lf 3227913))) (node (node (lf 954846693886673028) (lf 83566776352792) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578646) (lf 900814489917128748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295834777) (lf 747678904554258440) (lf 14295834777) (lf 14295834777)) (node (lf 3211569) (lf 6272640672762163413028) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 954846690329395224) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 116555346772020) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425509) (lf 122058139484168) (lf 128108474425509) (lf 128108474425509)) (node (lf 3539307) (lf 909834889216999492) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 9060483112) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 8412697168098940895260) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476249747652) (lf 918839883542921280) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2007253) (lf 828750302298767380) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 1026930675532202056) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 116554675683368) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 1026940568519573594) (lf 6510223433) (lf 6510223433)) (node (lf 3178773) (lf 6272613645666841002010) (lf 3178773) (lf 3178773))) (node (node (lf 18143619768341) (lf 8412490000317058220056) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 9150566939844758159404) (lf 106115288719513) (lf 106115288719513)) (node (lf 794715) (lf 792716001010696200) (lf 794715) (lf 794715)) (node (lf 3244351) (lf 882806693040783396) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 918820090991149084) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 100062001053750) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 5682263784414951669772) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473785) (lf 7674737355146901635140) (lf 3473785) (lf 3473785)))) (node (node (node (lf 221195) (lf 94567328907308) (lf 221195) (lf 221195)) (node (lf 26940786647049) (lf 94564442800168) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436448843) (lf 7822338331533634011208) (lf 5436448843) (lf 5436448843)) (node (lf 2007277) (lf 891813891221798932) (lf 2007277) (lf 2007277))) (node (node (lf 1204243) (lf 1035947767908483083) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 136347495776296) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 16443572232) (lf 1794259) (lf 1794259)) (node (lf 3277083) (lf 127555698114586) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 819738701508034584) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565801250972) (lf 112155286782004) (lf 105565801250972) (lf 105565801250972)) (node (lf 14967070927) (lf 855771894291628040) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 936849888703545382) (lf 3260743) (lf 3260743))) (node (node (lf 88521357631641) (lf 819740897712701468) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926681115941660810297348) (lf 8043735279319965663286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071983720075411622) (lf 5903633720499123699724) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 702645106632753163))))) (node (node (node (node (node (lf 286725) (lf 83572212269080) (lf 286725) (lf 286725)) (node (lf 7084274890716363292816) (lf 954848888547082268) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125908377182403) (lf 8412697182392592056374) (lf 125908377182403) (lf 125908377182403)) (node (lf 1117020816129425608) (lf 6125012663782550487052) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1400971) (lf 9328607284) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 3892740136) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 8043735289215570313288) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248805055) (lf 7305793440084505690132) (lf 17248805055) (lf 17248805055))) (node (node (lf 1812127763) (lf 126452897726560) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 918828887084269612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 1103490770423824406) (lf 1744981) (lf 1744981)) (node (lf 3277089) (lf 7674584212968361459744) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 900803493190123544) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211759) (lf 136347495383092) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827023) (lf 999887084514967560) (lf 1827023) (lf 1827023)) (node (lf 3162443) (lf 7453376409769309945894) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 774704907143184412) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 7379562406379015110684) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 1117002666804314170) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449960551) (lf 7305658327697637818380) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046280383705464964) (lf 954863185889493046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 1116992771199516712) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 954875277631717452) (lf 5436465223) (lf 5436465223)) (node (lf 3293443) (lf 7305649325995941199894) (lf 3293443) (lf 3293443))) (node (node (lf 46732801155093) (lf 7084252369413516525592) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 1026915279751823404) (lf 12282388627) (lf 12282388627)) (node (lf 14967005335) (lf 747674506507681800) (lf 14967005335) (lf 14967005335)) (node (lf 3162411) (lf 127555698163744) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 7527172385566955733016) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421873) (lf 1117002666804314164) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 891806189405683720) (lf 15504007363) (lf 15504007363)) (node (lf 3375461) (lf 7305793455477668479024) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 9328558120) (lf 2483200005) (lf 2483200005)) (node (lf 94569074278532) (lf 918820092333621276) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477224663142154248) (lf 7114326074) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 679987) (lf 7305586274501646270484) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 126450682773515) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 954873077803057192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 981901274113589332) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 7674701301061115166742) (lf 3195149) (lf 3195149))) (node (node (lf 30238650343447) (lf 981868287690604568) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 918828888426643500) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586587) (lf 891794094777597960) (lf 6107586587) (lf 6107586587)) (node (lf 3424565) (lf 7674593222366639472676) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 1035911484024815640) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 1117012562409111604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108474179749) (lf 936856480001851400) (lf 128108474179749) (lf 128108474179749)) (node (lf 3441009) (lf 127556637884486) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1630343) (lf 126453166161960) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 1116978477548699676) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291233317385855918090) (lf 8412670166292385923136) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 25233924214) (lf 1044923084412551188) (lf 25233924214) (lf 25233924214))) (node (node (lf 5435957257) (lf 112159514951756) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 119853210615848) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 1117012562409242714) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162391) (lf 6125057707475405668378) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462613) (lf 900803493190074392) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120780440) (lf 9150611975841031946284) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 794701) (lf 936831191234035720) (lf 794701) (lf 794701)) (node (lf 3440961) (lf 7674728330355460833316) (lf 3440961) (lf 3440961))) (node (node (lf 35736342749209) (lf 774704901304713244) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235342531) (lf 7822284278442500816950) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 6493920523659648335884) (lf 131407277777095) (lf 131407277777095)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 83566776221703) (lf 548875) (lf 548875)) (node (lf 864779649745617040) (lf 1116978477548339228) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111478853765) (lf 1116992771199860790) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355080093896) (lf 7010456379322219577356) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 116557561364532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 116553870114856) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 954873079279550536) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181687998) (lf 1044943975133790228) (lf 17181687998) (lf 17181687998))) (node (node (lf 10403094675) (lf 9329000544) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961004) (lf 1035922479140732972) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531270608053633044) (lf 1103490771497566246) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260709) (lf 7674593220167616217120) (lf 3260709) (lf 3260709))) (node (node (lf 981871590655615114) (lf 83569326637080) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953575607) (lf 981890277923356724) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 101166075904008) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178833) (lf 1071984265803972646) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 864776894657298443) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8412580074508629049372) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 1026932871938015290) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13503516619794991923246) (lf 828759097855049740) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253963) (lf 100062001020939) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 125351036928040) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 9150539935839179931724) (lf 6375989323) (lf 6375989323)) (node (lf 3449251) (lf 1044926383081701398) (lf 3449251) (lf 3449251))) (node (node (lf 117108257235091) (lf 8412417942723020161048) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387137825643986964) (lf 864785692898099244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1745097) (lf 882782497342062600) (lf 1745097) (lf 1745097)) (node (lf 3309867) (lf 7674728328156437577760) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638221) (lf 8412616101106624823320) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197744825) (lf 1026932871938015284) (lf 141300197744825) (lf 141300197744825)) (node (lf 55531981545509) (lf 936845484885409800) (lf 55531981545509) (lf 55531981545509)) (node (lf 3539301) (lf 8781541988576371720240) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074117765) (lf 105562176487464) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 8043735265026314502172) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007219) (lf 828747003763834900) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 981890281211904064) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 109958276907048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 116555346870356) (lf 1712209) (lf 1712209)) (node (lf 3326221) (lf 7674737329858134196246) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856606773254) (lf 1116976278524985368) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 8412670155297269645356) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 127553281097736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408183) (lf 7674611236765148987428) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 1116976278525526040) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 136347495694388) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 936859778536783880) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359091) (lf 127557308973136) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40134926016521) (lf 94567328546860) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 819749693805658152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 981890278997311552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249018089) (lf 7305658332095684329492) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805715085) (lf 981901276328181844) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 125351037239336) (lf 16040468655) (lf 16040468655)) (node (lf 114912656949392) (lf 126450951569504) (lf 114912656949392) (lf 114912656949392)) (node (lf 3293463) (lf 6494019610548032061466) (lf 3293463) (lf 3293463))) (node (node (lf 12416393367) (lf 1026904284635496472) (lf 12416393367) (lf 12416393367)) (node (lf 34638576050203) (lf 918834384642424884) (lf 34638576050203) (lf 34638576050203)) (node (lf 630813) (lf 101165404733448) (lf 630813) (lf 630813)) (node (lf 3178821) (lf 1071984265669754916) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293661) (lf 7379472334386467536924) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336097181763) (lf 864791191127326774) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567)) (lf 9060024331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817895927611416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8043600157037493141532) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 981890277923356730) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 7010483400919983849484) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479126669) (lf 9328918580) (lf 112710479126669) (lf 112710479126669)) (node (lf 95668988559498) (lf 136347495333928) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886822541) (lf 9150566955237920948296) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105537) (lf 6051225692985136201750) (lf 2105537) (lf 2105537))) (node (node (lf 12013723795) (lf 1117018061242564708) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 7822239236948668891180) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098995421161226388) (lf 16443572408) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227943) (lf 7305703374689027883040) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 1116976278525132824) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 105560230330420) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 792724797103849480) (lf 6913040483) (lf 6913040483)) (node (lf 3342685) (lf 936849888971980842) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1089541) (lf 85770967449628) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 7527172387765978988572) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503777987) (lf 1026937269984591930) (lf 15503777987) (lf 15503777987)) (node (lf 7449747505) (lf 936849886958714892) (lf 7449747505) (lf 7449747505))) (node (node (lf 647215) (lf 109960223064122) (lf 647215) (lf 647215)) (node (lf 130303739125925) (lf 918839882200645672) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 9150566957436944203852) (lf 7449862223) (lf 7449862223)) (node (lf 3383707) (lf 7674638250666331865110) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 774702701744554008) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 7527172396562072010796) (lf 34638307581975) (lf 34638307581975)) (node (lf 1646745) (lf 127552744161288) (lf 1646745) (lf 1646745)) (node (lf 3457325) (lf 7674755349754201849888) (lf 3457325) (lf 3457325))) (node (node (lf 846763051944411276) (lf 918817893310365720) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171377) (lf 116554675683380) (lf 106115557171377) (lf 106115557171377)) (node (lf 195719848296484) (lf 108863999754248) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391851) (lf 936853188446388286) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 116557292929064) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 954848890023739420) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035269) (lf 900825485704495168) (lf 128107132035269) (lf 128107132035269)) (node (lf 134155586912434) (lf 6125039689778361270292) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 7600842271574581133446) (lf 109960223260744) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 112156629106728) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 9150611997831264501844) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260687) (lf 8191291199919214952470) (lf 3260687) (lf 3260687))) (node (node (lf 12282224791) (lf 7084324427007554584600) (lf 12282224791) (lf 12282224791)) (node (lf 828762948696850582) (lf 981879283209945132) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122060489179290) (lf 738672804676943880) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440955) (lf 7305703376888051138596) (lf 3440955) (lf 3440955))) (node (node (lf 14966595743) (lf 85765799608348) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 918834384642457654) (lf 5570617411) (lf 5570617411)) (node (lf 56631493189671) (lf 1071971067906097160) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408249) (lf 7674737351848366751806) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79791760605864921497911300) (lf 954857688331354156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 918828887084204072) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 1116998268757999680) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105589) (lf 7305703368091958116372) (lf 2105589) (lf 2105589))) (node (node (lf 14027071633) (lf 1117009265149542484) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 125351439925288) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 134700240912392) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 891813891624452122) (lf 3162395) (lf 3162395))) (node (node (lf 828750302635278484) (lf 819738698957897752) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559213) (lf 1026920777309929524) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 747685501624123400) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162439) (lf 1044931881713664038) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919820304) (lf 774704904257503260) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 8043699250522946633782) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166999206) (lf 1044916486805815308) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 9060483083)))) (node (node (node (node (lf 1335429) (lf 83572212629528) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 981870486714007580) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 981894675969933370) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676909) (lf 7010501415318493364236) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 9329000500) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 954863182198259752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 9150611991234194735176) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3195139) (lf 828750302432985110) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 702645107438092312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 918828887084318764) (lf 3557187619) (lf 3557187619)) (node (lf 1827015) (lf 666609712007053320) (lf 1827015) (lf 1827015)) (node (lf 3408169) (lf 882806692772347936) (lf 3408169) (lf 3408169))) (node (node (lf 2214830101) (lf 864774697781821464) (lf 2214830101) (lf 2214830101)) (node (lf 175926223028256) (lf 109957605818420) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 891803990382395400) (lf 7181492323) (lf 7181492323)) (node (lf 3342687) (lf 891813893100847152) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630585349) (lf 85771235967004) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 8412616103305648078876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453701) (lf 119853210615866) (lf 44535120453701) (lf 44535120453701)) (node (lf 24696717360) (lf 1044949472155140108) (lf 24696717360) (lf 24696717360))) (node (node (lf 1302673) (lf 119856096297018) (lf 1302673) (lf 1302673)) (node (lf 130304007577765) (lf 1026926274868150312) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 1117004865827766348) (lf 16040730831) (lf 16040730831)) (node (lf 3260681) (lf 936849887629803542) (lf 3260681) (lf 3260681))) (node (node (lf 954848892909928580) (lf 864774695634141208) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512780695877238806) (lf 8412616112101741101100) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711852185) (lf 792714901499052040) (lf 16711852185) (lf 16711852185)) (node (lf 3244337) (lf 6494001601647080685604) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 8412670144302153367576) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 1117009263874179124) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497681093) (lf 15570763784) (lf 130307497681093) (lf 130307497681093)) (node (lf 3285391) (lf 936856486981271620) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 9328918568) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 9150566931048665137180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 918839884214009920) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7010483405318030360596) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 1035937874518523976) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 1026937269984591912) (lf 4228243499) (lf 4228243499)) (node (lf 5436416017) (lf 1035947767908532314) (lf 5436416017) (lf 5436416017)) (node (lf 3195157) (lf 828750302701420570) (lf 3195157) (lf 3195157))) (node (node (lf 13745439023113) (lf 9150359763266782461976) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 1026915279752134700) (lf 136902151184567) (lf 136902151184567)) (node (lf 745557) (lf 101165136265224) (lf 745557) (lf 745557)) (node (lf 3309887) (lf 891813892295540772) (lf 3309887) (lf 3309887))) (node (node (lf 12819095703) (lf 954848888546983964) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 1026920777309962294) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 5903624713299868942348) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506553) (lf 1044943978355015748) (lf 3506553) (lf 3506553)))) (node (node (node (lf 352267) (lf 1026915279751708679) (lf 352267) (lf 352267)) (node (lf 1333091880732508196) (lf 1026915279751708712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921869) (lf 8043699260418551283784) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007229) (lf 936849887495585812) (lf 2007229) (lf 2007229))) (node (node (lf 1543675923) (lf 119856096428122) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 819749693805723692) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 1103463281961631756) (lf 1728707) (lf 1728707)) (node (lf 3293467) (lf 7305793443383040573466) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 8412535036313332006936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 116553870164020) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 882793492458504200) (lf 1827035) (lf 1827035)) (node (lf 3293511) (lf 127555698212902) (lf 3293511) (lf 3293511))) (node (node (lf 106113677910173) (lf 85765799706652) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853827) (lf 954863183003811894) (lf 117111478853827) (lf 117111478853827)) (node (lf 136904835916005) (lf 6272568601973985820684) (lf 136904835916005) (lf 136904835916005)) (lf 702645114081869848))))) (node (node (node (node (node (lf 548869) (lf 819738698689216519) (lf 548869) (lf 548869)) (node (lf 725166411895472272) (lf 981870486713958428) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 117111747322053) (lf 1026920777310273590) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355080093924) (lf 6272586616372495335436) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1663115) (lf 109960223064116) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 105557411659816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 954873078608461896) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040845503) (lf 7674728321559367811092) (lf 16040845503) (lf 16040845503))) (node (node (lf 3422740499) (lf 126450683084811) (lf 3422740499) (lf 3422740499)) (node (lf 106114751783085) (lf 954857684640104492) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933445) (lf 1103490770692259866) (lf 5704933445) (lf 5704933445)) (node (lf 3178789) (lf 8191093047033168429088) (lf 3178789) (lf 3178789))) (node (node (lf 120407194820755) (lf 918817891968040984) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211743) (lf 900825483422728244) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826975) (lf 127554086502408) (lf 1826975) (lf 1826975)) (node (lf 3195211) (lf 7674737338654227218470) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 85771235524636) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 7822284264148849655836) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 954875276826345530) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960527) (lf 7674593209172499939340) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046286980976582794) (lf 981884783653765174) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510409228) (lf 109955995090984) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 8412670172889455689804) (lf 6376005711) (lf 6376005711)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 7379400274593406222360) (lf 46732801187861) (lf 46732801187861)) (node (lf 100067571941522) (lf 94565114003500) (lf 100067571941522) (lf 100067571941522)) (node (lf 14161600663) (lf 792710503452475400) (lf 14161600663) (lf 14161600663)) (node (lf 3195179) (lf 1071957877122252832) (lf 3195179) (lf 3195179))) (node (node (lf 103914386186389) (lf 7822320290746845429784) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421857) (lf 954875276826345524) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007331) (lf 101166881308680) (lf 15504007331) (lf 15504007331)) (node (lf 3391845) (lf 7674728336952530599984) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 100064618266664) (lf 4630683653) (lf 4630683653)) (node (lf 125355869642914) (lf 8412634117704157593628) (lf 125355869642914) (lf 125355869642914)) (node (lf 1477224663142137864) (lf 136347495694394) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1666396739890462770) (lf 7674521155976508391444) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695883) (lf 9329000506) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 981894675969933352) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 9150566961834990714964) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 7305793441184017317910) (lf 3244301) (lf 3244301))) (node (node (lf 84022336846697872777953286) (lf 83569326489624) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 9150503889449974857772) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107521051) (lf 909808493555515400) (lf 6107521051) (lf 6107521051)) (node (lf 3473717) (lf 1044926384021225508) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 83569998037016) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 125351037239348) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497435301) (lf 127556502716424) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457393) (lf 936859785516154954) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40133852209157) (lf 9329000488) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875298467) (lf 1026906484061798428) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 954868681233039424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 25233924214) (lf 7305649324896429572116) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288604689) (lf 1026932874555457612) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1035947767908483112) (lf 11879702699) (lf 11879702699)) (node (lf 941365585509941392) (lf 1035953265466703968) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211543) (lf 6272631660065350516762) (lf 3211543) (lf 3211543))) (node (node (lf 10268893333) (lf 918817891967991832) (lf 10268893333) (lf 10268893333)) (node (lf 136351858475160) (lf 1116987273641803820) (lf 136351858475160) (lf 136351858475160)) (node (lf 794653) (lf 127553415331848) (lf 794653) (lf 794653)) (node (lf 3473729) (lf 7674737337554715590692) (lf 3473729) (lf 3473729))) (node (node (lf 53328528793625) (lf 6715389547731715719196) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 8043645207327418089526) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 828743704692031500) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 83566776221707) (lf 286739) (lf 286739)) (node (lf 864779649611399312) (lf 7084369465202851627036) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125907571875973) (lf 8486529194683838267446) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080077512) (lf 7305604284502109274124) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000833945388945089052676) (lf 119856096297012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 119852807651368) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 9150539933640156676168) (lf 130306155323589) (lf 130306155323589)) (node (lf 140753462083774) (lf 7674755343157132083220) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 12013707411) (lf 136348502524000) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 1116987273641361452) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916741) (lf 134705745100848) (lf 14295916741) (lf 14295916741)) (node (lf 3309861) (lf 6494019613846566944800) (lf 3309861) (lf 3309861))) (node (node (lf 981870491076804746) (lf 1026904284635545624) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953575599) (lf 105559559241780) (lf 12953575599) (lf 12953575599)) (node (lf 6510223393) (lf 855774093314916360) (lf 6510223393) (lf 6510223393)) (node (lf 3342673) (lf 7674638261661448142890) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 918820095219302428) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 8486367050803601473564) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736546106405347334) (lf 1117004865827602490) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040911055) (lf 1044931879968833548) (lf 16040911055) (lf 16040911055))) (node (node (lf 647179) (lf 100064887046198) (lf 647179) (lf 647179)) (node (lf 130304007577771) (lf 7114014760) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 981896875395989580) (lf 7449731147) (lf 7449731147)) (node (lf 3482023) (lf 7305676347593705472022) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670547) (lf 8486204919017992585240) (lf 117108525670547) (lf 117108525670547)) (node (lf 169328347742228) (lf 8412580083304722071596) (lf 169328347742228) (lf 169328347742228)) (node (lf 2040021) (lf 891789696731021320) (lf 2040021) (lf 2040021)) (node (lf 3375405) (lf 7453376406470775062560) (lf 3375405) (lf 3375405))) (node (node (lf 720662262378037388) (lf 8486403077401597247512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 1035940071326974004) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848542276) (lf 127555160375304) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359079) (lf 1044949474571059248) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221601413) (lf 109960223064104) (lf 13221601413) (lf 13221601413)) (node (lf 125355869642884) (lf 954848889352650780) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399367) (lf 8043681241621995257920) (lf 14027399367) (lf 14027399367)) (node (lf 1859795) (lf 7010456383720266088468) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 105562176749632) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 1117002666804314152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 1117009263874277460) (lf 44535523156041) (lf 44535523156041)) (node (lf 3162383) (lf 8191246163922941165590) (lf 3162383) (lf 3162383))) (node (node (lf 12282175639) (lf 774702702281457688) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 8486457131592242069548) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 1071938082556772360) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522871) (lf 1044928583044513828) (lf 3522871) (lf 3522871))) (node (node (lf 10805829787) (lf 774704900767809564) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 1117018059967332404) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 127556905418760) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391859) (lf 1071971072872398928) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40134926082057) (lf 94567328596012) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 94561892663336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 9150566950839874437184) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17249018041) (lf 7674593213570546450452) (lf 17249018041) (lf 17249018041))) (node (node (lf 11879456909) (lf 116557293027412) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 126450683084840) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 136347495776352) (lf 1728595) (lf 1728595)) (node (lf 3326231) (lf 828755800259641370) (lf 3326231) (lf 3326231))) (node (node (lf 10805780629) (lf 1035911484024455192) (lf 10805780629) (lf 10805780629)) (node (lf 1414164371814629418) (lf 954863182198259764) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12839366270349736509468) (lf 891797393312530440) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3195205) (lf 828759099599880230) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293657) (lf 7527046286976412385308) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734143692867) (lf 7822320307239519846454) (lf 46734143692867) (lf 46734143692867)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631)) (lf 100064618266635)))) (node (node (node (node (lf 1106053) (lf 954846692946640920) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 819740900531290140) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 105559559241786) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 7305631306099873546252) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552868493) (lf 125351036878855) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 100059450884136) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697860) (lf 1026930672914923592) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17249018049) (lf 828747003898052630) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161207443) (lf 126450951569419) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 819749696624312364) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 1103496271069052996) (lf 1827027) (lf 1827027)) (node (lf 3260711) (lf 7674638256163890004000) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 7379562404179991855128) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 918844280247222324) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 101166210138120) (lf 7181475939) (lf 7181475939)) (node (lf 3162463) (lf 127555698245674) (lf 3162463) (lf 3162463)))) (node (node (node (lf 872488965) (lf 85771235885084) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 7822320292945868685340) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503843527) (lf 1035944469373550650) (lf 15503843527) (lf 15503843527)) (node (lf 24696963152) (lf 127555697999884) (lf 24696963152) (lf 24696963152))) (node (node (lf 81605370723245044590002182) (lf 109960491499578) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 954868679756480552) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 1026932871938179148) (lf 14027448523) (lf 14027448523)) (node (lf 3178761) (lf 1044931880639922198) (lf 3178761) (lf 3178761))) (node (node (lf 702645114753925252) (lf 83566373699608) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424633159703) (lf 7822320301741961707564) (lf 65424633159703) (lf 65424633159703)) (node (lf 2039961) (lf 675621309442588680) (lf 2039961) (lf 2039961)) (node (lf 3522861) (lf 1044949473497317408) (lf 3522861) (lf 3522861))) (node (node (lf 846764701413179532) (lf 8486421091800106762264) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557171361) (lf 1026937269984591924) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307766132963) (lf 111063023042568) (lf 130307766132963) (lf 130307766132963)) (node (lf 3441003) (lf 127556101013566) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1105927) (lf 116557561364520) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 9150539909450900865052) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012101) (lf 7822338327135587500096) (lf 15638012101) (lf 15638012101)) (node (lf 2040053) (lf 6272613642368306118676) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 109960491696200) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1117004865827602472) (lf 4228259887) (lf 4228259887)) (node (lf 5436448841) (lf 1035944469642133588) (lf 5436448841) (lf 5436448841)) (node (lf 3293455) (lf 1044949472826228758) (lf 3293455) (lf 3293455))) (node (node (lf 6715326495144419672198) (lf 7379472332187444281368) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855785096552431766) (lf 8486484153190006341676) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 120410617757850) (lf 747680004065902600) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473723) (lf 7674638258362913259556) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 864776894657396764) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 954863182198292534) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 130857453862920) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424633) (lf 1044943977952362558) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79791760605869320014209030) (lf 981879286095626284) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 954857684640038952) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 1026926275271098432) (lf 1679437) (lf 1679437)) (node (lf 2105581) (lf 7674638249566820237332) (lf 2105581) (lf 2105581))) (node (node (lf 14027202705) (lf 119856096346202) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 1117018059967332392) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 16443179016) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 936849887898239002) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 7084369463003828371480) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 100062672109620) (lf 12953559197) (lf 12953559197)) (node (lf 1576312652513787934) (lf 792721498568917000) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3211591) (lf 8781442903887011250214) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919787536) (lf 774704904928591900) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 918834385984782390) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1044962122311188646) (lf 8781316788803793485836) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 702645106632753159)))) (node (node (node (node (lf 1597573) (lf 1035911486239457304) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 85768349892636) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 109957605818426) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906480301) (lf 7674584201973245181964) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 136348770959412) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 100062001020968) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 9150620998433449492552) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3227907) (lf 7305631311597431685142) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 702645108243398680) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 954857684640153644) (lf 3557187603) (lf 3557187603)) (node (lf 1826967) (lf 675616911396012040) (lf 1826967) (lf 1826967)) (node (lf 3424553) (lf 891813892027105312) (lf 3424553) (lf 3424553))) (node (node (lf 2214830093) (lf 8412580072309605793816) (lf 2214830093) (lf 2214830093)) (node (lf 1441187619047604256) (lf 1026930672914726964) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 909818389160312840) (lf 15504023779) (lf 15504023779)) (node (lf 3440993) (lf 936849889374634032) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 1116978478823964700) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 9150485866255372320796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 1117012562409111610) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 5682272796012252938260) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 9060483130) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 105560230330408) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 1117004865827848268) (lf 13893198023) (lf 13893198023)) (node (lf 3293449) (lf 999900282413105174) (lf 3293449) (lf 3293449))) (node (node (lf 954848893111279748) (lf 900803493189976088) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105015777091763) (lf 9150485875051465343020) (lf 105015777091763) (lf 105015777091763)) (node (lf 136353670561944) (lf 101165002031112) (lf 136353670561944) (lf 136353670561944)) (node (lf 3309873) (lf 828753601907441700) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 981868288093667352) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695649) (lf 119853210615860) (lf 141300197695649) (lf 141300197695649)) (node (lf 125909316706469) (lf 130854232637448) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342703) (lf 127556503666756) (lf 3342703) (lf 3342703)))) (node (node (node (lf 581639) (lf 125351036780551) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 1026906483659112476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 9150503900445091135552) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 7305631310497920057364) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 1117002668079775816) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 1035944469373550632) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 119853881753690) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227925) (lf 7010483408616565243930) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768329) (lf 819738698689445912) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184537) (lf 1035922479141093420) (lf 136902151184537) (lf 136902151184537)) (node (lf 745549) (lf 882787994900283400) (lf 745549) (lf 745549)) (node (lf 3350935) (lf 936849888569327652) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 981870486713860124) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 100062672142390) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777123) (lf 6051198665889813790732) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539321) (lf 1044949475913236548) (lf 3539321) (lf 3539321)))) (node (node (node (lf 614411) (lf 1026915279751708683) (lf 614411) (lf 614411)) (node (lf 1333088032240467976) (lf 94565113888808) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 42336231399437) (lf 918844281589432392) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941693) (lf 127555698065428) (lf 1941693) (lf 1941693))) (node (node (lf 1812111379) (lf 1117012563684425818) (lf 1812111379) (lf 1812111379)) (node (lf 3288703017) (lf 94561892728876) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 134702523580428) (lf 1728659) (lf 1728659)) (node (lf 3178785) (lf 7453376403172240179226) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 8486322012608304431128) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 119852807700532) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 891800691847462920) (lf 14967070879) (lf 14967070879)) (node (lf 3342663) (lf 7305766428382346068006) (lf 3342663) (lf 3342663))) (node (node (lf 88521223381137) (lf 864776894657495068) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907571876035) (lf 8412670160794827784246) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608659657) (lf 7305586270103599759372) (lf 128108608659657) (lf 128108608659657)) (lf 83571943735320))))))
set_option maxRecDepth 524288 in
private def p32479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc87fc4bb01a91a7e00a869f0d8d1aae35580908dd30bb418946e18f7a1b82369c059016e016436987d10dd243fc0a35133898e14aa898c3d320d544be03e90808ef302dc36987d10ef24422896c7750d6d44ae02c807f0d4e442a894c7cb0ed61da41d0512788ee139a880c3d32201421684280b6a0ab0b6c82a51258eee1e1e3f18786a247021417380d488e3021c238512180b202dc36787e10d6e01d40029056a23f03cc10350fd8bae43f288ec0b70d9e1b4c3f087d10d6e1de40398007085111d60438474a237018c17480d4a22b071403d9114a2330304069830ea22f0cd438c5115820a444e19a9080a1cf0b9c8735107a20e11d2888c0370121443e0608312a217128c02c83d32215443602c910b888210aa882d105016d442602c8441085d441e01280d4a20b1b4c35d80748db31b6405b469f8fa21a7a0a4c05902be0522881c0bd019e0c3a880c61108cd43fe198826a8d43016435050fd8d4e10ba865c15f219543ee36780b6a0af415c12e50f98ce20d923e7c7e50f9e191a87bc05904ee00ec03850f58d761cf2846c15f01c209e416a8718a0bf06e405e80cf07160e5c189471980b242343cd871904b6003c002905ea11b016435f86ed21194216842825ea1e701640af814aa1e302f40678312a1df0a5c18550ed820a070c03e836d066a05f486d90890df1419e00a80b720ce1a72396c79b0e59438610d90e08ee31f443b850eb821642b23bfc75f0efd43a61d48312a1cf020415682908d571aac05b50e5809a0acc10d82448da31b4405b50c1810a4302871d0c30741438604282a90525437e85381f0a0eb086483a50dd8d761b1a86dc105028d0a1e1b68286a09b018c82650d980fa0a1a86bc7210fb5435617882eb058d1d0e3f28742a1a70bf41d050d185ce0a52867c3a1219b1da4335876b0fbd1d4e3f28752a197016407081bd03e2051c864d0890e05431e07983128d971cb43cd86caa18b0ba418950c38fae1d92860c22105de0a5285fc2e904d51c863e48720a0a702dc8298072a17b10cc295504d85d24132850c31b0462428285dc30307351f5e3ec87d68daf1b5c05b50b98a5e0daa85bd09b06551d363a687e50ea60dc23c9c7e50f2542d618d832aa1670c6c1b8475187361ad635a8750a1630c6c194505181da4142857c4bd01a942b603081dd068e055a855c31b21411c963f08724a153085c2eb82608e2b1f4438a50a78e061aee3e886baa123017413c9090a14b016c0a450a382be07c2840c05b21014286194903506e1427e3f38750a13b03d4106509ba082199a848c03900e11d0e3a183288d8b1f8c36247278fc61c9a842d0850e2941fe02e90908e2306ec0cb80b7011e1aae36787e10d851a9e3bf80b70d561b6234dc7110e321a6c35386b70efa41fa84cc6d3016d1a8605b86cf0da61a6c35086b70ef241fe83f8074a12f02dc21586d3212b1f443bc50938e321e6c3be5091842e0972847c3d3086142360388003028d1cee04683050d8a1f8c39d508b810e12dc06a5087a10e02da841d083016d42263e886e8a10f1ba4842c7d10da5420e36a9019028d420605b86d30d421ba40a6473f8d4e1cfa83fc0070855414604081ab20a11b963f086e4a0fb18442a48ae8a0c7016c831507b80b600ec070815f20f301c483bc0b720a7414c35b507585ea018c1a2826a8df71ef437d505ba0b61c42839c1c3028d41c617a8354a0df1f8438846f78fc61bda836c2cb059e0214178821b05291dd63f08774a0d702dc36986a10ef210a2834c0b70dee419e3f186d0a0cb1bfc0f9418d81060632831c10520c302dc36986a10dd20522375c6eb0f7a1c5a82fc14700e24176372905b8fc21ada36ec7e30db9093e042824ea023021c80850598d4e1c623dac7e50f69415e38c80b70d4e1b5a127c2f10521091e123801d049d06460418190a0ab085c12d41918226064239cc305016e1ce4829c7e10d9d414602580a0a09f018c17a904d843209aa3e3c51302751abe35787c6a097007c0188244a093133424b474f81060642359c6b30e9d40d681a8750a08f088c1128654a05b0ddc8165045829e0d52821c095093d40ce8198750a0831f5481fc7e50e851ab63eb86ad0eca0e6a81ec11f06551d8680980328d6b1ad43b0503b8ac62d3281cc1ef073940de1ce833b0ec21d2e3f3874a8e8b1d141ce86ad0ec940d63f387408de70c6419546b18d621bca819c7e70fa540c63ec8744a05f00b401785a8a05b080c04a81b2a0570bbc14750298c36104424b44ed8fae1f643cf44e389c6030427650278d2619ca812c01b005e106a158c2f1051d0a3610d82b10519408e2948523023940860878136a03f021c25f83e108e91d663f08758a03b1a541ba8680a0371dec80cc7bd0dd5405e21c85e18bc2195280ac0c7019a00ca809c21d043e1952808c4c108e9403e33881730a7d40360b7853e8f2f1f843cb420f817603241054209841e02f4104500b897613aa804c0f307760c4a803c1d5040d401604383db2009112625c806508920f6421c5005890a12dc23650038c3e192c800c3790d013ffe3258ffd86ee1a027fdc2f305213fe6110828c9fef199c2d88ff58faa1e9e3f287a69fe7192c30f86809fe3197c3344fef89ee13e40194fed860218f27f5c32106fe0dba7f4c22105de09ca7f3c30105413f9626b84db1979) (ReplayFast.packedGroup 6 0x158c47984f521861d543eb90310d26246428a811f1136479419551e9826a14528f3c5a30b4200ca8f2c6410cd1478627a8550a18701ec03e91e0918b13ec2a94881a1860e723ddc7bb120d218e18082a290770be434647bb8f7601ec03c807d0ace158c41d88f30cb61a041bc889b1102231418d83730eae1cd4152823110c5478e2be868ca3c3231444d91df86360dca48bc07f00fa476a3ddc07f00f201f42b288e90c3e186c44089171226165c30c87bb0e6e0a9411a8862a3bb1f5c3db51db8b2e18628ecc05d0efa425482c9099001609728ebc08101da03528eac01b0489474e816837701aa02040d951d18cfe125a380c1f10e0202328e7c04f01454736028824aa1ff10ac8968074a037075407a90fe8f7f016c3df901b0299472e32c824aa39300f421f842b238f44b403951c58af6470e27d8550a383075c0898188a37f187c24e51bd85d60c3a8ddc1c9066a051a8dcc10d039e06840c451b78312063408d8550a36b07441d7820ca367116484251b1813e06ca8d7c5eb0ca946b61f283e30ca946ae3bf8428a3530bac1d491a0a34f0f041dc8680a34b12e421c51a38e2a096a82dc21321ee416c12d51a181ee0c4a8c7c0f3231d467e2268438a33b01840ee80d4a3370ed43405199806e110c241807321ba023a8cbc1dd05d60ea41a38394a32b0bb4187519385d6431a8c8c6950d15463e1d78312a31b0afc34043b187621a020bec36d038a05f28c5c3a905d60c4a8c4c2eb03c244d2394c21505121ca411f515383ba01848a9518783e6023c380c6c50e0146161a58654a3071b7c36351818dba04a237ac6f502fd16ee2dd8654a2ff0c6c1b7517da22a01c28bdc0ed09d545e6338860e85830b0c1608680875b0eb41b551778ce245d62e9860ca2e70eb43405115a22a1ada8b8c031083945be3c286d90d6e1dfc03a916d800e10a2864d0c9214941963c29064a2d7064c09e51698d0a1a028b3c0230489459614b80a4a2c7404c126516187b210e28afc39505f21a228aec3cd0855456e1d58360a2b30774164c10b02ad0b16164867f0589455e1ec844d083d44fe02680ed058206b405051378b8a107a364c10503761b1c36490890e0a051c0f8833122570e5c1ca51158dca0522888c3d9083d443636383dfa11242921eec3df07ba1952880c04d0586125405250fb80e2417483947298e161ca2854c2d504ea1cee06e8041053e1cea847c71720320532846c15f20e54216338860ca0f742240a65057820a0532369c0630da51b3e07586ce8e7701e439d46ab80f21aaa80bc05d20ad1f9e02e90848e23036c38847e580ca405a3f1c4ab22551a6e02f869a8fc306f483d428780fa0a1a3ecc07f22011f4625a85788f9b0b8488a47c980be42a23dfc4ad211d1ef60de913e8f73019489b4149837a05223d9c1bd21191ec6252910c8f5f01e488847a980a2091203ac05900e901c602c807080e70164039407780b201da0bec07b02f9096e02e825a812301e4048428980fa0a220bfc07b02fd060603d8180885b017c216442b80be10aa046c0790119118e03f84628853017c214443180be10c2217c05f085d098602e826084bb017412e425f80ba097a0a6c05b0299052e02d814a828f016c0a3446180fe1182232c07f08c9023e03c808e851701f4145446780fe119a38fc7d90e3d1bc63ec86f08f471f643d447318fca1cc2385c7d10e151b7e3e886de8f0b1f8487d46998fc21a623b5c7e10f091da63b587688e931dac3a447378ed61cda391c76b0e451e863d187a08f071e8c3c147ab8f921ee23cec7c90f611e063e487808f371f243d546478fce191a3ccc7e70f651d7e3f387ae8adf1d7c2b747958ebe1efa3c8c75f0f391e3e3af878e8ee71d7c3b9470f8f361c3a278c7bd09e11dbe3de87988e0b1ef4382469d8fc61a72384c7e30edd1aa63f187088c8f1f34323456f8f2a15ba278c79109e1005635480148d4b1a9400a46a38d46005234ec69d00291a6634c8014a1bf038402c90de87130db40e282dd0711415602e9054a0e7041402d9072a17f018c85f502b810a40aa158c0850561409e32b9026a0430144810428d810a0a328aac0f5201511b6043846c814b020405245cb8cb2172a135c06304d511be043846e88e7021c239427380c609ca137c06304dd09b6031826c84e3018c1384295810a0a52147c085051d0a4604282909ff302147fc4293810a0a4a21cc0650871055e03081568147020405140a181020282053c081014d172632c85c88ba319642e845cd8cb217322e7c6590b9d145632d85148ce7195c339418b8106062a0c4c0830311063e041818ea1a3021486850eb82ca43aa7f4c0631fd1454e17c90aea2a3186c340514f80c207440b48156a1bf437c038514d852e09128a5c49109cd45263a387358f921cd2848c0e3212139861df86810c36092270cce19032e06546f74e199c320664730514785ae039c1cc8304a1b7071486d90c903e144ee30f8496a1b7071402e833521b51b3e89d858d0d9e1f8437f830103ed451607a84e68ebb1e6c3ae514383921c623c5c75f0f151bd63f086f4a28301e406e829f0082023289fc0fd02b6051a89ec2cd01de0c4a36ac08303b644d22b9c2371fed02de05b86d50f7a1e642b94ffb810a3fea89dc0eb094e02da89cc6d5016d43b602e90eca26f03dc25c80d4a26b)) (q (ReplayFast.packedGroup 6 0x2284045886f10da20ac92b88190ac222f2436c915045a218408f888506320cb43a487df1fe121861ba88598102020c0da408b858220fc0458859114121760408083036a04c41b348599096197c442885384620c64418d09b0651209e2b188311149208e81890b0876f02040418df90e99022e0a082c1107e208c74a83b7077e0eac1dd80c5005209ac413884510ba022a422c567115d022e14b801900520914040808511f2211432c86810c36214c0458e231bfa0cd47144823858220fc74a885910ba492441187fd02f2495c40c9254904702144148823106e197c17f86671e1e1f6c2c791ec90bb0a14433885d0462227242ec8b10cbe19a444e87d5207e42c242cc297003200a442e924910b20914701485d818a0a5c05c8081010a020c7038e931dce0a7c1878eec90b30204041829d05323822413c297003200a412280c504d6020404288291046209c1188e0311f20db470e829b1ea52116422823104762182422c845046a2262429c8530462222a3fec0851c961ff40cb81991cad1ff67258081010a378c0ca8e128583050406280190052195c34b835f04d61ff41bb924d07760eac4468859110a2114160824510da217411a8899113a0a143408895018e02e4042861b111613a426c82ff1f1d217604288fc85830eec1bb808510ba0b0242cc35f06ee49341dd86970cae0204041885710321a040da811f10b22174486c8770ab621ea42ec0190052245430e824a90b30c6400c8029052e091419587470f36217442c48fd9c0623e41b68f411b1e09e47a948f99e923a8c19a8f3a90bb021c042855b118221741188e03121a151c1428f4a90b3216447b82310aca238430d88f9119a23f271fc2850c29215e04080270032020c42b488d8102009c00c8083115e20c442bc13b036920c640c855b114d185e14286168ffb14bc3fe4819810e020c77247fd86be1ff442b88290ad622923fec7fd1062201409388189063048c090888c8ffb1ff441381251061215e42b856b0ac620da42bc02706be006409b80c5005209ac0a080c3017220c4103885706be206471f81eb11e138fe72a8d391c820cd413c8e5d07523962459ce3f1bb2065c720483f919205044598e95107e05e47244e03810202140418e031dce0a6c7744ee589ea155a74ac3770102020c0d98e0584020d9a48ac3770102021404182c5077606ca459c8b3122a21ac850889e9167245445980c50052020c74a826b10d63814118889e9d2b0a5c749c0190052091248ac8b3018a0064014888306ea40dc135886b113e2454125861d1db92456040808501060b3430e8915046e381677283351d2937e670283351c7e3a4c0cd8df8a06f0dd4040808510d6227c855822d046e0b3430e89149dbf00dc0384ed98d2a1a32727c313058939362ef86549c93494447f4e058102020c76c8e49033638120a0c0c3004e055c0a092511c9a492c2b08e4e9dbb0dd40408019010a00a480e91cb05993b6e3d587569c9f14dc41f4e4d8a6e23fa725c081010a020c7038edb0336392a70ac2cb018a02e41894e0d8b3e1952705c0190052092a466c5970b611d360408083119a38320a0ce4f0186009c0ab814102da05ac0b385312496382c7264141804e030c0ab81670a3e49447278141114e1d3434a83210d660df434646b38cbe1aca466d2451cba066470a474d9c9e492c41988a70cbe0c840a080c5018602041ca88cd06fe40dc19d92450e9939362ae88309c1b383476f4e0b82f202040418edd1c16066c72646b3867619a435987dea4af009c00c813ca4ab159c47b525389d6126a928c087010613ec2ab524b804e030c9258156a49f08041e250378cbe0c841bf9036a49b020404181b29c9f009c06181571c9e20ac925c0810106059c0b581ae9c23066c0ca8e10a4930a5c923c0c501720c3a727c56711813836727819b1c1949160ca81971bd1490e0b68156a483030c05c820aa47f0bbc110826ca47b41740a3523b85d24492114c22704521952892c21904d9119e25583d308624494233469980ba084c34c519f87b2467a91cc4af07a6175c21852378bae10ba91ac8c508e948ce03f84ad0f0948c617081cd213108f613b8213047948be0ec8188a45b03cc0ea80d4a45712e4273522983a60bac1d783949f470eec1d58fa2a44f16d4912cff50ccd488e23e84791bd5488631c921f8d5e1f6a90ec1d30419471e8e38428a4371e2c00a5219898e1a2290bc0f501da37c290ac51d07ca1a242f58438a4270eac198817306c148462a48460a41f17c4139520d85d60e52905c08505e20352904c2f504d5481e07e81051bb5481608c874ea4071a7435c506180b64182900c0550b8a092a8ffc055006547f62d28654a3f70c241ba861f012e0b2a8fcc2d3042a0a6414451ef897e47ba843c1bd210e052a18ac1d905e20e52186c315017e0c328fbd0310ec90b0616382c1059547d604f81b6a3e716542d851f18d2e1a0209fc10d031104e609f801b027147be1f08438884316bc3d187b68833106400f8420a3db1abc31e51eb809e12341ed841aa3cb13d428a50c380f201f4431491989ea244e2088514920f053c29548fb8822173a479c755206242d2474c5a30065226e3ea86688f77430c3aa87a30fae1eec3498919120e15942b188e911e6226c1f584111226199431f85ae91371eec483855b11f6) (ReplayFast.packedGroup 6 0x10f46da4e6b8886057475c4d4380ca350c22084431d09350e0328d45087a350a46ec0612489236646a856311a1050e0a2814320cd215622084431f71213e01280170b82107a404c81f0a662022421c61d2039207e1ae88609013056434b82b90042005c42786731012110446c88430a5e04ec40f885491b3018440484411ace10f46e380631b46009400b802311b23bbc125841f1b26144c13a8d4d1b5e056c1dd8d8691b32024031844124aa368a404c0651b960564032806300c201bc7c488091da1213e451815900c6008400b852f11a2221c09d81251ce2221c42780170046095446e8eef11b2092c11b8e6aa4c3136c40d46038c06136c427525fa1ee1adc12c8784a4bb0c0c1d0525589b649528e4c3cd23913dce03280631b3a3d0c13d8f7091d7156c4754f4580c636847a2827b1ee5496e2b18854a4b347cc92bc86d0651495645582551209492e455890504aa216a922ce43248a34fc030924982b63572922c0611af2390e922815f02c2390a922ce5b02ba3a72847d08f04c147d601080170275472e0ae8ebca38b032405d820d06ee081a855c3971f25428613a8daea0af005c011861b206f187c1264e8386f247d270ec8d5102207bc465484d81fa4182423c15f02c2391a15cce1d0ce214dc15c88470a5e210c3ff8021002e215409d81251d21211e2998ee4903f04946a6480986ba211c3ff86710042005c0af815d066a14bc09d8e6507563a0a15cce1d0a6e19c429982b906ba033405d880909d6005c0118f8f04963bbc6e9806300de228c46e82551f1520260318017004620247728f8f04963bbc7c58255103d0ae63498657019a02ec42684eb019602ec0318f8f1ba63e2c13c8faf06160ae415e86809f6b13ac6e9484d819202ec10687ff10b621340f78ee51e6d3e4e06580bb06253e3e0318dd31f1609dc7b54e1d8a6638727a0c06f1af13a8e03280611d7636d40af8f1e9c3b14dc06680bb00c601842758e1d1d463d027a4cd8d04ea369a72cc27904ee3d4270ec0cd0176018c03084eb1f963af47bd8db91e8238747da83351012211c03788a29c3b36e40318f7b00ca3f040308ebd019200843438fcf05c6175c2598e1d1dee01ec0e18f49075e3e7c07182791cb23d4e80b8f4b802610c27a4c0611d7a070c03d8db91e1e3c8407090629e8336e40318f7b0196032405d820d06263c3c7cf8f3b84f21ffa787c0611d7a36e40af8f209ddf0194031859f0bed3bb60328db504ee3d72774c0651b6a09e47ce4ee7802e008c1254ee5819a02ec2754ea3871a0d5a74ac6bd0ef61104214800700e5397682e814a9cb30b548ec4e5785aa405a34dc69b04b939561098e4b85c60972724c7710f11390680a84389c53131c21c4e238bd24492236c48d07b611b22a5c54b0e9d38762be874e9c33411c1354e138a920602704c1c320ad381e02d81cb0dad380e27e83e70ca937f616d82609bf7069409f4df9839205326c7c4692389282e20b80510b9d26f60f78915910219aa488c1b3121b06dc086874e91fb130c47cc3e708dd23d6320863f0aa615440bb845d06e23b6c30948f191e223d4496812514a123d60908127137923c64b68a0b02462eda476c06304da00a406a48c38faa1e9c2d748c18cba199245dc4f30ca922ce2cb85ae91630e3476c48af89f615448f7852a91430fcc2d748458b3e2112210c5970842184a447c12f036d2236312859d0c25222e1bc861f013e0b2a43dc3ff081e00ca43bc7a30f8921d62cf84330bed218634b867290bb40c419443b7876e1ff646085630ab622ec40c88bc876f0edc3fe885d122220642ad88fe90bb0edc3fe89110ac623d2422c5ff0b9120fe1be868a8ffb14bc92887fd11e2157447b47fd8a5e1ff241ed2150a5520de26b86369067021c0418554905f021c040882f08b2115c24c482f818e02e4043808100560064417841f09d61262417c0c70172021c040861b24a5209e1938654876f0edc413882f106e20cc2b08827106e206447b4833903220cc0458087010a020c41e82851dde151c7c94837904e20bc41b856b11e120be457865f06ee020404181b5023e2254415d09b216920a634a9150904f159c41387fd103220a42ad883290532064040808306ee06d408f855b111e0b047f847fd8ac6156c92888ec876f1ff440c890c85831f5481f90b4828343240fb408b82820b0441f808b076e20aa412c125216d0ede1db8829104a15ac41788749073101c275482986ee20a2417c8190ac221da414c85d0ffb21ec2b18874876f0dd444583bd076e1d343fe884510511ff6014882e876f222c062802904d60eec1d482fb0ffa0edc417c915239a21821dbc88d0c3e20bc1db9257103215b42b088e0905f197c41c882f107a199c2cb87d50fb61e9c35785af090218f2446c37501020064042802904960b323fec88b077a0dd43a6c6590c3a1a021dbc7fd0e9a0db41db488b86ea2216040808505960b1430e8e0a90df16c4436c79b0e8d20ae160883f1142197c44d808b10de22140a082c1107e2284436882b06ea197c0628081010a00a404187a704d6212c33387db0e421abc445822d111a0b2c17d83a9077609f43a683b7066a22cc0ca81991bf5227618c81210655223630e88c7119a230a445c86d1056021c0408085058a0bec1d483bb0ffa0edc4638e190c2218e2442c2c1107e))) (q (q (ReplayFast.packedGroup 6 0x35047434d4b903601bc42d4d419a823b9c7344d4180c639bc69ec27710b534ee88a90f687ab0ae41ea8d4c99e713ac6a443d5815e352c1ea890f0fea05640318d3b00c234dc69f843b00ae3b946a484a50a62403c69c81bd01d23c241998d410d0e353a1eac5171a7e10ec48792451a9235342528cf31a7a45d43fa83d5120934f606480bb01d203ac69c8d3d19f30eec1064cf380c234dc06480bb039206f46a08e6b1a710f5669f83d700c634ec0308d3719e6015c19983d51a9e0c5c72643d780c634ec06580bb05c20b546a090e91a790f5684c9095086200441eb83d521020cdc3ff43338bae0b8c84c9095086200441eb83d521020cdc19987ff8cca191c3e947a987d6164c2dc85af120102be26d87ff015e49146a4479f8ef6425480c909900124292057c7ff09b610ec06680bb00ca02bc2758dc8815f02bc3ff84db1eca1e7c2e1c43b0572033405d8017004613ac67c8d911ba6092c3d4836b0b864072850d09508613d9626d87ff0876033405d81710de11e7e06680bb08761ffc26d86f189d636e2057c7ff09b60ae405785910f3e1f5c37881631d7205c40b78d789d7319ac41040af8ffe10ec06680bb09d602ba3f5c59f0b951e0e0318d971cca366a2ecd0a11b45042633584470f061f72057c4db1ba236e4116843b057239940b88dc5079a01246e98109015e36b40a185d58c1e18342cf85ce8287032c05d860f0c3a0c3a057c0611aca06f40318da1042609d407380af020d042603c807b0fd234cc6b881eb034a1faa083c2d500ae1b4436b8e570d3a41642ec85d5020e042412d864702861f4c3328820815f018c6d082d500c235940648057004202bc21384ab04ba3734389869d020a35c4428c54d0e9d1ffe26d843b0572018c0308eb924b639940b888511eca10fc9388ee51f061ffc7645271857239940b880cd0196032405d806309d63cb47c190091c3a081c0d582771f4e0e5c0c992711c713d960b880cd0196032405d806500c63d942758f871e6209dc8048e1d040e06ac7d48397032638ec938c2d50e753d9606680bb00ca018c03084eb1f0e3b343ffc27702be1ffa428d25b08760ae475c81710a7e196c93884db019a02ec032806300c2008c428843f1eca47343d4836706d6170c19883750d020ef41df84eb1f0e3b3479887b31f513d9606680bb00ca13ac7b34851a4b610ec15c8eb91cca136c06680bb1eca496c21d82b91d7205c429f865b1cca49c426d88509ecb13ac7b248518572033405d80630042005c01191cd0f520dac09b85c306ea1a041de84eb1f4e159474e8f8304f2214293bc5950b5d49d61709116a4e710ec15c80cd0176399493a843f24e549c626d9271087649d606680bb00ca13ac7f0527189b610ec06680bb087e49c4939c4eb1fbd49c692d8eb908760ae4732525b89b610ec06680bb24b649be2758e90a4db40fc197525b89b610ec06680bb00ca496c2758e8aa4b7136c21d843f1dca3a1c92d926d0572183a70ec0c901763872936c0631cde10442e28e6904ee1594428525b887610fc7728e8700c639bc89b8e6904ee496a935c17323893ae626d843b019a02ec75c84eb1cf93ae626d8eb902de495621d82b900ca14fc2898ee524c93ae621d82b900c249540ac8ea3087e14fc2898eb902be3c7292ac4db08760ae406680bb00ca495429f851324d313ac93252679f7e10fc7e252659f82498e21f8fbca4ab136c21d806300c200940108017004614c48c1843f248a344c7e58f7b1d7a3c847de8fcd0a2e03840de841f226e16e47af865521ee1adc372814b06620c9a922c43b1dc944de0128017226d460e06680bb00ca069e2758fc0827b008400b81a702793b9e2e28ee69dc3171415d82489013066c4044e0f9c1e3b840cc8e169c1f066c0ca8e0ea1fb1b940a350639fa61f3477e4f498b821a02793c06500c23a7c0ae8e5e9187165c461866a9e471fb43c24f1b89e6244a784c33505c2421a74ec61f013e127a353c6a7086139ae1d5820c9ccb05c4289853e9c3b05cc10648d187a61182465c1c320c522d606480210e9d1d0e3a187d4914708dc85842c1858219aa443c23b0b69213e06480bb02b2083446e4809811e460c094474580f201fc3f98d29091a36da301d0610a621fa215cc2b91012213c33887450f8e14bc21d80cb017601940318025002e221c6da8f7910aa107c30183131dd1221e21d80cb0176018c0128017088210f46cb8db3083e180c2e283131e911f1e33880c90176008400b8537041a206c46e8ea3088210f43e38db2902321546da47f189b622aa3a2c811109e19c440480c90176018c0308021002e056410688dd023e1fc41ab813b06fa14e445a88cb1c3a221c3a290b48fe314cc064880901760564106884f0ce20ae4032806300c2015c3f88e1d11463c7c7848d791d3a3c8c252833501ca051478d86871e4e0b8c87e484f90120ae442785330a5e032405d8159041a008400b813b11a239ac6c38d6702b63532468c02102b2005c09d80c90176083470e88d11cca221a738c013000a43fa732c1251cc9359e0308d669cd7019403084411da2057c799484f8572213c408c5370a66204246cc7090d71202629b8809057214cc9308810909f14dc93048098d2e0ae432b806500c2008400b8159101219c4297813b0a66236446e91c50d02213c6a18e6b1b66) (ReplayFast.packedGroup 6 0x68c6974e5f82e6394606480bb040d391e01f8199025139160ca8f2c9b53066c8c34809807e036c40443d58c9e1452033c43b019a02ec275806684af14fc057c4f30a29019e057806700ca095c6da8db3087a36e212bc067015e35b412b83d49afb01946be8d83087a35fa6b6c0651b9635366e3843d1ba5352621e8da09a5b34cc21e8d2c9a8736a421e8dac91df48bc6b643d780c2357c21e8d6487ab350c6a440afa48a23bc22183d7015e15c40328fc107aa3a2a6a3c3350f65095e0b880af087619c42b8806500c2095a6a2c29f012123be1eb8067015e01947dc8e85248a01947ed84a701ca05c40308ec711de1e0c2c6815f103523be03280631f02018476380c90176083410383ab0342418a367c59f0b911a0e3c088210a1b1f6c33543d78882019c21d80cd01760194934843b00ce10fc22080cd017613ac74380af0ae20f5603280610a5614441ea42578a7e1444295413d819a02ec2724067802e10ec01280670836143c057857100ca01842954067827a008400b850d00cd041e0318da101d235d205bc7690735019e1eb80af016e12c409e843b1b8a018c03086830d9e19c47728e471cde072c4778df1091a125474783d31a6e39dc03f82d504f2038c02b916b213205640339095020e10c40078257210123be21d8dc51dca19c423b88ef1cee34e60a18d379f2633ce1de919a91df036401b80631cde015c00b802304f20b5477686ab1cd20a5c2e282488d9f033405d926e8d07033405d8cf287af02bc05b84b1027a10ec2208d4d0d9e10441eb858d201e34e21ebc68309ba0f5a341c07900fe34742468d4687af0f5c0308d370396015c34186d88d9f02dc220813d1a9a170e338925a816f04f40578065248a170c74584db00ca35147468e7b0ce2018472281cb094e03940318e6d0876015c05b88ef21321aec38a860f0b8a399c13b821321ee1f8412d81591cbe0cc419a836507563a0205bc0651a8a3a3473d84a700c239140318e6d0876009400b80b71cbe1b3c20e85c50fea399c13b87e08d9f01940308e451a8a057c73d81cb01ca018c736857100ae11dc3678ded091a3a242a8923309ea1adc89b90f71ccd1b3e03280611c8a35140af8e7b0396129c072805700f200dc89c86ab0e0a1b3c0fb90ab1ce902de2a080651a8a39ec0308e450396129c0728057016e02ec032801700f201fc03d8ded1d1239440d1848d014539ee03180651cda0b541708e751d020ea47c948ef819a019403c807f1bda11b474445c38b8604f2378c2851fd50cce03280610c9e14aa09ed24500ca04f42898d3f1cf6110473e413d815e10ec031806100ae23bc258813d1cfa36e475e8f7b03963f3489b86f11ebe3c3c790803b04ee038403886b70eea1b940a581490012004492f8430827b02bc477843b088236f469f86f11af203a42c686f11af201846ae81cb004a005c20d84770e8a12c44718dc506661a048fa813d02b235b408290a50dde1a0e3c88576866701846ae80631b2e015c336853f121e05641998f091b7e1a0c6d848ef815e019473d8fc10de23c7c2c688ee8de305bc37848ef80ca36d475188ef1e3d45d6329852aa2d7038c13c82d5222f1e1483086b7000601c2874c217202d16d643685b4a1370b6c83f4f4384ee416a712d00d01c601940318f431c4a00ec14f87af21ba01c2806c2fb04f23dca7dac1c9222d3cb60c48d6e9ddb0b54109829f0d56024421386c70e2a09721dac3b52341399684d86f29b8b009400b865b0cb2107a6a5c0cb01760c3a477c01708760384032806300c200842208ebb1f8a3de40de91371eba43dc35e870522d607ca471c025002e107c30d841a8f273c842208f1e8f073cac2208f2c8de3144c8fa45c38a260f52286c51302e204ea1eac17123e902be1ea80af0572243c77685c3120a197433287d5207e1e4c3788441087e352c92a853111de1434322832b11251bc677682b907aa10ec06680bb1f6a170c15c843b0c19170e77680af05721fd41ea843b019a02ec032806300c2015c012801722ea460c2e183eb1cca144c3c18dbb1aba403429f841f1af205642dc84eb0bf636e426e84a51e121a1c6d845c3815e0f5477691750876033405d85c31b6610f437845c3815e0f54776918322ea0ae421d81710b863b946e284d711c643a43075273846e224a2e1c2b908760f540b88065015e3bb48c19175121e033405d8063087a13ac6d0866b0fb61abc92d859f10b617ec31185c304ea18ea8c1d175057210ec06680bb1f6b460c6e3843d1f69460e21d8e651b7945d621d80cd017611048ba927309d63f328bac441057210ec06680bb00c645d47328513226e13ac42d8f7b04ee3d7a8bac4410876033405d806509d649946a5c1711a953bb61ea8eed22ea0ae421d80650a7e05c46da8855230545d68ba80af0a62352a938c37910f145d61ea8eed015e0ae48ba80651b96496e21d860ea2eb019421d8db502e2372c06680bb09d6372426b88e321d3186c0108017004617541228e9d026d3bb605783d50a260ae421d806500c639947bc8fc5226e3bb442d4f658faa40fc3794d3d866a3f521eac3d500ca35140578d4b015e0f5403292451d1614c40328d451d1a350c0318e6d087644dc69e8e669a830e5c1bd43d58876033405d83d5088249bc1ea80af08763b946a04d4f84f2216a6a0c43f0882)) (q (ReplayFast.packedGroup 6 0xebc1058193214a134403580650876019c01c80611d7605747728fc101ca03f40318f790dce406436e86bd025243dc28291371eb911b603080651d76018c7bc805706ae3ecc17083350fde420a1f6c06b00ca10ec0fc80611d763b947e080631ef215c415c84db121e0fb4236837d066a0d5c455446d80ca3e740f18fb3075e233c866839e87db1344032806b08763b947e084db00c6353c7bc423d8176009400b80a30836064c3fc417d819a45ea035c43b0d66019c26881f907da019403081731dca1b243388ee71b3a133c0ae806b1d9a3acc75287f31d8608f46ff8e5102fa068c07f8e98847b0184032806302ba3aa40b980390176015c03c829f08da064c0909007047a3b3c38584a7246111b610982d50e761b7c1cb86c70e2a096c198836482fb018403280631d520b5421d8ee51d9a05cc02b8e51034605f474c86fb00f60714269913882fb018403280631d520b5406680cb00ae008c0c981a31d3201ec0e2817d02fe3abc2a0846d051e3b2c14b84a30e720e5c70e4d05892a107236fc29f0119133e268806703f20fb421d80650d663b943648ee71b3a05cc01c80610dbe039403886b70dca133c79d8eb301fa46ec7d18e1c899f10ec0328ee50d923b9c1f6803900c63dc4030806500c63aa407281730fd2015c6ce80710d6e1fcc7bf82d703921e1426784a3102a38942468f848dbf13440fc843b00ca3b940b983ed00c63e1c79d8fa88d930fb4364815d0dbe1fce1d58e1c8dbf1b2403280631f123f847d58fd705aa039413c8fb48d9301940308ed08d671344032843b0d663b941f746b383f2019c08f843b091302bc80743f186020e821f7cfdd08863f821f6c3bb1f2507e6268806700ca07e478f83ef1e2a0fb46a582bf00ca342469b43ed80ca018474f80fd00c63c2c08f8f27007210ec02b8025002e385c03c80d91ac20fc4363808d011e0a5c23b8d7f1e0643dc10986b90d3a1b741f681291e56141420d43f19ac2019470b80d900c23a7c07e80631e16047c793803908761aec36f908921ee04a48dd8f030a0a3ca4799913723523cac2218f3087df019c03281f909a2032401083ef032634bc03384d103f2019478f83ef0326018474f80fd023e3c9c0318f0b21221adc37291bb1e521afc39f906f05aa09e4071843b0176005c0508297060a0e5c799806300ca3c2c79383f11e060acc788917720fd0fc606580c920b60cc41ca43ef80ca018474f80fd023e3c9c0318f0b21221adc35c86a90dba1b1407180390876015c09485050d663cc43648f2b07e20fbc0478e671c2e3c448728f030d3201fc3f984891e5d1b260328025002e106c23b8491011e385a359c06300ca3c2c13c843b0196009400b8023099a110c3c18f33226e107c78185ab042608fc14b8299051e3c420fcc06709a200e421d806500c601840708161248a341c3648d05016206f40df8ebb1d523b34759844309b6424413c8ec71da21adc35c86bd0ce241bc36e86a90e0a07e469e85050252003c080825b0d66243a69ec06100ca018c7548025002e44dc20f8ea50b56084c180823e9a0b1344033816100ca018c0308d051f0e3b347d48d0d81fa383a682c4d100ce058407080390876019403180610886136c0f987030d761b7c0388d9d1a1a42447548f811a0a3e22686c06500c23e947d58eb31a0b44dc07e87f98a0a04a23e3c06500c63ba47bc46c99c8a1fe426d84d108861b24683806702c2038401c811f0876032c05d806500ae009400b8d0501fa06f468683a903e61c0c18586df21123a0c09487bd0a0a0cc420d83630f8e3f72686c43b00ce134468387f90886343468280fd215634f2686c0650876018c6868e3b1f11341603280611a0a3b4471dc6711a7134f60b080e1007201940de90cb03e2437c19a870304ee3f4c7eb86df1ec604a428291368ff3341c92284d100ce019403180611f823e1c76680fd1f260e5c1d48d3d21951b26683924509a2019c0b080e1023e019403180610ff205d473a8e6d1f0e3b3478086c9072e0ea486d8fd48d9301840328ecd02c200e4737806100ca3b340318f8701c2032c06480bb21ee3d9c18582bb21c20a5c71d8f99011a43b43648fd49ceb008406481889cdf03f488a4d07a48a019c06480650042064c0ca8d0703123c02683c0210326032403384d1088606246834e0fa22a4242683c1950326058407080650176018c0308057002e341c7078eeb1dea3a6477e80a3037a123424a8eff1a6e01fc2518ef321220b5483b4e6d89b620d2722d24509a2019c0b0811f00ca01847e0817524c106a60648021035206226e4d0dd2121369607e81489b3b40340328f7304ee3d526bfc01722cd35be06580bb19e60c2a6b0c0c900ca00840c98d2f8312383a268c06500c235840338db51ade35fc0de80fd02b64294844870308763b946e480e909b607cc0c9819b1a5e03a403280611ac206f407e815b214a40640318d9d0176015c00b80a109a2369415684db09a636ac3fa82d522711346074806500c235840de80fd02b64294844870300c63674064802100fa0b6c83084d11c8a07ca6e0c19b1b8139a605d801705660282733c07d042e1a7272fc03f1b83036c0474d6f80ca01846b080fd087635bc7728dc89adf387403280611ac20eac6e081c900c636741dd8dab05aa0cd472f80eb09a642043e680791ade) (q (ReplayFast.packedGroup 6 0x35a42a688b4857700fc0318d7505aa015c355829f1dce35ca0bac141091a11dc21d813d047a056403380fd00d6018c15d8d331a4a349c2528174857706f40ac806701fa0aea09ec48502790aee0cd910d1cbd0ade325852a851f03f40ba417d856e0a3a0bac1bd02f9050e0de817482834914035823d0286350c04881731afa039c0de815900ce03f415d833709b6050219bc33702e635f407381bd02b203f40648021077246ec844870303e2064c0ca81891ae10ee60b98d7d02b2370c0de80fd21920f7c0f842bb847a050c0358d43012205cc6be83990772129415d8dc2877308f40a1806b1a8602441dc806687db0cc418a43b982e635f419b82d501ce06f40ac83b910990f7e0108193032a48bc6b843b986061fb215dc4b3096237543438dd0828708f4048817302b201ac033843b248a35f46b681bd0ce2050c6a58f930baa0a5c1cb82bb1a5a00fc0cd80db0e010cde0318d491b3508f6922806b088210fc0338039012205cc0ac843b00c608f41dc80e1066e0f7c7c58f830ce239bc0388d391dce3d121efc0e1087610fc220823d1a1a0fb423686711cde43dc1ef446d81c2110401c80fd1f1e45f21f6cd0d087610fc220823d01760fb47ef91011f5e0aec6b743ed887610fc220823d01fa19c47738d391c1e3e9a19bc43f08820cdc1f68e391dce38f21f6c19b01c200e400b80231b4a1b9c362914d01190cde220803901fa018c23683ed1f160cdc7b5446d81c211040318e271a76387a1f6c67101c210ec21f8441047a00e407e83ed22fa34e47a243ed8ce210ec21f8441047a00e407e83371cde42441efcd391ead0ee621d843f088208f401c80fd00ca018c3c18f0d1e6e0ee470d8ee7066e3c121dcc3b91dce3c121dcc0631e1a00e402b827704260fb424a848d1a6e3cd478b807f07a6480c8484337842609dc03c80d921ee1adc372906f0d32429421280b104b908f66e28d16841f159c8c086e682fb0b540bac0e720c10246033809100d610ec03081751aba110477291ca82eb019c048815d02ea01ac21d8db3087a3b946dc41758122019c08f884f00c60244033815d1b2e10ec7728db9041e36341098dbd02fa009400b823d083a17040ba423d8122019c0ae84770e8a03f408f88dd02b201ac06480bb00ae081c0c98175092a122c6948db701be023c1e9869e841f0244033811f109e005c21d80250122019c0ae8dbd0b8a1074011903702eb018c048806702ba365c67b811f11ba056403091c502ea1a020bec0630122019c0ae8d9719ee047c46e81590876032405d8061007e011c0228d291b66363489f81a722021a046dc820d02eb0ecc1ab8db1066a1fc2048c06b00ce10ec0308017004605f46ae80fd248a36e421e84a51b7a36cc19b81cb07be369c048803f008a34a47708d8c8123083c23b823d02fa10ec03380611aba03f49228db900d6129421e8db3066e072c1ef8da707721b9c36e86c502ea36f40318d9719ee032c05d805708da238c89b8d8d04261a741e98db7091a469c69480df21de0242236c0611aba03f406480bb0a0a04a40c98531040d083e0be843b00ce01846ae80fd248a36e403584a5087a36cc19b81cb07be369c1dc86e70dba05d46de8cf7004a005c20d841d0a0a17042e291a71b1a01140948193041d08f61dc86e70dba05f403592451b7210f46d9806700c2357407e843b00f200043a28d2908ee08f21efc0611aba018c6cb8025002e0b5407590610c061d1423b841a866f05f403592451b7210f46d98dbd00c6365c03280611b76136c19b88ab06ae1a1c6df83550bae19442fd8904866f0ae44878dbb00c235740318d9700ca0cd419b8db10cca1f5434387a71b7e175c48287a90bf50ee60be806b248a36e421e8db31b7a019c0308d5d01fa018c6cb8065237636c40fc8dbb09b60ae448786871b7e175c48285fb0ca21ea41aa879b11561f6c19b866482eb05f49228db900d6129403380611aba03f408f81751af21fa40de80e909b60f7c0308d5d037a018c6cb805700421c0c84c81f305c2064c0ca88ef1b61069e06680bb229505f60d380e101c60364035844108760ee47cf8e2d02fa3c4a1dcc43b019a02ec275806500d611040d380d91c6a03843c98d1307710fb605d8025002e1074052823d0b560a5c371870f047d0ee606580bb06260c3c1e083b92319069e035844100ca018c0d3924524ca3dec7e690f71dce3d7a105c48509c9069e035844100ce00e421d80cd019602ec032806300c2015c01186b90d8a069c9338f7d1d823f3407e84e508ee12142488fc91c6e0f4c0488e67052e0a3c7cb41a78d72069c922820b00ce01ac22080611d7a03f421d86dd0d8a00e406480250042005c236841b047a141471a81291c8e064c1f6446d8192008423b848d1c6a023c0c9819907db062477b420b80ce01ac22080611d7a03f40318f7b0d721b7435b80390876015c01280171f8e01fc1e986991cce3d7c7ca91370b8a141420e8129032639a482b849a83f3072c85241a780d610fc22092451f7901ae21d80cd01760194268806b03f221540d341f980ca01ac7e284d100d6019421d806700c23aec0ae8ee51f8203940318f7900ae0fb47e181cb094e07e47ce87c705aa424479186b683f301ac268806700c2019475d815d01fa10ec0fc8ee51f8203941f68fc30396129c23680c90176) (ReplayFast.packedGroup 6 0x3f47558ea11dae38040b98ee71c3a081c3388d391d4e0e5c0c990a91d6900e60838061002a024403580670876018c0ba8039087e11040b0817d033611dc0d38ee51d563b5c70086711a7237046e48eb4834f066c21d80cd017613ac21d843f02fa0584070844100c2018c02b80fd1d5612542468d370d023b4c75a807f09560b5484886b70f0a06fc0e08ec50d0a3b520cdc43b087e05f40b080e1088200e403080cd0176018c012801709ca03f47558ed7083a19c42d585c51a723a9c75a8277042643dc35c86c50d5206b411f91651c0105d6033801500c205d468f819b03c6041c08f843b019a02ec0db8e6d09d635920bac01500c233d4048806b00ce10ec92280fd1aca359c26d86711a72356c0d38175033a20d20d3cd6700c2018c6ab843b004a005c20e85c51aaa09d442d4175802a018421d8cf5012249146b28d670ce234e46ad84db013e21e417f885a820f0054035843b019a02ec08383eb087e13ac1eb4107812249ac030801500d6019c21d80cd019602ec0318057004607e46ab8d53020e357c0ba8d6509ca069c23b84851a3e358c01f84ab07a63704361876b08c2150445a8d510e220b6c14a8d5882eb005403080631aae02440358067094a359c26d80e91dce35540228213041e356c16a823d1a3e06a40ba8d5106f2065441a423d89b6019c0cd829f24e239b2107c67d0cfe34da0fcd26b0cfa19fc030811f00c600e4220924501fa3b5c7558ee71d4e09dc750884701c243dc35b86b90d8a07e469b8eb483f341bc03080631d56084c16a825d084a06b470081a91d3601ec07f8698835b066c36f417d80c237146814175820e02ec0308057002e06a405280a11aa212340d680ff1ac6354c1e981bb20cd041e0658061004601f403c8d5902fa347a07ec06107ae10fc2208ec8802b02440358107087e110407e92451fbe19c40338015023e10ec12b41098346028a083c0fd002a0244035806708760424083853e8213047c0574107887619c47728d4c81fb0054048806707d6041c0ba867103f2056c4108109012205d4338801500ce07e40ad81bd01fa10ec01c853f0a0a429437386dd033a04a20fcc09102ea19c400a8067020e083c11e83eb03f21a0c22341f980ce00e40338091002a041c0ba820f047a19c421d81f8841f02440ba8671020e10ec00a8067041e00e40ae81f983f213b475c420f887602440ba8ee71dca19c408383eb0196018c2238da11b221e043ed90090cd636b413a886883f303f440d853f0b22141410781f8847b10ec0ae8ee51b0505d6083843b00ce05d40ae8ee51ba505d60ba852f002a205c2b1881a82eb005421d853f002a05d4083806500c2143c40d8eb90fba1e842c885710a5505d608383eb002a019c07e811f0876033405d80170046056c0de823d0a7e3ae43ed90a50f02406435e81751e36111c01c80e100e2092c41c8f8e82eb05d4033815b002a159440a423d82ea162c15c417580ce056c00a881a820f0054033810702b6498209ec03f1b51041e03584a5088210ec6e2801500ce024408f8107027a361c69086711a7214fc6bb80eb02ea3c6c03584410122170c6c3417580c635d416a80bb004a005c20e80a50b56171414b8d73008a084c13a823f0e0e1c2c837873d04b60c14198839706c904f66e280bb004a005c70e91c5066e04f420e86810b8218740528d34827b0eac1dd8dc500c6005c0118681092a122c30d861f1a4a34d46938d2b1a623984338860501d60b540e4833500fe348c2e982750fcd041e035801500ce03f4048803f020e05d421d8dc5004a005c011823d1c3a471419b83bb0d02498415d841d08ee187c730917901be110403180571b4636bc09e8d928577037c220806300ae17042e38da31b9e36bc6c9847d027908f6220843b004a005c6c38671077210742e0823d05750ee6266902907bd05d60358091002a041c220843b1b8a05d41dc841108da47146c3867107bd11b6340866f066e0f7e220925b1b0d0ee621d8175004a019c0358091002a041c01f84411b8a03f400b841d0a5e08f434082bb066f0efc70e42bb802e10ec012841d011237146c385c51a7235cc1678d77053e21e426a8872847b16ac03c84410876371403191c51aea361c2e281411ae635dc10982d504ea0a7c11f870720de1a64212825c82eb0334012848b08dd0506679836a827b084c16a82751a8a3bb436381452345041e220843b1b8a238c21d853f0ce219bc6c391c50d0100560358067012208f40a0813d02ea1294266843b1b8a05cc0318015020e367c6d184db00fe19c415d8d391b290aee03181731aea06f40ac80fd00424294830908905ae1c0c6cc81f3032606549178d6a802b01ac0338091047a050409e8175094a05cc0ac80fd00ae14c429b8015037a03a426d90a50fea243c8448f0920c21c0c16a81f7051f1ab433540158876238c2528dc501fa015c6c08d8700fe0f4c89b8d371ae635dc022821301d60b5400a90610efe072c0e492391b0a35ec3438d8882eb491421d8dc502e6360c0ba8dad1c76374a0bacdcd095601fc0318da102b20a3a09ec1410876009400b813d0a62106a09ec43b02823714048848b1a6e0504246843b027a08f40ba80791a66136c3fa41758282123423b843b027a08f4048817300d6019c0ba8d831aee34842528d8701d60aec0e581c31b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x328e6bb8ca50aca156c6514e0d8cb23832742cc7b0aca321a740c3010d5939ee2ae85631805205630d809b102939be30d801f013610546a84cc79cde331a73bc2ff054139d618c865f067139c62ae8bbe9cdf158c2ae8ce0998f331c6674e6d85fa0e6a734c5630aba31aa733c081010e02e40639252998f156c6634e618cca47b43ed4e5f81ea410a728c2e1066a057407191429c77136426d8b969b6f38ec6db4d678b3a189430a449f9ace127a725c55b1735391e26c86369c8b074c0d84e3b8aca156c5d44e398172030c106924c9a7b407c2388d3d0a55389e26d8fec9c4b06c40da80ed04192fd62b2855b17e935466a8849c9ba337445aa4e1f87d200ca70bc565197d38061ed846e9b03080c1e3464582623602277c4ef0c8a3802418c3190cbe08b44184e1384620ca268fc61b1a3d3296660855f1949383e08f90b69c0340f428a4dff9806157c5fb4dfda02609126eac45909d537462af8b449b9f08c46af4d7f9afe158c2b38a549aff33342b58a62998b35fc2b1855b198935fe6bf8ccc9b9b0f6c2394dc98d261a22477c8ef0cd532ce6e485650ab632ca6e4ccdf0abe32ea6e2c37d0d59370e11d823714f532d665a855f0ab632f265acce10aca32d26e0c5a70ca936fe11d8237150136ee6dd8ce10ac229926ddc55b0ace29726dbcbab0abe2efa3d1c64f0f4536c60d285149b5b2f042ad8bc69b5336a45048561177d36a62ad8567140d3016603855b1809316662c8c5b0abe31aa62cc55b0aca31626d2ccb70abe336a6cfc55b13bd28a6514855b14551e8e13385fa8b6740c43d1832d1b3e16ca6d1c053083936861188aec9b3f0fac08f851490df21bc1974a0d979a159c5064d9b9b363676525856514c9366e2b68567197936566ca85650ace291a6ccc56d13c1365665b856d14bd36466c88bab0ada28226c8c5650ace280a6c4c4f51b0b0154028851497f72fec2ad8bfc96932d242ad8b4a949b29342ad8561149d2936660856714991ab635686669b0748944594d6585f63592538c23b046e29c26bec56b1af9360610081b69aff15742b18cde9afb15742b18a588fff0c643ff4d7b846a3fda6bbc55d0ad2158c6574d7581da02826b9c23115b935c62b18a168ebf1d7c3e94d6f847635b62ca865d1fed35ae18c86610c8d23a62e885cb082a23a26b4c0cf0409359e04482a68e871d0c7f84d6583c60e826b1c1ed03d225aa6b0c23b1abf0c641944a419abe35845208565149d35862b3856d1949357e2b485630ad629126aec04d0145356e17d82c687cf0f9c2d44d5987c212fc237474386321d0a6abc4b709d535560f681e91385354e820866a9aa311d425b849e8fdf1fbc516493183da24c26a7c02f08e9353620991e89a970dd44234d498f6e1e8c459482186fe20826a2c6930d19350e2ea85d09a7b03440ab4d3b805a00bc14a80d308e9348606780d11a4134e608f90b49a6b1d4c699c17723bd34c62ad8c629a5f102474e4d2d824a0caa695ce9d05f613342364669a1c619a23e0c7990f8134a60fd80d49a4f0f9c23a4d258d2a1a22691c59f0bf5348614a803108e9133e32e84cf1119347e20488449a2f03d42754d0d8e8619aa684c7d70cd5341e70184748d9f17f43674d0589b618da681c5970d0533d60ab852a91df49b43ea48e389fe195246ec4ff02a614aa45ac153110313fc08e487980aa092a439d1f7074121a600f824a909f008c0658294909b0c2416748478cae47c241cc0cf041920d67b28ff0904322047f8481b882a205e12185ce902b105424f47f980b6421a3f9c125024e24aa3f8c2e706251fbe0f5899e8fd307bc48f47e3823200ca3ecc0bf017a0a5401681888fa3470429547c9898648d209ec0db02791f1e0728e948f7f206441747bd80ba48c23d7c1cb0f7d1ea607287e2847b133411e479381e646d23c1c0411a891d160e38e128e7b196c45d473b896648da388c0f724551c2e06f9198850f0b74143470789561f62380c1cd0fa11b8e16f87c889db088c27641ad80aa06b236fc2ed20111b7617b920e8d93016c3de46c781b21eba301c6950c0507e60ed81f880cf178c033428d85e20a32359c6930d151aae238846f09ea0f6c28a46a98bae0ee234fc4c905e6035234ec11f065d1a6e2fe851d0be51a6610c826a8d0708dc2d84603871a1a2a2e1c2e904e11706016801b0495152e88e8001001a471a276c34104dd135610c826e89a31e140068428899f4774334446d8c7a118690f866a884b417403943ef875648721efc299228d0f5e26182f30c650ee6738869a866f085c6fe42bb8afa231211ec44107dd083e43b863883f3046c2a541ad8552171410d8248835313d42a941a783b604fa0cdc65507ba05f62d3803282eb17947144107844240aa07ec113215902460438061069a411c32a83e7006501ae10083770d2a0f12033c6490c9e411c01cc2e904d9009684a8428802f175c725401580c20054048806b0876032405d8063004a005c083803900ce33d46ab8d5302e63b9419b8e1d040e03f41cb83bb0326359c6ad8ee71aaa1a0485485c11a0a347a033c0610876033405d8025002e10fc220817d00ce139407e8ea11dae107419b8f4880cf10ec06680bb09d610ec21f844100ce05f403080fd1d42125419b868080cf10ec06680bb09d610ec21f817d0882018406480bb00c6) (ReplayFast.packedGroup 6 0x3dfe018802f1efd056e0ad8de68ee71dcc366492f94c224bc0f78a2ea0a7167c2fe85ca9fbf0884177826a9f5b38940e881b09f57003400990169f530f6c74d433d80b6017419e4fa585ee09c27bbc10f02753c562d284350bed21de7ee852a87e7135c1f9863710ee16ba39cc0eb094e1ce2199c5970f361eac19985b09ddf01547ea4eb38afa470a70ec059220921060428081058a21026d5c5e9233d243e04282ef01a90ece25583d308510e9e1d983a70d01242e0e5814c920b038c03a49018816187442248d58d7a01ca0f8c0e103e2429c03948cf887e3f7a45fc56300ad22ae0328061112713ec2be852a90b719441aa462ba07e0c6c277864680af015c42d43339dce08b414182c6819b17dc328835880af015c449801511aa03342ff8901046e242c46687ad0e9242c445f40cd819a243c449805700ca018c2fb8eef0b26240415cc2371e21033600a88d500ae019403182b90c0215c419985f680af015c06680cb0c65015e02b890f002a14cc46a405780ae18ac482865d0cce1f4c3a586031156492c4678339064222fa467c05706fa46423fac61d07aa173a315c01511aa018c03285f90bfe240402b85fb0c06164c455865f227d015e031806500ae348c48085f9002a23543009137121d015e46783030176032c18987f5120a3eac3158dab121e183432e86670fb61abc02b4dab857215c46e4462b920a02ec065831300c6233c1818f770c4a242a02bc01506063eac032806100ae094c8a18f9d1b563acc7d684591c3a115c3158fa91e2a3e9407281bd02be00f482951438bae18e27d5c06500c63ec47d585d71ee944fe2b98892a26f242c2cb92731e2135f61148294949b027c8df48fb9afa293240dc61f10351e0e30d88fa81bb03743c1471188a21c4241dc6931075416e30e905aa253017492f505f85ca417a784c05d1e11420e02d90828f3f016c3cf50938bae48e4849825ea23b110c01e8072a22b1c5c35e8071000a09723e3c15f0f8e110480c81490022000c8e3510d80f6232a883c1671fb921ce43990b4a2030c2418380d4907720ec34450f78c621a2a730c3031cc143b609090b6a1cb11a42a850e385da48b286dc391071e0352866c2cf059a0c1c14a484d81262132864c081010e1272855c083010e155a854c15306a942467c488e2a10f194c1a9507f8b4210142e450778ba2172c2d0841a9d0b3a142b1856918fd419e27a84f90e9d418e42c81311c71416e2d182410b9520e605f8838a0af073c3a75049830a04ac0da5041864a1d3a6e2d2511f4600ca6bbcdc51aed2a2e2b28a8a9c7f167471f4e43850a0a8269fce431af2492469f503d89e6066a7dac2311f6940de14c839aa057101427b8514985330a461e855f185530a62ad85651851405633c81b69fab021c7ea500f9652158c596500d8aca315a7fbcf891d413d8e0c28f6285230b9c1484ff5850a0dba7eec1d70226055a7edc1d90e9d3f5e01691d49fab0f6c0194fd385e20a52144c61105113f0e0a7904506a63ee617a826c9f6b39b48fb90b09f6711ac24b4fa38a0606147d18fa79d36155a7d1c5510aa611bc0c290148307060c2a94af98bae2be279fcf890ca939663cc86149b2f07bc8694d8d9b2e363472c8f3e9f3308c413e4f8f846242c27c4c3231f113dbe28d86549b2f365c7b74f89864a00ca7c3c2f704d93e1602e916a9ee33dc47124d9784f609d46cb4f8389fe0c9432a4f81813e126a483c9070a7d3dbe7b78e591b4d3dfe19383dc8a97017c2a54f7980a604ea088c1550a55043e08781110ca93dce06080d1041934a60ff8d289ee307540d8416f836605bc0da4f6783b606ca1f4c4fd07d13d9604981b29ec7140c2a94f5785da1a2a437c23b10dd16d62da83289e932e1c7a2c59711413cee141845d0c313cd62cb86129e63130c7754f2f84763cb668686431e213cae11d8efe841f08d41074f2982e20d9a5e1c55b178534f675c8d3c9e4f15945d84f238caa05f62d2817c9e2f100428a4d7b8b2e35ea788cf030b612b662b18ad899d70c047f6858f07413356675856319a93c3e39b8fe69e1b19442f94f0b8ed61b0a781c79b0a1935266a48ee69dff3bfc33547ff8cbe1ffa780c6651dff3fd44664efd9b02035277ac55d19b53bce5aa855d1695083e181820f11993b0e3d687a70ed21f0c1cd8ec30c713bb656a855f15c93bae04391069dd3158c6694d2d863234b25a4c56316913b9e2cb86149da708dc7694737919a1cdc3d64ee58ac6156c6614ee18ac6156c6424ed5846a24da769cd5f10da2332768c23b1d9f495c4664767a25218f2330c767073517762b18bba84ab1674330862504aa17720b2c16502d206c2766c04b02753b2e17b8e189d93136c23647678d5e1d9a34dc59f0d353b1e17991909d8b0c0c2364ec38c460df43594ebb88ba412255cc30105fe2ae275cc4c108e13ad617f86389d5f13f432a4eab89b239c617f846c976739c42b1855b176529e61818a789d530c0431c4ea7881e1732752c67707912e9e2b18565174d3a7e5da8569175532b66568e9e9d4717fc2fa4cad8ac632b2750c4fb0ca932b62b28cac9d3f333c2b48cbc9d3713042374e898b3e3a2274cc6230d113a561188aea9d1b17cc17b826a9d17167c2e64e89886617ca738ce7117693a1e0d881b501da02926bbc14f06b1329600e80310835)) (q (ReplayFast.packedGroup 6 0x9b296bc0f31bba347407b8df101ae1f1a96ac0d71a3a03dc6f880f31bba4adc9588de0a5a733f425284a71bda148c6f952b780fa057c0de82db04ee1f8493a84a7095237a495b8df2a5a305640af92cf82ae3762895c2d3053244ac18240eb81d63472966d2a31fd24b2e2f38df4a593113c6f852c7801e09720adc331068a0d3c6ec815b20e54b160c98188a58701f416e9098a58309dc95fcde7069237828ffc3dd23fd4af60318cfd227e01c46ef8035043200f401983dd1bd54aee6f383491bb14ae631a92b78d0e37da075d2ab1bca03ac13d803b00ea1adc3ba92b71bee130c1d98deea56f18d46f252b5a42e3474955827b00764ab2959c3a91bcd1c3616e81890da21c346ed52b199fa08941118518a55f18d46f852ad81ca01d2955c4411a394aa61a48de6a54f1a646ef52a59fbe4a8e1a28de6a1d301f487452a186624a7e6f183151bb54a7628f8dd8a53709e468e529981d60b8c13c8e0188821aa2242c4851c014a5e2428deaa52b3764949c5291be54a463c98de6a51f09ec6ef528da12a10ba943c16d1bcd1e4e9438ddd229e05a408987931bb637940e381c51be637a41f7928b8d0e485c944c6351bed4a1e0dd8ddb02da3f723c9cfdd1bb606ec0e28ddd0f2637a2942c5d7079a12cc21848f391e642ca226c44d02e94a0e1bc8093036d146628c86548a47148c82350a381c2428a940cf8906a53a3e9408e8f08fe37c2940c48308f237ba386c727050d1b86370870ca4ff08dc579527da47e48ec166527b86d60d4a93cc011085149ce7b08f7d04ee36f2937cb73162e08ec603526da4de49b2938c5630ace2772937d26f03de07ac4eb526f957607a44f0526d928e24f40f6891ca4d704640c45269950e29c455e4dc7888210f46e348bd8c3622f2819cff120663faa800c081010643d245ec411219122e645e88b908be231a472d25111c34004472855b11c140062af856511ed396630f90008e5f390c1428e590e5d499e12582c4a4cb186c73384092191498606280c3076e0e5292fc5d30861107e289841ea4b7219c4208285109523a630d88e8a4af00c40178326a4ab186c2e443d588220f543c14a1f859a0b3c427c84f2245286e92a8a1f0ac6286a92ac5670ad630ca882c02f0a02155c8828550a4a727fc34189d6944f318c2b38a2694af295c2b18a64a497159c2b18a509dfb0de477e5249a49230f42b38a1ca49315842ad8a1e945328a42b3856118d54916200846b237d205e30e8417102d48de166923581de028a86ec5a304821e0a68dc57d0d11346667d8d191a351b1e86e86c69a33110468c52338b0a44ce8998688a46303948e44dc395222f1c11a8b0a9b43370c6d08b5ca457190c1944efda2023bf2912c2d504b94876009825c8edb1dd43b6520f8d8a023a688cd15089a3442901c0f3059d47de072911ca3eb086c77751118cb2196c88851f18cfa34a406a80ef036d47b6295852d1c51475618d91cd850a0dca8e5c5f50bf610cc30751c586fe3fac1cd8d5b8506356a39bc7371c850cce17d83328fc7196c80043398672270c4a387e312d6271c19c89c3119a1eb43a491d4a2e30c0476147d18fa21562787c2851e1d26ee11a88cc834f155c0d3855092b30e6c41fc623107d207600e91708fc708dc4b5463b846e3cb219cc057103a18ec19c859f0c36172420889bb0fd6105420186590aba26fc27d82bb0caa404c3f1463b8672167c8e591c51392251c4b5863b12f60d9c8e683191f421f543ed903f0d5e384c31c89590c46416c85f85f48c77015c40e863b136a0ce42cf86590ad247b44dd8655081614541928323108a173402880330c3a412a8f6c55f0ad226fc27a89baa38b14cc31dc9b51356135c8e5863b08da272231dd1cb136a26ac26b84e306723ebc34d86230c761f0c81f91c5061a18743f5822d12d64756858898ca397472c4ce8659128e0bfc4218958a39b3fc44bd51cb8606251a8e3c61d0b95471640f896b128e25ec18c8e1312b218746a5469b8d36372219cc3390bfa17fc279853e867317f44e489470b3e17fc8e2866b0fbe1da43ea903f0cb2195418b8339136a471c8e5899d12d634348e6822d0f0626ea8e6ce130742256419581e3023e3a0c3f951cba03a2564709896aa38f19648e343398b3e196432a83170bfa27244a385ff0cd61f4c3a587db0d5e1e044d584d708da3b1431b899d0c461a54301868b12f60df41c7865f1c320ce46918279084611128e3c2ff0606256480e899ca38b26ac30e861b12b226d4871c2ff09ae11b2848d09100653dd626490e29e8f161c346466f8d16188c68245d98cde17646c9466f8cde09e413b8f588cdf3d1c13d8f74875b19bc1d651b5860629da0fac58d03e9468e28d8e18a33719fc0d94305a27e09ec18251998cb61a02724c3cf08c639241fc40dd8ada03722e8c61b0ba1097e170825e9de301f403d8ef08d5312cc354518d87761ba28c3c63309921a328c1c2f305291d467f5837f0ea146067b08fa104ea3df28bec69521b61a328bdcaf7152a08ec5405177846208d45e7513f807644fa8b5c03b00e5459e7eb8136a2cb09e488a514da08e09b28a5c10f026d451e80991cca1eb0ddc0d941f1837a057c0f84305a1ea0c128a1c6630c1d44fe13d80709c0312dc70051378312429e00d90a686e30c841b8510583b60622853c02f0839) (ReplayFast.packedGroup 6 0x400380030076051c6ef86ef211248ec3bf85d30f6237b42f88df71ff312a41729098921737a40df8ddd01e6242a67cc05d1bc601f435b87851bce242e6f481c91bb206fc6ee806d02d233e2482c27912091de612c84cd1bde3a3c25184de8ee30bb485746df82d64272287c50f039a07046f48ddd2566464a287c44104b212cc02f82df00fa44e43c286d920321adc3bf850f0dbe175c6f0923b0b86377c198803b00ea4b8c6ec927912151b7e03e82df0966017c12c87788a1f017c12c86d90efe4b9a212d23f04da378c108828985be0a221dec5d3077a378417485c306260c3c1ba927d0c3a181c1ae8de6877b174c2eb8df70992077e17686328373416419b406d9a3a06e421d918d1be209640ef8ded00da378406884431bd637d48cf851d0ba617942908df31bee37648d1850f05c64b7c8868de903b2376a0dcd18d1be206e42538df303be094e28e8dec837334741298ddd231a37c412c806d1bc206e403d80010012376c0eb81d91bb237a40af8425237506e66fa81df1bda06e46fb85e51bce114c84241b9a31a37c412c81df1bda01b46f0805d0372143c17190990d7601cc001906120e5094e8c68df104b2094c0368de1037207440e781d31a3a37646ed92071bd201ec17083352242420c13c8de70a1e379436f8df684b3039468e42539a3a174c0ef8ded231a37c40368de100ba06e4068825325a610e48f783cb07b237bc6f5807f244600f484c877107f2379c6fa85ab22f1094e0368de105c209641298de91ff243841de52d383be37b4958c4531be915de01e8dea83bf01b46f092b11bb207746f482e10372075c6ed807b231a37c40e88ddd01d2077c6f9805d094a44e43b7858d0aed4ac68c68df12562377407484a525831f1c68e52b1a31a37c4252806d1bc2073c0e98d1d1bb637a407287cca34712c48d18deca54b40640a451a3896a12b46fb8def07c205d28c6cdf501a202f46ea50e1a0ba01da839c5211bb13fe60e981dd1bba057c6ec46d3889e47ba291c0e31a390ef60e981dd03b237747fc8dd880db01b40678cfd2346379a0a8d2a31bd1032695885e904d901b60368df71bb234742878151019101b697b806d02a23762036c2190442378c03680bd1bba073c0e98ddb1bd2379c1b6918d076b378c6ef8de5058a0a6453740c99bba074c6f481d51be6073c6ed80cf019209ac97b83311bee41cc25a82e50dda1b4c3ae80e30a4503266ee81d31bd2073c6ed806d01a2033c06480c30442378c1b6893b1a522aac2b389d482a3054468e815f01c201b40dc916b077a0ed400080030076420c6ef82d905be37948708de2876b057c03683bd01c206e41da8071001248f21dac50f00b201b40dc80e1077a43ec83c8ddb05ca07646f4406d80da34742878151a5ea37da0a5c4b31bed01b60dc80cf1a3a01b4892826d247e09c46ef92f51bc60cc413d92c11bee01f416f8de51bb2379c0a5834523420ed46f88ddd25a603940e79207210501b66fa8d1d00b206e405e80cf0ba6179c2f48df71bda12cc0368dd903ba075c0e88de91bb63774172807b01c247243688deb0e4e05441358fdf0422378c143829705fe0c3c6f241518192030c67e826725820d340a891ff1bbd01b66fa85e71bee17a46f684b31a3a01b468e80bd019e09ac10c8ddf04f63794189814b9a3a379c13d8de507760ea41da8ddc80db37b46fb85d303720cc40a586ef0efe10bc218806d001a004484182e505be4a946f452f7819e4b2e965826ca5eb4bd46fa521d8ede1dea287d21d0a1e377290ec0cf19fa057c6ec8de7243a37848d1c349234548768b5815f1bb214846f680e1037201640ee8de905ca075c6ed807b21321c5484a92f70e7610c4037921ca5ef175c3cf450f83a2143c6ec516b896612d482fcded1fe714746f9479f8a4237b2291d05f1bc9143e0af8ddd1bce37d406880bd019e40246f286351baa37c21dec3311fbe378c16f807d019e09ac10c8ddf04e234743f08df5096617a46f643b59bea34740708de9037202f4067805919fa148c198869904d63f7c1388de71bbe007401882250446378c2e985e90bce09ec32a8ded1bee379425992c323921aec6f5916b087611046f8850f23420ed420d83bd1fe60c3a291cdf51a3a03846f480cf19fa4bd46fb82e50f3e37b42f4826d247e378c291807d1be612d43fc52f581a2033c2f386328f3f06e417284b30f3e1fe403e800d1bc610c42e9923e9ff342346ed43059a3a37a41cc82d701c21a646ef8305052e0a647fc8de2a5e744fc6ef52f19fbe01f46f152ef85520c3a369c10500f606e406786d2a5db0cc413552eb85be37dc1698de525964ada952d2a51bc54ba616b82e51bca37dc07b84bd22354b9e2e99108a5cb3f7c6f152e385d248ec13892c11bbd4b861b68180a5bf072402d8335211e42648408715001e0982847c0090016423a96ec07d042e4a6c72b4e0985a20ba41758de11bd2085c19a82610dd63822805cdf7017e12a425984b51be237b46f9843320154b6e162829904f629ca96cc3990f0a1bfc36b875d06620d241c48dd91bb6057c84190a301f64b1296bc1bd037e4b566ec834f1bd14a4e07b8df1094a129c9498deca56f34740798ddd01ee37c406b80bf256e378496a92d304d943ce82e90f2a5ab035c68e80f71be203cc6ee92b71bc202fc96b8ded25aa))) (q (q (ReplayFast.packedGroup 6 0x12d40af8ddd242e13aa25ac5230ba6005c6ec912119fa45946f092070be204646fb8ddb096a44321dac5bb1be200bc95884390042009c03683b501ee1ee43b8900a8b773fcc12c802f256210e42e984ff002e376489080fb19fa072c253908100f6423c6ed8de10232481a2bbcdab1be914a629480748a8f09e44828529800a096a213c1cb1fe50ed600b8dd900b6448407d802f076a0ba417582e71bc237a46f181c900fa41ec84c82591be2113c21c85d31bf21bac19b43b5802e376489080fb005e0084013806d19fa035406b80f31a3a37740af81bd028e420c80c807b00021af46ed80730232046c21d87e51be90926174802d25d905a689080fb005a420408bc33104dd044e192888081c71bf43ae872d0df21c5410b8335050e096c17e8388802f448407d802f0226376c03d80e30a8e005c6fb82ed05f20bcc17b8de51bd2378c6f0852306da017408b8ded0a5237cc3e48def0e8a12b4834411781c6005c6fb82f71bc20bcc6f1821700360bb46f2929b1bea044c6ed82f91bd20db408a8547022e03ec0168cfd076a05a40c086fd0e5a0a1c14b85bb049105a607180171bee0bdc6f082ed1bca4a6c1798de302d2085c890825d1a3a017429185470226376c03d85410bc21ae436884ab094a109c6f78df1120a40142bb45e18a82038c00b8df705da0be408982f31bb637a46f1836d0036379417b8de125360ed410b91211bea3474069802f005a1c9c384828705160a5c12484750b5617146f78deb07a6117c21f803d07f105a607180171bee0bdc6f0805d0226376c17c8de905e6378c1b682ed1bca148c2a380d300f6448407d802f0e261c5437b92e12131005e2a380e30226376c03d8117022a448467e87011bca0ba43b780171a3a379c6fa81690bc237b20b4cde100ba01b425986d104b203846f88ddd07761b7a00bc76f0e26038c3808de505d2378402e81131bb60bac6f482e71bc60db410b854700f6448480f86d11e9637b42eb80171bce347407080691bba05a44c84f4b81c61c046f2811305d6045431190230d211dbe0898ddb01c61c046f282eb1bd20b9c6f1836d05d2378410b854701a6448407d802f0e4e1bdc14581810c224b4a380c7011bc2379c08a8117005a0d248dd826e8e034a6c291851f1be612d42a3805d0226376c03d91212132425436b90590a4237b42eb85599e96005a2a3c1130377376c0e386fa81c71e7c2a38df70ab2009c010806d01c6035406b918d1bc2044c6ed807b2242175c25987011bba06ec8ec8f528e03035c90b92ab0d5234722a3c027004201b407180d501ae151c6f4918d1bc201740898ddb00f6045c890802f0d0e37cc0e392791bde12b42a4876f2271038e0718559a31a37842a38de91a3a09e46f391971bc9038e8798de30226376c08b80e31bda131425f84c71be615646f7907d1bed038e8a98df1231a378407190f31bc6128402e81131bb601ec89087011bee13242618df31bde071c95591308e03085c25081131bb6448400b85d70e3643a43bf81c70e0237cc1e984c11bdd454e07190f31bc6128406085471bd246346f081131bb6448401384b922a612ec6f68df71be6175c0e390e881c7151c6f4806d04b237c468e80e301c237946ee83af0dbd1ec68d48de68e031ec468e46fb8a3e37ca2a3c1131bb603ec016870124461bec2a384c9098649f46f952e1830212ac969c541259711d46f74547a4461bec0898ddb038a03ec017802d2596151c6f782952022378c2a092e08a8f044c6ed81c524461bec07d802d052a378c1b6854703014b2e0898ddb005e045c91186fb01f600b46f9927924fb37bc3a2836d243949e62a98474a4471c0439581131bb607148c68de100ba01ec08b8115224200bc89c92231be649e425285291bd949e60178115022e1c040898ddb038a01ec890918d1bc201743959139004e008403684a1244637cc38b802d1be244d46f28d1d04f218cc2e9909b2439488e67e84a7096237b48d792c91c511cae010802700da035c12c80d5097a37c2380c1131bb646346f08021004e01b46fb872b01ae096406a8df1097212ec25b8ded1be637bc2a48700a43b0a546f14701a4724874380472b9bee044c6ed81c506fa46346f0805d00f6448407d802f005a0a546f1821706da1cac14586111bde407c89c86fb030215048088690a03f045408984b5096637cc8118dec8e5701ec89080fb0e561c9c37d86d1030212cc25785411bda407c6f7518da5524632903c5ef0ca946ee67e86550bc637d28c9c02d04d94636016826aa2434484168802d04d644848c68df705ca05428c6d12105a200b496551798bda1952890cde105b6378c16890f3805a0a52856c4a70ae203f46ed85211bda11048568def0a920ecc3bd876f8ede15e2856d0ad005e0d1c07e90f31bca0ea43e48dc906d143ce16c87c91bed1e4e0e68793068e37a2870c6071be91e8e19187a31b81437e25484b3095e37c46f68def010e1ee2857c2ed01aa0c4c26488b08eb737740de833101ae02e46f282f700da057c07c8de7068a37a49748399071637d43ad85e70d764494979509d82be06f407d8003240e4b1486f401183921aec02d82592586378c35b8775001200443c282e11bc2347491f85d30be21ec46f650858392057c37790f300cf096467e8073088237b46fa80670a311bbe0e4805b04b2) (ReplayFast.packedGroup 6 0xbdc17c8de11a8e37a200bc02f04de37b401c8ddb002e128425884ab1be637bc2a68474802f00e46ed80171bb2448407d8021004e01b42138df3015205346fb8181099203540a88df1242e1b546ee8de51a3a057c0a1415184de37b4955814d1bee109c6f981511a3a005c6ec912100b602a42ac818122de07240b4c6871bd105460a68df702a237842138df30042009c0b48ddd1eea347413c8de482d302a42138df30ab209bc6f68017258237620a6c4271be602a42ac80391bb609bc6f680171bb200840a68de50daa37c40b492c11bb905a605484271be605346f280171bb205446f08559224209bc6f685d7049105361378ded02a237842eb84271be602a42ac80171bb2448401080272536038c0de8ddd2036347494c8df0815305446f0826f1bda005c6ec912102d202a42338df70bae4b7c6f482eb05e237946f1929b0c6a426c6f8871b0efe48e49428def200a37aa054c0d302a237842138df304de37b400b8dd901f602a412c85231be237941f782ed05ce05346fb8de30dda175c0dc446782a2378400b8dd9224203ec17c82f31bd2378c0e48335225d05a60a88de1084e37cc01c8ddb002e376489080fb0a9a37bc03f816908ce37dc17c8de90392444a233c1690072376c2138df30a9a37bc2a081511bc209bc6f680171bb244842eb92df08ce37a430882f11bc505a606984271be6005c6ec80fb015209642918df11bca0fbc17682e7029a37dc6f186e70f0e05a20a8c1510072376c08d8119237505a601c8ddb04de37b42a0854d0e0e37ba0a8c15105d2379429180171bb20bd46f481c905de378c03e816882a315e41378ded002e376407d802d1a3a11048c985d3085e1dec80c826b066237e40a84579884e37cc2ac80171bb200840138df1203637740de8d1d02be109c6f980391bb609bc6f680171bb2448407d90610a9601fc21f8def1bd6153480245598042009c03680d704b2035425d8df08a9301f48608de2884f005c13785710072376c08d852a84e71ec46f44249a5be37a46f383a9218d0606016807d2439044e2eb929b01c747647d58430807300e40898df7002e376403d826f1bda4484010802700da0bb439580e301aa03cc07b8d1d1bba37c40af84a51195038e0898df7002e37640e1807b04de37b402d91210942130c25e86d91bde37c43bf80e28073044c6fb80171bb2070c03d826f1bda016c8908de50a46060436c877f0072130c25e8def1be2038e1e992ab085100e600b8dd9022637dc6f280e30072378419a8de90d0e37cc29181c3224201ec02d81810db21e4401785790a8215249654181802e376401c8de101c60cd46f481131bee09bc6f684b1022f1a1c6f940e39bca038c01c8de104de37b400b8dd90042009c03681170942129406a92171a3a1ecc6ee41179bca148c12440e38a46044c6fb80391bc2005c6ec81c304de37b489080fb005e034c17c82f31bd2378c19a836d01c64b8412441138072378400b8dd9038609bc6f691210bae12cc08981171bca148c0c08d1d066a1b746f44117822609bc6f680391bc2175c00b8dd905ce38246f1411384de37b401c8de10bae005c6ec806d022e09cc29181131bca0cd46f486eb1bcd09ce1378ded096600e46f085d7002e37640e1807b00b6448436b86d920b21dfc1398de525361562139c0171bb200e46f081811bce0cd46f4811700da1baa0c0c26f084e37b208bc26f1bda12cc01c8de10bae005c6ec81c300f6448407d83312102044e1378ded002e376407d8021004e01b406b825901aa37c425d84b71be61ebc6f74039805a0604089852300723792089c1770302044c01681170491044e1378ded002e00b42598df705ee044c1394181805a060417a85bba54609aa0c0c017005a060412c85231be2379485f82e923420c941a98d1d077603846ee41818ba637a46fa85e7030209bc6f68df7084f12cc124c0171bb201ec0e180fb224242020c0c26f1bda37dc25980171bb2070c03d805b224203ec017802d066209246f2852304d63f7c36886d901a6378c37b877f06da06042a084751bde0ed61e9843084df005c6ec8427002e37641da86b91bc2379c19a8de91a3a16ec13785d30662448403686dd0dbe3794375c3a907291b7e89085230b7609bc2e98d1d04f243a46f180171bb20ed419a8de921e61b7617582f11bca378c291827921d11ae613785e18bd237d22ddcd1d076a0cc400b8dd9005a01b42f085bb02be45ac6f38ddd1bee1b746f083351bd20be41d583948bc309bc1da80171bb237d42f485e51bc237dc19a8279095237a46f287b11be116ee05580b304de174c00b8dd9224203ec8529019222a37842f8916b1bed12d66f4920b1bc50fbe00b8dd90042009c03684b484df00bc1f7843904de4b2225ad18901ee37a488d83351bc109be7f98259002e37640e584a71a3a00bc1f784390876005c6ec912101f609bc85290612032000446a426f876a0cc400b8dd902be379c6ee826f1bc20cd49098de884df00b413743ef876a0cc400b8dd9224203ec01680d30182128426284bf097209cc6f98def1be237840e5807f04b20cd46f48de720c205641f78d1d02be37721dac0171bb2448407d83b50942131425f84b91be637bc6f881cb00fe096484043b59a3a0ed46f285bb1be200bc95884ff0872005c6ec80fb0a3a37cc0e5814d2032)) (q (ReplayFast.packedGroup 6 0x11566f38de52316242a212c3bd1bc6085c16d8d1d1bce0a246f882591bca008c02c80d30942131425f84c71be637bc6fb84250f26072c6ec442580fa1b5c3968424877b34741de827708cd0ef61448df104b237940118065004a01b46f3845522460ef425084c5097e131c6ef8df31bde37dc109807f1caa0b8c82c85c3202d11566f382891be209646f2802300ca00946fa8d1d00b201b46f1807d05b6426c38a90590a52115406a84a1098a1b5c6f985c38f26381c6ec44559bc6021c43284551bdd14a66f1807d04b2347402c82ed05d637dc6f4890b1ff111562f2844d9bee184443343bd889a3792144c2891bc9082e22a820a8047008c144cdf50a5237520dcc43b09d5008e2948ded004a01b46f880231bde06e46f180852246446c6f085c300c2376468e82890f520b8435c4289837a07241de41b99bda009468e8df1004637bc885877d20b20a240dc8de105b60cdc36087a90da30cc49488dd8837337b40128d1d1be2008c6f7910b0eee1e1c2948df500da06e488d8df701060b7c30887071bb61ea40bd88c68513008c6f78ded1be20a248628de08513009468e910b0eee1c9c10b82db0f521ba46f38df712160a2417590ee804737b46f884a51a3a110412c8529004a016401185c31bc60c4c6f382eb1bd2242c94692c28b8701b47c99122804714a40368087223637846f680250b8637dc17680d5004601846ec921d0d83129468e825900b2379c1d48de912160cd49618715066d170e2528d1d088209640128059002e01b417185c304ee377c6f383bb075237746f481bf089a378c67c92c3212a1c5421586e3000e0cc496880728d734acc6f445c39a3a096470045bb860a3772294c0d3061e12840698d1d00b2005c03682970a5219fc18982af057a378c6ef807d042a379c80483a91bba06dc6f480e1037e1c32294c0d3062633f46798de68a1f110495643bd8a5237a2012c50f1bc2174c6fa80250dd237dc2eb8ded256247bc1de8df10e2211248df830c877b00943f883bc8af34b446ee43bd9bea00943748df70a1e37842eb8ded0ba64ac48f78def1a3a378c1de8deb233e034c18943bd8c221334257803d08863a3c72485ab0c1100962878de10ba637d40129195061e37dc17585d71bda4ac4359860c804b37d42bc802508a637b2012c5790a1e378418385bb0ba637d41de8df3004a1ae487040259be2129421d8259052e37d468e85ab0b86377c2e282a91bd6378c1e6807d256637a401287bc8af30c1c2e98df50c1a15e46f683bd0d734acc6a245c384ee084c01d92ad047e1c3c35f45799bea174c306806d0af213142e184c71bed170e3118dc88af301942bc80d48b77174c6fa806d015637dc2eb8ded09721ee42288579805610e2287c5d31bea0ba491d923f0a1e37c48d0830f06ea0b3430e84590c11143e2e98df5247e378c03685791bee09cc6f68d1d0a1e0ef46f9457985d223b406385c300c642ba139c2e904e515660ac81568a530ebc6ee44679bca377c226c2e725dd109e16c9098884b0c3c14b8288876b129421e915c84df37b46f082d500be096425086351bee130c2648def1be601fc1e992ab20d6005c03681cb1bb234741d9877d0efe416436080770a520564137438983823772075c2fb043203ac6ef42dd8396073496a4273819237d2054cde70712379416e807d069e0384198834904e637646f887f901ee0ba403684a121be446c0548df687130b74141807d069e4b5c070833100c6016400b806d05f60ed413d8de71bea377c1a492d9043237642508389089a01cc2128deb00aa109a226c4a100c6005c01a803d1bd6109e7ea8dab1bde12ac6f6438987320e22212c43b087e468c82f4389802e01b435b86bd0eb21c141c483efa1464b146ed43b5869e4b5c1988de50a46005c03692a31bd20e641da8de706920d046ec92bd213a48f21dacde91bc6020c6ed836d10950d3e0af92ba8617170c0798ddd01ee37c4182cde704e70cc41a48345068237648428de884df0cc40ab407580760b6429186a900ea378435b80630e4a01b416c91f90d52378c4878de0830301fc6f741698bca18ca0a8c16d060a055a055c1691a3a05446f28df51bce06041378de104f20b546ee8523002e01b467e82730ba617942ef8ded08b219c430780ab077210fc6f585c51bbe084c12e906f0d6e44fc0af92d11bb20c161a18f6e815702ac6f98021253909ce6fa91b31bcd09be05f85e704e20d243ad8dd8849348bc6ed416982d237d20dcc2f70bce23b20c0c0f502d312f46ea415b87b211320a8cdf5097a33f407b82ed08b2139c6f380f7234233cc30f830e829b0ba42dd414385ea05346f18143019237b20a6c4af247e1dd42e985e9076a37b20a1c2f507a61dd439284af0c22050c8fc8ddf24be44920a1c4af0ed60f4c38385410eea379492f82f50dca1c9400b806d224a170c2128ddf069e0a5c6ec92b706161d3c1d78ddb02b6377207dc74f1bb5032e2288df4815712c46f68451234500e607b87708043377468e815f004200e46f28273015602d40318de11bce032c05d8cfd066a3d0c6ef830f057a34da010c0a900da008417691348153005c01480190056021c6f78df5095637b42f284511c8100e603180391bc100866ee8d1d1bca0084250806d01aa00e46f086870eb63474010815f060900e66a381688043) (q (ReplayFast.packedGroup 6 0x48042c684df1bd611dc47c8778801b008c00380f31bba03dc6f880d71a3a148428f8ded1be6110425281c100ee00940ac82e11bce42b46f440078f3e37940308de105aa347413c80070d6e1dd4837800d00c606e412e80130859018e00386b70eea00346f280611bc20b5468e802304f241bc00b8df101f21294214801304b60cc48a78de6801b001c35b8de500c2378416a8d1d088237c40dc851f001a37ca003c01700da001c9438156800f37940308de106621bec16a8d1d04f2008c25880250382377490b92ab0a1e151c00391ab0e35009601180d71a3a016407181b91be211040124061802e01b494392a902ad00968b780010a1d003625887750046035c68e8059085e10c4220800d242e0e243c2402380c237b429080611bda01d40128de3010a02ac6f880611bda0194011806d00c60354179928880c7008c0308ded015637c42639288804b02ac6f8806300c237b401180251bc20b5468e82790a46016403e90e92132174c35d80fb1bd60f640a18e292511050e68e8023004a378413c80ab1be21aec07d8deb00c2112c6f640fb807a110c95640ab815601846f684b900ca347401180251bc209e4291806d028607349058de301f6174c2248deb007a05ac3c486bb0e2a01c40a2905482d706ec0308ded097203ec2e98439079605ac6f78df700da01940a181cd2416378c3088063224e118a0bdc1bd1bb903ee0b58def1bee01846f684b900da01940dd8143039a482c6f18611004a378410b806300460b5468e8279002e426c38987270f0e0a2c273847708ca15040bd80fa828705ac6f7807f00c237b425c806300ca008c0128de105aa347413c852300da050c874820b0969050e01180251bc20b54291816b1bde01fc68e805900c61b643c58df700c237b425c81bb0ba610e41e581428417018c01180251bc20b5468e82790a46016400b806d202e1f9c0028331066a41e42ac8dd8839b37a40e481cd252906ee03080cb1bd905ae0308ded0da6174c01280611bda008c0b58de900c6378416a852325be41ca0b5c0611bda12e40318065004600946f0852300da482c6f18df508a247bc2e992dd022f148403ac51d1bb2072c6f94063894201846f680631be6129c6f8844f09d5018e1298061822e005c036807500c20cc40318dd902ae147c0b583891be5018e03a806100c637a403681bd1bba379c0b98e6a828b0cc400b806d02b20514967406180c237c468e80230a4600946f082d504f206e40558df7077210fc6f58df5212637bc25b820a8373175c0894117895612c46f78df300c237c425d8d1d022e10ec21f929709c9045e0308df1004600946f082d51a3a09e429186a9022702ac6fb40eb84f20cd412f871720de406435b8df90006241203ac023004a378416a852300ea37dc259811280eb01840558df080c3108c01180251bc20b5468e82790a4601b494c826f088212946fb80751bc6021417980d500c2376407587ed015103ae0e481171bd101d60128de11a3a008c13c92991bee108c13780751bd20be407581171bb2467404181ba822f072c08b40eb804a378403e84a51a3a110401182d504f2148c054c05922dd01d60128de1042e01f42528d1d0882008c16a82790a4601648b784a51a3a110401180251bc20b5413c806304b61c6c83786b7120a001c8d5406383921b42012c023004a0bdc6fb92af00c611646fa40639bea33f40318ded0bd246941f28eaf09da379a031c06300ea12146f74075804a0bbc6f182f71bee184403180d30046347407580a91bbe06e403a40eb9a3a09ec6ef80a984324802031cd1d1bd610fc031802505de378c01182fb0152135496d8dde8153347401282ef1bc60bd46f480a91bba12246f34063804a0bdc6fb84b305de378c03e82f51bd20b4406980230a4634742e985e304ca03ac6f7820b1bd600f41e6843f00c643fa075cdf71bc601f417d8d1d0c220f4c0318acd087e37ac9008ddf058a0a6453f40638ba612cc2918d1d00b2005c0368cfd04f6377c6f392011bd610fc215909502a242640e48dd8804b018c01185231a3a016403680251be2422c6f7807f04b237b407584ab07a609ec0558ddf1bce37dc89290750d320d2416c85d31bd237640e486a684b300946f8806300da12e406a802b1bea17a422891a481d700946f8806300da03ac6f984bb121e03546f180ab089903ae0128df10046005c03680eb087602ac6fb825905ba07040e58ddd1bb205ac0ab425985b20f4c255807f0a46347402c9099212a10c416c852300fe347402c86d90f16050e31284e308ee118a075c4ab00fe00946f880230a4634746fa80ab1bee0b6407586a11c3a174c01d91251bbd03ae68e801700da0b740e681cb1bd237640a181570d6e056403b40259bea008c01280c98bce4a22012c0c91bda008c036826d01d623b2011cde5004600941398de0804b0a246f88de5004601940368425004a12a42518df71bde0bb404380d4804b115421283bd1bc60b6c03e8d1d1bce0a246f882591bca008c032802500b201b484c8715066e0cc41758df705da1ba404580d485d7379401283bd1bc60b6c1448df104b2347402c845500fa426438a8337066210946f3802300ca005c03684671bde021c06a82eb1bd20cd49218dd888cf379401283bd1bc60b6c1448df104b2347402c845500fa1b643ca86110c59) (ReplayFast.packedGroup 6 0x3764002817b000a001c6ec81cb1be600240008de10a92004c6f2928b004500160008de10a92001c6ec802301ae347402c9079000600ec8418ddf066202aa000c009000e376468e8017001a00046ef80050d7a1c146f3800b072e0eac6ee81bd21461f840c9807b0491002e68e806d0002377c109802301ae02fc004800d000a1adc837825b0662002c0128de52256378c12e80071bb2019418a91290386376a005c0071bb200046ef8213001a001435b906f04b6379c004802301ae347402c815f028a37743c283ab001500160008ddf0426347401d800d0012001c6ec802301ae0304038815f1bce377490b80f301f6143c6f28deb1bda37d408b919f0ba6395c909908e800300340038dd9004602ec68e80170002057c6ee921700ce1adc07d8deb000a1c6c82c877f00e601f403f8de323ea37ba039cd1d0046001c6ec815f1bba485c06b8e071be614746f6844122da143a002c00d0046001c6ec8d1d0002057c6ee921700ce1adc07d8deb00aa00140048de70756056412d833121f237d2002cd1d01f637ac01180bb0172005c10880050066143c1ec8dec80cf002468e80071bb200046f3815f1bba0eac006802301ae016467e906f00161e140a281cb04b641546f982111bc60ac414682b522d1002e03e807b0016378c6ed83ed04b5000600480071bb2008c06b8d1d00ea0e5c00086bd00ee1c146ee81bd2146159c0fb4001801a008c06b8d1d00e201cc000806680ef0eac6f34075804a3794006800900ca019c01180071bb206f46ee9217039637cc95c800880e7008c0038dd9037a377490b81cb1be6035c68e80772556094a033c0251bca001c6ec8f851a3901960038dd90046035c68e807d00f602b46f18ddb07da1c62012c00d0012001c6ec802301ae34740798ddd037a1c646f383310752004c03e807b253d004e0038dd9004603cc6ee81bd01ae347402c9116801b00240038dd90046035c68e805904f209dc6f28df51bbe379c07b80f3075237c46ee815f037a004c3c286b7001a000c8304013800e376401180f31bba06f468e815f00fa01ec9508012801b008c06b80c1017602e468e801719fa44740398deb0882171402a8ded22ae19c48cf83d90a620da47c4903c8013001c6ec802301ae030468e80591bd207240068de501ee03cc6f88ddd02be00246f083351e8637d40128dde801300346f280091bd2003e68e904d1bbe00ec01180071bb203cc6ee815f01ee37c40e480d700b242fc7ef82231bc64b0c35d8066801b002468e800d04f609e40328ddf04323782006c02301ae347402c80071bb237a40e4800d21321c5484480751bc20cd4054800f1bf101d60048d1d00ea00ec6ef80ab8432008c05f826a80eb00240038dd91bd2072468e80590046035c00687850d6e018c6f580bf002e01b483c92d11bba1a6403a8dde80c7347401e8062801b00246f480071bb2008c05f80bb002e01f403f80010016378c6f7800d1bbe086c7778deb00ca018c35b906f01521a646f040a9866a096a032c023017e347413c826b1bc1018e01180d71a3a005c03680fb00e2485c2bc400d8012001c6ec8de91a3a09ec0068de1066a2122006d2f10013001c6ec8de90392008c06b80bb1a3a005c198800d1bc2019403e807f0012378c6f78221015237ac7778ddf00c637c490b80f71bba37940af80aa80c7005c03e8de3044201fc6f7802301763bbc6ef80090662001c6ec84cd00c6379407c80750d6e1b946fc40758046030403a40ab828e417489f40a980ca00240008331000e37640e4802301ae34740548de501ee03cc6f88ddd0886057c91e80728153019403d8ddb00fa378c0048331000e37640118d1d002e01b405492171bba0e6496290ca815337d4064923e80cb0cc40038dd90392008c06b80bf1a3a01643c290990d6e1bfc84a90890152018c0328de51bd603ec13d8df51bbe388c8928ded0ba60ed2054c0071bb207240118d1d002e01b46f8921701ee37746f2908d07320fba032c0071bb2072468e80590046035c3c286b7018202ec05c801719fa13340318de501f2379c1a080651bbe01d695a85771bd9019610c91fe80c7008c68e80f30b75003619880071bb237a40e4802301ae030468e8059001a49d47a182791bbe37d46f280f71be2009600987852132420c35b87150006003c88e807304c237ac22085d3233e37b2009c02301ee37c40038dd901ae347403e80091bc6051c0d690191bd61af488e400d9a3a008c0038dd902be37740ac825106ae37a40e480d7002e01b43e692df06b2376c2e9865303121d3c101800d0a3a22bc299836a801b347401180f31bca09e490b800701ae37b42958441015215340c040078046035c68e8059002e01b400380f701e637c46ee800d0eea018c00992d1069e379c6f083470a4237a46f681bf05c211042684013802600946f0406380464a4c003406185520c32009d2a9004a004c6f040258f3e00343ba8023000e03cc6ee80f71be2035c68e8441094a1cec1d9842f1bee37bc2e983d71bc60b6c2a581c10df5004e00687750046001c07b8df1017e347467e830b0ba638642938ded25264422006c00719fa00346f0851b208e42fc95f800d8f1a1adc68e800d04ee37d46ef8de70046001c0798ddd01ee37c406b80c11a3a005c0368cfd0a42146c28f81511bda404c6f98441094a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x832182c02d0609096e1bb884c83af12ac46841a181ee096a05dc1ab017503260d080c88323075c0c8430b86ea4332182c01b1f450bbe1c78ec685d70c8c6e042e387b20f8c28a410981da0422170c0510ec10b7602783db091a107216dc3a507610b662a6901085ab15d43cb86fe85a320447e0427185ea09c2144c28903d607bc51842899262268213fcbcb0bba09fc14442a99ab2478213fc27f17a22f2c1548b9503de19ac3ed87dd0d5e1e842968ba309b616442b889bd0c6e0ad61be86230d210ac617d84cd0c790aae2be82bb1a8a03f44574289851225c2154cbcb17861a5413f8bd109f615f42a98b830d1a22c40bb837d16ee3fc43ea875306e10a7e10183c882931a540a4429b84da48ec2d185ca8533086c8c1428d8e6a0a9a130c2e304c10a2e300886082870ddc0a142899796158c2988bba84ff2f2c29785dc84cf099c1154279a442199a139c59f0f0509ae21e826a84df078c17d866884d716542ed42659b12458a12fc5b110da088212ec61b08d6100c24e425b897a13aa06ec7130d8a03748a042598afe060a129c5a705290926029841e844703cc106422186360cb210bc56713d908461a9835505ea4532105c3031f4105260a4868c83ef188c68d41f3a08e3e1a0e6c56713e107262b28b40837b0c843e741bb8d5e1d1a0dcc04307ee1dcc04741ad84761e9c81f922b0b61063e29b83608317153424d41819876158c623417b826a144c70f417586b641120b5c1bd03e5053618d85b4829718bc34441498d2a0f141e18f750d15051e0c4818f03b615420a2c0bf1ad1050e1ad924e822f457c346411391b20fea073c4ad2421038e028804d0369035e1428d668197185476d836e819304340e7818a817703b4051c04b014502de0188292816b479c2e640b39f1a3db413b8dd6815b199c86b827e8157104c28a40a98b3e17fc7534067977e02b4033865f1806180c572865d19ba02a4348866306d602cc1a985251c1a02aa059c0670cbe300c3018c6b015a26fc0548ae506061a442c3868b0cf219048208c3d016229647b8811f1aa60caa058c1e9024221ca056c0670cbe300c3018c6b0cba33740548ae506061a442c3868b0cf2190431f866b0faa1f7c3d3903f0ed202b45df868306560e8466d811f03c6383482081b10a6229640938cc0815b019c05485170d2102ae31d8cda81532b94033865f1806180c635837d06060a3a03dc1e9122901de1bc81b080e7169421a85f280e33edc7cb836d1df5019e311807100ce1a5403940718cbe300c1c68c6b00e2197c601838d18d60df4330863880cf019c318862f19be188c0398f470a1a23dc02b80d50c7e1eac35786150c2618dc1418c3d050a2d548fd847b195d01d629688fa80e731ac28686af0c7201c61818ae480db118431b40678cba3372031c56b14710186017801f026d000e0018e2f1c420a6471540358cee19fc1e140259d7a39f40ae8db88047076c3a74021863243b200bc6250c6d004e30e85ce80230c0c05b400f94ae15ac2b38cce801b03c4050400b8c3e3e02004c6250b3a1cba003c0e7084d00161bb83c68007000c7c8829d1eb1000e14f829b1e9d00060028331001237840038dd90002008c001904d1bbe4bac9724003800600040058022800b000c0008023000a002e6f280f905b2044a002c0091bc200040038dd9004600346f480051bc64bac6ef8219029900160068de90012378400280071bb234740018ddd02be008c06b80170442002c6ed90fb006a00ec6ef82a90489003601180f71be200246f08005000e376468e80031bba057c00080b50162035c17286ef1bee01c435b801121f9002e9179283056100266f380071bb234740018ddd02be008c06b80091bbe00ec00082e11bd20b546f283a905b6378c0028017061a0aac6fa800b066243ec6ed81b7245d002e3388362801300041708de905aa37941d482db00c2378a002c0011a3a00146f082d505c20b6c13b8de51bd2378c6ef8de707520182002c0031bba000405a80230172347403680051bd20b5c9748de51be20c140074005800202d400540038002008c0798de505ae37a41698de305b237dc16a92cd1bc100060118001001a37b400280030026485a002c0211bca347413c80051bc1000e0008021004603e40048def1bba00346f680071bb234740338de100061adc372906f019647bc2e992c7029100260038dd9095e12b400440039bba019c6f080071bb234740af8021004603e46f28025000200346f680d700e2018c0018deb0892174c952916480cf009401180bf254e001c6ec8d1d02be00846f280250046035c05f806d227e1afc39f80671bc60f7c8958de880cf0094000800d1bda17847f44005804237940008d1d000a4a3a010c001004603dc0108df080cb114c0ba402580020cc40128de10042001c6ec80231a3a37c490b80f71bba1ecc6f24025866202cc0038dd90046035c68e80051bbe00846f8921701ee37746f2815f1cba44fa010c00d1bda004e2538ff2801b001c6ec8023094a12cc2588df1242e00266fb80211be5001610c8023017e09b46fa8e230bce052c6f64001801200046f0800500174a8c0038dd90046035c05f8d1d04e2413c6ef827b1bca37d407b80f30bd237c46ee87c71bd900160008de10012001c6ec8d1d000a05640af8de71bba0d148ad4005800e) (ReplayFast.packedGroup 6 0x1ae611d8b3e84bf3c44612825f174913560ec8e44802b005426a448d802a1232281c0150a0512fe00a84be8973005425c44d1802a1342170c01505c1119600a8464868f00541a34429802a10a20a4c015029105ee00a817a816b005405a417d802a05f2354c0151e451a9e00a908a8073005401c46a1802a42ba34fc0151df91a6600a8f3e8ce300548f3466f802a47c2334c01522f9198600a91008c87005486d462d802a371230ac0151a5117ce00a8fd48bc700547fb45df802a3e222edc01511d1066e00a819a8baf005443d45c3802a48b22dac0152415155600a91d68a9700548e943b1802a406a1afc0150da90aae00a913481ab005406a4033802a00ca107c0151fdd026e0f483a080c716d404d8e8500c63224107854b166e32341428b99063608ec42e87331cee2b12107c06319123a1404d85b5190e083c2b38a36841f313434986571cb22cdc1808c8d173208ec39b406380c6026c74285550d26195c10790270afa363c68d83b11076177c319420f8136018c10785550d26195c1af84fb0afa346c1d88399055615662f5852a8aab0054742809b041e0ddc0318563192e235c2aa8149204e0e3c1c686930ab115561ae85548ab313ec2be8d8f0a6e346c15d86330bca21da107c20f0ad6158c51d420f841e158c628420f80c6026c74285d70d26195c72c85631676346c64c8623041e2b22065c285019515562ac8bf0856b46dc2aa409b81360ad22ddc61f20390ad66478563193506f614182fb1115026e2ed85b500c6026c2be88b10b76158c5f8865f0cca1f5464c85971b06141c0de409b80c615f404d426f973a18ec564409b802a018c74285b50bb6170c33b8e670cf219d415a8c4d190e18545f78567146e3d8c13786410cba322c27d8d8f120e0bac0c184350066026c5cc82c11a1a08ec08f822d166e40549018a1e84df2e6418d82c11a1a08ec08f822d166e3a0c1378522856b158c628866b0fbe1da43ed86af0bc618e415a839a8b8717cc2e1461586423fc41bf85670faa1f6c3ef8915146e1d4c35787690b1e0dbc1cd8fed05060bec4458b368be717cc344868d0c460df42b184fb11ea32622f9c6650ac61f6c62886af0d12188c31c85e386062b222f0c57d116117760b881b68bb732242ebc563192d16d660d8563183d0bc614a918305e21a2a031c0631dc2321a2accb9d15923b4c64c454b8c3e352a031c5b50a961564031855d19222e6c59c831b1da2324a031c6570d2639642ae80628b6b16d464485c3991e16ee5cc863b158916d62ac855d19223254649856300ce2e6c18d8d830a1642da2bcc61f013e0b32199c6af066618e22bbc2851fcd108622f8420853f00540a483910a06440414f4575a40a19522acc55d1839152e2a58c7d0aba31ea2a5c55f0ad2321228dc4171416145214ed21f1c8d0a1e1c6806a83e31a34344837d0c460dbc3218614811b415c0db404180820a7410a808d0d960a1a02bc0f30fe1005600a81f100ae22ac2ad88d283e314b402b88bf0a3500ee01d81f08573165c15c45498c4a3aa22a3c61d0fc514ce1bf90371fd5149632e85248a531e9c81f922b0d05149631282788a470de404f861f059d146e45588ea873b0dfc1ce4125824a42d2286c2031ec9140e86d8148847b08f46e988cf1fc1140632886530bee3b2c786423d847a371c6e544ed82363a1a10cc62709a618da0ccc5a30432172a0cacda11b8500060008199032e398a000c001032a386a273c6750cfa0f221fccd250729010e2418043087a0f341da876d07f11396086885089ab3fbc28a44b3879a12ca268ceaf212112ce02f84b3212d12fe32a84b98a06140401944b595020c0456044b1809a092a256c5651b31129e0b884a38a2604e2246c0850d3d122605e80d109d511ee46091dd1acd016e02d805d1d59119e53d856314ed061e0c3857f118911963458f750d1907460ab81d11e41118e07b84ea88c3027c30f8d5088ab0184355442b845a42c21c9c4c308dd01d61bc839300ea10ac6dd4451860602c2215c39306f210aa216c1db031910ae29788fa80eb10ac03a82c10859113e26c863c889b297c2b08cda8893074c7a3442b86f20e4c6d4407587260de46d4839306ea0de4514839306f201d4215442f8bfe1faa215c42b0a620e4c1bc88fa88570e4c1bc8679085e1124226855b147219ac3ed89bd0d5e10aa226c379089210bc1c9855b125111262b3842f87260de421789bf0ac224aa217c3790fe6047c1c98121149e29642798515085e297c20884318abe2912217c379085a048418d8d0d046e2782216c39306f24922215c37d0cdd10a60628f8920e24a02213c0d91dbd109629883de877b311c2b38a2286e30dfc1b8439386f20dd433c857d05761a341c983bc883f15ac2b18a0887ef28142b38bb487df194410843ed86363b3a1f2cae10ad6278a1f1c9d10ad62a321efca270ad6158c51543cb94be15ac664439389f619f433c857d1a360aec34683b10726154426191c1079614aa1ebc27f1442049c61c43cb8bd618ca1dec1d9022d0a261448c7314c607a44e343b9924e28940f78a3a87670b4c39443b189f615f415d868d0caa076493543a5915e0e6628f91c111890e2627d857d057647848e0836d9ab214aa1a7c64d0ca635f21a4c58524310d1e096813300650d162359104866b0ddc6c0431583aa)) (q (ReplayFast.packedGroup 6 0x1bfe27a81a68df70ddc0db46f98ac615a456a46f78cb613d432a46ef8cb6083c34c46ed8ca60d3429546eb80ea0b32258c2c709620b2a373c55d0ac630f22f7c64f0bde14aa36fc19d2169099627a82648daf22c42648602850f0d6c14346d58ad6157452d46318c6218bc06a426f871a09ba132c65b04c91b462b28563194d1b2e2b38b9c8d8b2fc42b18bee89fb13f435446bf8a620d9a35ec379236116be60f85651831146609390b688ab115474d44f984520a4a241c65b1ff911fe03a919888fb0a14773442183de20821d2c28504fd09be1ad81488123461c345406380c614bc04883a5084209bc23cc567193509be2b3826e884328fc500863b13b10e9651e8567192d0b0e161856d0ace31fa161ca3b0aca28d212fc57d0749081606080d1040907762c280d482d30c6c768415b8d2a0ebc23240b7816e056c23e84791c61056e7dd84831c6502de71a8fc708fe3ef2048c0630a5e018c279842100c6024405b90f504be0b0c0988377249a04bc09a811f0cb61a5434085bb22c61aec2be8eb31a36363c458868d02b6121c3348fdd071e00cc295904702d203e41d481dc85930e349308642816f018c048825f058646e415d865b026a16ec8b181fd04061084097813106ee1a5428982c90b0a455424c80872022341c77586430a0602dc92b90f708ca0d0430280030bb229ca210c0630122097c16184f306ee196c34a80950b7641440d28081025e04c416485870b0a152c321868b05da0f1a164c69511621a3428c839105910b0e1bb865b0d2a1a0442c82c30a2a125424581b5036e3acc10181fd20ae481432a902f0726035432190f6872716140a542c386ee196c34a868109ea13e4046849504ae080421081b0811b02340da425f81220ddc031865b0d2a1a0412f86208307060c544425f80c60b0c09880910d2a097c27a88190afa3acc68d88b102b60e4a12fc06309e6097a210cfdb03f21a3212fc063058604bc048869508421aec87a825f060e183c2d746bb9fb63d1c3a745af8d2a463c1dd86bd08c9097e031812f01221a5412f90f505df3f6c002425f8122018c32d820303fa097c4588603091a451c162425f812207f41018063025e04c408f83770d2a196c16485190b0a097c14f87fd11be0b04444425f812207f41018063025e047c32d808b01aa0bbc162822d05c21b1492b8eaf0b26097c64e82c1173d146634a852b0692485428c866900520c9a210c063058602441bb865b0d2a1a0404080bb01260afc1e383c921d648cc32142c38122018c34a857900c602bc048837710b20b0c0da81b7214e415a161c3eb01220ddc031865b0d2a1a0404c82c3057e10747bf83dd071a180c0a486230c1e0d042ec8acb15862b342108ac68af33acc68d84c30d550ac61588e9c89df357c379822d09ab047c07544b787d6118e27787fe86cb0a143128d670f823aa217acf7f0839060e11d8a728123024429780628123018c04888df11b6418c44483791e5e21c2048c06309e6018c04882f5096e047c32d85130afa060c1b28462896f14541f5857d0da215f426a42f580c614c436541838d7e1b5465a40918af20242075ce831aca148a048c0eb00c6196c27986cb012235340c1811f0a260d948b1846300c604bc2798d4d01d6196c8e1846b0bbe00cc354904706d60bd2231c6d108c63cbc1608b1a88c7392c5ce43659d3a293425b84eb08c602fc291888b20260a520c1c4f31a9a3c5c2ef865b0caa164c28a83eb0d7616bc1bc8e83013e1e943cd81b5213e1f6c0bb81cf0cd608346128ba501e60c6c1b9828311150246365806309e603ac36b91c30122145436e83eb06ca05447978b350aca2cea048cf632386018c27981830cb6047c09a80910d520c5c36f86e59906159464d46df8cd61f5481f86b9865605465ce8565172d024603184f30cb61ae4457822d01220bd4875815111fa1a4236ec3790a2a0b740db8f730d551b5e27986bf196a1b5408f851507d6135236ac2c118511b2e6108c9d18a6325c4d68b9f0cd607bc18d87df1a1a1da4116856507e20e846408b3d05f6148a360ceff04fd1ae63608f2d184a327c2f8c31b24b103ae07585798a62018a1b2cc25174a0d940a644d58cd61f543d388b31932156c64943658d722e92188c3790af103ae03184f300c6196c075812f026a056c019904705c20d9408f860f03b90bd608f860503bb49cc5538a8905822b3a0adc135025e196c92b91ad0a561aa416480cf01a20774319869081d70d94031865b0a2a3dfc36b86cb0ca203ac33c80750d12045c34682f9017a077422483110a5647b40ad85f10bb234fc49f40eb80c6145432d86d30daa1b742e986df05ea1a440ad85f1061a3b047be8fb71f4203ac6de42f589aa0e5417c82f523951b7e36f868d0d2219dc3188d7d0dc744f416346df89aa0e5436f915e8d97018c32d86550d9619e408b868d01a2077441e46cb80c6196c28a8f7f0dc61b4c36a86dd235e1a441be86bb0d951b8e32d83790da61b5436e91af0d221a2426a83950dbf19dc86a46dda3da10e434880d301a20e5236bd01310f11b5629586d39fba3eb2368cc950ab6326a365cc9d18a6325c4de89ac8d8b30846128eff18451b065d28d6d17411afe5cb855f17351af6041808500e222da35dc65b0a2a19541f585930b5e1eb43cd87490fb619ac6128ba52162) (ReplayFast.packedGroup 6 0x35ec31d876f129d23e64e18ec511d7163c92e476f8c7621842a2c96b0aca259a231c65f0cca1f5481f87a7129224dc459872d08c6250a2a1c5730cbe19943ea87a711d614b43b78543119a15142b181948edf197c33287df0ed20c0c1d081ef11f21dbc66448f98cca1f543da863b10c23a7a475c5730cbe19943ea8753207e14b437c88d50d4b197c33287df0ed21f543da903f09de218454945738cbe19943ea87a70cc60da447586a50ae6018c30788b780de36f2352c99f1a06258a2b9c52d0cbe19943ea87a7207e22dc3da85730d4a319247bc4071d3923d66388d03171d23ae32f86650faa1e9c81f88b70f6a2af42b9c8610ae523a644e8d2d13b9236e331853f11b6274446fc5671521236e81f8d5f0de608b408f83d511b622742b6894091b727842b289da845f197c33287d5207e235c11789ff0ace2e3a117cdcf045d236610489ff171e258c5c381eb1e81235e49e8a87113a275a46ac8cf11aa34b453b86f11551235653586f11509234e1ea878311a304d40978670919f24ec3b8893491970f543c18135025e22f433848c78ffe3162351ca85126e108454845438cbe19943ef87690faa1d4c2a186a3164a2ab46cb8c40917f3a742f9800a8da31b4466441038cbe19943ea87a7119a22cc3da87d30e961d4c81f8d610e5a040a2b9c5970cbe22fc29688c70ae61db2463cab70ad22ad245fc597117e15cc7a48b88917f2ad47a28ab2916f22dc55e8b2f1b9e2e4245bc8cd115f29c4934823516010ac615885229157158c93748679956159466648658ffe32ca41ed02f0ca9042e0858ecc8fe3158c3f88b8e8fff0c143828eb30afa055c41e47f19a5a2672396cff10fa6197c18c85068d4b197c33287d5207e267c6968b908d471dc41bf89bd16b9151632f86650fa61d2c3ea87b50ea640fc3d388b3119a151458386f116f915166b0810289e331945948d6117150f4632f86650fbe1da43ea875307a2018c278854392b61bc44c744f189e21fc459244f18ee20dfc81c8b5c87a3197c33287d50ea612dc43383d116161bc45c043d18cbe19943ef876903de20841d0830115fd0b7e4328b04845f1bcc4aa812113d5040e02489170b2e197c18c86f3045e1ffc19e83d102061a94351872d09e2150c2a28f3523b60dc416f90d88dbb13cc5e386f31b4a047c36e488189b632da0eec58703b921ee21f8dbc90f32e4444e8a2c90ef2dbc5ff8f2f162905160a2855490c33c042cb8d8310a308b41f58860909b27ec2b38b728fd3358c3f441bd88f606f429240218e8620d4010822d023e0f544cc47af8f5e290a2d6c84d141d118e3a183eb0b5a118a3f7c8511aaa1fbc638426b8c4a09ac00b487586924852286c3750a1907d607481f48bb718542ed48718bfe3a2218ac0f506290c1601783048c2b168430a44f789ee3c5a288c2cf05d34344166417b8a2205ea14dc2e90535008632f802083eb07040fa4867929e1bc44b048658de22dea430c3111e76293242ecb6d1a56148a42cc37f164d2146516892d03de297a426ca1703de24823f4c7e9141112de33587d5207e1e9c2cb84b71165212e2b08ba88f731ee429f4849803e02740298d50907b3564387439581a6034431783950d221604651470d8dfe11bc068813f0e191c0606887008dbb1b7475946478c5e140a283c5971b06141c3234775a4a21dd2412c55b0ace296a408c7df0ed21f6c357830112b23aa23fccbff0ac6301a3f9d03b16b91fc632f86650fb61abc3b88fed09b631023f6c9e70ace2c5a3f3cc310ab630ca3f0ce7b17f51f3e7728cc88f7310cc27d87b889db46442c28642821f195408784ec80ef04c403b47cd98022dbc58a91d517ad1f264e1856712591dbe2b18bc70ede270a3e3c56315d91f065458a908df31be456d856515a11ef65e4856317711df633b8679058d1dee3be856d0ef51ee62be887711891ece08f91e48f631ec42b1856b14c11ec6665856714a51ebe2ad8a44897712ec52a8569149112ee2b5856d19550fe625d84bd07f11ea6219905b0b3e3a3443a464d8cbe197460745018c9a14023cfcc710ac6319208bc7050afa045a38dc64f0e3619c2383c6d10e0e32da3cbcba71d3d1e4e3c98bf70ad22ff23cacc0b0ac630023c9c5650ac62fca3c8c70509f63d8c67a478da09a17e23c5c78b0ace15b45fb47738ee62ff42b38a12895b12b456a856713b51e2e5088565142d0f2e92583ca8ef31de49388ada8f130de430e87888e2f1c5c16347898a460b3c04c90768f0f03b4165477f8c3e46622bfc4f30aa2155c37b857f24d51df652d855f148d1dee2b08cb08ef315ac2b189e08eeb13ec35447738ad635c23b8c28520651dbe32f831910491db65c7856517111dae1bc874c8ec32d24779461588064952136d23f04d9107e30a81b687ef107c1fb475b8afa22ba3acc12f026a02d23a2ceb311fa346a392c4050e491cfe20892548c5b196475085a30c591cee25c85508e231c4465c856919951cbe3978ad10ada2772397c56b0ad2276a395c0bf239d09b613682e9058d1ca6577856315bd1c9e331853e87470e8c8b947258b3e105c377471b825e145238cc15306b11c5e6ae82ca8e2b177c39e41998ca20d541a981991f711c462b18565195119161bb86448e1f13cc295470d8352130437f47078ad23322382c4fb04b11c068f291370351))) (q (q (ReplayFast.packedGroup 6 0x198c1b4866b0fb61abc18186390c4614944bf8ec5015a25f430e81e712f6136c4bc40ad8572257a034c12102460cba010c021000e01a405681630cd61f7c3b48afd21a607bc5b940ad82c619ac3ef87690faa40fc05641138cd61f7c3b487db0e42044a056c0ad21a63e3c0f78bda815b02b458b41638cd61f7c3b48a6d07e207bc54f411385fa434c118828102c223ba034ca9916d22c4433587d5207e3e3c5e9402180d20084003866b0fbe1da40b1925d0225058e0f485ac824709ec0b14113953e159c4e940698042001c5b48a0f02420b045e9402180d20084003866306d2048c07d861d0cd61f7c3b481130cb20794762925d037a13340f181ef18122054741859f1eed048e0348021000e198c1b4812315062dcc7628565099a136c5b688f716d5048e30e866b0fbe1da43ed86af0faa40fc089812303ca104474e84cd1d8907960568bf682472a6c2088a9708560ac2089c66b0fb61abc2b28a9f06063b14292863909ae302431181e717e103ee54f8563153901a6010800700d219ac3ea87a701f62dcc5ba85971e2222cc2b2822d07d6217207dc66b0fbe1da415c8c07015b07bc92e40698cd61f6c35787d50f4e2a842cb8f11116608b41f582b11536159454f4021800e00845f5866b0faa2fa4034856317c901a65f48b69207e15942ad8be317ce10445e98d3923c9008654c82b916d1001e00380ad01f6008432f86650fbe1da43e9874b0fb61abc3ea903f00d2159c4b589470de6067492e4069923e1fec48e87f724ba0e7c1818ec50b1e03a41c38385024618e201ec22d023e0f52010c9250ada00842b5899a804300844b14007815a03ec3318369000e044c01e830d0cbe19943ef87690fb61abc3ce866304320c0c12a820b0c72079431480690bfe14fa01ec66306d200f210cc65f0cca1f7c3b4926d07e2273c2b38a7a807b0c3432f86650fbe1da43ea903f041200f4181809b1e261fa40f78dcf13e900f628285ab0cbe19943ea88db081600f2089c007015a044c07d41e78bfe2114217820b08961e32089c66306d2044c32f86650fb61e743ea866303ce09543d884210a7d079e81f88e907c5044e32f86650fbe1da43ed879d0faa40fc08981e706063b1404d925d0fd207bc1dc8d5f0de6135c116811f07aa29120f3c65f0cca1f5481f926d1042275444e88de822714142d58901081600f41818255013624bc92e403d887608249368f251e3a114c22c8d791e3e3c8401e83cd0226143a003c0ad045e02b407d83df0412197c33287d30e961f6c357879d0f021f5481f866306d2235c12a84631202236418c889d067a20b45158a25043201bc68284db1af218f4223844503ce001c1e690a088c728bc44e8b928673167c39e40ad81f602b42318339119e0c0c25b8ec48d47114c22b8da71f3a48c47cd44b78cbe19943ef876907360e841bf858f131912ce1c390648673197c33287df0ed21f6c3ce87d5207e12cc12a8ec5067213346978421096d0ce6351833909b2136c4b284ef13491a8e4e284db135d12de4e284d9136d12ce32f86650fbe1da43ea903f128e15944a084ef126d118e056899d0ac6266c056896301f6197c33287d5207e260c85a84b721610e7e32f8d5f0d5a09d473a40698c1a1eec21d845308ae369c7ce8f9b00d212ca0f2c38703ca0e7a056c0ad08c61dbc33180fb0cbe19943ef87690fb61abc3ce86a30606095431c83a10c4614fc0f7887117911ea6548856315191dbe23180ad0cbe19943ea903f0fe22e2a3b6cabb0ac62ada231c0ad01f6197c33287df0ed21f543a9903f0eda34b423188d51b9e49740f78b4a88c7357c11683790c3a13bc8e286f908c63b123b6c0ad0cbe19943ea903f0eda1fc45948dcf156d1db632f86650faa40fc69686f31abe318c2b2811f045a315c36ece8300af148c02b8310884317fc3d440ad815a198c1b480fb0cbe19943ef87690faa40fc210830307360e841bf81ef0dba2e046e78b228dbb0c0c1d081ef07360dfc2b98b808d4b135c0a845739abe1bcc116811f0845108605686a30cbe199407d80ad0faa40fc6af86f3045a047c1ea87ff1dda1084614442386f218743698d3f03c60e8417d8d8d1fbe0b1a1e8c06f09ae111a056c0fb0cbe19943ed86af0f3a1e043ea903f07a209542b98b8f17261db468f8273170e08b468284db00de02b4311844504a2108c69145738de6357c25bc11f045a0f5446343d18cbe19943ea903f150e2aec3798d5f0aca047c11683d5156904e631481238c4e419207dc66306d20f4407d81230f9218ec48f856712d5048e331836907a203ec104865f0cca1f5481f87a7096e04e409185730fde23c472d45738cbe19943ef87690fb61abc3ea87b50f4e198c45989170c761fa4792860f0c0e114c21d85d31af23c7c18180690c720e7c31483870965048e09c820910f223d42cb92531a0607ac5c581231cb512de331836907a2082425b86a50fde15ca352c66306d203ec104863b0fd215ce79285438a5a183a07dc20924da3c94307860708b2115c22985d31af23c8478e8f1f01f644b41da44b78cbe19943ea903f0f4e21e446b859724a6159c47a4463984e136461943d18cc60da42b984630a86018c307853f07a222dc331860f0a7e197c33287d5207e1a9427187c11f9a12dc26d86dc88c7197c33287df0ed21f543da846311f2) (ReplayFast.packedGroup 6 0x1abc29182b105f6102423686390d8a134c26e862909b62fa445688a907420e6c0dec1bf20c904a6010866b0faa40fc0038411025204b411681bd16e6285c4778561023e479460141bd8ace156c4fd8a1502671ecc477412d917a0f543c1812d026619c2094c41102620f548f2822d0252156c09ccb7321622f6a094cb7121622f62093c1270042001c29887f910ee165c4558f10815b04a41c180ac824f041401080070a6219ac3ea87b50f4e1dcc3fc85971e22214445941058042001c298879281372fd46ff40218136008413f865f0cce1f5481f87df0ed21f4c3a58753037a2cc46e78abe808b219c2b4823e807b02140408e1480430ae408282970136197c13f8319004216ac01e8127216e0f5c32f86670fbe1da43e9874b0faa1d4c81f8743063242dc022837f1fd60e6c1cf83b2824f026c15c827f020a008401e83190cbe0b7c518403d8632197c85b803d0e85008604d827f0632041432f80070cce42dc3ea903f0a62008409381388043299c32f86670faa40fc13f802113c50b7e28c8c668573041404d80070a6212ea082c09b0cbe041433387d50fbe40fc3b482b909de09fa15cc09b0572001c298823f19550ae60038531013615942b48ccc847f158c65d41058136001c298810398ce158c639409b8206001c29881050cbe026c33387df0ed208fc20f839c847f040c0828007013605642b1856b13ea0cf45044103800e040c2988105013605640c9865f0cce1f543a9823f0ac60f8c15d817706e22e0419e8b22847f064c2d5865f0cce1f543a982b9072a0aec0bb8371047e082a081c00701360b7c0038531020a026c32f86670faa1d4c081865f0cce1f543a982b9072a0aec0bb8371163e30d47958b7c820b10840038105013614c430f80750cbe199c3ef87690faa1d4c1fb833b1435108604d8105000e14c4210865f0cce1f7c3b487d5207e13bc3a982bb02ee0dc410544218cbe199c3ef87690faa40fc2778bb2873b27c45a58b1f03da0e7220fc65f0cce1f543a986f114350f8e3b086f10dcd0e563b0855b0de230c219dc3e30e85086604280810599040e2b1810318821bc45ae41038206086216fc53107ee040c1e54163976e158c5e3411387d6058a04dc0070a62026c32f86670faa40fc16f8563171e044c59642df8cbe199c3ea903f1652044c5c5409b800e14c41ef8007020a026c298833b1cd2499404f865900ea1c146c784fb04ba14d42be82bb05be3d8c05f8d7d083e0b84188433b8cbe199c3ea903f17160c6485b8d5f023e08b436e42df813e187c03a8d8f030a13ac50f8815048222fa04dc007084a001c29881050cbe199c3ea87b50136218416f409b98ca026c63142df8ac631c215ccb4b0de230ca082c007020a14c45204105800e14c415c8193088a3fc43ea875302b2111c2d58659020a0b7c65184fb06761c4475983950b3e11bc92b8654820b15a43cb8565020a30ca15cc0070a621e5c003844b0a621d0c11684210572167c0099025194a328c32c846389f6209a15cc61d00ea0ae2210c075000e14c42258743045a187421082b88897001c2988445088f111c2b485630f2e040c65b44478f2e040c3684445800e14c4211c4230ac615a462d4423a01a318a1f1c22d23890f462cf84be87731f3c7728ef4870f20644704385817e0a5219ec65f0cce1f4c3a58319067a1f7c3b487db0d5e1f5439890c307e23aa41808fed01d218a431384b30d5908fe32f86670faa40fc11f81051b9e2aa215cc7110572356c23d433b8cbe199c3ea903f0de61f6c35787d30b3a15246b58509047d0ae6292871085132c1c2b18b0a847f041458f422f8aca309a10aca030abe281a082c7430cbe199c3ea903f0de6011418c87d30e961d4c3b8837f06e240cc1cf833b020a085411f86e10251086632f86670faa1ed43e9879710c2082c19087710a0e2c1a105cb7d0ac62e020f3c6cb1401079630d85d50ba1058e11682b08227373c3b640ad8dea1b6a04dc65f0cca1f543da903f10c2158c278406989ea3e9c0d44007800e02b45518bed130201a458c811304fd01a600380ad13022a8c5f6866b0fbe1da43ee86b10faa40fc034800704fe001c0568bed17be2604551866b0fbe1da43ea903f0cc60da485a90b11146047c1168423182101a650c81e9013601a413f40ad800e02b44d0894b0cbe19943e9874b0faa40fc4c9837f073e09fa056c163000e02b432f86650fbe1da43ea903f04fe22744f1828924b9058e0b180ad0cbe19943ef87690fa61d2c3ea8753207e001c13f81bd9abe06f41cf8dcf10b106f653f8533155d058e003827f0cc6197c33280ad0faa40fc3ef876902c60da42b980070cbe199405687d5207e1f7c3b48d5f045a058c1bc87530c3a47145574163815a197c33287d5207e1f7c3b484ef000e34b4432813999a6008457040ad8cbe19943ea903f000e2afc0568b311b9e09fa091c61b08063eca056c007157e197c33287db0f021f5481f80ad04fe34b43798d5f18ce047c11687f507aa0fac2058c5d07a23152056cabf0cbe19943ea903f18ee09fc010c2371abd001e003802112ee24e433587d50fbe1cc43b480ad12a20bf486981231242067c153823112bd048e003802112ee24e433587df0ed202b44a88e6d21a606fc3ed86af1016201c0c98ec51d5203a42c78138815b001c01089771272)) (q (ReplayFast.packedGroup 6 0x1a541c6860305da461a053cca508360f6486091830bf500d601a80a700d2099c34a838d0dae1b14002833503fa0e1c06a42f38b3e196439281070331099e01a80690cc60a1c29f403580d2029c2cf8659006a18741ba82c7059e004c442804f04ce10142ef88ba84cf32942e6403580d2029c1c68603116200d403480a70b3e1a54283819914820d6c33587d5207e0e1c392822709e61cf410ac515062e047c1958214844f1b1c8f24035806a1fac2f3851f06ad06661918266829f10840198653086a14aa083c24f020e0a4c7fd84f9044e1e8c2938358814f01a4331814f014e0ddc0cc861d058e0b3c04c80850e3610142ef90c10c1a471c82d870d1fa61c620ccc663014e053c1bb80690cb21a541c6860301221a0428380c505ee18341078405082e177c0cc420f8a9e193c3ac85148333196420b85bd041d029e33180a70c3a0dd42bc82c6814f01a4331860d0d2a0e3430180910cd6188c05f82f705e61f6c05380030d5e1764539883714e9053e331806914821aac306872706ee053c1008ea503311aae034866306b614fa2e5c60d1a86013c83b45798c1a350c82d85cc833306642e542db85b633cc1a8409b871a0522034c00704aa01a404d80690d5615e437982b9000e0ddc37a866b0faa40fc3a990b5023e3a1c0bb87430aca2fe48ea8b128e87302c8ea8b168e571a5424146f597aa15945ed46f396da15945b945798f2601a637a806884ab1964421406984aa15d4395800704aa197c33387d5207e01a48f2811f0de61f02034c65f0cce1f543a9806902ee1a543a18e65023e15e23a1c27f150a1b34535472b84aa1be2368c5350a3115a656d855d15c909562b4800704aa196442186d08e37004c46887f48da31b4438ac7151ba115a62b4800704aa196442186d1000e1c6c58e856516451c6e32f882b023e1a542bc47158aca156c5a1470d8c3a168c3388099061515a637a82550cbe214c0e4c1c90ad2158c5a246e396a2158c5b042558cb2001c421879704fe1b8c5828bab1ce2095471d8baf0e0b102c38046e38f2e09fc12a86e308161c043828eab16191b8e2b286e317391c1612a8bc88e0317fc74546ab8d561bd630e80070cb24072146c28d0e8d1aae2568d910cd61f5481f86f50d5627d42b68b448deb373c3c546e39616438c5d546c780c21c32213c6c7084d1b46118874284c748fc13186e2814712dc1c280a28d5b0c0c29245cd86161cac14a454f8c1a173222dce4d235e029611e845b00c50136368808d009a029225ad1a10a9e002a115c6ad0969031e06180850172031406388ed010208aa378c3490479083e10786548dc3021404080b9018a393a115c0030bb22102107c22b041d1b761ac851f0d191b6e4e0845f13711b560b6852a8ab3193c2ac86908d5b0c0c35643d3a05a03520ebc3d32436075a368c0e31d0d07260e48b4a8d9b0c848e645d58aca158c5a045199d6615f428c458784aa31122bac5d51dd907e62c381f90ae91b2e11482f08d8b1a541c790f68d6313ec2be8d1b0d1a0be4319834909861f42356c2ff166509567f8875f04a9005648c80148d57159c2b289ee8bab156c2b28ad2889b209422645ad93f2159c5b14591907618ca20cc41900c515ce26b88808adf069c2378e9b01a204fc2a94549883a1452299c1dd226514666ac87908a1f13fc41e43dd903a0f742d445079ff6093c34543b3831a07640ed868c873f0e7c1d944979aa2012c00680a1092e030469344cf811e15bc3664105a4a2041200bc0171d76133a27ec52d04bd13c62b18c4089df305c2b18c1289b315a461941e983d213640f78a6489b3268c0f48a3289a724cc2b389c889973284641845f192912ee7ee81b083db07b4499449d9aae1272259cdcd1f521c0435540a5814a023205ecd7909663c72052c0a5017a1d3a25bd237058d0f5e4418285119107ae7f283d683d307ac0f48c7483db27240f689a2896710fc78f444b8ac2159c65741cb83963be2223cdbd1e4a057c76044458ca610f2220c653217910f6229852a886f136c2c844198c0a0d520b3c1670a550dc620c837082fb05f42fd42a98a3a0aa2218cd3d005e11ca212cf3708823cca210c8e309fa00ca20fc43709950f8e1f18dd31fb23ebc7488ed71ca23e2a1f1c4db09ae2b521edc4c71a490f5e64184d919350ece4d284d913550e7e26d84d713690e761688062872b015420e4371847a018a103c0bf019e081a19ecfcd1b7a110c7df42d185a20cf49318db886df104427143559b7a3f342208fc4867b215421e8db286773ee41aa42df8ce21c5215cc417026a4792158c8bd08221c6a00ac01507a903c62b2855f0ada296200ac8bd0822186c8158d51009a005486e80a1018203c423a9028842b08542b6884a847f1b54661856114a101a627a806907b6155a11cc561086106f64f0856115c904e61a285de8253148c188812785ce35f2082ceb3057611ac056c1850065008607481bc800f008405680070a621e52056c127020a008433587d5207e04a405682390ac604e211ccb6f21622f5a056c021020a049c0948773000e08fc3f08541032619ac3ea8753207e0564056856316e62c5c1188a9e815b2c545f28b6f17ae1f3411c831b216a0a141b780ff015908fe3f0877302b20de404f926504ba08fc1218241209200ca11fc773032619ac3ef87690fb6) (q (ReplayFast.packedGroup 6 0x10411686c081fb43ac07e81b08383086c17841a7848e01020bdc0070382099c32d85bb034e3cbc0bd865f0fd905ee11c81a71e5e099c0bd8b230ace27a20d3c1a70cbe21320d3c23904ce09c43338d831b521f541f584f50f6a14548ed845d034d09c61388567059a2c2a138c9fd050a2792133c23907ee1dcc13385671da61cb456d42679da61cb44ee4239838208e430f82670cb64072133c27f0c760f9211cc27f1e5e08e42b38b60847309fc79789f6837b06f42b38d9e83eb0b4c39c41c19b2208541168f2c833301d41bd40a3814614420bdc6671b06165c14941438b4e0662049c55b0471022e260845480ef04bc0bd406b83b61392020c0130d2a08541bb806b1162022c03b81c10fc60afc02081fd1ecd0106009821500d6022c03b869503821f8c15f82af0dae0c24301837711620e340a1809309d2064c35082db010607d47db8f611f9a3e5c77d8e3701be01020fac0130cc6150c0e0c06b0116004c10a80770612180c176837711621a541c6814310ae0772049c58305f21a82045c69500d60e34009821502861b5c458860306ee001419a81fd091a022c362855501aa0b14310872b10ad022e009821500d60e3434a83351162180c00281fd091a1b5c27486630c0e031c06a82f700ee0b140d585d90bc2328c29680630a3e0f8a03bc6210e56099a035c695002608541bb830500d601dc914866304e2024c0458ca281270ea4184868707220ddc0c983970a8220cc1a880390c8e12843038fd11e4a3f340e0858d05aa07d203bc06b04e21a1c182821506ee1a54331888500ee18bc321829f05e6024a03bc0130cc601ac13886071f4a0e1c189806b04e21a1c009821506ee0c143318885070e024c33484bd0722131c303836700ee14d41b84387871e18cc174c4c31d6509c610a830500d60ba4138922901260c1c1a8c39106ee190c04180812336287a045c7e3057e022c0d943078b0a3492138c215060a01ac174809306ee1a54442864307260ba40358013042a0c141c886630c0e09c41838077062746042ba407786ce0eac322813100ee02647ed9067005e14ec2a4430785d2328a049c3770406096c049919b011706dc0868fda80d70c14009821506ee1a5433180a705f60c2418391910c4601ac346808b0fc60abc15f864506ce052404187fd0a8601c2045c2790cbe0774453855d114901ae1bb8695230e1a3431785830d3e2064045806b10ad0c160098215060a0c4c00982150d2a198c3108ffd0c9619241a8838f0d0e15446ac84c308de18cc01892090bee1b4430743518d2a478a19cc6fb1e520f12189c013042a0ba4182c6210e56328a054c60701510be640c885685e70d9c75984fb1ab21b52174c6951a35085625682150c763642166c28517010a4e3ea87d307d618aa10ac0131b2906e65d68565178d05be4368886821f120407281b8815309c493940a786ee001470283c280d31c1c31d8796806b0be41e3401380d200d40fc80a9014e167c40b8013080a1b842ef8338814f07e42cf80a900261874217803500d201d46528511009e029c20d84b7058e0f6404983130dd209a42fd40a9842a07e405487050cd61f5481f803500d2043c331836b02dd085633587d5207e112a0b7c59f09e6206437b82f3062e0aa428a84e3023e0b4435c410f8a6202a6331816f006a0dac0fc82150bfe01a421786770cfe141c7cb859f03320c347d08f610e0202a46de827b24b6043c39742638bd21bb20b7c06903f229042cf82150e0202a421786770cfe141c0cc810f010602040b7421583f200d42cf86590cd61f5481f8ca30f2e3a1437c8ea1062e108c7098ec50baa135c5a2420f8be61cea0fcc40f006a083c149837903f2102c831871a83f3103c14983790c3a083c01a80690cb2198c10a80130dc2098c32885a30a6a0dac0fc835102a63f4c338809905990a4e107852d006a0a4c2de4215994601a42078215041d0a4e02287110df20bfc2924215a4a20852107c40f006a01a4331820f06f20a4c831871b082e196430691c70ce214c41ff4293841e18743318d43081e083c3318ca506f2187430685cb05d21e22107c6630c1a0a4c20780690cd60e1c3ea820f207e105c20285df08960c1433886f685270a4c3318d430a9e19dc3a28ca2852700d418686630c1a32941498ca30b7a000c8f58eb28b7b011438886f90d5a403a2bcc1530421112e6148db70e2a3e3c2ba426384c609b2051c04b0145103e52084fd0616290427e80f087ff054c0fc430b88961eba0fcc36b03f1043e1ff86590bbe043c2eb4035806a14b418543ef8c9e234428a430b80d2099e2f08ca2842b103c1ff826683f3193c1f741af882e101416f403580d200d410a83770d2a0e3430182ed035e151c1879247220603bc0a485e105b506be03480350c0622c41768663035e18741848d43194a0c2c04081dc835f01a410a80350c060bb43318659050e22c41c68695230e0c3c2cf820301de17840fc8f83233606bc7bc8d428a4f006c09a808c85b70ddc1dd90f5036e0a46097874e84cf177c3164215806a01a4133859f042a18741ba8309060e004c8e782cd0522329414a42918c3a0dd416680850b3e004c32c8817080a177c86082da842b099c2cf803500d2196433182910332491c52087251a8619fc13782270cd61f5481f84f3042a22ea133c03500d2) (ReplayFast.packedGroup 6 0x3060058e8306f246c408684eb0a46030429182e706f2002c8d884eb0cb212d46be40c1a1e21d3a056c3111116090c878825d0e9d002e275809f06f2187400581fb0182205474e849b0a06100c09581b500ae09041218185015a34ec06990c7111504ae005861d01823a7420185030256169a060c0c103fe002c932809f06f2187432c905b08e604ac0da81850232046c23085110b7e19520ffc4eb001649940608057013e0de42e2824320921182060c00b03fe027c30e86150806099a005c4eb24ca3dcc005830508ea030440a831520b612e412c8223041a0e1444543159d3a13ac2e28056818313ac93283151ec60302182c09f0c3a00c4017801f0c2a100c45f8e5f04cf099c182400b801603d426a45a789d603061218056815b030412e80ac89d719642dd44d58016293420484ea851b08b43b484d481cf0bfc6e782310519036601b80d901ce3c2c047411d8c9e194408e4591840603522c4c58922f5163687380f7093516262c491771b7e2c3a2c5c31b06422a0a2c4caf722ee2d922c0c3770af3196441444e589ca077a2bac35d083515a634985468abb08b4020454f85fa15222a5c2ff0a9308c472191491f1d140634d80628943128455e82ff165d090e1218241006510962128d8685ef3d7c6dc8f7b1f823f3c13b8af884eb19ac5d240ed81da3572109c2f7229a45e42f383410a01037610980dd04ea48920eec1dd24d22e441188b2e8a672d346b98bb68a4f015402785108a1f430425843139e5a1b020c1c3130305140e040808709350aae31b82ab0c2513a611d831b0b2e05dc83391d50b661d52272c0d3221d017e7b98d1680b3016402f8db489c30364907871289a303dc82141f983f212ee20885d087af0f5c48d44b7a4760b2a256c5fd0ce51286181830114f9127e79b8f390c6a3c6224ec5911b9100060008ee30002384472944958c3a144219cc339078912362ef84d0890340d41104473a0b600cc12185da88df177c2bc803288c7187412184171a8511563c387168897195c3498e58885f0c9445a40178cca1f6c357801688370ddc04d412d825a004a1ffc4f507fd103e20881e487ff196c6c48dfc87cb16e41f743e3880610542ef43878c0e3d621bdc30d0c1e3d621b8ccd90ac633ba1a8caf30ac62b8a19cd11f07850c4e11b823516050c2e2b4855b15b10c1e1ba809a839b07345a5856b13e90bce2d581950ac60c1c11a82f2860f119c11b8288860b127427142f985f2162c2c48f0485f33c1c2c78f6885e708ec54641f583ea24d411b894e82f305e45e242e1864a42a216ac15503aa421c295406180c213da169ce0308e50b3633b867f07910abe2c188b08557133422e913a853f2f342b18bbc852731a42b18c748437133424f4201845212da078c0f1061507d611d8ed4839b158c0e641919cd206420eec5ab115d072e04280810595071e12990c10bed026604c852680d301a437c41c380b6001a0c8cd3118c105ee270904282cf17ec22985f482cb13cc29941578b024392060cd4f0e9d016e10d805b0cb616ec0bd8695076e198c060815702b6029a0abc17b0182080c10081fd00b6196c34a83b70b560e3c32181dd0692055c38740c182f6016c10d869506ee05941e3866322060ddc34a83c50e5603041b3416582f6016c10d869506ee1cac33185ab071e0e4406082cd0a5a018c0b383930592152c33580950faa06dc3da811f025e1aec7598d1b08ba188c79a827f02ca06b432f8b1882cf13cc296872b07220e3c1bb875b0c0a059c09d888f1fb5059e34a83770366152c24a84930de104ee24a8db081830ddc098864503621254833851480b705ec10d805b0d2a187c76e85bb013e02a4184815b1d0643d408681670c860a4a054c88b0382148a02dc69502f60ddc33185ab01820804101885706ce016c3408d150a060e4c303405b8cc605ec060820106ce16ac12383770436215c10181fd0d2a0e5c33d815b0292140c283838f0b0a363c1c9815707f20c1c798860701523e941698f971f423bc47e68fd100b60aac09d81f482cb09fc0d6882b164d055e0ab8115055d04ee09d81cb1d2d04ee0e181c71d7d030634a817b04360ddc09d86810cc603041e48367053e49841c8838f02ca059c16480950bb9059e2c28d8f0692064415b416586ee1a541e4902d0a9605940ee8349056d04ee331817b06ee1a5406083c906ce04ec2ee414b8b02052a09dc21b0cc605ec1bb869501820f241b3829f0b56025424a849305aa0b22060c5ab053e49841c8838f0d2a05ec10d83770cc60ea409d86811ffe345417080c1012a40b407b8cff0c1e344c821849b02ce06dc0868f7882cf33dc0c981590cde04343858d110e9e15340b342e1871e0c3a09dc29f072205ec10d83770cc616ac33d91bd012a40b407b81b7021a1d3c170813b1ef2007424c87b907ce118a170c29f02f6086c1bb91bd205a0e4404a81b7021a1d3c07b911907521a542d5857d1d6613ec68d848b02ce077c2f28433067a018a16ac3930692198c29a80630c0a08f2169ceb307261aec902850e859b456425d42af8726143a14fc69502f6086c1bb83c7053e025418782ed23210aae79786c11e5e08d43d4429f82f60ddc331869506710a4e346868b03b60bb4155818b0e9d09c611c82e084cf115c22c8e9c843701041168f2d043508e601888688437))))) (q (q (q (ReplayFast.packedGroup 6 0x1f543a987b506e605dc2ab845d0c321674673856319a108d6023860301ae1ca431180570cba199c3ea87b51c7e015c0b38d6f04fd075e0eb8047013608d42f087f91fe21f5481f82d902c508d602b863b046a35b43de42d980ae18ec7c7822e83af16040074047808e0a7c0238797001e0ddc423861b03ae011c02b827f05b2158c5488069178d0b665db806915190a265b9856316dd075e1058047801e0ddc023865903ae060434b915103fd075e02381d706e2015c02381d70a960d420ebc00f0cb20ddc02b869722a201142a586f8808f011c0e4c16700ae08bc2a587c715b9059e7748ce8821f2bc42b18ae0820333b42b18cd681cf30dc2b18c4281af2aac2b18aa8815b390c4118732808f015c11d804703020fb41b8404780ae08ec023804507da07fa023c0570476011c05680d7119a1eb43a480e71abe03ea073c05704763b4c17f87370151035e02b823b00b21e5406b856319da2bc46e782ff0e8e05343cd87210d5e0fd42d8827d1d6a32642c982510c46059a06bc05900ae08ec0078193199a2b846e782ff01ce1d1c0a6879b0e421abc2d882810c7a166426d810e815b003c40f882f0ae9016661c85631889011e23b8057052e08ec04d85410ba647cc2ca87a50f5a1e643a4824703ae0a240e480d705b2207c194832f08a6115c080831d1eba3d6c02c888d008e02b206bc79900ae373c18c8d6b065a142406b8aa885b3015c06b80a88513015c11d835d2162358405441d780ae075c1ae8d610f29075e00780570476409c41785751abe1e52054cbd70ac62f6a04dc0a901360c2a054c00f06ee02a44238cc68153328c00783e30b020ee204dcca300ae186c66283b9033201a617f82350e6d015e04d80a9198e015c03481d709d60f8c1dc4237a0da0f0a054c06903ae187c02b800f0b761a5476e864b02ae096433080a8845f13c461a41d7801e01a404d822f00ae119c144863b0b021fca0e4c6970c1219ca04dc1c900d2015c34b8657001e0ddc8a887f301361b8c144831b05e63b3a0e4c00f089601a602b81c9001e0ddc03486970e9a1c1c02281ff0f2e0c6c76782370df101a665681b50faa40fc0ff87970aba42c202bc05703fe075c02b81b500d21f520dac66b195904e60da82831a6501a681f8cad0f2e42c4116801300d1015e0eb82d900ae158c09c829f03020c6c1e58351046e3b3c66c42d980ae075c09c83cb05b20f2c2b183f7171618ec3b643f7801e148c17d83de80af075c09c83cb00ae33bc0c0829f063649fc767405783ae04e402b8c1718c60f2c5c78c731186142c16043e3976618ec185405783ae04e41e5805704160c7e31d8aaa80af075c09c83cb001e027c1bc805717663cb4116831e80af075c09c800f079613ec146805705b308b4189405782ae096430f83790622148c14182e7109e015c8d0858d208604a413f91b108d60fac33a8d4905b23a621e5c00f00161e7c66a83cb18822f1c007828d863619ac1608d0d051a1f7a1e5c563001e002c66a879f079619ac3ef876901d630d408f82c1176d0f2e007800b0ac60f2c5db43df88da0f462c790ce879708b4007800b19aa30d41c2c31b1a190c7e18882990506047c07581b51a6a1d8a14cd0b50e82427c18d83790622148c14182fb06e621cc0bb81e3236104e60e481d7201e0a643f9861b063e10244228138863f075c3b081c9045e403c14c87f30512026c18d8d0d045a0c7c09cc467027208bc18185250dc50c7e32c859f000e49940f28107082a0f8c0a184be853308bc144863b08cd08be5a9856316c5075e117900f03ae0a242338299045a0bcc3f981c90c36414c18acd8f0afa127214cc303013642c43a3903f0d5e1d8c34990bb06fa1a2c3118638845f003c225822e84872f942b18be8845f003c1bc86f90d261d3402287070b2e108c1818ec30d061e5a0ffc1ff09b230aa0ffc563045d075e3b0800f0896328a0e6c5230532222a0ccc6e70fcd04e65af8563169d026e58f85631645003e1fb877901361dcc00783cb1da635fa007c7791482196430d800f0d0204e41ef8375039a286c2a58d7e82731964520861b001e1a041cb8198801f026c34a8693000e003a04dc09b001e075c520813907ee1de431d8579079504e61ef81ff0136003c47d8a410ef20c541e5865924ca0e1418f824307ee2904932861b11f6173c6bf8139039a152c50d41398cb2090440d813907a10c7e18f800e870b167c18fcd7f0a4a1ec218ac09b001e18ec1fb409b83ae290432b831507961de404d881f07be0c0c34986810c3e0bcc182c247061a3d6204dc31507961de404d835d07ee0f7c6bf8d0306063b0a04dc1d7148223ec18287bf01361de40e682ff062a0f2c11a830d048e3d42182c65703ae290430f8304862b195c0eb8a410c360c16349868084cf186c32b86cf0b3e090e1f18ea083ff0c0c3bc413d9c260cbc18f82fd0ed21c8c73690d3027a0a020fdc23105fa1f0c3e287cb0e6240fc38f8769054e384c19782811cda434c18f813d82c206fc40485630279075e0fd83df06ea075c0e68a1b1afe152c3bc41fb83f601d40e641fb852e35020ebc37707ed04ae5c58563171d03061c88f46816702cc27285d8815b01fc0eb400b80163a0c1bc91b1021a020c275809f015a002c741837923620434041809f0cb20304121840304ba29347018d212409) (ReplayFast.packedGroup 6 0x199c3ea87db0d5e1f7c3b4894f1d521cc44018801095e1844740886307e23fb4675862901be06fc0cf906480fb193c2df851480bb0de404f81390621010e1868247011e010c04d805d1e5e01f418082ff150d017604d8043011e091c18680a901aa05640658f51070e3d641b183311e2211b431f859b244e09e402e8d8a81ab023c021809b0152091c186836b1ea2032e1818f2d160102a67968a6a813706540ee809b0602010c03c860f0306136c2b191b50a620dac0fa8fcd03de017c792409b811e11b40ee83d1032901762e984a901ca47248fb8f550d6e17a483782611e7901264ad896d04622522021c4a1011e0c3433587df0ed202a40ee83a10086181c7d0836b06c605c40b681590662026a021c4a1011e19ac3ef8769015207741d0830d0ba601741b58fa10c1e115c229845908763e6c7ce8f9f1b4e012402183cd076a129471687770d461c240b0815f07f639cc758850502150176250830d00ba3e8429a860e80bb0564250808f0cd61f7c3b480a903ba0e84186836306620174307817102da026e73c8eb71b5e1b2407090890e0611b40ce858f02d5017621d81590cd61f7c3b483a1051e06fc3ed86af0e421f54398846d0c72163c25482e50196430c04d805d112e3e6442f409b81d2026a065c0e910fa21fc04dc09b0db102a62508247061a01f204dd0650f1e15b426f408f861a091c115858900fb3d441b5837b00cb14ec00440038d2a01947ff90c902ae000c101857d0cd1000e34a8065219201f40478fff02ae3ff41bb88470b0211dc04d84e7078e093c1c682c906ce05ec04a81590c1e33ec68080031a16343c13d8426813743242688695061e190c7ab406589f6160430f867b013640b40bb8377040602540db811f017e02a4123806501ae03542be85511b92351422e84870c460df406580db14fe29f45378f351db642ca06dc0db15562ab411d82f881b742cc3aa875720621eac110823b0c2e2bd2065ca9304fe29ac54285970b16032a06bd02d012a02fc34a838d11620cd42a6835f0931035606a8a8115f62ac42c48a95154a120436640d583862a4c41a8aa08153178470c4065813640b404a820302ae160405480f7093211ac2a680d51b9212746a283a9204e0a2c032839c81ab22c41bb81b70b023b641d492730c1e441c21e40a98136080c04a80f9090e3aca04dc695215609640ab864301aa43dc18a815704b242ac06a86950c8643dc2be86950d1e22c40ef80a6811f1a5418885230c3e293474e825b20060b9c12c86a680fb16041bb8695048e027c30f8a4d200611a412c866103820b2a03cc52d001101662ec81f31f62375c13d8f6c80af020404292470006220a023c67f0cee0b348de83c4808b13b469240398186076c08e8032806f14b4271400f9c1609c2004c0090072003c01b8331000e06040cc8693022d00de01c8047006e011403e876c808f011402b800906020dfc3a88fb5050a043a022c0470012015c18083a50ea1002600482890012015c054804501f6153c3ca4045801200e412140378072040a004c045006e002402c829f011e2eca02cc009008a11dc01c805700f2026c277819901ae07ec93282671d6a039c3128058813700e402b809b032233142a7830a81370114047d26504ce0c5203ec54b00ad01e601c8057052606041b8854f06a1002602b807900fa002466a8181047617c2004c08f045e026c02b80390f3e0c040048166811f00e402b823b23e61eb43a490b122e213ba03cc07900fb058c02b8297008e0bcc1058f0f04fd01e602b81c900f2039c18d8ed1020101e603c803900ae13bc0c080d700b226ec17e8ec280f3015c11d831b1da205340d687c30e3a00e402b829706e201e417f8eb50c7a0a0418286230886180428040798f861d8c01c80570eda33ac57840378cd6015c01b808f007201f4185854100f213bc14280da80f3003c02b804500f20a1406b407d998a015c01b808f008a003c2a0807d00f2036e3ed86af0faa1d4c81f8039001e064c27790b523be45fc0e280ff02fe1bf43ae838b05ca0b5c31c407d80721db403e87df0ed21f6c35787d5207e015c007819306020f7c7548fed07e20e6c17280e9095206fc02c8909199a0494832408f84fe003c02280571766082c02382850cd601e618087d50fb61f7c40887310d5e1da433b867910c63aa47f683f10736022431184cd03c60df40d9818b0d2100de022847700ae003c0c980370416011c17e866b0faa1f6c3ef87310d5e1da41cd90d3070604ac1c0823304fe0a14151807901b6023c3618ea919d6189c448878482571f5439880570416390c13f4047807204aa01bc04508ee00e402b800f032608c401b838509dd00de11882fd008e199c46086411c261d1c39087351f320a0415082a7066e00dc270404785fa08c43ea87df0e6240fc09e82a6808b015c01c84230df201140ff854f0f2d00e601c80570df2011c33181b503fe1f5481f8f8f0f2d026e02b829705e606542b185328073075c007809b00ae0a5c02385810d2a1b140a58039076e016c11787f902ce197c190828511361a540a586c50ea61ed40f883730b0605dc1e940398d2a0ddc157838d0c060a1c458885701aa080c8168095066a06142a686fb00723de424c41d7801e026c0eb858109f6011c04d8057046a016c11787f90c9a059c1908667050a)) (q (ReplayFast.packedGroup 6 0x47449141179c1e045a07fc02112ea01b44ca8831002500863e28021131603fc4c385e1130603e40248303089d03fe07c80ff12a6002c2b3892281ff00844c585e1130603e43e2876519d5008607f80210ac2248a010c7c50eca203c40681930b02002c4c1895306020fc47548fed073612a4172858f004104762c0800681ff157c4c340b38c76012200bc9b10092005c4ab82ff00da15244c24017802e0954031401780c602cc02489970606005c2fe89af0c4a18e43e187cb207e1da4036925d01fe0de44c286df124d03fe05980170cda1d32059c049132e0c0c00b865701fe26bc31286390f8640fc0368063016608b48588984816718748e380b30c9e0a6c02c40ff80c6005c409861d20b61b3c07f83610d261c944d3856b0ed6249a07fd027002f01b403180ff1366005c4d4855b1355005e4d580090aca0ae44d282b10822005c07340ff924e159c4d5404982560024092869300da04744a489470ace156c48e8945089613d449d893500920c6c4a585970b661d543db80fe825725042b28946824b2534036811d1292002432d8f2d045a012409284f5128e159c2b2891d02522502092c9450ab6251a08ec0090a5e25340048947024a08b408e8565128104764a6800900da19ac3ea903f023904960098123897609cc296860c823b1a7408bc4110a5a095a074c1cf01d1042e0e982d481330de404c40d181a2042a089c833041d042e06983f8820714c40044101811e01a60348ac30aca2b22034ca89159e018c56480090ab6104456381e5002f08b4099401184fe225400880690202040c00b8bc7020201a400883750cc6045c30f86030c4619ac19987da82072f341ae8306820304745e380178cb201a44218011802e2f2408586930022040c5e38a91021609fc03d8bab171e0c0c7618100802309fc03d8b8f022600445e34113912a01a430e80171792042c82982410d9e1c94004410b802e2f2413f807b17562e3c5e68011178e167c009866b152208b43ed83030e421abc13e863d0c72094435286231d4501ee034861f00f62f34349847f001101ee00481230cd61f7c3b487db0d5e1f543da87a702162f1c00b8bc9171e01a444a865b022628246d484f504fe0c4c1758597116608b41f591e50556188c1a286ff068e117403687e923b601ec1d0828306fa0bec3be868a822719ac3ed86af0faa1e9c13f88b302263bfa091c10b178e047604781c31799042e08580070249042e5c78017179201a454883030c3e042c5e681230d9d042e08e866a802f01a40958bc70c3a042c5d5808f179a19740048411002d042e0958bc700f22e745c784d702722f345488303173a135c034863d0f961da40048569021504e65c7865d1cc22a42095c12b0f361f6c04788c1179904ae03c8b9d001214bc93b8bcd0cba23043ed879d0d5e09ac13f406980d204960478bcc80d301a45e48b0b04fe03e4142847a80d304945e38b0b152209fc03480f8824b167c585827f025603e4142800901ce08b40928b8f1fce34243994125824a0022095c59f001236a41ff80e6824b16041ff8db682471044004411d912a167c3ed86af001218f4480881701ce13345ce824109ae1bbc5d58123001636a208bcbcd0b5622541c686950c0622c46c88041045a091c6b68bc9022e0af4087411786ee1a5419a83c703aa18c2087c483001100465d5810f1756188c08b81010d661eb41be80111521045e5d58bcd0b2e01e45ce8f031141043e2cb83f300f22e72085c53d0fd249745484103831e12b2080c5ab0b2e2284004853900c503fe23e883f1fe903ee222860c81f30024296800901fe14bc62380f9045a103c00940f9983e2aac2978c4701f203ec621865d0cca1f6c3908101050201bc4c6827d04a22e043ea903f06520c5c0818d77182d040e0ba898c8203040407f861d1556196480e8303182d04065c0852f188e307c55580f901f6310c59182ff0cba19943ea903f1646384c18b87db0e4209f4140825100de26340808175182d04064c6865d0cca1f5481f8e13062e35da07dc52f188e19ac3ea903f170214bc623866b0faa1cc42978c4701fe167c073822d01f60ca418b86f7249103ee2978c4701fe167c073822d15560ca418b86f7187a157c615861b0822002c59182ff043611b207cc52f188e03fc5ed865f0cca1f5481f80fb1886167c07c80e681f714bc07d8aaa81ff023c6238b81063e310207dcc470b0e2f6a07cc22d1abe2e0207bc36b067503a60d1814481cf1e0c00940e5898a0f6a036c06d12e6023e297800880db25ac0478623001214b44b284db00d9023e047896a802f005c13f40df94d2297422f8a4a81b71b6c4e640d780a2459a024c1f5009103562988060819710cc29582b70882193c21040a98e7e104445e83ee8137012c08681a5026d023e2a288050ace156c004891f12d2196c27a8d4d011e16ec225809f12e6491400385df0dee04a410f8104811f159c48f8545129e023c4b0827f12e6026c4b180a912da1a6c1b2896e815325844a7893703ea0bf439b409b8b0225b40348936811f159c48f8545011e160430181c312d9023e2ad89690ace247c004865b09ea13e46a68007013625b4132808f0cba25bc0a181048137159c48f855b12d22014004841107de0ffc3c1408f8cce1f543da827f0b2e253c0478619050a2582047c96304fe) (ReplayFast.packedGroup 6 0x1d42798001005e14bc32d873d0b5208a437582c7092205041aa4031801e00bc00084f30cb61cf41ee8514801f00f4007861f005e13cc000865b23fa138c6d180310a5e183c052403d8062003c30f802f0a5e18142718513014900c6000800f0e7a19dc43a400f801e01d4017852f000213cc32d873d006200f482385a904d217bc340868506a60a540a082c6807b003c00083590e7a216c03a865b075a1a02018c0010e7a003c03a865b00621694340807310b6000403a803c80e701d4000873d0b4a00c4136400f8a2601cc0a9807509e6196c0078399109204da007c00f014501ce02a802f0a42147c039807d149a138c052407d8002196c03e809f05a501f603a84f30cb61bac09382ce80e704d40aa8153005e0004279865b0dee1dd42a881a907ce37ec11486ea80ab00bc297860e805f14c4017403d84da00ee1d68358805f00bc297825506d500be296865b000213cc706821102a61cf430e8075005e145403e8219035d00be32d800109e6383410881530e7a168c7e185a10c3a14bc03a846308de3b74017402b9d66036c7e3400f803a0802000c52f0a5a1944000800f0c3a17242e7822d102e01541928323062e01d429884e30c1a00ac1b5803d05be10d40a282d10076479408f857d057601cc04d862323060b2c17d86390f861f1481f87d7065a09d2015c00f0c3a1cac015407f9e4e004201dceb908e2130c039402b800214c402a809c801f14bc296805500020c94279865b0a621454007807f0056010404b402b80fe015405e84f300021454192865b001e14c40c9802b011a0d0c1b5839709c6183c0f5823d1e6e3dac6e9803b1dad01fe02a80bd005601d4298924d06460c9427980010a2a04d4019865b001e047c290851d1ab20aa421a860b00fe02fc458836a817f111c06d8fc880ff01041b5844700da0b04059405580020c94191807f00a902f62988001013b089c0784081832e037a03fc61f2192021c29880af006604dc1f08a4c80ab14c4000802b064a0c8c32884f30c3e432404380af006604dc1f486bd08d602f2000c02b064a0c8c02a85f30002020401981af08020f641fe809d0a5e08e402084e30c1e02340f5834306820cfc6e98fe31fb23f8479b8ed71f16038403f84ab02be3c2204ec52f00aa0c8c1928001010200cc0d783fd07b214c4200809786d60236271860f010b0d54031400186460c9402a85f3005601d4279852d0a5e144c0db81470002021478d84f71c16177a042c323064a01542f98651005601d428981b70afe03c2000c5110c3e04ac10a800080ab00ac19283230ca201d42798817010e014c02a840d009e149c297812b036e12cc10a8147000307ac0008d9c80570c8c03a802b003214c40428055009e149c33b82f108920b1423283af04450216191802b010a021e03a84f30c3e027405580510a210216015801f09e6145409a856f01e100ae0438531107200ac04380850a623dcc279865b011a025a039c323064a00cc21a807304c605f204bc32506461944344868d0c6646140a7408d811a1874191834f010e02142988f7303aa15542e19266811b021c01587e30a620822043c085060e14bc0438323064a0214019807500561dfc1a083bb04720104296860f0bb22bcc2b28ad6810f021403a802b0efe0c94328861d0a8e06bc2e780ed011a0d6c1dd8207010d0236328861d010a0c940d785cf00ea00ac3bf854701da0c8c019907f0a5e196c11b80f30a62401c04b814f01f5021601580750186021430e8547039614c488f408580ea00ac3bf814d0a5e2064296860f110a0ebc1dd8084805719dc03a802b0bbe072c1e0814c805719dc03a865b0a6202fc8d3802b01aa081c1a78454805719dc32d80bf074e469c29783230056044403a84f30a5a033c28a84f720560b8c046850f06ad023633b8325064601d41a6851f0226023425884e30566460c020817d03d60bda067c1110cb619dc05f91a7064600ac29683a7064a194403a84f3035646e41658d7d2182034c1ab8d17117e148428f88c508e201da05fc323005614c40888677064a194403a865b041203a407b81ab017e033c0aa81d503a60d3c1ab814f096d03de2988209022219dc03a84f309ee0b8c07b810b021202fe1068223017e021a074c3230a62082433b807509e6196c2888129017603a417180f6829b418c9204111877e14c485c40f79ee2044471240bd864a008c088874e812f05541a583430671012602081eb09c63dac6e98f8b1d223f3413b83bb0092058479b402f806638e409b40278a5a14bc0138531041217040a983250cb603dc1b5814d06a62374017821502b202f4031402f83c2170401680750b0a025a013c153005e006c013802d00ea196c0b1848d0a6214bc1b580f70852094a0b1c02d214e187c258414b829610bc0ed857b031903de0a98325005a03dc93d415983d207b20a5c14b0945053627f8325240e0b820a5c4a70295025e30f82cf0962025c2da414b864a00b4013802f09fe006c29a82490cb2383423741458b420fa2043c34f059502160438085010601c445c8fc8827b05bc6b041398aca0042095c48f09c504960308496823b0824080926d0849045e85880f881d303a40d1820481ff1d8c3e18cea8167023c010c99500da0084059898e80432654684899500da008407f89750632197c08b89890ad6))) (q (q (ReplayFast.packedGroup 6 0x1b41ad802c80db033433183b3038e14fc28b865b042600b603892488037147c45840038afa000c0bb88c48007006c001802d1162016c03e86950d1a34943118d9505d220cc1be805b00fa190c1019283023e23cc07c8bdd185a197c14e8666805b1a542dd88330059006e00188b100b601f434a8899003616ec016c64b02ae154c3468d250c860c248fd81cd0fb1006e458805b00fa06e2001c07d0d2a006c0018621021d000e00d8695021e006c27d85510916000a00dc07d00da1a54692801b0d8a1ac200dc4fb0d2a1a341c882b508d218cc1c88553238249ac09f8189005a006c08188b1076e198c29580cb235e444412b407d801201f4009858104e613f203ec695010247942e3848300f9020629880810b02178428c40818a62362412a916680fb10441c4407b822e004203ac1ad01fd01ce0fc83e501cd01b6123821480cf2ac4556802f14dd01961ff800880bf32fc5a38285185d0176000853e80ab3efc43d8fc4802f00c400b404f8c760a340de40498efe08fa022c05d0d6a03aa00bc04f011e011400b804300aa017c00980411a3e019c0248b590a4a2d5a024c23100920192033cae90a4a2b9a02fcb5b187e31bc1808e9500bd0156116805516b630fc637830100bf02b46724055845a017c59090b10e921f7c595804100aa199a02fc05f00cb305418083df01f1017e1168ab9009342c43a386af015a18f463690b1207e1d8c3a487df07e2163c0244017808a2ce46278c1d0602005c11680ad192501561ef8066802f01140478c9500c60c0400b804b8056002200bca39009615ac058822d190a04b400b404f808a023c03c8c9500c630740278a390ad63214025822d0026014e09687830c36104409283d480970c6c51c83290e92159c025404f8636018c2c08c7d002608b419487490aca012e3ef804980ce199a022c08f173601140248bc5009619ac5c68a8f009e07bc032806c809f1f7c3b4925d1719012e03d8049978a0114004865b0b762c240178bc10b0236a2022c1391751010655c8a79165500f626d81ef0ecd00ae0098e6f0562039a010c0211382156c4e44021804200f44e5806d001200ac08f90b50e82427c03689cd057600740bb91d512b900ae4e491e5082200aa01ec06d001202cc27a84d304b215f40d489cd09d2003c4ae403b840e0ec2006cd75001a02848e880ef078d00e6098800880630074004402f8b5600bc14b8663008500be335800900b6180c311802f0fb61abc2d5863709b614b4031402f9e5e0042015c56513710076297800f800201d400e80070d2a1dfc0078389003a0004007800700ea1a543bf80f0801f01d4000801d000e1a543bf804100020074003869500ea151c3bf85310a321cac29682bd00564004007402b8386001c101802b12061594473402b838619ac3ed86af00c6001c02286230ae618da013c69500ea1dfc020401d800213cc32d801d0a62009c28c8d4d0252404c0824027803a14c40c9852d000201d4279802706d200bc7b9805f006207ac218802b1f8e132c01c85151f7a032405d83cf1dee38d405b8db905a2036428e8fca8073144c36980248063187c04f849b1d3a100423a402f803a00bc296848909c63a0c14886bc805f007465a8e830a263a72013c5310a5a000432d82550b76138c0f58026801f1a542988075000a0f2407e800e804f183c1b38fcc801f196c2dd82550d2a14b400084f3000a026417a8515025e003c286864301a6059200ec5310a5a01d401786950efe138c00084f300ea00bc34a877f0a5a0e242188027003a006c19386bb0cb600e41b381eb1dee3f1c73e80df0062036a01cc6550d2a1b2c00f8019003a01d402980510096125416285a90612116c022402780020d9c03a802f0d2a1dfc296800109e6196c3658389076610c427180270072187403182f50a2a452c43a82d0804f07ac27183c9246a3bdc7e38027010238d201cc0750892447c22a402f8a5a00041b4820902b2009c0008369041205640178039010614b4279865b0c3e018401d81370066051c78d80af202608a416e86ea807701847ee8159041213cc32d802d021a046478d80af0caa16a401d8d8f030e224c2be8eb30fca17ac2ac8485241a127a01dc42d031a07642ac40398a5a00740438026806304840bc8b84805f0aec6dd402789c607ac790400fa0ae0bba000c65b000213cc809802f1b0a092a000c5310a5a13cc0078515004e00c400084f30cb600e48bc8602807300c402a80270ba600bc29780750002003c279865b1e2a00e430f80ab043200ec170819a807701d430f821907461c640cd40398082107402784e303d601247c58f6b1f5e037471e402780aa00bc297800f09e6009c30f851502560dac73f8fcd1b7a0e7c0ae8ec10a420212013c52f001e095c03a82190062000401784f30cb600e4167804f23fa066c20e8523004d00e603a82190cb601cc3408031055a050c01782dd009e03bc02a8001001e14bc279865b0e7a47f40cd841d02a6124404f803d00fa00ec01c851d223617e201dc0010e7a17bc01d407d8296107a01ec5eb0bda00f2039c4f30cb6049c375403b8bf2148401d885a806300bc297860b005e00c4031403d86d649cc08e40318062187c03a84f30cb6003c27b802f00021cf42d48229058e0894297803d0a42050442d403d8062187c00780af09ee) (ReplayFast.packedGroup 6 0x14c00b804d009e07bc1808872804f14b42988021000201cc123860f004e019c6c9406183fa164200ac0150655011e2608060805b0f2401680ef057e011a034c40b06dd001e21f800680cf01bc003406589b6001a030c54108e101762a0874e801b155c0064031801214b4030825f00da01740048061001600c4033806500063b4418d806880cb0194139402b827a00aa00ac31b06320052024c57d0019000e0018048804f000c013405f8006017a010c003004101d6001807e80af000c02b407380061622038c00307ad01b60018a0c80d3000c1de4067800616b2031c00303d501860018dba80bb000c6cd405b8006227a02cc00318e901560018b4680a7000c5d8404f8006317a026c0031979010e0018af2807b000c435403980062d8a01ac003110500ae0018c0c802f000c617401580062f82007c00315ad002e0018cef0006002c2b38a688017000c007800b18f1003e0018cef1c2e000c34a8cef189609fc2c0803500922d9c11d90b10e8e00242ad86af0a5a003400384db03ee18da005c00f000633bc004855b0aca003465f84f50a5a002c489800716ce04c4180803d0041003e001827f009233bc0048075001e2d9a002d1670a29000e00480050cc6000c009c01d00850016004801d002a0024002801307fe03c200ac009000a004c00a8051003a13cc00d40138cc6048c10a4005800a002400b802b002609cc40c8072802f08b433587d5207e01ea002c009003a000c3318043002e00140048039009a004a01cc0090cc622f405481230c360f9482584f30a3600e200bc0170012000c33183ff042a048c021404d8ab60ffc006404b8aa20032024c03116ca2f3c6788c490a962bda022c2bb0019006e00d8dfc8083006c083403f80363dba01dc01b09f100e600d8698806b006c72c402f80360baa016c01b0d0100a600d8654804f019c54a8af715f605a45404023800e172419e80550b42167c8d2401f8a62035a00cc01b1d260914306821d0d51005e2ad800d811e00c400c8043003e006401380170082008c00680090a0a19ac3ea903f21621f6c35781930c7a3b2426b84dd164240fc39882a7065e00fc2674027801a008c116804a803f00340118027045a012c00f800c804f003400c866b0faa1cc45c6827f161215dc5bf40198006003665a801b19c22f1461f8023004e338c0148b5b0b7631bc006822d00322baa006c00d053100a60138ce3178a30fc18d8ed119c9009e6708c3f00122f1400b88ff0046002c208861b0b020fbc5ad85cf18de08b471381bb2161008e0118a291b52009c2b38a1d0636005c26d802914ba002433582c11a1a1f6c08f822d0d5e08547f683d513e6013c52d4029804e159c013801713be0c0c29b803d1251009e0118c6b01f229640088103137e11445724023811e000c6dd401f961200bc5e0401b8cb6002200cc3030a521d8c3e188eb0c79003608f8044800f023c01880630012001c33587d5207e006c00f82c30032005408f800d065d007e0048023117a104400f83ef0ab61e0c21580f88047004c21585ae803f22f420883ef0f0608b485881331839006e003801b0cd61f54398800900c619644448011160609fc0f381510ab610445cd8b7907de0ae41428783045a178c152808904b9006e00280068033085c59d4007974a001c372400d846201a2003cc2508f228fc031800b02022cfc2a58ca0800b001c001c00504aa0014001800d0b02002400a853101ae014a006c00301e2000c002801306ee3a4c8258fd7001a22c4011800901c60b7a006c00d000600140098fd706ee00e4026400d800600140098fd71d260ddc32c866306ce05247ed800901c613cc6fe40058d2a030401881a7000a016c001800d023e007a006c00d0d2a00c400283b7004e056c001801b0cc6006432180a680331a540048027000a198c00c80e507560344057840707261062013c003001a0ddc488802703621d3c08d800902761caa013c11f000a016c001801f980a20d46d6401b86ee080c81680951219006634684c90d150016004866b0fba1e843ea903f116215c400680030036007400c800503c614b421b8062800b180c1c683770d2a493400291030d4203bc16d401b801a0e341bb869508360f0c05c80c51c16009c187400d80f2003200cc19500f5003600180190c06016c34a800d06ea012200cc01b2286006400f8215005208e47148395014900a625e9144803f0064006914300c61a5430f801f07760684281835508920d24330401f801a187c00c83750396007c8aa84bd01ea19a200fc00d06ea187c0e58663003e09bc02e401f801a006c00f84c723de458489d401f8032450c031866306aa05cc1b340198d2a000c00683750032006c31986d700d900661768034801b0034001802c801b006c8a180031162180c31180190052003400f867d048e145c02c81bc803f22c41c6869504de00ec1e3400d871a1b5c00d91430cc61a540d38071003e01841f09161001a1262030c06306aa0d6c030853e80e3018c8a186d7003610e4331835506b6069c00c860311620e3434a8d19014a145c29f82130826177c36e40298c060bb41c6801b0d2a024200cc6030dae006c8a18029003209340ef80c680db016c024c0490ef5006e001801b005b016c226401b9162147434a800322860ecc00d88b10c060e3436280cd2182)) (q (ReplayFast.packedGroup 4 0x1e298852f00020d9c29780050a62008427985150b7214b478d806309c6000473e80251b7200fc0b0811503a1001629785310a5a0004003861b082200141b38022800b14c4002800d204214bc29684f31c1a1832006c0070a5e0014028852d09e6007409780190151001e297852d00c6138c279800d025e00740028051000e00647e6400d800a007400f4005800a14bc29880210a5a0074000800d1196018c08f8075002e00543a385650d5e00e47f68058801b04bc09a852f0a5a007400083b70ce2234c27180630a2602d42e78677000e183400e8001076e0ddc0a4838f0a0e234c297852d07260184016804e800f14bc00086be800b14bc01840018a5e14c4013800109e60084029800508221014205806900c6001c2cf802f00821bbc122805b006a01c401e82311e99001e031860d1ba6019c0218565001d00160038053004e13cc002861b0a2a04dc0a9810d009a024c0064005804e13cc0008053000e00142968d42800f0004279805300360004296802709e614540978d4303ca138c031803b00aa16dc3068029028623940198057086a001c1a19175008e01ac0224057825e00cc21a807680ab015c05a4053804e13cc20b91e90061013e0038f951ab202dc02f404d89e6022c1b640079f7a36e40038fc0804f14bc013401780aa) (q (ReplayFast.packedGroup 2 0x194006400b8b2e002a003c52f0062003c00380130e5614b42478493090e02bc09780151a2e455425e8d24802b14b424484f323360174024804a802714bc0028012801f00dc003c5310a5e00041b380071f990036008802b0071001e2978543000b14c4297800106ce14bc003852d000a3c6c03184e31f99) (ReplayFast.packedGroup 1 0x2400e852f0a5a001c00080050022003c00184f3001a0fac28a811f001621ba008c0650071003e0328010801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32479 : (runProg 6 (evenMask 217) (s32479,get4 s32479 0) p32479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h68 h84 h90 h93 h107 h108 h112 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32479 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3985 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z796,(R Z4940 u90 90),Z796,Z796⟩,⟨Z1743,(R Z5469 u117 117),Z1743,Z1743⟩,⟨Z2700,Z6912,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4235,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5071 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u46 Z1935 46),Z5657,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7138,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4650 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u56 Z1197 56),(R Z5195 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),(R Z6094 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3470,Z7378,Z3470,Z3470⟩⟩,⟨⟨Z625,(R Z4809 u117 117),Z625,Z625⟩,⟨Z1555,(R (R (R Z5333 u90 90) u93 93) u112 112),Z1555,Z1555⟩,⟨(R u127 Z2441 127),(R Z6787 u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3656,Z7605,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4975 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R Z5526 u93 93),Z1764,Z1764⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6957 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z294,(R Z4316 u93 93),Z294,Z294⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5096 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,(R Z5703 u117 117),Z1977,Z1977⟩,⟨Z3322,Z7197,Z3322,Z3322⟩⟩,⟨⟨Z452,Z4736,Z452,Z452⟩,⟨(R u57 Z1248 57),(R Z5227 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6716 u68 68),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3512,(R Z7448 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z679,(R Z4834 u117 117),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5358 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6813 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,(R (R Z7695 u28 28) u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4124 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z5002,Z897,Z897⟩,⟨Z1825,(R (R Z5566 u93 93) u112 112),Z1825,Z1825⟩,⟨(R u57 Z2941 57),Z7038,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4396 u93 93) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R Z5125 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2018 71),(R Z5761 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3359,(R (R Z7255 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨Z493,(R Z4757 u84 84),Z493,Z493⟩,⟨Z1369,Z5258,Z1369,Z1369⟩,⟨Z2295,(R Z6739 u68 68),Z2295,Z2295⟩,⟨Z3563,Z7492,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),Z4881,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,(R Z5391 u90 90),Z1652,Z1652⟩,⟨Z2598,(R Z6849 u68 68),Z2598,Z2598⟩,⟨Z3826,(R Z7749 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4168 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5037 u112 112),Z943,Z943⟩,⟨Z1893,Z5609,Z1893,Z1893⟩,⟨(R u57 Z3033 57),Z7076,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4524,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2069,(R Z5821 u112 112),Z2069,Z2069⟩,⟨Z3417,Z7300,Z3417,Z3417⟩⟩,⟨⟨Z557,(R (R Z4785 u90 90) u93 93),Z557,Z557⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5294 u112 112) u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6757 u68 68),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3614,(R (R Z7529 u28 28) u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4914 u84 84) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5429 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,Z6888,Z2642,Z2642⟩,⟨Z3866,(R Z7825 u52 52),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3990,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z807 u112 112),(R (R Z4945 u90 90) u112 112),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1750,(R Z5489 u112 112),Z1750,Z1750⟩,⟨(R (R Z2715 u84 84) u120 120),Z6921,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R Z4268 u90 90),Z247,Z247⟩,⟨Z1046,(R (R Z5076 u84 84) u90 90),Z1046,Z1046⟩,⟨Z1954,Z5666,Z1954,Z1954⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7152,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4657 u112 112) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,(R Z5200 u90 90),Z1222,Z1222⟩,⟨(R u46 Z2143 46),Z6322,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3489,(R Z7413 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z646 u93 93),(R Z4816 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1574,(R Z5341 u90 90),Z1574,Z1574⟩,⟨(R u46 Z2456 46),(R Z6792 u68 68),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3665,(R Z7616 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4983,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u43 43),(R Z5534 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u56 Z2829 56),Z6973,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4341 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R (R Z5105 u84 84) u93 93),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5712,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3327,Z7220,Z3327,Z3327⟩⟩,⟨⟨Z462,Z4743,Z462,Z462⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5237,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),(R (R Z6721 u28 28) u68 68),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3521,Z7454,Z3521,Z3521⟩⟩,⟨⟨Z686,Z4841,Z686,Z686⟩,⟨Z1637,(R Z5365 u90 90),Z1637,Z1637⟩,⟨(R Z2556 u117 117),(R Z6831 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3778,Z7713,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4131 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),(R Z5008 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1845,(R Z5575 u93 93),Z1845,Z1845⟩,⟨(R u121 Z2951 121),Z7055,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4416 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,(R (R Z5131 u84 84) u112 112),Z1125,Z1125⟩,⟨(R u71 Z2023 71),(R Z5768 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,Z7267,Z3376,Z3376⟩⟩,⟨⟨(R Z515 u43 43),(R Z4762 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1375,Z5269,Z1375,Z1375⟩,⟨Z2310,(R Z6743 u68 68),Z2310,Z2310⟩,⟨Z3570,Z7503,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R Z4887 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R (R Z5398 u90 90) u112 112),Z1658,Z1658⟩,⟨Z2607,(R Z6864 u68 68),Z2607,Z2607⟩,⟨Z3830,(R (R Z7757 u28 28) u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z158,(R Z4182 u84 84),Z158,Z158⟩,⟨Z961,(R Z5052 u117 117),Z961,Z961⟩,⟨Z1899,Z5615,Z1899,Z1899⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7090,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4535,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5839 u112 112) u117 117),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3425,Z7309,Z3425,Z3425⟩⟩,⟨⟨Z578,(R Z4791 u90 90),Z578,Z578⟩,⟨(R Z1445 u84 84),(R Z5314 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6764 u68 68),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3619,Z7558,Z3619,Z3619⟩⟩,⟨⟨Z770,(R Z4923 u93 93),Z770,Z770⟩,⟨Z1706,(R Z5436 u112 112),Z1706,Z1706⟩,⟨Z2649,Z6892,Z2649,Z2649⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4955,Z811,Z811⟩,⟨Z1755,(R Z5495 u117 117),Z1755,Z1755⟩,⟨Z2735,Z6927,Z2735,Z2735⟩⟩,⟨⟨Z270,(R (R Z4285 u90 90) u112 112),Z270,Z270⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5081 u84 84) u90 90) u112 112),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1963,Z5681,Z1963,Z1963⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7165 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4668 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),Z5209,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2166 108),(R Z6538 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3498,Z7427,Z3498,Z3498⟩⟩,⟨⟨(R Z651 u93 93),(R Z4821 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u127 Z1589 127),(R Z5346 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6801 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3703,(R Z7641 u52 52),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4084,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,(R Z4987 u117 117),Z875,Z875⟩,⟨(R Z1791 u43 43),(R Z5543 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u127 Z2869 127),(R Z6993 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4356 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1107,(R (R Z5113 u84 84) u93 93),Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z5726,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3337,(R Z7238 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z479,(R Z4747 u117 117),Z479,Z479⟩,⟨Z1341,(R Z5243 u117 117),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6725 u68 68),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3528,Z7469,Z3528,Z3528⟩⟩,⟨⟨(R Z701 u110 110),(R Z4845 u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1641,(R Z5371 u90 90),Z1641,Z1641⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6839 u28 28) u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R Z7732 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4146 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z5015,Z917,Z917⟩,⟨Z1850,(R Z5591 u112 112),Z1850,Z1850⟩,⟨(R u121 Z2962 121),Z7061,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4474,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z5138 u84 84),Z1129,Z1129⟩,⟨Z2035,Z5774,Z2035,Z2035⟩,⟨Z3384,(R Z7276 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z531,Z4769,Z531,Z531⟩,⟨(R Z1389 u123 123),(R Z5273 u117 117),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6748 u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3589,(R Z7512 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4905 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2612,(R Z6875 u68 68),Z2612,Z2612⟩,⟨Z3854,(R (R Z7766 u28 28) u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z162,Z4208,Z162,Z162⟩,⟨(R Z968 u84 84),(R Z5060 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1921 u117 117),(R Z5632 u112 112),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u108 Z3117 108),(R Z7105 u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4564 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5174 u84 84) u112 112) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2105 u43 43),(R Z5858 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3434,(R Z7341 u52 52),Z3434,Z3434⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4795 u90 90) u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5319 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,(R Z6774 u68 68),Z2401,Z2401⟩,⟨Z3635,Z7581,Z3635,Z3635⟩⟩,⟨⟨Z779,Z4927,Z779,Z779⟩,⟨Z1723,(R Z5447 u112 112),Z1723,Z1723⟩,⟨Z2658,Z6896,Z2658,Z2658⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4012,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4962 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,(R Z5521 u93 93),Z1759,Z1759⟩,⟨(R (R Z2744 u54 54) u61 61),Z6940,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R Z4292 u90 90),Z290,Z290⟩,⟨Z1077,(R Z5089 u84 84),Z1077,Z1077⟩,⟨(R Z1972 u110 110),(R (R Z5689 u112 112) u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3317,Z7181,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),Z4703,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5218 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6646 u52 52),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3505,(R Z7442 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z657,Z4827,Z657,Z657⟩,⟨Z1614,(R Z5353 u90 90),Z1614,Z1614⟩,⟨(R u57 Z2515 57),(R Z6809 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3754,Z7668,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z881,Z4994,Z881,Z881⟩,⟨Z1814,(R (R Z5547 u93 93) u117 117),Z1814,Z1814⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7011,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4380 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1113,(R Z5119 u84 84),Z1113,Z1113⟩,⟨(R u71 Z2010 71),(R Z5733 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3352,(R Z7249 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z489 u90 90),(R Z4753 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1363 u28 28),Z5250,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2282 108),(R Z6733 u68 68),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3545,(R Z7488 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z705,Z4857,Z705,Z705⟩,⟨Z1646,(R Z5377 u90 90),Z1646,Z1646⟩,⟨Z2589,(R (R Z6843 u28 28) u68 68),Z2589,Z2589⟩,⟨Z3806,(R Z7741 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z5029 u112 112),Z935,Z935⟩,⟨(R u108 Z1861 108),Z5600,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7071,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4490,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5149 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2044 56),(R Z5784 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3390,Z7294,Z3390,Z3390⟩⟩,⟨⟨Z546,(R Z4777 u112 112),Z546,Z546⟩,⟨(R Z1393 u123 123),(R Z5288 u117 117),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2347 u125 125),(R Z6752 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3606,(R Z7520 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z745 71),(R Z4909 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5423 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,Z6884,Z2633,Z2633⟩,⟨Z3861,(R Z7789 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4226 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R Z5065 u84 84),Z976,Z976⟩,⟨Z1925,(R Z5648 u117 117),Z1925,Z1925⟩,⟨(R u126 Z3203 126),(R Z7126 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z386 u68 68),Z4628,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1175 71),(R Z5185 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z6010 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,(R Z7359 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z609,Z4801,Z609,Z609⟩,⟨(R u126 Z1546 126),(R (R Z5328 u90 90) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z6783 u28 28) u68 68),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3645,(R Z7590 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z784,Z4935,Z784,Z784⟩,⟨Z1735,(R Z5460 u117 117),Z1735,Z1735⟩,⟨(R Z2664 u123 123),Z6901,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3987 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,(R Z4941 u90 90),Z798,Z798⟩,⟨Z1744,(R Z5481 u112 112),Z1744,Z1744⟩,⟨Z2706,Z6918,Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R (R Z5073 u84 84) u90 90),Z1023,Z1023⟩,⟨Z1937,Z5661,Z1937,Z1937⟩,⟨(R u127 Z3246 127),(R Z7143 u52 52),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4652 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u56 Z1200 56),(R Z5196 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2128 121),Z6202,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3471,Z7404,Z3471,Z3471⟩⟩,⟨⟨Z629,(R Z4813 u93 93),Z629,Z629⟩,⟨Z1556,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1556,Z1556⟩,⟨(R u127 Z2443 127),(R Z6788 u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3658,Z7607,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4052 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4977 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5528 u93 93) u117 117),Z1765,Z1765⟩,⟨Z2825,Z6959,Z2825,Z2825⟩⟩,⟨⟨Z295,Z4322,Z295,Z295⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5098 u84 84) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5709,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3323,Z7203,Z3323,Z3323⟩⟩,⟨⟨Z453,(R Z4737 u93 93),Z453,Z453⟩,⟨(R u121 Z1276 121),(R (R Z5228 u93 93) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2226 107),(R Z6717 u68 68),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3515,(R Z7450 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z680,Z4836,Z680,Z680⟩,⟨Z1633,(R (R Z5359 u90 90) u117 117),Z1633,Z1633⟩,⟨(R u121 Z2542 121),(R (R Z6816 u52 52) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,Z7698,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4126 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z5004,Z909,Z909⟩,⟨Z1831,(R (R Z5567 u93 93) u112 112),Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R Z7043 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4400 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,(R Z5127 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z5762,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,Z7258,Z3372,Z3372⟩⟩,⟨⟨Z496,(R Z4758 u84 84),Z496,Z496⟩,⟨Z1370,Z5260,Z1370,Z1370⟩,⟨(R u46 Z2300 46),(R Z6740 u68 68),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3564,Z7494,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R Z4883 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,(R (R Z5393 u90 90) u117 117),Z1654,Z1654⟩,⟨Z2599,(R Z6851 u68 68),Z2599,Z2599⟩,⟨Z3827,(R Z7751 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4171 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,(R (R Z5038 u112 112) u117 117),Z954,Z954⟩,⟨Z1894,(R Z5610 u112 112),Z1894,Z1894⟩,⟨Z3071,Z7077,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R Z4526 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5155 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2077 u112 112) u120 120),Z5826,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3418,Z7302,Z3418,Z3418⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4786 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5296 u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6758 u68 68),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3615,Z7532,Z3615,Z3615⟩⟩,⟨⟨Z758,(R (R Z4917 u84 84) u117 117),Z758,Z758⟩,⟨(R u65 Z1700 65),Z5432,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,Z6889,Z2643,Z2643⟩,⟨Z3868,(R Z7835 u52 52),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3991,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u112 112),(R Z4946 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1752,(R (R Z5490 u112 112) u117 117),Z1752,Z1752⟩,⟨(R Z2716 u84 84),(R Z6922 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z267,(R Z4272 u90 90),Z267,Z267⟩,⟨Z1049,(R (R Z5077 u84 84) u90 90),Z1049,Z1049⟩,⟨Z1956,Z5667,Z1956,Z1956⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7153,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4658 u112 112) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R (R Z5201 u90 90) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u46 Z2154 46),(R Z6394 u52 52),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3491,Z7416,Z3491,Z3491⟩⟩,⟨⟨Z647,(R Z4818 u93 93),Z647,Z647⟩,⟨(R Z1578 u63 63),(R Z5342 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u46 Z2458 46),(R Z6795 u68 68),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3670,(R Z7625 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z4984 u112 112),Z859,Z859⟩,⟨Z1788,(R (R Z5535 u93 93) u112 112),Z1788,Z1788⟩,⟨(R u56 Z2831 56),(R Z6980 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4342 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1104,(R (R (R Z5108 u84 84) u93 93) u112 112),Z1104,Z1104⟩,⟨(R u7 Z1990 7),(R Z5713 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3328,Z7222,Z3328,Z3328⟩⟩,⟨⟨Z467,(R Z4744 u112 112),Z467,Z467⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5239,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6722 u68 68),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3522,Z7461,Z3522,Z3522⟩⟩,⟨⟨Z689,(R Z4842 u112 112),Z689,Z689⟩,⟨Z1638,(R (R Z5366 u90 90) u112 112),Z1638,Z1638⟩,⟨Z2560,(R Z6832 u68 68),Z2560,Z2560⟩,⟨Z3780,(R Z7716 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4136 u84 84) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5010,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z1846 108),(R (R Z5582 u93 93) u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2952 121),Z7056,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4422,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,(R Z5132 u84 84),Z1126,Z1126⟩,⟨Z2024,(R Z5769 u112 112),Z2024,Z2024⟩,⟨Z3378,Z7272,Z3378,Z3378⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4764 u84 84) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1379,(R Z5270 u112 112),Z1379,Z1379⟩,⟨Z2334,(R Z6745 u68 68),Z2334,Z2334⟩,⟨Z3572,Z7506,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),Z4892,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R (R (R Z5399 u90 90) u112 112) u117 117),Z1659,Z1659⟩,⟨Z2608,(R (R Z6867 u52 52) u68 68),Z2608,Z2608⟩,⟨Z3832,(R Z7760 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z159,(R Z4184 u84 84),Z159,Z159⟩,⟨(R Z964 u84 84),(R (R Z5057 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,(R Z5625 u112 112),Z1902,Z1902⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7093 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4558,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5170 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5841 u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3427,Z7325,Z3427,Z3427⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4792 u90 90) u112 112),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5315 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6766 u68 68),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3620,(R Z7559 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z771,Z4924,Z771,Z771⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨Z2651,Z6893,Z2651,Z2651⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4004,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5511 u93 93),Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z6934,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R (R Z4286 u90 90) u112 112),Z287,Z287⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5082 u84 84) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1966,(R Z5683 u117 117),Z1966,Z1966⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7173,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4675,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5211,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 Z2177 108),(R Z6550 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3500,(R Z7434 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z652,(R (R Z4822 u93 93) u117 117),Z652,Z652⟩,⟨(R u127 Z1597 127),(R Z5347 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2507,(R (R Z6804 u52 52) u68 68),Z2507,Z2507⟩,⟨Z3708,(R Z7646 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z876,Z4989,Z876,Z876⟩,⟨(R u107 Z1799 107),(R (R Z5544 u93 93) u112 112),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6995 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4364,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5115 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5728 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3339,Z7241,Z3339,Z3339⟩⟩,⟨⟨Z481,Z4749,Z481,Z481⟩,⟨Z1355,Z5245,Z1355,Z1355⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6726 u68 68),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3530,(R Z7472 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R Z702 u110 110),Z4847,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1642,(R Z5374 u90 90),Z1642,Z1642⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6840 u28 28) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3801,(R Z7734 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,Z5016,Z924,Z924⟩,⟨(R u108 Z1852 108),Z5592,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u121 Z2963 121),Z7063,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4482,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5140 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2036 56),(R Z5775 u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3385,Z7278,Z3385,Z3385⟩⟩,⟨⟨(R u107 Z535 107),(R Z4770 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1390 u123 123),Z5275,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6749 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3591,Z7513,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z739 71),(R Z4906 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5418 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R (R Z6876 u52 52) u68 68),Z2613,Z2613⟩,⟨Z3858,Z7769,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z163,Z4210,Z163,Z163⟩,⟨Z969,(R Z5061 u84 84),Z969,Z969⟩,⟨(R Z1922 u117 117),(R (R Z5634 u112 112) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z3119 u123 123),(R Z7118 u28 28),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u71 Z368 71),Z4571,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R Z5176 u84 84) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5958 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3437,Z7346,Z3437,Z3437⟩⟩,⟨⟨(R u108 Z591 108),(R Z4797 u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5320 u90 90) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2423 u43 43),(R Z6779 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3641,Z7583,Z3641,Z3641⟩⟩,⟨⟨Z780,Z4929,Z780,Z780⟩,⟨Z1724,Z5454,Z1724,Z1724⟩,⟨(R Z2660 u123 123),Z6898,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4022 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z4969 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,(R Z5522 u93 93),Z1760,Z1760⟩,⟨(R u126 Z2815 126),Z6941,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,(R Z4295 u90 90),Z291,Z291⟩,⟨Z1079,(R Z5091 u84 84),Z1079,Z1079⟩,⟨(R Z1974 u110 110),(R Z5691 u112 112),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3318,Z7183,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R Z4716 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5223 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6682 u52 52),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3506,(R Z7444 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z663,Z4828,Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),(R Z6810 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3756,(R Z7689 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4103,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R Z4995 u112 112),Z882,Z882⟩,⟨Z1818,(R Z5549 u93 93),Z1818,Z1818⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7017,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4384 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R (R Z5120 u84 84) u112 112),Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R (R Z5734 u112 112) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3353,(R Z7250 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4754 u84 84) u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1364 u28 28),(R Z5251 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2283 108),(R Z6735 u68 68),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3546,Z7489,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),(R Z4861 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R (R Z5378 u90 90) u117 117),Z1649,Z1649⟩,⟨Z2590,(R (R Z6845 u28 28) u68 68),Z2590,Z2590⟩,⟨Z3809,(R Z7742 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4162 u84 84) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z5030,Z938,Z938⟩,⟨(R Z1867 u68 68),(R Z5601 u112 112),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4492,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z5150 u84 84) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2047 56),(R Z5817 u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3412,Z7295,Z3412,Z3412⟩⟩,⟨⟨Z547,Z4778,Z547,Z547⟩,⟨Z1426,Z5290,Z1426,Z1426⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6753 u68 68),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3609,(R Z7523 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R Z4910 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z5424 u93 93) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z6885,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3862,Z7798,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4228 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R (R Z5066 u84 84) u112 112),Z982,Z982⟩,⟨(R u46 Z1926 46),Z5653,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3204 126),(R Z7130 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z387,Z4631,Z387,Z387⟩,⟨Z1182,(R (R Z5188 u84 84) u117 117),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6022 u52 52) u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3446,(R (R Z7360 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨Z615,(R Z4806 u112 112),Z615,Z615⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5329 u90 90) u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u107 Z2438 107),(R Z6784 u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3647,(R Z7592 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z785,(R Z4937 u90 90),Z785,Z785⟩,⟨Z1736,Z5465,Z1736,Z1736⟩,⟨(R Z2665 u123 123),Z6902,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3988 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z805,(R Z4942 u90 90),Z805,Z805⟩,⟨Z1746,Z5482,Z1746,Z1746⟩,⟨(R Z2713 u120 120),Z6919,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4260 u90 90) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1032,Z1032⟩,⟨Z1951,Z5664,Z1951,Z1951⟩,⟨(R u127 Z3247 127),Z7145,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4654 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,(R Z5197 u90 90),Z1203,Z1203⟩,⟨Z2136,Z6206,Z2136,Z2136⟩,⟨Z3472,Z7406,Z3472,Z3472⟩⟩,⟨⟨Z632,(R Z4814 u93 93),Z632,Z632⟩,⟨Z1558,(R (R Z5338 u90 90) u93 93),Z1558,Z1558⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6790 u68 68),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3661,Z7612,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4056,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z4979,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,(R Z5530 u93 93),Z1768,Z1768⟩,⟨(R u56 Z2826 56),Z6964,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z296,Z4332,Z296,Z296⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5100 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5710 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3325,Z7208,Z3325,Z3325⟩⟩,⟨⟨Z456,Z4738,Z456,Z456⟩,⟨(R u121 Z1277 121),(R Z5229 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2228 107),(R Z6718 u68 68),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3517,(R (R Z7451 u28 28) u52 52),Z3517,Z3517⟩⟩,⟨⟨Z683,Z4838,Z683,Z683⟩,⟨Z1634,(R Z5361 u90 90),Z1634,Z1634⟩,⟨(R u121 Z2547 121),(R Z6822 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3775,Z7705,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4128 u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5005 u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R (R Z5568 u93 93) u112 112) u117 117),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2947 57),Z7046,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4403 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,(R Z5128 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2021 71),(R Z5764 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,Z7260,Z3373,Z3373⟩⟩,⟨⟨Z499,(R Z4760 u84 84),Z499,Z499⟩,⟨Z1372,(R Z5261 u112 112),Z1372,Z1372⟩,⟨(R u46 Z2302 46),(R Z6741 u68 68),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3566,Z7496,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R Z4884 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,(R Z5395 u90 90),Z1655,Z1655⟩,⟨Z2602,(R Z6858 u68 68),Z2602,Z2602⟩,⟨Z3828,(R (R Z7752 u28 28) u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,(R Z5040 u112 112),Z956,Z956⟩,⟨Z1895,Z5611,Z1895,Z1895⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7080 u52 52),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4528 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R Z5165 u84 84) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2078 u112 112),(R Z5833 u117 117),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3422,Z7307,Z3422,Z3422⟩⟩,⟨⟨Z575,(R Z4787 u90 90),Z575,Z575⟩,⟨(R Z1443 u90 90),Z5301,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6759 u68 68),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3616,Z7541,Z3616,Z3616⟩⟩,⟨⟨Z764,(R Z4921 u90 90),Z764,Z764⟩,⟨(R u65 Z1701 65),Z5433,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,Z6890,Z2645,Z2645⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3993 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z809 u112 112),(R Z4950 u90 90),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1753,(R Z5492 u112 112),Z1753,Z1753⟩,⟨(R (R Z2717 u84 84) u120 120),Z6923,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R Z4276 u90 90),Z268,Z268⟩,⟨(R Z1070 u93 93),(R (R Z5078 u84 84) u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1957,(R Z5668 u117 117),Z1957,Z1957⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7156 u52 52),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4660 u112 112) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5203 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6422,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3493,Z7418,Z3493,Z3493⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4819 u93 93) u112 112),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u127 Z1586 127),(R Z5344 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2463,(R (R Z6796 u28 28) u68 68),Z2463,Z2463⟩,⟨Z3689,(R Z7632 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z4985,Z864,Z864⟩,⟨(R Z1789 u43 43),(R Z5536 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2851 u63 63),(R Z6982 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4343 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R (R Z5109 u84 84) u93 93),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3333,(R Z7225 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z470,Z4745,Z470,Z470⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5240 u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6723 u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3524,Z7463,Z3524,Z3524⟩⟩,⟨⟨Z692,Z4843,Z692,Z692⟩,⟨Z1639,(R Z5367 u90 90),Z1639,Z1639⟩,⟨Z2570,(R Z6834 u68 68),Z2570,Z2570⟩,⟨Z3783,Z7717,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4138 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u90 90),Z5013,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1847,Z5588,Z1847,Z1847⟩,⟨(R u121 Z2953 121),(R Z7058 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4440,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,(R (R Z5134 u84 84) u117 117),Z1127,Z1127⟩,⟨Z2030,(R (R Z5770 u112 112) u117 117),Z2030,Z2030⟩,⟨Z3380,Z7273,Z3380,Z3380⟩⟩,⟨⟨(R Z519 u43 43),(R Z4766 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1381,Z5271,Z1381,Z1381⟩,⟨Z2336,(R (R Z6746 u52 52) u68 68),Z2336,Z2336⟩,⟨Z3574,Z7507,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R Z4899 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R Z5401 u90 90) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z6869 u68 68),Z2610,Z2610⟩,⟨Z3833,(R (R Z7761 u28 28) u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z160,(R Z4192 u90 90),Z160,Z160⟩,⟨(R Z966 u84 84),(R Z5058 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R Z5628 u117 117),Z1919,Z1919⟩,⟨(R u108 Z3114 108),Z7100,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z362 71),Z4560,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R (R Z5172 u84 84) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5843 u112 112) u117 117),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3428,Z7332,Z3428,Z3428⟩⟩,⟨⟨(R u108 Z582 108),(R Z4793 u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1461,(R Z5316 u90 90),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6769 u28 28) u68 68),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3632,(R Z7566 u52 52),Z3632,Z3632⟩⟩,⟨⟨Z774,Z4925,Z774,Z774⟩,⟨Z1713,(R Z5439 u117 117),Z1713,Z1713⟩,⟨Z2652,Z6894,Z2652,Z2652⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4006,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4958,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z5513 u93 93),Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),Z6937,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R (R Z4288 u90 90) u112 112),Z288,Z288⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5086 u84 84) u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1969,Z5685,Z1969,Z1969⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7174,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4688,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5212,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2187 u110 110),(R (R Z6562 u28 28) u52 52),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3501,Z7437,Z3501,Z3501⟩⟩,⟨⟨Z653,(R Z4824 u93 93),Z653,Z653⟩,⟨(R Z1600 u93 93),(R (R Z5348 u90 90) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2509 57),(R Z6807 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3749,(R Z7647 u28 28),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z35,(R Z4094 u112 112),Z35,Z35⟩,⟨Z877,Z4991,Z877,Z877⟩,⟨(R u107 Z1805 107),(R Z5545 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2888 56),(R Z6996 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4374 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1109,(R Z5116 u84 84),Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z5730,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3341,Z7243,Z3341,Z3341⟩⟩,⟨⟨Z484,(R Z4751 u84 84),Z484,Z484⟩,⟨Z1358,Z5247,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z6729 u52 52) u68 68),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3531,Z7474,Z3531,Z3531⟩⟩,⟨⟨(R Z703 u110 110),(R Z4852 u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1643,(R (R Z5375 u90 90) u112 112),Z1643,Z1643⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6841 u28 28) u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R Z7736 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4150 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R Z5017 u117 117),Z926,Z926⟩,⟨Z1856,(R Z5594 u117 117),Z1856,Z1856⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7069,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4486 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R Z5141 u84 84) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z5777,Z2041,Z2041⟩,⟨Z3386,Z7284,Z3386,Z3386⟩⟩,⟨⟨(R u107 Z538 107),Z4771,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1391 u123 123),(R Z5285 u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6750 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3593,Z7515,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4907 u84 84) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),(R Z5420 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2629,(R Z6877 u68 68),Z2629,Z2629⟩,⟨Z3859,Z7777,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z164,Z4216,Z164,Z164⟩,⟨Z971,(R Z5062 u84 84),Z971,Z971⟩,⟨(R Z1923 u117 117),(R Z5636 u112 112),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3200 126),Z7121,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4584,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z5962 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,(R Z7355 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z593 u68 68),(R Z4799 u93 93),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u126 Z1541 126),(R Z5321 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2425 u63 63),(R Z6780 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3642,(R Z7586 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z782,(R Z4930 u112 112),Z782,Z782⟩,⟨Z1726,Z5456,Z1726,Z1726⟩,⟨(R Z2661 u123 123),(R Z6899 u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z4971 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z5524 u93 93),Z1761,Z1761⟩,⟨(R u126 Z2816 126),Z6950,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,(R (R Z4300 u90 90) u117 117),Z292,Z292⟩,⟨Z1082,(R Z5092 u84 84),Z1082,Z1082⟩,⟨(R Z1975 u110 110),Z5696,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3319,(R Z7192 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z436,(R Z4733 u84 84),Z436,Z436⟩,⟨(R u57 Z1244 57),(R Z5224 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6713 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3509,(R Z7445 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u46 Z665 46),(R Z4831 u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5356 u90 90) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z6811 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3757,(R Z7690 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4108 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z885,Z4996,Z885,Z885⟩,⟨Z1819,(R (R Z5559 u93 93) u112 112),Z1819,Z1819⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7029 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4392 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1115,(R Z5121 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2013 71),(R Z5736 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3355,(R Z7252 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z491 u90 90),(R Z4755 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1365 u28 28),Z5252,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2284 108),(R Z6737 u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3547,Z7490,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),Z4862,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,(R Z5380 u90 90),Z1650,Z1650⟩,⟨Z2592,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2592,Z2592⟩,⟨Z3823,(R Z7743 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4164 u84 84) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,Z5034,Z940,Z940⟩,⟨Z1871,(R Z5604 u117 117),Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z7073,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4494,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5151 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2049 56),(R Z5818 u112 112),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3413,(R Z7297 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z548,Z4782,Z548,Z548⟩,⟨Z1427,(R Z5292 u112 112),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6754 u28 28) u68 68),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3611,(R Z7524 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z748 71),(R Z4911 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R Z5425 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),Z6886,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3863,(R Z7801 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4229,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5067 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1928,Z5655,Z1928,Z1928⟩,⟨(R u126 Z3206 126),(R Z7132 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4636 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,(R Z5193 u90 90),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6030,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3447,Z7370,Z3447,Z3447⟩⟩,⟨⟨Z620,Z4807,Z620,Z620⟩,⟨Z1553,(R (R Z5330 u90 90) u93 93),Z1553,Z1553⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6785 u68 68),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3649,(R (R Z7595 u28 28) u52 52),Z3649,Z3649⟩⟩,⟨⟨Z787,(R (R Z4938 u90 90) u93 93),Z787,Z787⟩,⟨Z1740,(R Z5466 u112 112),Z1740,Z1740⟩,⟨Z2694,Z6905,Z2694,Z2694⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3989,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z806 u112 112),(R Z4944 u90 90),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1749,(R Z5488 u112 112),Z1749,Z1749⟩,⟨(R (R Z2714 u84 84) u120 120),Z6920,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R (R Z5075 u84 84) u90 90),Z1044,Z1044⟩,⟨Z1953,(R Z5665 u112 112),Z1953,Z1953⟩,⟨(R u127 Z3257 127),Z7147,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4655 u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1210,(R Z5198 u90 90),Z1210,Z1210⟩,⟨(R u46 Z2141 46),Z6266,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3488,Z7408,Z3488,Z3488⟩⟩,⟨⟨Z638,(R Z4815 u93 93),Z638,Z638⟩,⟨Z1559,(R Z5340 u90 90),Z1559,Z1559⟩,⟨(R u127 (R u107 Z2446 107) 127),(R (R Z6791 u52 52) u68 68),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3663,Z7613,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4060 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4981,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z5532 u93 93),Z1771,Z1771⟩,⟨(R u56 Z2828 56),Z6966,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z297,Z4340,Z297,Z297⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5103 u84 84) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5711,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3326,Z7210,Z3326,Z3326⟩⟩,⟨⟨Z459,Z4739,Z459,Z459⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5231 u93 93) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2230 107),(R Z6720 u68 68),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3519,(R Z7452 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z684,Z4839,Z684,Z684⟩,⟨Z1635,(R Z5363 u90 90),Z1635,Z1635⟩,⟨(R u121 Z2548 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3776,Z7707,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4130 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5006,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5570 u93 93) u112 112),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7048,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4408 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,(R Z5130 u84 84),Z1124,Z1124⟩,⟨(R u71 Z2022 71),Z5766,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,Z7265,Z3375,Z3375⟩⟩,⟨⟨Z514,(R (R Z4761 u84 84) u112 112),Z514,Z514⟩,⟨Z1373,Z5266,Z1373,Z1373⟩,⟨(R u46 Z2304 46),(R Z6742 u68 68),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3568,(R Z7499 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4885 u112 112) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,(R (R Z5397 u90 90) u112 112),Z1656,Z1656⟩,⟨Z2605,(R (R Z6861 u52 52) u68 68),Z2605,Z2605⟩,⟨Z3829,(R Z7754 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4176 u84 84) u117 117),Z156,Z156⟩,⟨Z958,(R Z5043 u117 117),Z958,Z958⟩,⟨Z1897,(R Z5613 u117 117),Z1897,Z1897⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7088,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4532,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5167 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u120 120),(R Z5838 u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3424,Z7308,Z3424,Z3424⟩⟩,⟨⟨(R u108 Z576 108),(R Z4788 u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5308 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6762 u52 52) u68 68),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3617,Z7547,Z3617,Z3617⟩⟩,⟨⟨Z765,Z4922,Z765,Z765⟩,⟨(R u65 Z1704 65),Z5435,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R Z6891 u28 28),Z2646,Z2646⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3995 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u112 112),Z4953,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1754,Z5494,Z1754,Z1754⟩,⟨(R (R Z2718 u84 84) u120 120),Z6925,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z269,(R Z4284 u90 90),Z269,Z269⟩,⟨(R Z1072 u117 117),(R (R Z5080 u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1962,Z5670,Z1962,Z1962⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7158,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4666 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5206 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 Z2164 108),(R Z6526 u52 52),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3495,Z7423,Z3495,Z3495⟩⟩,⟨⟨(R Z650 u93 93),(R Z4820 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u127 Z1588 127),(R (R Z5345 u90 90) u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u46 Z2469 46),(R Z6797 u68 68),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3696,Z7638,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z4986,Z873,Z873⟩,⟨(R Z1790 u43 43),(R Z5540 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u127 Z2868 127),(R Z6990 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4344 u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1106,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R Z5725 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3335,Z7231,Z3335,Z3335⟩⟩,⟨⟨Z473,Z4746,Z473,Z473⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5241,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6724 u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3527,Z7468,Z3527,Z3527⟩⟩,⟨⟨(R Z700 u110 110),Z4844,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1640,(R Z5368 u90 90),Z1640,Z1640⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6837 u52 52) u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R Z7725 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5014 u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z1849 108),Z5590,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2961 121),Z7059,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4442 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R Z5136 u84 84),Z1128,Z1128⟩,⟨Z2031,(R Z5772 u112 112),Z2031,Z2031⟩,⟨Z3382,Z7275,Z3382,Z3382⟩⟩,⟨⟨(R u107 Z529 107),(R Z4768 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1384,Z5272,Z1384,Z1384⟩,⟨Z2339,(R Z6747 u68 68),Z2339,Z2339⟩,⟨Z3579,(R Z7510 u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z733 71),(R Z4904 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5406 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R (R Z6872 u52 52) u68 68),Z2611,Z2611⟩,⟨Z3835,(R Z7762 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z161,(R Z4200 u93 93),Z161,Z161⟩,⟨(R Z967 u84 84),(R (R Z5059 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1920 u117 117),Z5630,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u108 Z3116 108),Z7102,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4562 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5173 u84 84) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R (R Z5848 u112 112) u117 117),Z2083,Z2083⟩,⟨Z3430,(R Z7333 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u108 Z585 108),(R Z4794 u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5317 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2370 46),(R Z6772 u68 68),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3633,(R Z7578 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z777,Z4926,Z777,Z777⟩,⟨Z1714,Z5444,Z1714,Z1714⟩,⟨Z2655,Z6895,Z2655,Z2655⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4959 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R (R Z5514 u93 93) u112 112),Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),Z6939,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R Z4289 u90 90),Z289,Z289⟩,⟨Z1076,(R (R Z5088 u84 84) u93 93),Z1076,Z1076⟩,⟨(R Z1971 u110 110),(R Z5687 u112 112),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3303 126),(R Z7178 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4695 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5215 u112 112),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6610,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3503,Z7439,Z3503,Z3503⟩⟩,⟨⟨Z654,Z4826,Z654,Z654⟩,⟨Z1606,(R Z5352 u90 90),Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3750,(R (R Z7650 u28 28) u52 52),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4096 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z879,Z4992,Z879,Z879⟩,⟨(R u107 Z1808 107),(R Z5546 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6999 u28 28) u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4376 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,(R Z5117 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2007 71),(R Z5732 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3351,(R Z7246 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4752 u84 84) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1361,Z5248,Z1361,Z1361⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6731 u68 68),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3534,(R Z7481 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R Z704 u110 110),Z4854,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1644,(R Z5376 u90 90),Z1644,Z1644⟩,⟨Z2587,(R (R Z6842 u28 28) u68 68),Z2587,Z2587⟩,⟨Z3805,(R (R Z7739 u28 28) u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z88,(R Z4152 u84 84),Z88,Z88⟩,⟨Z932,Z5019,Z932,Z932⟩,⟨(R u108 Z1858 108),Z5598,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7070,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R Z4488 u112 112),Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5146 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2042 56),(R Z5779 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3388,(R Z7285 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z540,Z4772,Z540,Z540⟩,⟨(R Z1392 u123 123),Z5287,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6751 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3594,Z7517,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),(R Z4908 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z5421 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,(R (R Z6883 u52 52) u68 68),Z2632,Z2632⟩,⟨Z3860,(R Z7780 u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z166,Z4224,Z166,Z166⟩,⟨Z973,(R Z5063 u84 84),Z973,Z973⟩,⟨Z1924,(R Z5639 u117 117),Z1924,Z1924⟩,⟨(R u126 Z3201 126),Z7123,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4624 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z5181 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,(R Z7357 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z599,Z4800,Z599,Z599⟩,⟨(R u126 Z1542 126),(R (R Z5323 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6782 u68 68),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3644,Z7587,Z3644,Z3644⟩⟩,⟨⟨Z783,(R Z4933 u117 117),Z783,Z783⟩,⟨Z1734,(R Z5457 u112 112),Z1734,Z1734⟩,⟨(R Z2663 u123 123),Z6900,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z4972 u93 93) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R (R Z5525 u93 93) u112 112),Z1762,Z1762⟩,⟨(R u126 Z2818 126),Z6954,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,(R Z4308 u90 90),Z293,Z293⟩,⟨Z1088,(R (R Z5095 u84 84) u112 112),Z1088,Z1088⟩,⟨(R Z1976 u110 110),Z5700,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3321,Z7195,Z3321,Z3321⟩⟩,⟨⟨Z440,(R Z4735 u90 90),Z440,Z440⟩,⟨(R u57 Z1245 57),(R Z5225 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6714 u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3510,(R Z7446 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u46 Z667 46),Z4832,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5357 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6812 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3760,(R Z7692 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z887,Z5000,Z887,Z887⟩,⟨Z1822,(R Z5564 u93 93),Z1822,Z1822⟩,⟨(R u57 Z2939 57),Z7037,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4394 u93 93) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,(R (R Z5123 u84 84) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R Z5748 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3357,(R Z7254 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z492 u90 90),(R Z4756 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1368,Z5256,Z1368,Z1368⟩,⟨(R (R u108 Z2294 108) u112 112),(R (R Z6738 u28 28) u68 68),(R (R u108 Z2294 108) u112 112),(R (R u108 Z2294 108) u112 112)⟩,⟨Z3550,(R Z7491 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R Z4876 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1651,(R (R Z5390 u90 90) u112 112),Z1651,Z1651⟩,⟨Z2596,(R (R Z6847 u28 28) u68 68),Z2596,Z2596⟩,⟨Z3825,(R (R Z7746 u28 28) u52 52),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4165 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,(R Z5036 u112 112),Z942,Z942⟩,⟨Z1879,Z5606,Z1879,Z1879⟩,⟨(R u57 Z3022 57),Z7075,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4508,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R Z5152 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,(R (R Z5819 u112 112) u117 117),Z2052,Z2052⟩,⟨Z3415,Z7298,Z3415,Z3415⟩⟩,⟨⟨Z551,(R Z4784 u90 90),Z551,Z551⟩,⟨Z1439,(R Z5293 u112 112),Z1439,Z1439⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6756 u68 68),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3613,(R Z7526 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),(R Z4913 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2640,Z6887,Z2640,Z2640⟩,⟨Z3864,(R Z7810 u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5069 u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1931,(R Z5656 u112 112),Z1931,Z1931⟩,⟨(R u126 Z3208 126),(R (R Z7135 u28 28) u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1195 56),(R (R Z5194 u90 90) u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6062 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3469,Z7377,Z3469,Z3469⟩⟩,⟨⟨Z621,Z4808,Z621,Z621⟩,⟨Z1554,(R (R Z5332 u90 90) u93 93),Z1554,Z1554⟩,⟨(R u107 Z2440 107),(R Z6786 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3651,Z7598,Z3651,Z3651⟩⟩,⟨⟨Z795,(R Z4939 u90 90),Z795,Z795⟩,⟨Z1741,Z5467,Z1741,Z1741⟩,⟨Z2695,Z6910,Z2695,Z2695⟩,(R Z3978 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32479 ok32479)
