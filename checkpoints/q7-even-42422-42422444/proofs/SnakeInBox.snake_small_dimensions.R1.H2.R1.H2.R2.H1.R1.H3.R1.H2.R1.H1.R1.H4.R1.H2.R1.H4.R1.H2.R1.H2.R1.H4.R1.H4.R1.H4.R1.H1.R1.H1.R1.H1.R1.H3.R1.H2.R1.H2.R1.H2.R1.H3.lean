import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s40468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 1103512761596231716) (lf 57349)) (node (lf 87045020344130017658339344) (lf 918836587893719098) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11953940565910645915652) (lf 837755300651417628) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101305049) (lf 8412553067204515938358) (lf 15101305049) (lf 15101305049))) (node (node (lf 9740061028098951421958) (lf 3457393) (lf 828747002958528520) (lf 9740061028098951421958)) (node (lf 22542605918217) (lf 1008926172358901850) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 864793387331960872) (lf 1679437) (lf 1679437)) (node (lf 66527500755045) (lf 8855401027962940342330) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1450129) (lf 85770967089180) (lf 7969669061156398088212) (lf 1450129)) (node (lf 1958063) (lf 105557411659800) (lf 1958063) (lf 1958063)) (node (lf 14698602707) (lf 8412535047308448284716) (lf 14698602707) (lf 14698602707)) (node (lf 1666396739890462770) (lf 963882478497087564) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85231410240267290920763402) (lf 1080958476085461003) (lf 828753601907441700) (lf 85231410240267290920763402)) (node (lf 1573049) (lf 1035953265466703896) (lf 1573049) (lf 1573049)) (node (lf 14564384981) (lf 1035930175722176564) (lf 14564384981) (lf 14564384981)) (node (lf 3260687) (lf 1103490769484300296) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597573) (lf 3359063) (lf 1103509463463952426) (lf 1597573)) (node (lf 2617548835) (lf 1080966174479351866) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 954848890023739420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1035953273856082082) (lf 954863184614424630) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 95118293082253) (lf 3187075) (lf 828759097586614280) (lf 95118293082253)) (node (lf 102815948431523) (lf 126452897759334) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832738445) (lf 1026926274868150312) (lf 14832738445) (lf 14832738445)) (node (lf 131957033582820) (lf 1026922977675739194) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1220629) (lf 1035913685531148316) (lf 909828289731313684) (lf 1220629)) (node (lf 132503030833297) (lf 1035927976698888216) (lf 132503030833297) (lf 132503030833297)) (node (lf 117112149942421) (lf 8043645201829859950636) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 8486511196778003169364) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 116553870114827) (lf 8781695104366632828964) (lf 1286173)) (node (lf 434221) (lf 85769020833820) (lf 434221) (lf 434221)) (node (lf 999920078253867210) (lf 981896874993221684) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195163) (lf 1103492968776024076) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 1103490773510832196) (lf 2483134469)) (node (lf 55528088969251) (lf 1080969473014235200) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630345) (lf 8855473069064303984668) (lf 1630345) (lf 1630345)) (node (lf 9003056068993060733092) (lf 8855464076158700388406) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723245044590002182) (lf 100064618266648) (lf 6124985642184786214924) (lf 81605370723245044590002182)) (node (lf 3020201997) (lf 1008892084880637976) (lf 3020201997) (lf 3020201997)) (node (lf 14966972619) (lf 1026938369496236072) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929839) (lf 8043744292016778559552) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1237015) (lf 116557292929064) (lf 882806692101259286) (lf 1237015)) (node (lf 12550856883) (lf 1035933474257109016) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 954857687056285740) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007261) (lf 1008923972329013334) (lf 2007261) (lf 2007261))) (node (node (lf 121506840682637) (lf 9060565044) (lf 828759099868315690) (lf 121506840682637)) (node (lf 1532079) (lf 837755296490618908) (lf 1532079) (lf 1532079)) (node (lf 1826911) (lf 1008923970718318644) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 1103489670912180246) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1105927) (lf 3457383) (lf 1103512765085892696) (lf 1105927)) (node (lf 1368103) (lf 1008922873824018516) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 116553870114856) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608413863) (lf 7822338323837052616762) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 123154631229464) (lf 7453205258689818394636) (lf 1187857)) (node (lf 1433647) (lf 126450682626072) (lf 1433647) (lf 1433647)) (node (lf 16174915729) (lf 837764092583641132) (lf 16174915729) (lf 16174915729)) (node (lf 202317723713584) (lf 8855446067257749012544) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 963870386419851398) (lf 94567060111404) (lf 828755800259641370) (lf 963870386419851398)) (node (lf 1396180759362191382) (lf 116556286296088) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 9076798001593970114710) (lf 954863182198259764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 1080987063925211232) (lf 3482023) (lf 3482023))) (node (node (lf 1319071) (lf 963870384875814966) (lf 1044943977549987910) (lf 1319071)) (node (lf 5033746499) (lf 7896026204447548293148) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 123153356161076) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424567) (lf 1103489671583268896) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548869) (lf 3293515) (lf 1103489671985922086) (lf 548869)) (node (lf 123708011454623) (lf 963872584167505978) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 8043645193033766928412) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764448) (lf 837769594302578742) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 221195) (lf 3391859) (lf 6125057697579801018376) (lf 221195)) (node (lf 57727112241161) (lf 119856096542810) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495237412451287052) (lf 981886979388424232) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66527500754985) (lf 8486484160886587736122) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3422724115) (lf 837755296490422283) (lf 7969687075554907602964) (lf 3422724115)) (node (lf 62125695672361) (lf 119852807651352) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 7822257251347178405932) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 1026932873280389196) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 100059182432267) (lf 828755800930730020) (lf 102815008792731)) (node (lf 3959775259) (lf 126451891093528) (lf 3959775259) (lf 3959775259)) (node (lf 1794139) (lf 918839882200645684) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 1103509461182251016) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3227993) (lf 1103490772168654896) (lf 1204363)) (node (lf 11208532131) (lf 981890280943468608) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 963856089278496796) (lf 14430036163) (lf 14430036163)) (node (lf 1603338648727339044) (lf 8486466144289054965814) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112711552835717) (lf 85771235328007) (lf 909828288926007304) (lf 112711552835717)) (node (lf 837765199746654346) (lf 126453166309478) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 105561169854504) (lf 1695823) (lf 1695823)) (node (lf 1630363545428901930) (lf 1080966173204283450) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46732801155093) (lf 85770967646236) (lf 8560262109091584475156) (lf 46732801155093)) (node (lf 1080961229026328720) (lf 918836583665713176) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834406036) (lf 864785693569187884) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 8855464092651374805076) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 117653515960331) (lf 8560081975002093977638) (lf 15944730714125)) (node (lf 12953542839) (lf 6715389547731715719196) (lf 12953542839) (lf 12953542839)) (node (lf 999919527894007962) (lf 112157300195380) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211553) (lf 1103469879568367636) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 1103509465208782916) (lf 4630814725)) (node (lf 55528088969221) (lf 954875276826345479) (lf 55528088969221) (lf 55528088969221)) (node (lf 1777861) (lf 94561490010152) (lf 1777861) (lf 1777861)) (node (lf 61029942616135) (lf 1080963973644107830) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 105557411430407) (lf 7231790286609372577804) (lf 1433745)) (node (lf 130304007577771) (lf 1080949679992307736) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 119853881704488) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143398363182) (lf 963875880487796800) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84022336846697872777953286) (lf 119856096297000) (lf 999900282413105174) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 963882476215304216) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 8855401020266358947884) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023663) (lf 117655798104150) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084556) (lf 131948911951883) (lf 1044936280029069354) (lf 990879889489084556)) (node (lf 864793395251757214) (lf 963856087936040988) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 12913148743045081579550) (lf 1080981565829988404) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195179) (lf 1103475377529241626) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3391851) (lf 828739306377019400) (lf 581639)) (node (lf 88858040197222780681601030) (lf 1026937272601968724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 125351036878888) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941383) (lf 918836586618650682) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 2214731785) (lf 126450682494983) (lf 828753600296828940) (lf 2214731785)) (node (lf 3154468903) (lf 94561490010136) (lf 3154468903) (lf 3154468903)) (node (lf 16175079569) (lf 963864884029063212) (lf 16175079569) (lf 16175079569)) (node (lf 132507192074417) (lf 8855464081656258527296) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 48929945346069) (lf 837764092583575563) (lf 8560027928508030550048) (lf 48929945346069)) (node (lf 101717107859607) (lf 117654858416152) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1026920777309929524) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211529) (lf 1080989262948466788) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 1026920779659116598) (lf 1044946176573243466) (lf 14966579355)) (node (lf 13624729795) (lf 819740901202378780) (lf 13624729795) (lf 13624729795)) (node (lf 14967038111) (lf 125352379449396) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 1103509462792863776) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 1103503965637296166) (lf 286739)) (node (lf 123708011454609) (lf 1008908580172857402) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295801989) (lf 864776897476165660) (lf 14295801989) (lf 14295801989)) (node (lf 6778806339) (lf 8043645207327418089526) (lf 6778806339) (lf 6778806339))) (node (node (lf 1269899) (lf 3252619) (lf 7453223270889304653832) (lf 1269899)) (node (lf 57727649128457) (lf 1035951068658057312) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480331) (lf 102261695397928) (lf 15906480331) (lf 15906480331)) (node (lf 66528037642281) (lf 8412724206189379584058) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013707411) (lf 954848892238331932) (lf 8560009907512451268628) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 7113965592) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 46734814781461) (lf 8412553061706957799468) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 1080976068808933452) (lf 1859795) (lf 1859795))) (node (node (lf 120409073885339) (lf 102263909990452) (lf 8560081973902582349860) (lf 120409073885339)) (node (lf 102816283967642) (lf 85765396955164) (lf 102816283967642) (lf 102816283967642)) (node (lf 1558297154224275482) (lf 1008911876090232884) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 1103469879031496716) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1103509463866605616) (lf 1597603)) (node (lf 11476983971) (lf 1026926274868150283) (lf 11476983971) (lf 11476983971)) (node (lf 15503909063) (lf 8486511165991677591580) (lf 15503909063) (lf 15503909063)) (node (lf 128108474425541) (lf 8265123229802647207990) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7527046280383705464964) (lf 2684551175) (lf 1071957875511640072) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 85764591550488) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 981901273039798312) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 7896161332227578953792) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670547) (lf 9060122664) (lf 7969714098252183502870) (lf 117108525670547)) (node (lf 1466419) (lf 1026922976333217816) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8486421102795223040044) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1080980466855444564) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329101) (lf 119856096297012) (lf 909828290939273254) (lf 1946329101)) (node (lf 12953510063) (lf 8043555121041219354652) (lf 12953510063) (lf 12953510063)) (node (lf 14832853149) (lf 981901273039798324) (lf 14832853149) (lf 14832853149)) (node (lf 3195173) (lf 1103489670777962516) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 1103503967784779846) (lf 13221568645)) (node (lf 125905692565667) (lf 1026932874555457612) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564237449) (lf 1026915279751708712) (lf 14564237449) (lf 14564237449)) (node (lf 61029808136231) (lf 7896071256936496496698) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 112159246352408) (lf 8191020978444014092300) (lf 1695883)) (node (lf 130304007577765) (lf 102258474024984) (lf 130304007577765) (lf 130304007577765)) (node (lf 1843407) (lf 1035953265466703912) (lf 1843407) (lf 1843407)) (node (lf 16175194287) (lf 8412697187890150195264) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546408279781031942) (lf 126452897726504) (lf 8560262110191096102934) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 112158239719448) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 8855464070661142249516) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 1008926170412744794) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 9329115188) (lf 891813893100847152) (lf 2214846491)) (node (lf 12953526449) (lf 1035913683047710748) (lf 12953526449) (lf 12953526449)) (node (lf 123710025195679) (lf 1035947767908483124) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244337) (lf 1103492969715548186) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3539307) (lf 828743704423596040) (lf 1630343)) (node (lf 100617059360931) (lf 116557561659476) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385788735498) (lf 8053489704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266394310) (lf 8486457139288823463994) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715085) (lf 131950724382744) (lf 8560054939110678544396) (lf 10805715085)) (node (lf 11879702695) (lf 963864884028997656) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1035922479140732972) (lf 6107603027) (lf 6107603027)) (node (lf 16175145137) (lf 1035933475465379904) (lf 16175145137) (lf 16175145137))) (node (node (lf 18143619751945) (lf 918828887084204043) (lf 891813892027105312) (lf 18143619751945)) (node (lf 12282290327) (lf 119853881704472) (lf 12282290327) (lf 12282290327)) (node (lf 66526963769429) (lf 100063611633716) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 1103458883646619656) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 100064887128118) (lf 1044957171689521246) (lf 1318945)) (node (lf 1613893) (lf 7822257242551085383708) (lf 1613893) (lf 1613893)) (node (lf 193520556818520) (lf 131948912394292) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195205) (lf 1103478676735262756) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 134702523826218) (lf 1106053)) (node (lf 8265006124671624773776) (lf 1035930175722176523) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182341) (lf 7896161312436369653788) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 864791191127326774) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 3449251) (lf 828753600028393480) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 123154631426144) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 954868679756480552) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404901) (lf 1008908579166224442) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161207443) (lf 1008892087498440732) (lf 828753600833699860) (lf 14161207443)) (node (lf 132503030849709) (lf 918834384642424856) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544182333624451366932) (lf 837764096744439852) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007269) (lf 963886876543598676) (lf 2007269) (lf 2007269))) (node (node (lf 6862900449933387776138) (lf 105562444922932) (lf 972878685588357156) (lf 6862900449933387776138)) (node (lf 483357) (lf 954848888546983964) (lf 483357) (lf 483357)) (node (lf 121510733373595) (lf 1080969471201902644) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 1103478675124649996) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3211615) (lf 134704671424600) (lf 1409359877)) (node (lf 15235113123) (lf 105562176831552) (lf 15235113123) (lf 15235113123)) (node (lf 15637995717) (lf 1026906484061798428) (lf 15637995717) (lf 15637995717)) (node (lf 128108474179749) (lf 8486511180285328752694) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647185) (lf 94567328481304) (lf 5534689831825006821388) (lf 647185)) (node (lf 24741897609229) (lf 864776894657298456) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695943) (lf 1080980466318344232) (lf 1695943) (lf 1695943)) (node (lf 1080994217999302828) (lf 8486457142587358347328) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 116558702747794) (lf 105562176487464) (lf 828753600967917590) (lf 116558702747794)) (node (lf 3691405347) (lf 954868679756480536) (lf 3691405347) (lf 3691405347)) (node (lf 52232641470535) (lf 8043735273822407524396) (lf 52232641470535) (lf 52232641470535)) (node (lf 206716307161192) (lf 981902374564741206) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 86322065875085) (lf 125353654517812) (lf 1071957877524906022) (lf 86322065875085)) (node (lf 1581215) (lf 774704904928591900) (lf 1581215) (lf 1581215)) (node (lf 14832804045) (lf 116555346772020) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 1103469879702585366) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 1103509465611436106) (lf 11074183301)) (node (lf 1026915284114751620) (lf 112159515148364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1908873) (lf 100059182432296) (lf 1908873) (lf 1908873)) (node (lf 131407277777095) (lf 8486367067296275890234) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433759) (lf 117656804573208) (lf 828747003226963980) (lf 1433759)) (node (lf 1062946280693907620) (lf 117653515862040) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1974477) (lf 126451891093544) (lf 1974477) (lf 1974477)) (node (lf 1974385) (lf 981890279936835648) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 131950724382760) (lf 7969714100451206758426) (lf 118209782210711)) (node (lf 1396146124410372118) (lf 1026937269984591896) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 8191327264458147414166) (lf 1080958476622889004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 8486529217773582450784) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 864791193073483830) (lf 1071957878195994672) (lf 6375596059)) (node (lf 106115221553312) (lf 6863008536317934354460) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321423) (lf 1026943867054456884) (lf 15101321423) (lf 15101321423)) (node (lf 3473717) (lf 1103473178908606496) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 828744803935240200) (lf 79790579942186610048679940)) (node (lf 1035927981061849222) (lf 1026938372113596502) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 1026920777309929512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266164902) (lf 8043744288718243676218) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879456905) (lf 85764591550475) (lf 1044936278015803404) (lf 11879456905)) (node (lf 1433771) (lf 1080958476085461016) (lf 1433771) (lf 1433771)) (node (lf 14430150867) (lf 6863008545114027376684) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 7896161338824648720460) (lf 974899) (lf 974899))) (node (node (lf 10330573015638421454868) (lf 1008900883591462956) (lf 1044936279357980704) (lf 10330573015638421454868)) (node (lf 12886417590) (lf 1035951066443415576) (lf 12886417590) (lf 12886417590)) (node (lf 12691792317210438565912) (lf 963872580610506804) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3260685) (lf 1103473177297993736) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777241) (lf 100064887242806) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128261) (lf 8412553052910864777244) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321437) (lf 7822257256844736544822) (lf 15101321437) (lf 15101321437)) (node (lf 3211591) (lf 1103492970386636836) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 1103475378334548006) (lf 90117)) (node (lf 87046200935750735069642768) (lf 954865381221548043) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295802051) (lf 7527136358968959959068) (lf 14295802051) (lf 14295802051)) (node (lf 123709890961569) (lf 8486340043499488362550) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 79174032212100) (lf 3482023) (lf 828750301493461000) (lf 79174032212100)) (node (lf 57727112241189) (lf 1026940568519524363) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 918836583665713192) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498665) (lf 963872582892437562) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1204243) (lf 85765396856843) (lf 8559964871516177481748) (lf 1204243)) (node (lf 1450033) (lf 112155286732824) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 819749698234925100) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 8486484170782192386124) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 1080958477897957420) (lf 7969741127546529169444) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 1080989262411497496) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 102261695397940) (lf 15101272279) (lf 15101272279)) (node (lf 3293455) (lf 1103492968507588616) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3408215) (lf 1103512761998884906) (lf 1204359)) (node (lf 2885984291) (lf 102262634921995) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504384708614) (lf 8855392004271011168284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 8043744286519220420662) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3219847) (lf 8560081958509419560968) (lf 112710479126669)) (node (lf 102816082649251) (lf 126453166194790) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906480269) (lf 1035933474257109032) (lf 15906480269) (lf 15906480269)) (node (lf 61030076604459) (lf 1035930176930496570) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 29138736029715) (lf 85769020735499) (lf 972878684514615316) (lf 29138736029715)) (node (lf 132504104607889) (lf 100062672109592) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307415701) (lf 8265006130714777223212) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 8855446078252865290324) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236565) (lf 116557561364532) (lf 828755801064947750) (lf 18143888236565)) (node (lf 434205) (lf 1080949679992406044) (lf 434205) (lf 434205)) (node (lf 999920078253867162) (lf 1008918473160097844) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 1103509461450686476) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 1103492972534120516) (lf 4630618117)) (node (lf 29140078370853) (lf 105562176946240) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638143175) (lf 1035913684256079900) (lf 15638143175) (lf 15638143175)) (node (lf 9003074083391570215076) (lf 1026920778652483638) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187979) (lf 102258473893895) (lf 6272559594774731063308) (lf 1187979)) (node (lf 11068262641749675245580) (lf 1026906483658555416) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 1080981565829988392) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833839) (lf 8265105220901695832128) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 30238247673875) (lf 116557561364520) (lf 891813891356016662) (lf 30238247673875)) (node (lf 12282388643) (lf 105560230330392) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 8043744281021662281772) (lf 119311441748119) (lf 119311441748119)) (node (lf 1941725) (lf 8855464093750886432854) (lf 1941725) (lf 1941725))) (node (node (lf 121506572181645) (lf 7113965579) (lf 8560081977201117233194) (lf 121506572181645)) (node (lf 1532063) (lf 864776894657495068) (lf 1532063) (lf 1532063)) (node (lf 53332690034775) (lf 1026938369496236084) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 1103490770423824406) (lf 3457321) (lf 3457321)))) (node (node (node (lf 73735) (lf 3309929) (lf 1103509466953613406) (lf 73735)) (node (lf 30239321546787) (lf 1008922874092453972) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829174317131) (lf 117653515960360) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407143526599) (lf 8043699252721969889338) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1140957193) (lf 125353386082328) (lf 7969714092754625363980) (lf 1140957193)) (node (lf 3288719403) (lf 7113867288) (lf 3288719403) (lf 3288719403)) (node (lf 1974497) (lf 864785690750517292) (lf 1974497) (lf 1974497)) (node (lf 202317723664432) (lf 1008911877701107776) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 7896026205551422750854) (lf 94561490010123) (lf 972878684917268506) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 981902372551442456) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 963870381587218484) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 8855473108646722584676) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 981884783385329718) (lf 1071965575314260038) (lf 14966595743)) (node (lf 13624713411) (lf 8043600157037493141532) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 1035953265466703924) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 1103490771094913056) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 1103490771497566246) (lf 155659)) (node (lf 106113677893777) (lf 981886979388424199) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295867589) (lf 8265006121918684200988) (lf 14295867589) (lf 14295867589)) (node (lf 1859683) (lf 7527136373262611120182) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3424627) (lf 6272631650169745866760) (lf 352267)) (node (lf 26940786647049) (lf 1026943869403299936) (lf 26940786647049) (lf 26940786647049)) (node (lf 182524098150412) (lf 1008908577555300392) (lf 182524098150412) (lf 182524098150412)) (node (lf 66528037642341) (lf 981886980462428218) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 864776899422322716) (lf 828750302298767380) (lf 1812127763)) (node (lf 62126769446957) (lf 123151745187864) (lf 62126769446957) (lf 62126769446957)) (node (lf 8043744303020015894674) (lf 7896044227642150830124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 8855473095452583051340) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 100064886702132) (lf 8560054952304818077732) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 8053932056) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909905995) (lf 954868679756480564) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 1103512759717183496) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3277145) (lf 1103492971191943216) (lf 1335435)) (node (lf 11476967587) (lf 981890281211904064) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 963856090218020892) (lf 15503777987) (lf 15503777987)) (node (lf 13134550210374361710628) (lf 963870382929657910) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112711552966797) (lf 102263909990407) (lf 972878683709308936) (lf 112711552966797)) (node (lf 837764100167843978) (lf 131948912394251) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 1035940071326973992) (lf 5302214727) (lf 5302214727)) (node (lf 1630361895557480490) (lf 7822338327135587500096) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46732801187861) (lf 85771236081692) (lf 6272586621870053474326) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 954865381221548056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9002984002601856041108) (lf 8855301941074556616748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023655) (lf 1026937271326900308) (lf 2023655) (lf 2023655))) (node (node (lf 1946378261) (lf 117657073008692) (lf 8781442903887011250214) (lf 1946378261)) (node (lf 12953542831) (lf 6862963500321660567580) (lf 12953542831) (lf 12953542831)) (node (lf 15101305051) (lf 1080976068271767604) (lf 15101305051) (lf 15101305051)) (node (lf 3244321) (lf 1103472078591655956) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 1103512763743715396) (lf 9463472261)) (node (lf 55528894341157) (lf 954875276826345483) (lf 55528894341157) (lf 55528894341157)) (node (lf 1908933) (lf 837764092583575592) (lf 1908933) (lf 1908933)) (node (lf 61029942616103) (lf 1080963974181027894) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 105562176487448) (lf 7305577262904345001996) (lf 1695889)) (node (lf 95119232770189) (lf 85769960259608) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695949) (lf 119854821228584) (lf 1695949) (lf 1695949)) (node (lf 16175194343) (lf 8855401031261475225664) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517438318590189256710) (lf 123154362794024) (lf 1044936278686892054) (lf 84023517438318590189256710)) (node (lf 837769598262853778) (lf 1008918473160097816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804250415255) (lf 963864886311043116) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023647) (lf 1080981566367072342) (lf 2023647) (lf 2023647))) (node (node (lf 990878240020267148) (lf 131950724382772) (lf 1071957877793341482) (lf 990878240020267148)) (node (lf 1581121) (lf 981870486713958428) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 117655797940276) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 1103478676064174106) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3441003) (lf 5534689829625983565832) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 1035944471588290644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 126450682724392) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726941351) (lf 7896161328929044070458) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288473609) (lf 126452897726488) (lf 8560036924712169029644) (lf 3288473609)) (node (lf 7449468971) (lf 837764092583575576) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069697327248) (lf 981879282806980652) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194289) (lf 1026926276210622528) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143619768329) (lf 837764098019508268) (lf 828753601639006240) (lf 18143619768329)) (node (lf 135802102669479) (lf 1080981565829988376) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 1035927976698888244) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 126451891126374) (lf 3227913) (lf 3227913))) (node (node (lf 1302679) (lf 1035927978913873974) (lf 999917876880851032) (lf 1302679)) (node (lf 14161633475) (lf 8855256896282189807644) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 126450951569460) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522881) (lf 1103512761327796256) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 1103509463195516966) (lf 548883)) (node (lf 864779649745649808) (lf 1008908580441292858) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15369543813) (lf 8855301932278463594524) (lf 15369543813) (lf 15369543813)) (node (lf 6778806307) (lf 8265006136212335362102) (lf 6778806307) (lf 6778806307))) (node (node (lf 1400971) (lf 3375481) (lf 8560027915313891016712) (lf 1400971)) (node (lf 10920940892388331929636) (lf 123154362876000) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13758980237) (lf 1080966172666970152) (lf 13758980237) (lf 13758980237)) (node (lf 13282160193960349040680) (lf 8486511182484352008250) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14161191059) (lf 963856091224653852) (lf 6272631656766815633428) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 131948911951896) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 8486340038001930223660) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 8265105231896812109908) (lf 1859763) (lf 1859763))) (node (node (lf 120407194820755) (lf 105557411659783) (lf 882806693040783396) (lf 120407194820755)) (node (lf 532539) (lf 819740897712603164) (lf 532539) (lf 532539)) (node (lf 1558297154224209946) (lf 1026926274868150324) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 1103472078054785036) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 134703329247300) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 1026926277485690944) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1008892085552283676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474425509) (lf 8486484158687564480566) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7527046286980775231620) (lf 9060024344) (lf 8560172030501967134728) (lf 7527046286980775231620)) (node (lf 3288703019) (lf 774704900767711256) (lf 3288703019) (lf 3288703019)) (node (lf 7449731143) (lf 1008922871206674472) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 8043735284817523802176) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 3489988619) (lf 8560009908611962896406) (lf 117108525670533)) (node (lf 3691421747) (lf 102261695397912) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 8855355984270085161004) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 8265123247394833252438) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397525) (lf 123154362794036) (lf 972878685722574886) (lf 88521223397525)) (node (lf 12953510047) (lf 8264916049926136627228) (lf 12953510047) (lf 12953510047)) (node (lf 15101305045) (lf 1008922871206674484) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 1103490770289606676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 1103509465343000646) (lf 10000375941)) (node (lf 125905692565637) (lf 112157300195339) (lf 125905692565637) (lf 125905692565637)) (node (lf 15637979273) (lf 1035922479140667432) (lf 15637979273) (lf 15637979273)) (node (lf 108203214782563847118798886) (lf 8043645209526441345082) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302663) (lf 116557292929048) (lf 8559955859918876213260) (lf 1302663)) (node (lf 130304007577741) (lf 105557411561496) (lf 130304007577741) (lf 130304007577741)) (node (lf 1974479) (lf 1080989262411497512) (lf 1974479) (lf 1974479)) (node (lf 16040911055) (lf 8486484164185122619456) (lf 16040911055) (lf 16040911055))) (node (node (lf 100615985488019) (lf 126453166161960) (lf 6272613645666841002010) (lf 100615985488019)) (node (lf 3557072917) (lf 963886874261880856) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 1026915281094344748) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 1035947769116541018) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 837769595309211702) (lf 909828291610361904) (lf 2214846487)) (node (lf 12953526433) (lf 85769020932124) (lf 12953526433) (lf 12953526433)) (node (lf 123710025162959) (lf 119853881704500) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309873) (lf 1103500666297057306) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3244399) (lf 7969660047360073564168) (lf 1122313)) (node (lf 127005875298467) (lf 1008923973335646294) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 864791188308672552) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266394278) (lf 954865382698156090) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456909) (lf 9060679704) (lf 828759097855049740) (lf 11879456909)) (node (lf 1450159) (lf 1008900880973791256) (lf 1450159) (lf 1450159)) (node (lf 5704933443) (lf 94565113954348) (lf 5704933443) (lf 5704933443)) (node (lf 1085498367919587504) (lf 1080969471202246720) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 48930482233365) (lf 918828891312324652) (lf 909828290536620064) (lf 48930482233365)) (node (lf 16577388695) (lf 1080983764853276696) (lf 16577388695) (lf 16577388695)) (node (lf 53332287332377) (lf 864793387331960884) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 1103463281693196296) (lf 3178765) (lf 3178765))) (node (node (lf 35736342749213) (lf 1080963975187660854) (lf 1071978769453793374) (lf 35736342749213)) (node (lf 55530505150531) (lf 7896044218846057807900) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457315872) (lf 8053932084) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227973) (lf 134702523777060) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1103489672254357546) (lf 1138821)) (node (lf 1008911880453079184) (lf 1035930178205564986) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 8043735265026314502172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 8855301946572114755638) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 8560036922513145774088) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 125351439925259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 963875879145439272) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257893) (lf 8486529196882861523002) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013756563) (lf 1008892087766876188) (lf 6494019607249497178132) (lf 12013756563)) (node (lf 132504104607919) (lf 963870381587218456) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531270608053633044) (lf 7527136367765052981292) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007253) (lf 8412697198885266473044) (lf 2007253) (lf 2007253))) (node (node (lf 8043492070650799079562) (lf 112155286732811) (lf 1044936279626416164) (lf 8043492070650799079562)) (node (lf 532533) (lf 1008892084880736284) (lf 532533) (lf 532533)) (node (lf 122610245066955) (lf 105561169854516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 134702523580428) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3244383) (lf 134705074077790) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 105560230330379) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277897) (lf 8855464061865049227292) (lf 13356277897) (lf 13356277897)) (node (lf 130307497435301) (lf 1008906380142968886) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 253963) (lf 3489857543) (lf 5682263784414951669772) (lf 253963)) (node (lf 3288703013) (lf 954848888546885656) (lf 3288703013) (lf 3288703013)) (node (lf 1827023) (lf 116556286296104) (lf 1827023) (lf 1827023)) (node (lf 1957999) (lf 954868681233039424) (lf 1957999) (lf 1957999))) (node (node (lf 116558232961156) (lf 105562444922920) (lf 7305658333195195957270) (lf 116558232961156)) (node (lf 3691405331) (lf 963875879145439256) (lf 3691405331) (lf 3691405331)) (node (lf 47834326425623) (lf 8265096202707324796972) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161176) (lf 8412724221582542372950) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 121506572230797) (lf 126452897726516) (lf 8560199068592405823526) (lf 121506572230797)) (node (lf 12550856879) (lf 8855211860285916020764) (lf 12550856879) (lf 12550856879)) (node (lf 14832803997) (lf 1080980466318344244) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 1103472078725873686) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 1103512764146368586) (lf 13221666949)) (node (lf 125355399856260) (lf 963886877550231636) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638143113) (lf 102258474123304) (lf 15638143113) (lf 15638143113)) (node (lf 131407277777063) (lf 864793390150582330) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 117653515730955) (lf 7453178237092054122508) (lf 1695903)) (node (lf 1062946280693907596) (lf 119852807553048) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1679505) (lf 8053932072) (lf 1679505) (lf 1679505)) (node (lf 62129856913457) (lf 8412724209487914467392) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 819742003734659206) (lf 9060679720) (lf 6272640667264605274138) (lf 819742003734659206)) (node (lf 1396180759362289702) (lf 1035944469373550616) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9076798002144061571222) (lf 837769590141796404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 8855464099248444571744) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 864791193341919286) (lf 1044942878038360132) (lf 6375596055)) (node (lf 1597507) (lf 7084369465202851627036) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 1035951066443415604) (lf 15101321375) (lf 15101321375)) (node (lf 3506485) (lf 1103475377931894816) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 7969669054559328321544) (lf 9739988966106397196292)) (node (lf 1035927981531652230) (lf 1035945571099918422) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981897982156300426) (lf 1035927976698888232) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9076870067985174806694) (lf 8265105217603160948794) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187977) (lf 85771235426332) (lf 1071957875780075532) (lf 1187977)) (node (lf 16040452267) (lf 94566053412888) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 7084369473998944649260) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 8265096220299510841420) (lf 811091) (lf 811091))) (node (node (lf 10330573015638421438472) (lf 1026915279751708683) (lf 8560172043696106668064) (lf 10330573015638421438472)) (node (lf 12886417590) (lf 123152416636952) (lf 12886417590) (lf 12886417590)) (node (lf 12691900403601495457816) (lf 981886979388424244) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3162383) (lf 1103478674856214536) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293661) (lf 864793392096739386) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021381) (lf 8486340029205837201436) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321433) (lf 7896044233139708969014) (lf 15101321433) (lf 15101321433)) (node (lf 3227975) (lf 1103500666968145956) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 1103478676869480486) (lf 155653)) (node (lf 106113677910173) (lf 954865384912748602) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543875) (lf 7822284264148849655836) (lf 15369543875) (lf 15369543875)) (node (lf 15101304993) (lf 837769593363054646) (lf 15101304993) (lf 15101304993))) (node (node (lf 1138699) (lf 3506545) (lf 7969714090555602108424) (lf 1138699)) (node (lf 26940786663433) (lf 1080983766665396314) (lf 26940786663433) (lf 26940786663433)) (node (lf 182524098199620) (lf 954865381221548072) (lf 182524098199620) (lf 182524098199620)) (node (lf 66528037642343) (lf 8265123232001670463546) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1543675923) (lf 85771235524636) (lf 828747003763834900) (lf 1543675923)) (node (lf 62125695688745) (lf 116553870114840) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 7084387488397454164012) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 981896876067078220) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 94567329103916) (lf 8560036937906308562980) (lf 85232590957989897410068490)) (node (lf 3959840811) (lf 125352379449368) (lf 3959840811) (lf 3959840811)) (node (lf 15101272277) (lf 1080966172666970164) (lf 15101272277) (lf 15101272277)) (node (lf 3326223) (lf 1103500665089097736) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3424599) (lf 134702523875376) (lf 1335431)) (node (lf 3422855203) (lf 102263910498362) (lf 3422855203) (lf 3422855203)) (node (lf 12027736550504854511622) (lf 954848890963263516) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731139018789) (lf 8265105215404137693238) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552868493) (lf 3416479) (lf 882806691161735176) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 1080990363735162982) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 105560230330408) (lf 121509793800333) (lf 121509793800333)) (node (lf 1630363545429098570) (lf 1080966172667363386) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 29139004497941) (lf 85771235967004) (lf 999900282278887444) (lf 29139004497941)) (node (lf 864788446912544912) (lf 1080963973643681816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 8412580083304722071596) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 1008922872817385556) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 117653515960327) (lf 828759099599880230) (lf 18143888236557)) (node (lf 368669) (lf 85769960357916) (lf 368669) (lf 368669)) (node (lf 999920078253801626) (lf 1026932871938015284) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277083) (lf 1103512759985618956) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 1103500669115629636) (lf 2483200005)) (node (lf 55528357437477) (lf 105561169854475) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564253833) (lf 85769960898588) (lf 14564253833) (lf 14564253833)) (node (lf 9003074085041038983332) (lf 8855473083357955145782) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187975) (lf 102263641554968) (lf 6493920523659648335884) (lf 1187975)) (node (lf 97318390292645) (lf 1035913683047514136) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 117655797940264) (lf 14966972615) (lf 14966972615)) (node (lf 13503521126143666995246) (lf 8412679173491640680512) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650343447) (lf 117656804573224) (lf 909828289865531414) (lf 30238650343447)) (node (lf 12282388627) (lf 1080969471201902616) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 8265105209906579554348) (lf 122610110881991) (lf 122610110881991)) (node (lf 16376496348) (lf 1026938370838528086) (lf 16376496348) (lf 16376496348))) (node (node (lf 720662262378037388) (lf 9329000500) (lf 891813892698193962) (lf 720662262378037388)) (node (lf 1499311) (lf 918820090991247388) (lf 1499311) (lf 1499311)) (node (lf 105784551419033653416149022) (lf 1035945568885194804) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522857) (lf 1103500666028621846) (lf 3522857) (lf 3522857)))) (node (node (node (lf 188423) (lf 3342697) (lf 1103512766159634536) (lf 188423)) (node (lf 30239724216359) (lf 1026937272333533268) (lf 30239724216359) (lf 30239724216359)) (node (lf 50032947060803) (lf 119852807651368) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143526567) (lf 8265060181606887161914) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731789) (lf 125351036649483) (lf 828752500785184780) (lf 2214731789)) (node (lf 3288719399) (lf 131948911853592) (lf 3288719399) (lf 3288719399)) (node (lf 1843345) (lf 918828887084269612) (lf 1843345) (lf 1843345)) (node (lf 16175194349) (lf 8486529200181396406336) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143619768341) (lf 94567328546860) (lf 1044936278955327514) (lf 18143619768341)) (node (lf 12416639143) (lf 1008923970718318616) (lf 12416639143) (lf 12416639143)) (node (lf 53332287348821) (lf 981884780365135924) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 1035953266674679908) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 981884783653765174) (lf 972888582535184458) (lf 10671579287)) (node (lf 14161584323) (lf 8264961085922410414108) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 125351439925300) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 1103492970118201376) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 1103492970520854566) (lf 286731)) (node (lf 123705863938193) (lf 981886979388424203) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369609413) (lf 8412580074508629049372) (lf 15369609413) (lf 15369609413)) (node (lf 6913040483) (lf 7822284278442500816950) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3473779) (lf 6493992579054663139336) (lf 614411)) (node (lf 57727649128485) (lf 1026943867054456843) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980293) (lf 1026922976333217832) (lf 13758980293) (lf 13758980293)) (node (lf 62129454227497) (lf 8855419042361449857082) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10134659219) (lf 864776899690758172) (lf 7453205263087864905748) (lf 10134659219)) (node (lf 62126769446953) (lf 125351036878872) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 8043618180232095678508) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 1035940072535146572) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 102263641554996) (lf 828759099465662500) (lf 102814874558611)) (node (lf 12550824107) (lf 131949449314328) (lf 12550824107) (lf 12550824107)) (node (lf 52232909840411) (lf 963875879145439284) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 1103463281961631756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1103500667773452336) (lf 1335443)) (node (lf 12013838499) (lf 1008911878707740736) (lf 12013838499) (lf 12013838499)) (node (lf 14430101703) (lf 8412697168098940895260) (lf 14430101703) (lf 14430101703)) (node (lf 1603336999258325028) (lf 8855401025763917086774) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6346382602072256233604) (lf 85770966892568) (lf 999900281473581064) (lf 6346382602072256233604)) (node (lf 837765199679471754) (lf 131950724382826) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 112158239719464) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 8412634137495366893632) (lf 16175177957) (lf 16175177957))) (node (node (lf 83417800140907063963435012) (lf 94560953106443) (lf 828747003898052630) (lf 83417800140907063963435012)) (node (lf 1080969475564880016) (lf 963872580610506776) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9003002017000365523092) (lf 864785694508711980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023639) (lf 8855473099850629562452) (lf 2023639) (lf 2023639))) (node (node (lf 18143888187405) (lf 119855827861556) (lf 882806693175001126) (lf 18143888187405)) (node (lf 12953542815) (lf 7084324429206577840156) (lf 12953542815) (lf 12953542815)) (node (lf 14832853205) (lf 112158239719476) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 1103478675661520916) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1103492972668338246) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 1008918475777507404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613961) (lf 864785690750451752) (lf 1613961) (lf 1613961)) (node (lf 57731273252903) (lf 7527136375461634375738) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302667) (lf 105557411430411) (lf 7453151215494289850380) (lf 1302667)) (node (lf 130303739125901) (lf 94560953106456) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101190349) (lf 1080987063388209192) (lf 15101190349) (lf 15101190349)) (node (lf 132507192058031) (lf 963875881427320896) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546404981246148614) (lf 125353386082344) (lf 1071957876451164182) (lf 84023517546404981246148614)) (node (lf 3557187621) (lf 1035940071326973976) (lf 3557187621) (lf 3557187621)) (node (lf 122609976631495) (lf 8412697176895033917484) (lf 122609976631495) (lf 122609976631495)) (node (lf 1958111) (lf 8412724223781565628506) (lf 1958111) (lf 1958111))) (node (node (lf 990879889489035404) (lf 9060679732) (lf 8560199070791429079082) (lf 990879889489035404)) (node (lf 4362477601) (lf 1008892084880834588) (lf 4362477601) (lf 4362477601)) (node (lf 123710025195727) (lf 1008926169741606964) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522861) (lf 134702523695130) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3457387) (lf 5903624711100845686792) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 1080980468130512980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 7113965608) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 8043735281518988918842) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 9329000472) (lf 828755799320117260) (lf 3288604689)) (node (lf 7449468967) (lf 864785690750451736) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1008900880973856812) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 1035933474525855808) (lf 16175177961) (lf 16175177961))) (node (node (lf 48930482233367) (lf 864785690750451723) (lf 828759099197227040) (lf 48930482233367)) (node (lf 12282388647) (lf 117655797940248) (lf 12282388647) (lf 12282388647)) (node (lf 53332287348761) (lf 100062672109620) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260681) (lf 1080990362460094566) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 1035927979182309430) (lf 1044953873154637912) (lf 14966579351)) (node (lf 15235375299) (lf 819740902141902876) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 1080990361923141684) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1103473179177041956) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 1103512761730449446) (lf 548899)) (node (lf 1008894837821505680) (lf 1026922976333217803) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377247941) (lf 864776898415689756) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 8412580088802280210486) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 3408249) (lf 8781388844198808289288) (lf 1663115)) (node (lf 1400875) (lf 1080987064931844192) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 102262634922024) (lf 121509793849541) (lf 121509793849541)) (node (lf 13282196222757368004648) (lf 1008908578226700346) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10403111059) (lf 963856091493089308) (lf 6493992585651732906004) (lf 10403111059)) (node (lf 91882494649641645491159056) (lf 8053489688) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531272257522516036) (lf 837764095804915756) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1728691) (lf 8412679184486756958292) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 105562176487476) (lf 891813892295540772) (lf 120409073901723)) (node (lf 483381) (lf 837755296490520604) (lf 483381) (lf 483381)) (node (lf 1558295504352788506) (lf 1035933474257109044) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 1103473177566429196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3473755) (lf 134703463465030) (lf 1089541)) (node (lf 15235080355) (lf 1035933476472012864) (lf 15235080355) (lf 15235080355)) (node (lf 1630405) (lf 1008892086491807772) (lf 1630405) (lf 1630405)) (node (lf 125909316706469) (lf 981884782378696758) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 9328459800) (lf 8560262102494514708488) (lf 253969)) (node (lf 26941055131661) (lf 85765396856856) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1026937269984591912) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 8265096213702441074752) (lf 15906676909) (lf 15906676909))) (node (node (lf 85771907383428) (lf 9328558120) (lf 828752501456273430) (lf 85771907383428)) (node (lf 3959857203) (lf 1080966172666970136) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 918828890037256236) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 8412697199984778100822) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223397517) (lf 123151745187851) (lf 999900283486847014) (lf 88521223397517)) (node (lf 1581239) (lf 8412490002516081475612) (lf 1581239) (lf 1581239)) (node (lf 15101305037) (lf 1026937269984591924) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 1103500665894404116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 1103512763877933126) (lf 11074117765)) (node (lf 94569074278532) (lf 1080976068271767563) (lf 94569074278532) (lf 94569074278532)) (node (lf 1908953) (lf 1080958476085461032) (lf 1908953) (lf 1908953)) (node (lf 128108608643271) (lf 8265006138411358617658) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433735) (lf 116557561364504) (lf 8781316788803793485836) (lf 1433735)) (node (lf 130303739076749) (lf 112155286634520) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079631) (lf 125352379449384) (lf 16175079631) (lf 16175079631)) (node (lf 16040911023) (lf 981890278997311552) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532435) (lf 9329000488) (lf 828750302701420570) (lf 118208171532435)) (node (lf 1387137825643986964) (lf 981901273039798296) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068439) (lf 8855473077860397006892) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 119854821359706) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 837769590141796363) (lf 972878686393663536) (lf 6375612447)) (node (lf 12953460897) (lf 1080949679992504348) (lf 12953460897) (lf 12953460897)) (node (lf 15101321431) (lf 1080983764853276724) (lf 15101321431) (lf 15101321431)) (node (lf 3277107) (lf 1103509462390210586) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 8559955857719852957704) (lf 22541666164741)) (node (lf 819750800901554310) (lf 1008923973604081750) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 954863182198259752) (lf 120410282221763) (lf 120410282221763)) (node (lf 8781695141208057757862) (lf 8855392020763685584954) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187981) (lf 9329115160) (lf 8560081960708442816524) (lf 1187981)) (node (lf 16040468655) (lf 1035922479140667416) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 1080958476085526572) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 105561170198592) (lf 974947) (lf 974947))) (node (node (lf 48929945329673) (lf 954857688062918700) (lf 972878685319921696) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 119854821228568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 918836583665713204) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 1103469878763061256) (lf 3195149) (lf 3195149))) (node (node (lf 53328528793625) (lf 1080963975456096310) (lf 1071984267011932264) (lf 53328528793625)) (node (lf 55531042021443) (lf 8043618171436002656284) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556818464) (lf 131949449314356) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342661) (lf 1103489671851704356) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1103490771766001706) (lf 1204357)) (node (lf 1008911880453062800) (lf 102261695397899) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630279) (lf 8412670146501176623132) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 864791192066850870) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 8781397851398063046664) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 1080989262411497483) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480325) (lf 981890277923356712) (lf 15906480325) (lf 15906480325)) (node (lf 16175145191) (lf 1026922976736215098) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161240211) (lf 1026906483658555403) (lf 828759098391920660) (lf 14161240211)) (node (lf 106114751766673) (lf 981884780365135896) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522401300) (lf 7822284272944942678060) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023543) (lf 981901275053113428) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539944263818) (lf 112159514787892) (lf 1071957877390688292) (lf 8043618172539944263818)) (node (lf 532525) (lf 1026906483658653724) (lf 532525) (lf 532525)) (node (lf 122610245066907) (lf 954875276826345524) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 1103489670241091596) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 134705745166440) (lf 4630585349)) (node (lf 1351717) (lf 105562445267008) (lf 1351717) (lf 1351717)) (node (lf 1777863) (lf 1026906485001322524) (lf 1777863) (lf 1777863)) (node (lf 9003074085041039229124) (lf 8486529194683838267446) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 647199) (lf 9060122648) (lf 5903624713299868942348) (lf 647199)) (node (lf 26941055082509) (lf 963856087935844376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 981902372551442472) (lf 1958095) (lf 1958095)) (node (lf 62129856929895) (lf 8855392024062220468288) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 954848892909928580) (lf 112155286634507) (lf 8560036930209727168534) (lf 954848892909928580)) (node (lf 3959840787) (lf 1008911876090232856) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 954857686116761644) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307046488) (lf 1008923971389489238) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 88521223348365) (lf 126450682724363) (lf 8560262118987189125158) (lf 88521223348365)) (node (lf 12550856863) (lf 774704905868115996) (lf 12550856863) (lf 12550856863)) (node (lf 14832738461) (lf 116556286296116) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 1103478675795738646) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3408231) (lf 1103503968992739416) (lf 13221798021)) (node (lf 1026915284114751620) (lf 963886877818667092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874094915720) (lf 105557411659816) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 135805324288199) (lf 8855301948771138011194) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695919) (lf 119855827861528) (lf 7969687071156861091852) (lf 1695919)) (node (lf 1062944631225090188) (lf 123151745089560) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16175079629) (lf 131949449314344) (lf 16175079629) (lf 16175079629)) (node (lf 202317723713640) (lf 8486511185782886891584) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 963857191810515078) (lf 9329115176) (lf 828753601236353050) (lf 963857191810515078)) (node (lf 1396180759362289686) (lf 116555346771992) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9076770979996205891734) (lf 864791188308672564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 1026943868396666976) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 918834388602028086) (lf 972886383511928902) (lf 10805829787)) (node (lf 4765294659) (lf 7527091322972686172188) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 123152416636980) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359031) (lf 1103478676466827296) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061023700435124228) (lf 3408241) (lf 8559964864919107715080) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 117656804851798) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981896882577490058) (lf 1080963973643681832) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1908841) (lf 8412679170193105797178) (lf 1908841) (lf 1908841))) (node (node (lf 11879587985) (lf 774704900767711243) (lf 5903633724897170210836) (lf 11879587985)) (node (lf 1433767) (lf 100059182432280) (lf 1433767) (lf 1433767)) (node (lf 14295916739) (lf 7822239236948668891180) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 954875279242330188) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 1026915282369413164) (lf 8560262115688654241824) (lf 1269787)) (node (lf 1515702) (lf 1080987063388209176) (lf 1515702) (lf 1515702)) (node (lf 12691900407449987498008) (lf 1008908577555300404) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3211535) (lf 134702523547656) (lf 3211535) (lf 3211535))) (node (node (lf 53328528744465) (lf 864793387331960843) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953868503918561476612) (lf 837755299711893532) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025179297) (lf 8043618185729653817398) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260743) (lf 1103503965503078436) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 134702523793446) (lf 286725)) (node (lf 123705863954589) (lf 963872583899070522) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 7896071240443822080028) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101272225) (lf 8855274924974350483510) (lf 15101272225) (lf 15101272225))) (node (node (lf 106507) (lf 3359091) (lf 8560009900915381501960) (lf 106507)) (node (lf 57727649128487) (lf 119855828107354) (lf 57727649128487) (lf 57727649128487)) (node (lf 182524098199564) (lf 963872580610506792) (lf 182524098199564) (lf 182524098199564)) (node (lf 62129454243881) (lf 8412697184591615311930) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812111379) (lf 819740903148535836) (lf 7453178241490100633620) (lf 1812111379)) (node (lf 35737416605737) (lf 117653515960344) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 7527109346167288709164) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 1008918474770874444) (lf 2007251) (lf 2007251))) (node (node (lf 87421711769747) (lf 100064618266676) (lf 8781397866791225835556) (lf 87421711769747)) (node (lf 3959840795) (lf 1080990361923141656) (lf 3959840795) (lf 3959840795)) (node (lf 123159866687700) (lf 102262634922036) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178773) (lf 1103503963624030216) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3178841) (lf 1103489672657010736) (lf 1597575)) (node (lf 2886000675) (lf 963875882433953856) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8265105201110486532124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727339076) (lf 8412679167994082541622) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 95118293049477) (lf 3383707) (lf 891813890416492552) (lf 95118293049477)) (node (lf 783720904639398026) (lf 126452897874022) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 1080969471201902632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1630363545429098538) (lf 102262635315258) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46731190542357) (lf 1080949681804935196) (lf 1044936278552674324) (lf 46731190542357)) (node (lf 1080969475564880044) (lf 864793387331960856) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002018649834406084) (lf 8486367059599694495788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798647) (lf 8486529211176512684116) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830107) (lf 117656804573236) (lf 7969786164642314584102) (lf 2214830107)) (node (lf 11658630516849915559964) (lf 774704901304713244) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 990912328639266970) (lf 1035940071326974004) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178785) (lf 1103464382010146836) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 1103503967650562116) (lf 4630683653)) (node (lf 55528894308389) (lf 105562445381696) (lf 55528894308389) (lf 55528894308389)) (node (lf 15637995657) (lf 1080949680529866780) (lf 15637995657) (lf 15637995657)) (node (lf 1892455) (lf 1035927977907241014) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 102263909990424) (lf 828743704692031500) (lf 1302673)) (node (lf 97318390292621) (lf 85769020735512) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1035947767908483112) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 8486466149786613104704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447000599) (lf 119855827861544) (lf 972878684648833046) (lf 47832447000599)) (node (lf 12550824099) (lf 105561169854488) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 963864885371519020) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577847519) (lf 1035945570093285462) (lf 16577847519) (lf 16577847519))) (node (node (lf 990879889489084564) (lf 131948911951879) (lf 972878685991010346) (lf 990879889489084564)) (node (lf 1499295) (lf 954848888547082268) (lf 1499295) (lf 1499295)) (node (lf 12913153249393488019486) (lf 117654858416180) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162411) (lf 1103509462121775126) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3359083) (lf 5460866824533992112136) (lf 319495)) (node (lf 56628540153895) (lf 1026937269984591883) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829040083011) (lf 123151745187880) (lf 58829040083011) (lf 58829040083011)) (node (lf 127008828350631) (lf 8855355991966666555450) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 125353654517784) (lf 8560027917512914272268) (lf 3288473613)) (node (lf 7449485359) (lf 8053391384) (lf 7449485359) (lf 7449485359)) (node (lf 1974417) (lf 954857684640104492) (lf 1974417) (lf 1974417)) (node (lf 16175194345) (lf 1026926275271098432) (lf 16175194345) (lf 16175194345))) (node (node (lf 13745439023113) (lf 819749699241558060) (lf 828752502127362080) (lf 13745439023113)) (node (lf 12416639127) (lf 1026938369496236056) (lf 12416639127) (lf 12416639127)) (node (lf 66526426882133) (lf 1008906378532012084) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 125352379498596) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 1008906381149601846) (lf 999910180299456586) (lf 1302683)) (node (lf 15235326147) (lf 8486322014807327686684) (lf 15235326147) (lf 15235326147)) (node (lf 14967038159) (lf 1080989262411497524) (lf 14967038159) (lf 14967038159)) (node (lf 3309885) (lf 1103500666699710496) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548875) (lf 3440973) (lf 1103500667102363686) (lf 548875)) (node (lf 123708011454621) (lf 981886982677020730) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369674949) (lf 8486367050803601473564) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 7896071254737473241142) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3506547) (lf 828752500516749320) (lf 1155211)) (node (lf 57727112224777) (lf 1026943869671735392) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738507) (lf 1035930175722176552) (lf 14832738507) (lf 14832738507)) (node (lf 66527500738601) (lf 981886981401952314) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403094675) (lf 918820095219302428) (lf 7969714097152671875092) (lf 10403094675)) (node (lf 62125695639569) (lf 126450682724376) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972369429) (lf 8264979109117012951084) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 112158239965260) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 102258474123275) (lf 7969786163542802956324) (lf 120407060603027)) (node (lf 12550758555) (lf 774704900767809564) (lf 12550758555) (lf 12550758555)) (node (lf 1558297154224275530) (lf 981890277923356724) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 1103466580496564236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1103503966308384816) (lf 1597587)) (node (lf 15235063971) (lf 1026926277217255488) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 981870487788011548) (lf 15503843527) (lf 15503843527)) (node (lf 1603338648727093284) (lf 963870383869182006) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7526974222789667537028) (lf 85771235328024) (lf 1044936277747367944) (lf 7526974222789667537028)) (node (lf 1417261) (lf 9329115242) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 963886874261880872) (lf 7449731147) (lf 7449731147)) (node (lf 16175177933) (lf 918839885153534016) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980732527781374738436) (lf 94567328481320) (lf 828750302432985110) (lf 83418980732527781374738436)) (node (lf 1080969475564863632) (lf 1008908577555300376) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9003002018649834291348) (lf 8412634126500250615852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023607) (lf 1035944470581657684) (lf 2023607) (lf 2023607))) (node (node (lf 2214830101) (lf 119852807651339) (lf 891813892429758502) (lf 2214830101)) (node (lf 1581243) (lf 7822194192156302082076) (lf 1581243) (lf 1581243)) (node (lf 14832853197) (lf 963886874261880884) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 134702523645972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 1103500669249847366) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 1026932871938015243) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143173) (lf 918828887084204072) (lf 15638143173) (lf 15638143173)) (node (lf 56631493189671) (lf 7822284280641524072506) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433739) (lf 105562444922904) (lf 7969660049559096819724) (lf 1433739)) (node (lf 97318390243469) (lf 3489988632) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174932173) (lf 123153356161064) (lf 16174932173) (lf 16174932173)) (node (lf 16175194319) (lf 8265123235300205346880) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517546408279848181766) (lf 125353654517800) (lf 8560172038198548529174) (lf 84023517546408279848181766)) (node (lf 3557187605) (lf 112157300195352) (lf 3557187605) (lf 3557187605)) (node (lf 122609976631447) (lf 1008900882584829996) (lf 122609976631447) (lf 122609976631447)) (node (lf 16510730462) (lf 8486511200076538052698) (lf 16510730462) (lf 16510730462))) (node (node (lf 1302559) (lf 8053489675) (lf 882806693846089776) (lf 1302559)) (node (lf 175926222913568) (lf 1026906483658752028) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321435) (lf 1026940568519524404) (lf 15101321435) (lf 15101321435)) (node (lf 3178801) (lf 1103489671180615706) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3506539) (lf 6272559592575707807752) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 116557293224020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 131948911951912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805189808295) (lf 8265096210403906191418) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731940489) (lf 131950455947288) (lf 7453250294686092181516) (lf 9731940489)) (node (lf 11879702699) (lf 954857684640038936) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1026915279751774252) (lf 5839167571) (lf 5839167571)) (node (lf 16175177905) (lf 8855473088855513284672) (lf 16175177905) (lf 16175177905))) (node (node (lf 48929945346057) (lf 918828891043889196) (lf 882806692772347936) (lf 48929945346057)) (node (lf 12282388631) (lf 1026940568519524376) (lf 12282388631) (lf 12282388631)) (node (lf 66526426882073) (lf 1080963973643681844) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 131949449314410) (lf 3293449) (lf 3293449))) (node (node (lf 1826975) (lf 100064618692662) (lf 1071975470918910040) (lf 1826975)) (node (lf 8338874188302428700867) (lf 7084387479601361141788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 126451891093556) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178821) (lf 1103475378200330276) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 1103478677137915946) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 1026922978950807610) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111747289221) (lf 918820093004709916) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 8486367065097252634678) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3424633) (lf 6494001586253917896712) (lf 1155085)) (node (lf 58827831877675) (lf 123154362990688) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 918839882200645672) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196226605860028456) (lf 8855446063959214129210) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 12013723795) (lf 981870490002604060) (lf 828752501322055700) (lf 12013723795)) (node (lf 106114751783085) (lf 864791188308672536) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522515988) (lf 8855274919476792344620) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1108019663920054450) (lf 8855401042256591503444) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073868947) (lf 105557411659787) (lf 909828290805055524) (lf 120409073868947)) (node (lf 483373) (lf 864776894657396764) (lf 483373) (lf 483373)) (node (lf 12765570287405265141786) (lf 105560230330420) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 1103475376589717516) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3490139) (lf 134703731900490) (lf 872488965)) (node (lf 12013887651) (lf 1035933474257109003) (lf 12013887651) (lf 12013887651)) (node (lf 14564253893) (lf 8486529180390187106332) (lf 14564253893) (lf 14564253893)) (node (lf 130307766132901) (lf 8412724203990356328502) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 385041) (lf 94567060045848) (lf 8781695088973470040072) (lf 385041)) (node (lf 3020251173) (lf 837755296490422296) (lf 3020251173) (lf 3020251173)) (node (lf 1695947) (lf 1035944469373550632) (lf 1695947) (lf 1695947)) (node (lf 15906480301) (lf 8412670166292385923136) (lf 15906480301) (lf 15906480301))) (node (node (lf 954848892909928580) (lf 102263909990440) (lf 8560027923010472411158) (lf 954848892909928580)) (node (lf 3959873587) (lf 102262634922008) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 7896161321232462676012) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264484952) (lf 8855419057754612645974) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 121506840682651) (lf 125351036878859) (lf 1044936279760633894) (lf 121506840682651)) (node (lf 1581231) (lf 8486276978811053899804) (lf 1581231) (lf 1581231)) (node (lf 15101304989) (lf 1035944469373550644) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 1103509461987557396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 1103500669518282826) (lf 13221601413)) (node (lf 125355869642914) (lf 112159246712908) (lf 125355869642914) (lf 125355869642914)) (node (lf 1777801) (lf 94566053412904) (lf 1777801) (lf 1777801)) (node (lf 128108608643239) (lf 8412580091001303466042) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695879) (lf 117653515730951) (lf 6272586616372495335436) (lf 1695879)) (node (lf 792728653582860428) (lf 116553870016536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843405) (lf 1080990361923141672) (lf 1843405) (lf 1843405)) (node (lf 1080995317645164718) (lf 8855419045659984740416) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782145171) (lf 131950455947304) (lf 7453205266386399789082) (lf 118209782145171)) (node (lf 1499191) (lf 1008922871206674456) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 94566053920812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 1080983765390327898) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 837769595577647158) (lf 1044936280431722544) (lf 2080595991)) (node (lf 106115288670369) (lf 85769960456220) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025162911) (lf 119854821228596) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391797) (lf 1103472079396962336) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541666230281) (lf 3309935) (lf 5903633718300100444168) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 1026938371845161046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 963870381587218472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076843046387410583718) (lf 954865383637680186) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715081) (lf 85770966990876) (lf 891813890684928012) (lf 10805715081)) (node (lf 11745452199) (lf 94565113888792) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 94566053478444) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1080969471739166784) (lf 974931) (lf 974931))) (node (node (lf 48930482233353) (lf 981879285827190828) (lf 999900283084193824) (lf 48930482233353)) (node (lf 12886417590) (lf 1026943867054456856) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769369) (lf 954865381221548084) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 1103472077786349576) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732825) (lf 100064618807350) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 8264979100320919928860) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556769312) (lf 7527109351664846848054) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162439) (lf 1103490771363348516) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1103503965905731626) (lf 1335429)) (node (lf 1335331) (lf 102263910383674) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 8486457122796149047324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007331) (lf 918834387595395126) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 828755799051681800) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 1080989264223535204) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758931085) (lf 1008911876090232872) (lf 13758931085) (lf 13758931085)) (node (lf 16175145189) (lf 8855464078357723643962) (lf 16175145189) (lf 16175145189))) (node (node (lf 7748434236364146507923) (lf 1026906486276390940) (lf 882806691967041556) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 1008906378532012056) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530389) (lf 7896071249239915102252) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 8412724220483030745172) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618172539877081226) (lf 116557292929076) (lf 8560199067492894195748) (lf 8043618172539877081226)) (node (lf 532509) (lf 1035913683047612444) (lf 532509) (lf 532509)) (node (lf 122610245001371) (lf 963882476215304244) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 1103490769752735756) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 134706147819630) (lf 1409392645)) (node (lf 29139809902627) (lf 1080969472745799744) (lf 29139809902627) (lf 29139809902627)) (node (lf 1908935) (lf 1035913683316555804) (lf 1908935) (lf 1908935)) (node (lf 9003074085041039229092) (lf 1026920777712959542) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 647215) (lf 9328558104) (lf 6051198665889813790732) (lf 647215)) (node (lf 3288702989) (lf 981870486713761816) (lf 3288702989) (lf 3288702989)) (node (lf 13893198023) (lf 1008923970718318632) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929871) (lf 954868682172563520) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 116558702747780) (lf 112159514787880) (lf 828759098526138390) (lf 116558702747780)) (node (lf 92484965266054652776169490) (lf 1026926274868150296) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151126) (lf 8855392013067104190508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 8855446079352376918102) (lf 2007277) (lf 2007277))) (node (node (lf 121506840682645) (lf 126453166161972) (lf 8781695105466144456742) (lf 121506840682645)) (node (lf 1532087) (lf 819740897712701468) (lf 1532087) (lf 1532087)) (node (lf 8265136760400524181660) (lf 981902372551442484) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326247) (lf 134702523662358) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 1103509466550960216) (lf 7231862348606289805445)) (node (lf 125355869642884) (lf 981901276328181844) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 112155286732840) (lf 1663051) (lf 1663051)) (node (lf 135805324288167) (lf 864793391090106426) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7600842271574581133446) (lf 119856096296984) (lf 828750301761896460) (lf 7600842271574581133446)) (node (lf 1062946280693858444) (lf 125351036780568) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101173905) (lf 819749693805723692) (lf 15101173905) (lf 15101173905)) (node (lf 1657386792662138928) (lf 1008911876761583680) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 963870385950048390) (lf 94561490010119) (lf 6494019610548032061466) (lf 963870385950048390)) (node (lf 11437512780695877238806) (lf 1080980466318344216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061472918) (lf 918834384642424884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326211) (lf 1035951067651424352) (lf 3326211) (lf 3326211))) (node (node (lf 10805829783) (lf 954863185621057590) (lf 999907981276201030) (lf 10805829783)) (node (lf 5033730115) (lf 7822239228152575868956) (lf 5033730115) (lf 5033730115)) (node (lf 14967070935) (lf 1080987063388209204) (lf 14967070935) (lf 14967070935)) (node (lf 3408183) (lf 134702523744288) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061028098481635332) (lf 3441009) (lf 6272586614173472079880) (lf 9740061028098481635332)) (node (lf 26940786663461) (lf 117657073287254) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 100063611633704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129454243941) (lf 8486466146488078221370) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1319057) (lf 774704907143184412) (lf 828744804740546580) (lf 1319057)) (node (lf 16040452263) (lf 102258474123288) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 8043600165833586163756) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 8265105227498765598796) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 94565113888779) (lf 6494001601647080685604) (lf 50031738724379)) (node (lf 12886417590) (lf 123153356161048) (lf 12886417590) (lf 12886417590)) (node (lf 123709622509781) (lf 1026922976333217844) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244303) (lf 1103489669972656136) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293657) (lf 864793392365174842) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940561512599404548) (lf 8855274910680699322396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321377) (lf 8264979114614571089974) (lf 15101321377) (lf 15101321377)) (node (lf 3293511) (lf 1103509463061299236) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p40468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a3aec75d013d1e3643a878ca6af1fdc3b353558f421fe2968d2d101814a7e174929ea6a704049a753518ff220164518804a69f024c17780de88f7025423d477b80c603043bd88a10ece01f400392a0a69b0c8406f52d381824b4c0a5534b8d3a19da23fc09508fd4d2603782f101bd4d1e26d80dea68b032c19653438c4609629a0c037013d1f2e3b587caa66f03ac2559336a67f03ac258864d266d4cf63ae809aa6770dc433b47858f0a030299cc6a308e14cde148875980c61d6299ac77b01814cce060877b11421d9c03e52a1a54209aa444c8a511121c02998c6f106594cbe0b580e90103018c040532d8ed61f42995d29901014b6e0b580e9050a0b943de407b80c601ea958c063007a01ea3dec06325b620fc3de82690022001c95852db80c61dbc3cb92daa5a34b4413653298de20ca2993c7930f454aee00b80c125761d5295ec09325794c9603681ed0a8e0572991c3d307011fce44887f2a64308ac16d531f821a4a8a400c7e910013c360de8f0c8ebb1d74060531d80aa0b2c98dc22b04a91df63be80c0a6332cd41ca8b12a62f08a49635315821a01b40f5815aa627018c071809b00f64c463b58776a61f13dc2e18590a52701bc949530d89e2145214cc08b05314bee14987c311353a966f883951d49396e97d8e5aa60f4c1c6c1530b872e360a984c3951a294c1e1c98d96a60b0e541cd8e5a8fcb22943f2528f80d60134947530381e60b3c1924bfd872a2ff2056c08f01e60b3c0565301872a2cca5aecb5d162236e40938bd296bb2d74092812918412d765ae812b158d4bfe17882748f87220c3e1528d89e215d494647638ec62072949c2f125254bf692c85f2a5f70e546cb4831914a20c297cc5f324b21cea44bc899112d1e0e3c180c0902f229440b52f799220e5463652f58d02486294bc0f1252d1e263c488a30ed14bce25e80dea5e30e545d552ef87323462951c06d03d64a8a3e4c29b01824aec3e447c791421f1a976c2270ca209ba3dcc8910f714bae3d5876b91221daa974c16b04014b9e03280c125a60542972c0ff0c0e086a3bac8a30ee94a6e94d8312a54f1c04953884e815b015405652df91461f22968d2d10f714b3610783d88ff7019c96f47b583a20694060809d0ebb1dec45087728ea71ed43de87530eba1d9c3ff92cc8eff1dfc060475981821dec3bf87530eb21d9c3fd92cda59a01f2971c8910ff54b863de883f0ffd4b7e113826aa5bb0f8429e8426a5b701e40028148a5b3013404152d7812a4b5625b80dea59f4b3c060479391221e4a969c79325a322443bf52cf8f0248ec0a447d38eba1f4a966c00908414a5e04781bd252d1e3e450878ea597019401d80e902d64b2603c929981824a643b352c785fa01bc1b282748f4b21d43d252ada55a1ed2962c1d702914b0e17e8374a58322843da47a191461e8295fc09305f24af611582ac8fef22843fb52bb91461df295cc0ed256f080406092990f4d0676048819ca56b031c19252b381de020a3ddc10d02b51e563ca88750f754ac60a48079255f1e3c956c8a10ecd4aae3d492a991461e22953c8a7110d097e049825ea54b1d743de4869914a21a2951c36702b54a863de80c10eba1e0a12fc2f90551095e12b801f04bd067e048819ea53f089c134419f822a067a94ec311253703043e7929991421dea94bc05301594a5603782fd252708a413a488180de0bf411482768ec31d844405291804200c412a528f81ee020a3f1c091033d1d9638d840b0b72149a11ac7650fc508ce11982350e2d4a3628b928b903a1cec3b1c76311394a2644a87d7914a1f5a943d23700654a1640c85168fbb229c3ee52839a4a4a061cd8ceea4ff13c428b527d8b5e1d1293dc14706b949e6199826706b5222e44587009033226440c527781fe0f623cdc7630f3549d602c8258a4e72054417c8a7105d49c641788a7112549be38088331132222a410c8a7104149b69348716a4d70c8c18d80dea4d300b40178620a4cf16f4051820d0391499611c82fb054d498e394856d028e14fa930c2f7054d497e1fe80170fde22843a8525d8e6e496e2f89259912e2264423525789de145292ac22d04560e42929c39124a3024c11582f9054d493e2a9854d023d493603580f90105492e2d9924983c20852923c1110269157e1f4855ea48b025425f83e908fd3c3608681349e173c2c33f868b1e193c2e78886811e150006003800105ca09ac921c3130f6a22843e75241898a07b42a985eaa47f032c06d8214a47b1ff491dc8750f29197632a865d0e2d48e606880d7006548de116822f0e2d48d626480dea4671c2c388855aa46312ec917c1e30bd548b607b81df042948ae07b922980d6020a10ec10d026d085e10e80c7042d489e35b87448abf025425f84768ab3157c3868558a44b18143a245f98bf21d12911c09507c6123425b8476a4431c8c2bb873aa43f1adc383921d8b7a1d1290dc4690d51486639c8629242f2254428c8a510a1485638392138d6e48462da8744a41f11a42ca520d89a2139406f520b8e4215bc39d5209823a066a903c7110e1a19dc33882ff04e93c5e78b8f230ace3cfa78bc56b0ae23c5a902c7230e75480e9018393073e2ffa901cc1307323972900c39f074a34aa8ffcc13073a2eea8fec4fd09fe00ca8fdc23105ee09f28fcc5c309ee163a8fbc2670525) (ReplayFast.packedGroup 6 0x21c2434a19946e2862a23c08d011650daa22c6ab0e6e510e44b886a946f0ebc51b5441a61e50fe419943d912e1ceaa1dc4bb287313a406f54378c1e1aaaa1ac4f10b2950ce03387ff25c64a943bf800d04d550c604684af100550be04780f101bd50b600e8254a857023c0e454298b5e169aa13c057015d50963ba87f8a8470a44a10c3e1283f1084a0ed35700f9506e26281dd0a9a4fec2ce820d0bd550660f180ff26b1505e032853d111e48f40a85415835a026aa09c71904b5504601e80eb052201f2a07c0e70906010c04f540d8b6e0732a05c03d08424d5c03d540985e60f449985407809602baa02c2f50dd6500e25e86d6a80304549bb45dd8bba14042d053ff83ca04540cc53fd8d6e129a9fdc59d24114fe617993bd06514eae04d93ab04054fde0f2815aa7eb14042d585cb0b414fce08781dd036606629f8c199033a04742d053ef83be0f5410d46018c021d12334c03b00f9198e33186690e2d4fb63108716a52f03f494b81bd00a60b4c057813f27d716e49f4c71b0e894f9e04781caa7cb16ec3a253e3a56607129f0c72f0e9d4ab6956826aa7bf13e4293533785a64cda9eec85f1066163a9edc6cf0e9d4f66278858ea663040499853d7898a10ca9eac3d522e54f4e03681eb01bd4f462ff821aa79f01ec9e6d31101394f2e0f6815aa7934a8c9e3c01d24514f160f582f307a20d9c1e4536980da4da2377c6ef0e894f0e175877ea78316240c253bf83de0f229dec6af0e894eee1a08390a7731ac416e43ad875a037a9dbc2f303de4d6a9dac1ef24694ece2c084f90ec94ec61ee841ea75f14c40ae53ad83d601b49c153ab8eea1ea29d4c01508414e9e1ab826ca74b1624918437386e60dbc38b5235860248d29d1c78b0eed4e869758202a73f1dac03d539d8db21a5a9cdc03104b54e660a5923b0eb51bb63768744894303d40e184a1015d4e5e31d8744a4870b9432586db248609aa3dbc26b0f6e1efc3f388011082100421185670d294e56312824ea727144c097539182964c9c0c1535da6ba0f229c7c38307914e3616a8744a71748dc12e5389a55a4a7a9c3c04f24514d76180874ea6830d5c1bb533f8c9a0f74210533987a60dda99bc4a301614cd6396874ea627183490c52ed86024b8626380dea58b1e3c96252dd81ea127c05847cb8f9601f21f3c1c10e890f961f383e50e2d4b6e03c92af25894b6639685d50e9d4b460269228a59704ec2dd81c8a54305ac962524b872a04b2900d2e108411d76043875ca3ff019c95048a780ce4b423dac0e50f692296046933691470b9499f475380d21d4a450c1d3259522660469338912301a4976488f895a4b72446c0872625222e2dd924a910f01c49ae488383a64b6a43cc087268121de02c825480fb018c03e407980c601e203fc06300fd0606044818084d3019c134409f810e027a14dc08b0535060e0448182830b02240c2442380d2108a210c0690841026e043809a88df0234237441f80d2107a213c069084d1096034842484df019c137426b80ce09aa136c06704d905460328150829701940a5414d80ca05320a7c065029d0526032814888db0234236409d810e0272238c08d08e10a76045829c90eb48048ff486d80da4b6242fc8991115214e44c885e904b226441247e191321f82426c89910a52036452880c8eaf22443ab4829912220a23d9c8910f651e2e448878a9007228499a475191421d423f6c8a110051fae3f687ea8f9b1fb43e647c58fda1f123cec7ed0f39212e426884a906f213441b481d909a2072409c84d1025219e441886c90c3220c43048119106204242ac88310a91d7e453875e90cb229c433485b914e216a3f4c7e910f121063f48864907f1fa4420482d8fd220b23fac7e90fe90e9e41f83a690c720fc43b483d907e218a19fc875067d20ae43a883c8fe321d441547ad90ea1eb23aac8a30ea91f9e45187f08f63228c3d84701911e1c023eac88d0e011d7e4438700874f1f9c1d3433f8faa0cfa00bc75f002d1d6e3ad80168eaf1d5c00b47558eaa005a3a8c751002d4e1617c83af05594a7e033929ea58b042c03292c4a6fb07449be52ff80de4bfa932c09324c949860499260a48f01649234477812a11da059c08f016502c604780b08c7f1c6431f427580de09d223cc09508f111f604a847c84fb01bc13e427980de09e213bc06f04ed09ee037827a855b024c15642a581260a92153c093054d0aa604982a88557024c15545298e3614a20adc06d02b50586036816082c701b40b140af811e02ba0afc06d02bd0576036815c8c7b1c6431e46458e321912320c7190c81190e38c86428a5f1c6c297452b8e3614aa293c71b0a4d14b638d852ca4130244904419b8122066a0ccc091033147ee03791faa7070c04979538182ee080a9bfc1df0f7701b43dd537d8112041c0d18180a6f7128c91253798d661d129bbc06d03be056a886c6b705b1438687081a503464332870d0e103524432918c5ff24614dd60298134886701c42195373a3a60a14854479f91421e7a9b8c08701ce0af4020809aa6df00bc20d536d812207a49ad536b848e48629b4c1df01bd4d9e018841aa6cb08a412d5363886215723c0c5830c1103063c080c0a567012c03592b2a6c3013c915524d809e49329afc04b24994d7608084b901bd4d6e08093598976037a041c025003e)) (q (ReplayFast.packedGroup 6 0x1bc13b802b01bd4ab644a88510c4d4a2636590e58e561d3a554c71f0e6d2a9627c87350e2d286e37e8354941f183c31346f98d161be442a86290dea1bf439c928906a91be63ec889b06aa1be439c4a0983c25322502c743140307240e38053016127d630b956693e31cd42ab49ed8c1e524435249d78d7a1854352498b8d6e02ac16d4959880a104c01947c3803a4dba235c3030dbd118e23180cf005609d414989652a8e0df40688095011e024c23586a10d6a1b5c16d82dd060608f43e189f512b22a9455682671157468c8d886a323711f0e067802b04ea1f0c55489f912ba2abc13386bd23711f0e4f6873911361f0c1ca898b137e47dc49a446b88c6033c015827512ca551c1be846b13ea25642338aa488d7118c4b2954706fa11ac4a980d1019e255436b86bd23e911ae23189652a8e0df406880cf012a024c23591c923d21b5c55186a323e911ae23180cf12ca551c1be80d10dae033c015827508ce11ac8fa47c1909a21fa235c6bd13e1119e13391b688c70a4c4b295472a9e0a4c2318691072a24d2231d51305272594aa38a21052624dc3488a248527118c11e88c713ae2594157837d2a22033c0618095011e00a400d8093005609d449b94132452119c1a5899104b60ccc35a8a1f05b60c0c149826504ce286c30b846b0d36452a235c991118e22ac04780290036051c0a28a090e621c5c27c8501140a04ec5078129218e11a4235907101c600dc3ae4293a2720a4c84c81670f821f5c1aa4467a28a46c4854937302d64f52231c8c71156275c4b2837d2a22033c0618095011e021400d809300560b7435b86b504ea24dc9148a01143e285c23182471321118e8cb918121ca44d4847846708c6099413181450286038c01b92ba92d74ab403e496592ca550c4b5556ba39243e415a91d6aad3049ca9755678d3618f2495c9d1025624aaab2c1210a2d558e04a80910b621692ab0c34b0e2d25961cb8964aabf0fdcaaec7012ab7207428a5559811e00a400d80912aaf04ec0e5555588d247e2aa9d10b220a0694863553b8b5654ea4b2c39512c95546047801b012600ac12d82dcaa9f0e544e5554d811e024c16d82d70d6a547aaa5c5850a4d55263919218aa8f023c049831f2a4555163a182daaa6f023c0489536aa870e844c853638e624d8aaa0c5b30afe51daa9fc4af0d92218c3c1446588c2119495d49ed8e461c7c4f6553d8c1e18a2a9dc0950122173c2d255398d221ce2a9bc5b7041e0722a9ac4690d4954ce3468628aa6311a42c749118ae649fa46ac095012216b4a9548af915e244445f812b11a924460938125134522be45789050252244293dc72924f554be27785690a2d54b623486aaa597023c014801b01224b2c0e2552b89f6169aa94c7430391549e00d802b04a905060a0835caa4b504c16e55238d620b6aa10c4ab2841548616e951f803600ac12d4235846a1ce2a8ec0950122546e28085df0b515466347868b12b1545e391835d0e7608d611a889eaa2b17543044879806e01ec9888878aa270e544e85511805203340ad550f819e030c19450e38352438aa86c2f7046209daa85c2f12a0d08de11b82390e2d542638b82390721541e1148276aa0b12ac1f0842726a211c2a81c10109d5540625783e10ca2109aa7fc5af293553f604684ad100553ee14891b6a9f305bc0a754f781e60b1c05854f583ce0e3c0cc54f381fa53c60f080dea9df078c06f54ed85de53b29a1c2af268553b616282a584560a92a75c1e105e60f541e454e98c1e4862a73c4f10b215396345862f29c7485c39c54d380da534aa70c50128d5537e307862ca9bb532406f80910721536ea2186a6a9b31b7ca6bc76111355356867816f2171534e038855886c3131c3a7435986b21be41b0534187a64d02a68c58d08d9533e02c813a84fb19b413e54cd83ae042c0c054cb85e60c929c9c0472725532604982f901bd531e17e8274a98b144c2bc47898a261e2403d54c3820a042c85d47898f1204baa60c4a301621ac427554bf8946522aa5ec7550ed14b4e03292d2a64f075c0c09327029552ee02e8032a9731874a5bc7330e2d52d618e86b7014a0b6aa59c2e304460ac414d54b18966192421054af83ca04540b154ad83ce0e3c17c83c8a9570e3c15554a985a60cbe07980b0864f0cbc0648326a94f16f405581cca94b5294a538c710d1a37a2a53c6910d1631a2a52cdf518de1a3c6f354a3a76e0f62a50c60d0c51527e27785650a2d52762d98526a93714042d1413f821e066209cc13f003a04e2a4cc7110c79525e27d8764a92b173423c549389f6149aa48c627291f2134435548da8de1222a45c0f5016152262d684fb0a51521e40b88510c4e1bec28a548589f614b2a41c7190e89520634f863ca8ff1cd42b0547d881e51ee27c852aa8f3103c297547789f214a2a3ac4150c8551ce3848744a8e316c4a35546f90ca202aa36c8450be151ae0c885a2a50b4a144195469912a1ceaa33c845108e205c44b85170dee1ceaa32c1ff0bed518e099852ca8c3186c30c8032a8bf15c428b8121039a07c42fb545d89f61682a2dc70d0b415166046808b0d514d3618c934ca8af1d3ca2ac7030e89514e36886cf2871514636880de841b083410380dea89f0c0436b4a19886a149a4dec9bd072a0e6c50c544d902220d2a25c2fb289308ac1534a37811a) (q (ReplayFast.packedGroup 6 0x248a4b6c9330ec6482a496c39507360e8449686b512da26061d7896892e3225c39c492d872a0e6c496808d010e022c4b886ab10de204c243497f832258d24b8c60f142a0ebc518493d845209d2496c92d0d6a1acc4b8492d925a293c35b83a112f524b6496893d12fe1abc1d0898092ff24f44b8c3a112e124f635886b714a924b61d0892d0d6e294ca23860f10d621343e6893c925b25fca23860f10d621343e6892c926704a4a9747cd848e54ca161c7cd13920b0c4e1899b0d6e24ca4e1d43f136e02340438487101621944e1543f8f9a272416186b51267258c18489329387511c4e149b5a87e47e23e6c7430112023404386af0d5a270c4cd89b7288e21bc409883709120fc41fb89a12cce26d43e689af0b2a47e427689a910e3160429347cd8e86270c35689b7288e21bc409808d010e1abc4cd848907ee26841f8886b112e13ec29385630b02273caf589a88587021c045966513921ac43568963138626dca2388710f9a0b0c1228932accf022404683f107ee26842c2852709da13ec2ca89aeaccb273c4998089011a022cb329667076a26243919539112a1f944e186ab0dfa0ebc1c5898eaccf21ac44b83b52a721c8c4c4566592661a44044808d132e270cb32886b10de21a444b883710fa54e436f86f70e3a1c8435d89a90e9e177c2e08597135d5996a2389b70d6a0e744b156638d060914a50566185e209eab2fc02d003a096ab2ec22904f1596ea21873aacb31b8ca6b873cacaf03ac3a95655a55e01eab29c3d72c5159461ee8422ac9f130c17d86d68ea7507c3a95567844e559ab26c72d0a02177c2ab564b8bbe526ab24c39507262c02b23c059027959168f491f50d464722b21c3f729bd45662b384ef0a81438e1d183a519ed437686e90e322b159062d98528ac7f1ccc30b8670ac7b03e4196563b87220b14929459d823a167291ac06b01de48d2a03c0ef280d58e6026821cac6f08ac12c563589f6168ab19c71707ca58c630f8032ac5f0e547505261846249829f0d3e1079158b608a92a2ac5758acb168ba7048e2ed2b16c243048a2f3ab15cb8f173a092c5c8562981fa084c10d8325065a589e2db95e4ac4b00841f1957ea55b15a42b6856f1e4929ce38f860d255a1ce2530ca7314c215ac52d4a738ae2159c53956238c1a1a04b10d1a70e7156063289580ac3f16f40e65607835a581ab0ec5b90a59586e38387030ac158660da80aeac2f1acc38c9210ac2b4a9413556138b1217aab08c59f0335583e1ab94aca1bb06b40d190dcac1b12543a2560b83b6582629e814aac0f0af404d5605807e06a409756038f161e8ab00c5b5277957fe241809ca74700fc07293a2abfb1c4429655fb8b7213e429655f980e201bc3988676abef0af404f55f591361cf2af9c2ed0eb957c61108268abdf1d8c39e55ed8e2a1c3c2b055eb8e421ceaaf4c3a31225579e11391fe8ff70ba43fd55e58d621d12af1c02300321c6c09d55e1872a0ebc50355df848e26caa18c737234f1d7c449518f8c2e18fa851c7110e16157284dd0a321351ed604487b4a30750c43b346798cf20a0414586f1234d19e68c182850de2463a33ac6790e1619d28a0d14102d645ba9d1c1ad2745569639595a4abbb0f8423655db8e5a56daaecc5ad0e89575e06980c5043656aa9d1c09d274604baaead59b1195507e00a8007283d574e2de93bcaba31ab431e55cf807a01ecae6c3ff2b971f9c3b455c98c1a189aae3c31f07b156ae036806b2b5529ae5358940a57705140a192baa84b509404e55c58b625702ae1c25b2b831ad43a255bf82521472adec39b119556e619995b8a8170f74a054a2f932a091c51755bb8736267a996d32d062556e630694a10e4e4a9aadbc07100da13e42ae4a6b94d6099c4ef55b593ce2a44133894aab4322ccad088c0ab67289c1cd89a6ab6329ec4f08267128956be855816d20f156ae3ca95ab20e201b403595ad82ca41e2ad5c06d0f2a01ac84147958f2a05ac0b890fe8f2b442c0b3912e82a309bc3ca8150ab5305ac8bb50a384fe428aad3c5b10322071a421c84324c55696038806f0d9619e2ad1c5bd0429568613388eaab3f16c43a2559d94220e544d9559b873622f28b8c39513f5450e038806d00d6450c853816b22e15666037806b213246941459180ab2f0a14140918cab2b1ad4322559380e201bcac8c6170ced4746038806b214e0a148e8558f80325636012825a90872084421527d8d6e49f2ac5c129293d562600f8274ab0f0b948ff47538ea609aaac2c5b10399560e110958185da09aaabfc13b026a55f62dd8526817f108405f826aaaf7036c065821aaaf30b9c073877e8b3b16743f15577846609d2404c46f0d8e218c40455758b1a0612ab9c1d702160542ab8c3ed0e2d55be00f8134aadb167c2af556785d209ba901c1b9027d3a062d784730bb92fae3918beb1d02480c72e954387363612901c72317d63a041df8e1b073635ba740c3b5075e381a5f5c72307060e6474085b717d60ed49014e819d020e4c1cc95430f034b6418085d50f020784aa7c58329a64832aa1ca412a6e249aa89c1c9281a524608787e2a6e7130c1f68478943317542bf84f91432155a740c7210e4638b49b98ecb077e0e4c74053d590ce20d29b9c3b51c5930769b993d5158604a460e53d5824a04ac5ac5373961a2f3c0938db4a6df) (ReplayFast.packedGroup 6 0x593c23f872b07d65bec36e972110f95cae05585bd2dda5ca61c7972788fe072cb92c02f004204eab91c73b112a5c8640b88310a2e50d4090817d03955c7e06b847eae3315c490296bf8b7a225444e88171096517ab58c5bd290559e66ee9211a4221aa6381874e892b487c922829508be1aa4b5297192cf612545f883a3072a2fd4b3c860b0c2a5c5c5fd567989e20e541d18bef0d5621ac1da874f17b21c74b5f4495ae321254b8f967b2e320a5422f968b2d0e13c430786ab10de219c41b94352cf22f041c387d50e3a1d3ab3cc45f2e3e0a54b3d96870c1e1aac1cc96b12e3259e43a785670e5a35e2b8fcd7b07322f2ab10c6150e3e588224ac7190e8a12543a782f90e165b14156571d8e56185c33d571b903a215ab8cc4c305f61c02b8bc72b0cf55c5623f971387da0f8c31e5711847208ac31f4701855a00c423f46a9a43e5b8c3548700ae1f1c7cb2d89d6ae1b2f441cf8d94ae171a1455457098e221c2c2ab5707881a27d2993c1e5022a066a604c3f113e91aa638c845f075e484435483a307365adcb548c15181213c42b88383077e2f6c19987232a2e1cec44a88171062145ca1a91f9264d5af637f85168d535bf41d797032d521c6490883af05420a7c922829508be5af4b848bcb179a15c4354872d0e5e2f245df91f924e24812354d245052a117c35483bf177e481444a886913ae1aacb838bd08d531c6414a845f0d76130cb2786a908fe185c43583eb112e1c5c9028341177d5c261cf8d911b1e15c4b5889d70d521aac6ca86bb2e0f182cb8356b189e221ac4378819106e5ac2b83c72b0cf60efc13a532782524c9a380d6e3243e1c02b82c3a307363052b81cbd7073e366ab79d6f32d795c061d18c46adff0e8c62256fb8ac6159c2ab8dc6ad6b225439c497192e221aab58d4350356145a380c7010b6a1d1438183c30e9e130c26f96faa88b225439e4701875e5aa4a2296fd077e0ebc22f96ff0e9e1c7439683a307362f6c6038c09181a0ccc277860f0e0220dc8fc96b6a88b5bf41d7829508be5ad4b5496ff21ca1d3c3969685288a0e7c5ea8bd7179e2f4434596b113ad5bfe1e184c309b65beab7ec3af12155bee23f802729915be61cd8ebaadef21a443e86dcadeb183c3e6568982020cb2485d68912155bce1d1839b18255b8e26796e2ade300cc1a496ef8a0a1c5a939c4f1286a49cc28a56cf8c1e5b3c31356eda8aa4f6ab75c50502ae51fab74d48711295b9e02e825aadc7487c04a847f004e5b8c1e1934cadcb0e8c60656e3a43e11fc1f183ed2dc61c6431e848f0dd95b8e150921f08fe008412d921f08fe009c16f8095053e02941e180deadc30e8c5ed56df8c1e4dae347936aad1b008412d521fa43e5a32b6ec2f905595b6e945851cad93091c37c521f812a11d42d780ab243e5b6c0e585a30a125b7416f822b00b25b22b6ec2ef055a007c09d56dba43e5b5c055847303160be4a6482ad0456040416f56d9872a3a9ab6bc02501aa0ab2b6ac31d05bd5b4eb6983950736393ab69cd770726362ab68c5f724b21cf2b67d48f0d55487e2d78191243e168ab66c6150ebd5b2e42f886b0d555b161158642ad1b5a34b62567b97fa59eab64c2ad01aa00cab63c40d0c855b162d796c38b465b063838744ad7f0ccc42f56bd97aa0e7c6cc5677acee4812a22cd931b3636646c6860f0d161c84a2256bb83ba084ab5cd6b52d6f0e8c1cd8c0aad6b2f341cf8d90ad670e8c61556b1a8862aa2b57d48f0c515ab644a8736aceb2fbcb3a56ab9b260e7c5e756a9ad520e8c1cd8c04ad532f1c1cf8d8a92172f4c1cf8d969203242c480568d871e5a6cb4656a783fe2ad2b51c4552d455a9611882f705595a8e21e8674ad430e54741569f887e19ec350569d9b0a0e645ea569b8192031c156802d03315a66087813cad1b11ccb4656978ad62d4ab4ac395156d5a4e0ee8218ad1b0254b46568fad1e5a461d1839517ed5a3e6be839917992fc61ca83a317e15a3617c94f503ce008c06f568b978e0e646bb4bfd87462ff2485c3a30736242a5f7c39b07460e545f7568987360e8c60856879afe0e645e75675ad0659d2b42c5710aca372ab41c39f07262f02b40c39318b559fe3478c5cacfb0de481c567b9b060e645e9567997ae0e646c35677a8861aaab3acbc3073235cab39c5710ae62c52480c901073e2652404c4af1011544e2db9512a84712aca1153ab81ca4eaa539c68114e5581e0769606aa4b1cfca925579810e55e2233c68908cd4e060749380a82f076ca0b5243850e490a8acc72122b148d60479234a7df03f49f75605820e5812afbc0412bed55d60ec9574954b1c6c55254c181ea5302a79c2f329e54c9e0859326a65304049945415807e505244cc4af113122461758890911f01a4447488d806e2232aa5c5b32a9554be2d8952e92ff16b44bf567183d25842b37c1df02b928663968a18acdb19fca50427d85fe09f2a70c5b129c14fde08a93f6a66f03d499b459d83d216729fdc1e927f5128602984a0946328c4b3580b0a8d711ec23c803107d651ac155566b803e0084b34c2a701ba11e2b33c7430e9e1c341c785a2accb185435555338ca21d4aa97c1910b4950fe3a18a55832228ee2d18715072128c606480cb054e00c423c492d89920bec06f42c3858628c4496839b147528c6161892d075e0e5450e49c38746)))) (q (q (ReplayFast.packedGroup 6 0x1ab4358845f2ef20b041ce8d9a85835e946d2839d05822f0ca1b8295287d36965e28da5287e225414a9798af4b0e746c95779aef233dabd1c15b0ac15e8614a9436aefb2f6c1d183a50d6233dc35886ad0d5e4a24bbc56cfad9e215a160c3f705815dee1d28bbeaee70e746c4565b8e86596ca1f4bcf874a2f3a5edd77d0b5e520c5ed545790b6224a5edd77d0b5e5b0c1d78bdb2ef6242c2d794570d765b0c1d797732512117c5e78ba717a2183c352886b109a598c5c852f58c1a1c7c97a579f86661c9c3af579dacc631c2bcdc5711bb55e664349436af2f091463057958e26494a4f8c50113e15e4e06c8212af2334b4bc7c3a11b355e366ab83a11be55e2e1cd8bceaf130e846925787873a365abc2c39d19dd555e0519556af071cc42188556af0319f4379577d97b65decbc083af2efa5dca5d6c3a117595e06bbe83af2eff2e9c1ce8bc2aefb16c452a96ed28d55dee5ed83a3075e59a2244cda919e637946f583f701321834244880f109a189c3408df29b4f1d3c35d86a49b4b369c6d297038e3e5c0abbcccef19ca5d446785777975e2f1abbac3a117795dce1d0839b175929562d88a54aae30facab857718ace15c479d576b82020c92b34c39f2cd1596eb2d966b14625daa5d7c3a1175d5dbe1cd976d87423472bb5c1912aad0b06435886f109a204cb2182c109112ed61d08bb4aed30e946795765874234a2bafc39d19e559de38685a2acd30e94671565b805a00bcb34558d8d3e18faa1cc055015d2f6e5ed9741075e5aa25edd741075e242cac6965b2e825d941e19439075e0efc944845f2ed259dc60a8bc31816303c5ed85710c2a1c7c199873b112a21a444486a509de1aec99a8c06acef5634b2d97412eca0f0ca1c976925125d7c1cd967717ad50e604a85ab2dda11e40139438aed3596c1d792892b1a0e7cbb4975f8e321d142cc83910e1e0d1c1a493db08f2009cbaf576987465ba66cd8d911b2636246ca857107ee1a04b748aa8aecf1a0455457658192037418c847905b60084057570d81ea02bab67c81d0a3959de5e78bc52ea22f42b2dd7412d9e1c64bac83af2d52242cb829289077e0a5422f970d2cb62efc5e6967717a15c361d183bf25120a5422f839f2e1a36446ae96778c2a15c4b3b57639b7a5d861d18c24aebf025434f89590c7a19141f6825300655adea3385f6acb7596c1cd8c0eacb7185438f965b2d6d5d7630b86990c7d5d6e5e2839f1b115d662d58744aeaf256431e57558a12065c2d156cf875e5b3aba9c4b708f15c0e3408738ad9f0a54ac6974108be4a24b6796a907360e8c6068c03181e5d4460a56cfad525c0c48596ab2e1a50dc340886b2d9e21341cf8a0f07ee3622ba8c3f714e55d3e1238b96ae9b3d742b28f44ae970fdc92b56cf978a2f3c1fb96ceae931cc433857478d1e2e42ba2cde50d1e31b2ba1c3e9097e11e2ba0c5b12d870644b61558d8b5e125452a9473891e0f0c24a958d28e60e42b9fc4f12c415636ac6819b005e5bb423f558d8b5e520c04a849508e616bc51d958d032a24049a6849305b556362d78473012a1d1418f94b50e0e0b6416d85a3015206541d5958d01bd5cf6b9e890987460e54484573d92060e644c7521f818e487ab9dc5b9091a12dc29384fd09f611fab9cc72d0e2d5cde44a883123f15cd60988032ae43051ca8b5705ae0a5c0aa31c4b708fd49662f992590e6d487e0cd80cb005e11fa41bc5b9082e518a380d3f30c11125690f84950b7a02ac41b87012e421f8cb9a81ca9cbb0e5472e5735a99e04ec16f801f2e470bbc1565721805a00bc15680dd08fd5c6610795128e03036406d8700a8db20c4a3656fb87263602b71cd7d07263642b58c3951ced517e1cd83951ca948461ca8e5e9ca70e6c1ca8e529c7f35ec1c98d8e92e30e547454837892a487cb718837075e5c8471f945f052a117c1df96b124220e6c75b89711c1948461cd8ebc906f0ebcb908e3f28be0a8414f80ab0b7a491414a845f2df60efc90896b12e6a13c441b94372e32275c355860b0dea5c8c2b88f5904ea5c5ab8ccf5b2e323902b9ad7352e6e21ac44b839b1da23b3c34585710e795cdea1b839b1da15cd61cd8ed6ae6705f40e4573190d6225ca9c565b8ae2596ab90d45f2e420ebc1cd8ebeae435ac41d78e3f28be0a5422f9727106e1aac30796f987363baab5fc1291719392619983549c7f517c1d796f92d625c84278945f2e660ebc05596fb077e4844b9885712d7e392439e868b240a38fa724d2051c915c86a2f83af2e415c7e013971eae675ca4a2f573187363b7ab97c7110ce15cae2818032ae530ebc1cd8ef4ae4713c4b91528d82524a32b2dd65b0d555c9e1cd8ed8ae430e6c76a567987023fcaa2fd6b128bd20de05585bd08be21bc41b943502fa12dcb93545fae56491414a845f2cf25bec1df97212422517c6da8dbb1b7a25c46b0545f81565ca4278945f1ad25c646ec545f8b7a183c355886b10de225c40c884b28be377c6b3868b2e5b1c8c39c572989e202ac2de8de90c1e1aac435886f103220dca1a817d03960724090937f0a2e158c2ac968509ae3782b90cdcf1bae37546b289718c1e1a2c39189710d555bee05585bd09865ca2b3cd72b015637946e98db91be237cc278868b2df60efc6b687230e725afcb3c56fb9ba613c46f880ab0b7a491422f86bb0986) (q (ReplayFast.packedGroup 6 0x20444228517261a603409083f12e1e121c2fb97ab012e07c44fa8743039949c623496cd0ae213c4a1a91f90b1e05f42e09807077e49c4c06970f2f561cacaaa84310cee49841c8871506920f0cbd15795873a3572938c67d0d366034938970f0e4635aab66c5710d3e5b344198835106220644338845261a0fc4a40860b0e161a9435d874f0b8217c2b66c6ad09e250d42c7817d0b825e54c0f928907e20cc498697ab102a1c7cb66583d8c2e60aac1dc6bb0e9d5f660be97d8a9031ab4a40583982522442c19d81f2f2a0d1c1a48958b05360a4c195837ae9260d617f8274b0670ebcba858318ae62beac14d82907420e6c1d78d20b05360a41df839b07420ebc67d8723251a2bb2c17c39b07420ebc694582d8c2e1902c15c4312e915d76356975cb053382c1d7976eb04f1ab432258259022206a92dd25b0e755136a268484b047071c0e580f101616086278920eb03f601c929863ea96f1c6430b94b6b03b177ca7054dba9b61ce2be9d7512fa5606ebb79800b0331c7c30a91a72e156056bdf8dbcabdf57bc28c580986661c8c1ad58078e26186cbe7580199ce0e746c557f9804a08ec15180deafc3024401597ce92c325841ce8994ad8b5b1406a82a32ff1382e2078e0aa8db4c3c2e1946c9c1716ec70584fb12fe06442f185270a5a169c09997d708f200c430c84552fc1382e2dd97e91c155cd61ce8cdea4e31cdc44a889b113a5dfc406876110965dcc23486e30bee121c1e682bf19c5382ebeb8e0b302a6004c0b98070b765f941df8e0b302249c41d785bb0a5a04cc09897e50e325fecc0c867d0d0a6024b9a97ab0c821cac91b8033085619c41f786d308f5606639b88952efe20c4aaa8d2723f211a4bb9d77319c9605e1d7943eb02b602c6f08dcb0ada2c52c00c5bb2fca382c1d797d7077e50fcc0098079be6375c6d697f11b95600638a871109da6044c0a867d0c82494c0be9801300d605639b8895301a5dfc434980102fa494c1c88641052a1a6cbd598138c2a1af435358118e461c846b1555599d20e746c65271962635bcaaa9271244155566e48dab1baa55546f85809818a035c27557358c361864b9a92393011601e44a9806b01f31741ce8c48b017602c585856f1b81603667a839d1b31602e2bb856b160d602606284eab00f601c3488c6324162b3ac03cdc924162c4ac02c1e1038d600e34886891bd960064189801073a365c6c4920f1b1d60066798ce5241e33aa705c40f1c155ffe57d856d1a955ff627c9738aff7030c066821b25955fe69f380332fef0634be753e7868e0d2401952ab81224f9a705c5bb2556382c27d897f0bbe149c2e083af0ac60efc1cd925b2ea25fd639d87230e42383abf9c0dd01960ca2705c5bb2fae5fcc29383bf25560ebc2c085270ac60e6c705975096932da42348b48afe70ebcba883bf075e13e4beb92ab0736382c2b5857716755f360e381cb01e2086a705ce0b0e465f32705ce111c16383cbf88e18af9b0e84bb297cd1a4211a468d57f188d25faaa31d463094d4aae1d797dc825f04bc9558202afdf0f8c23c57ed87423562438c4f90b7621c2bf5c5c328da47e2bf4c4f910e15cd62dd87110c361864b9a852caf2b18f4bca8644afcf13b429357e58d5a520abf1c2ff0ced5f8612a8640ae0f1accb8357dfa46e0952beec3a10736348a2cac17d0b295f6e09097d983e2071abebc7190d664872412c82510655ec61d7977eaecb0e6cbb25769af625da45e957d585e21bcabe9d65b1b355f46125824718ad5e9ebe7870f0cf60bf4bd357cf87222eb617c82a685832eb416097b2af9b1cec44a83a11062348c69091f91a3d0b0616097cb8d5e4faa871d0e317ad5f261d19774975b0ebc5d657c787e2538abe2d2170e6d2ed635686170d3218f25d6d7c5058225fc5d697c5058225fc5da57c585825f0e38d86b12bb15f062d684fb00ba016429656c5ad8a0a9abdfc3a11a815ef627b8d36af77091c7f9572fae5e155aa71d4e3141d26d62b589b4af6f0e74673578787365dfebc38cf2ae3f0cccaaf56ed941e556eaad8856acd313bc79c5473975a2ed290fc24b048e31325dad6692efd2eb61cd83a3175912561d18bb485830b04bdb971f012a12dc24a86d10786138406f4495858211fc01897b7092a1abcb8f80950e9e0f041e1870f0e06037c153921d243e0e4224ac6af05825c7c04a9473092a0f0cb76934caf730fdc93957b785825ecabdac1bb05b95ece25b847aae6f5cdc39b57b187420e8c5dc57af90c61ffabd6c39b1a415eae6ca97a9873a33c2bd3c2750cf55e960948516ad8b186cb6257999bd61a2463654738b7a51ca5d7c4b7175d5d461cd975097630e845d8543fa87e3642a34c333111251a2bbec3f7290d5de61229218aea30e84696566787360e84690565b873a33daa1fc39d19d9349e6c7839d19d51256a3984951315305e1cd8ee297b71a3c64e4baf89ba11ea244c7030e0a19c2160c48917b61ac4357965b0582305c3588bae988b14f48684c17874612265ed86b10d5e596c1608ce7074a2f1a160cbdb0d5e1ab4358845f251236941608489074630e460b8c452ea230fa244c48917a50b065ed83af2efa0b041d08d269b4b1d0ca1f946b0986599a693c6b11a4e0e6c6964d27a5121abc3588da50736346cba88d269b4b1ab4358839b1a490b061d786af2512) (ReplayFast.packedGroup 6 0x4cc1f88a7315ea1cc4b194da78aee15ac5784d1b9a3660bc0c44d4387360e846264d1b875e0aecbfa84f90e3606246a197510e5a0efca84817d07425d241d0860f0e46494c1cd873b112a20c44348da70b2611a49d98d1a9b4f1cb4307858b8b82162c6d357f58312350cba883af2eff183c1d083bf2aab555427b92532e930e6c67d55558736347a0c4c3af031151a612294688f1b183c3c64189aea206242bb8ae92ea206242bb839d160148ce2b5955483135dfcba89749057648cc1df8ce315d207fc27c871b2fee337c902889d109617cc2e0872d2e720624a845233ae920aec6a19751077e13e438d97f70e5a5ce4a84817d031217041ce8b011aba488444a88310b2611a49d98d88831306240ad858124655d261df8d432ea20aec4da926399d2337c2e184f7240a224c4109262936b5e5438d9811073a36342e184f7136a11a4bb995d31b321a2c39b889310426102afad5f50c51350e1d7974899ff34e467f8d4309de494abc8c56b0ae234daba4d79105765d24b33579185765d246935727ae4e375abbcc1ff028e44baba4c1910e3613ec4bf874b2a1151062b59440add31c843918e22a7171604a3b528380ba4e2a51dc69d30ed1e36347977885770ebc15d8a3b250628ec15d839d0f19555e1cd8d688f1b0e846c942bb875e50fc15d981d0342555cba896e90ae20ebc1df878d073634a66948d2119f6183c27892528f1b15c46758cf312c6257c6718cdf09e2183c3919205112a227440b888910964c3428b833906760fd41fd875b0f1a519409656e9873a0e84aab82bb303a5d442b883af077e5e3c51d9791301a13646cb96e91b121b2c218869d24e61c4cba457919aba1c8c6cb85710d1657bc1228c5caf1f0e74c355751875e5e3cba88cf6af1f0e741d7978eaedb1b2c944975fa76e1bca3b9c7ed0ee557d642a95f4acff5df444a565b8bce1d3aaabc3af30355526125860f2a910ace159887d10a221a4a9e82b730d151b61ce976ca42f485c39e54698d1e57ba929c72328d10aee1d782baa3ef0e846de42bb857650fa8d3d1a724090aee15d839b30360aec92983bf2ebe6044a368571073a33ac66f8ce9240a26d42e191f7112a227423481211062212cc26930f0be616f4bec546d873615c4bbf83bf3022183c1ce8cdf19d24814277889511261d7c40b83310a2a555c1fb9772a4a70aecba8965a857759fcc0d97910ae20aec1df92532eca183c1d08d1f19f61c84277833311122254bfa52538ae2338c6cb98111b1a363c4da84691b12574c384946d02fa494c1bc8c5d048a3fca15dc3bf0ae20aec1d08d1f1a5234ac390868b23ee0d4caf742bb8ae2338c6cb8d9930221a2caf787370576226cb8fc7610dc559fe1df981b2f2215c4c2597f92cfe0e8468f8d2919f6346c39084ef0c1e5c7ab3fcd971b1a3624277967f3091612e1df857130960e8468f8d2919f634ac39084ef0c1e0ccc3459430b0970efc6cb8d9930223634307868b09de1cdcc2488952ee622241989556aff3574c3849557832216c4c2e97e12fee494c1c897cf24c20f0c00f82392aae5fe2af7c737242f485ca9e54df8aea159c5b248258e5220928fbc5710e76225440b949f0a2e13c4af74859b096537a412c147104a16423e2c8590f8a47da41bc5bb032213ecc2f85a7106e619ac3cc0c110561712c3bc4310ce95fde01697f6909f1d7c427953cafbb5f746c8543fafba50fac3ac3330e52217ac39c17d038d61c63ab84af100e11b2937c3330e5249bc8fc586f959e31640a38c62ad5f1594ba542b38c1e1b7c15982bb2d5e61a2c36c39b30196196c328d98b0d70e846c758698c1e1a9aa84d5092f9d619e23a93e6b0cb0e8469558638c2a1c9c35e986184ce194ac2fc5bd30ba5f84be78391003e009401682f9046e0f0c06f84fb2aad61762f184730b492096412853eb0b713042f5534789964d1ac2cd3d50d494b8603892e0b0af00c42855855885a1b5ac29c51b2e36283ac28ca3b250154ae2dd81912a555ede2348484a5034a04bc4d7891b255e86bb28d96a4e711a41fb930d24e6206c0be88672f420e42bb7d76f2f6d613ebb2977e9a7b3aec1ce8d3caedb5db46c55281873a4a02c26c39b2ee5612e417884eb0930fdcb765847838e0724c22c0530275610e17f9576a4c7498c5745841a4c62c02a20c72128815cc638f973113ad60ce348830d2cb160a608c815e910b22142f84843908617c2c0bc0db09d5601e260847ab003140c38b56c58d220c24b2c566ba5521fe2af7cec1073a350a442c84b110951ae02b81caa87b13dc2e19262a4e311e4010813b3045382e209864090f708f41f8864490b7216c43d4a3ba87a605c705927103225f5ca1e98070b626104b2583bf075e6044c0085711476170492e85f10cfa555442284ef102e145c28a812107e2608c0e580550c8128ee0c898070b62168c51d95630b4a13b4283946b1b4a59ac06b982930665b14090867d07e257bac20c3af287e50f61d7943d2ea160fe2d897e4afb7130423c543da4e206442d88e0b2c965f74bb7857107360e8468f87210e7650f444a8847102e17dcbed949eb053608c0e5805500ae190a938d82924e20ebc693581f913621843295271b05249c4c0bd65b2d9b0ebc6cd5271afae60a41d798171c165dfcc0084f10ae25dcc23496cd24e220cc41a88311032))) (q (ReplayFast.packedGroup 6 0x61f617e8276b0f71c64acf5877873635f2b34c187038e077c08f52398b6214240c7923924c75f6c2d352398b625dcc2d18479031e48e278ed2632cd23c72c37c18b0b4561b639998410e2d61ae01c807ab0cf1a8c4045597872e3252758ceb1211e565c8c04e4f872a393ac2fc3951cdd61761ba81190e2d61468ea91990562471ac26cd2d07263462c20c34330814b7602b92dc8a97152c2a18716b0970e5468757bd8a025dca758ceb12f7961061a28032b05f0bfc13b580d8dee1452758c28b04fe426269eceb11a795fe685791d7050a46dabfbc7350a0a0d1438b57f58b7647f401981310a514f569ea83930736316a9ead3d518b95f9e1cd8ca8afc315c46fc57bda34a565c85057b180b604ea908d21107360e4c6c35211a422366aa3fc15928fd044608881130e2d5e1e72e869127a949c693891a505124282bbfc5bd27f95dce2d885a0aedf252c3448a90aecb290c49c868914695c8654b894b13ce119c54856ed931a0e4c4ca566d821e07227afcccf04ce3d7aae9c0a10391557e10680df0142544aaaac5090b45552617a832ca92b0e54754546d872a32529eac395190149ce1cd8ca6a4e30a1c1489098a467366c6fa830d18e10eb61d583aca34f16dc3a2519781420c7416d4d3d9a7a3afa758ceb10ace3ac42ba8b3aa313141c23c4f378032009c035807108361172758ceb10ade2ce269ececd0ad22d1a69bc68f18a92bc669b85670aea2bc269bcd370ade2bba5edc4910e8904261d7810917b606242db87151a7a149c20584e30e3616dcb364d398aba4f2c2ab4cfd9c322d0c0a38ec897b734f40c481092fa634e479b83bf0e36574c2db837b19fa465c0c485b714325d941cd977f17b534e60848f372fa61c6c0c497f70b6e28641e183bf02c634e41bd9189232f1bb48f651898d1e0decc379146a27f1a043458dec9e6f042438d81890b6e59b46d2c4d7031134f60848d398b0a06224bbc29512ed34a60c885a699ff1c342934cfd831213ec0c897cf006233f242cc859241d33f62db897f292a169a4bbc45f0d5525d61f793e692bf46248ce86a3232d208e30786a4866311a478042b389e213bc79b4109875e613cc0d860f02120d0438483312ea20accae9882312be0e6c307895f2ee60fdc1ce8ceb19be13c4391955c92bf257c1d08d2892bf363c6ae8d8909e21c8caaf48238e12574c93842b3b03604241a083312ea20acc411839b0c1e0e746758cdf09e21c8c8d3482382121c54ba481888f5f051c8a342b3b03604241a083310e2a5d440c49749104661ac27883a10c1e36646ae868b0e4650c2126c4310b061172084c1092ea20acc126984e867f0e6c6b6424d877e0f0c6d297e10312183c19f895f09e249cc1ce87af24a655544b3824c8f5f1ebc0c4495f8c1e06241ce8ceb12ee093467f433f877e369419f88239a52338a19fc3bf1b4a0cfc939818907421ebe26e9772867f363c7088bdb2a910ace69e8da502125d441e197e10312183ca368d3912ea339c411824d8baa1cb4a1b4109af563694ba882b32ede5e1cbfb97e103120e6c0d0839d0c1e1a2c1e1838312be258c67584f12dda0fec1fa972119d21c8439b95ef112a205c4448517044a04243a8875b0f0e1ebc19f812d049a0d5c0a3830d02c60dec193913e90474f5492983bf19f90aceba88da52f625e8434582b319c60efc69442b383125f842db82b307421aec6c79233132a4b648728d8d0b8217641df83c1041a35744118b00af631a2c6c58ebb1a3a092c90b57abb0da6192bd3c68f194d5e5e27884ef1d815e561f88a72af1f17549445667acce3aea938c3490e2a06242db819128e2169c2e69270aecf006c09d92aaae93173ca3857218baa0f0c1e0954eacdb1ae43a255658b965382412d79719cd208e2778729028e209429f817d1046071c40b9564accf0e6c6dc484f8c1e092c199884ea4cf5f840c481912f9e499c01280df08e61734a975453a54e59b2a1fc4ef2abd50dea29874ea7ab13c4bde52339b2e48cc6ca526389e213dc78c52338cfe1af41594f3b89be133406f4da583125f842db81910b9e5f3c1e1952f2d860f040128da524ce617406f49b58b7614a24b0cb770ade3cea41bd3d5241d06261d781888b1715ac2bb8b66857715ac78a4189b0a206241d7943e83130624c1797b103130ebc0c442b7a4d60f620c4c2b72ea206241a0981d05765fec2c583a12e92183c391936b073631322c5c349068e1c3c38a89610c1e0d043878331106e338c6758cdf15d2481439181ff112a227443488891096162c2f94837906e349a4b0c5bb0ac656dc29485270266100c019483786825e5430783310e460e745809221112a22744348889109617c4307870f0b150ade1d782b72ea2183c0c48341106e599c1d08da72aa920de15b975103120d0441b8ceb19d215ac931483785760adcba8818906825e3c91989b4856f06241a082b72ea20cc41d0839b1a3e33ec576856b2e410ade0c483412ea26044c05818905761c540c894710b62169c22f85c111aa5d441a083470e261c3c3848961106e5d0c3a697a72f561a04bb395ef112a2274434884b286e17cc15b8ce303fe2ba2b19c7310e2e58c630e96309a3715d456e4af587e25f9a45bc7230f1906261d7943f2ea2346c2b885770ac606241d08da72fee5f8445b8aef0e3616ec27c94770a4e) (q (ReplayFast.packedGroup 6 0x240453e4335846a0cd44ddca43073627324d6c70d0e9651c2480c9f70ca6034c062806d11e6086c1bd9778866b08d40118019066a17044d688cb1202289c39a94d30b020dec09d95d6920308d44d683350b82194c38685c314522654480839528e227ea4d6c39b066a170432982350e1a1cb44d385c3135a2404a3888eb87262632327d1492b5242b219ac235066a1cb4ad943358e5e194c11a80c501a6086caea872b06f614e43a583348a7712cc11092008a7301b44ca9779130d0cd6038806f00da01ac8a491df236a42b48bb853b02d623ac32788c0846b2a4432989bb0e5a0cd411a871d24b50cd639586530ad614e453d42359376194c39683350469251e1ca89d28a731c74385870d01ae0314038806b0ac629843b2853908ba13ac33e9481128a29dc12393128a730fc42078a7314ed0cd639783352bd2251c0a383a311590cd639785c1066a14e44f085c313c514e62e083352bc2170c0a388dc866b1cbc3869471066a0e54462814713a50cd61ca8a06846b26ec548872d0e3a1cac397833513c229ec19989452b621a2411a835e866b1cbc39589bb0ca62a442b5833513d60ccca8b43358ca6170c548856b0b8226ec38e85390e76224c3ee88210a820cd4199835f0c9f193c92943358e3a15ac397873b1126278c19a875f0c2a27ba19ac72f0e1a0cd44e99471128f0e8c48345398ca6170c397872b0b8201c4037806d09de14e489d894721d629aa4a3c07100da01bc89d872f13c6099c4a350eb8e061c3406b80270b5a16843a2849108f126ee39689a70ca62a4438e872b13761cbc4c390eb0ad61cec44987dd075e26348d5c33706b543ae1338930954f03a41008a97a5d601ea548c72d00de01b453e8a91152e44e439789f7028e23ca54bca9112b623cc3968a7d0ca601b40358019004a15b454b9079228e1cbc144828113ee452c89a8267089e096c31b89f5154d2a5e53e8147076a27da549c35706f92a46397837c925323cc32980d3018a01b40118019125204d410a81f9024a43f2545c40f29012a062b892f8949b1cb4038806d142314045084a2d8b0256da508c5df0ac1279ea6b873892f3059c0b2908692971c4c3858374923352f403e46539296194c54b46a7923261a2329c6530d4e1a7c5088a8a923308f414a82d88d4f279c548871f2ede5ad44f38a910ca6031400c802510d228b448c86b1063e2a5426c86bb149a2a4c30a86a70d4a0a5423482d905b62a04a09938d0b6202ba48cc65310a2279cbb78a9101ae03140378027003225e4b318a8b0e321ab426c8a4d01625674ada90eb013224643a285b1150211dc8dd8469152528b64f38a2d00de636c1bc9720952b1ac418f86f29423279c548860d0e3e635a4f3c65313671a74ad246538ca626cc54b91ab152a1a6c5458a930c1e4dac39189e7072a0efc50851ab8e56194a54aca95152e1a444d9865300e201bc33b95930c162a2c12398dd2be9194e54b91ab15221c7c54a95391136218434386bb2b3a56d432988930fba279c37e835aab3b0efcace51ab952e46ac54a86912bbe2a4438f953911362184c6c83b52b6a2a443298615152557f635a95fd0c85577e03780710cea1a6c54591ab2e2e0ed430589e70e46635a8d5c06f00e246acb8e971715162a5454b95df31bb1c4406b80c500e201b42b190a314c21d9427551ab945a46acada98db877e0e4c50851ab95222a5406280d5065a01bc516830d2356636635e8a92b1af4dac4d955df8d222a4c30795df2be9635635698d3881e27d2c68c66d305d581e01f9606b19f0594c67577f81565dfa694c5b11a5151d63599474a46b07bc91a568387365a0aafbc0e72bed50560729414b13316acc4c55558b625552c55c6b53155524e2d69492ac4b0434b374a198b6628621f5c3eb2c494aee03292ba88cb0234232539f82d24e7aa9fc08d2a7d4b3e03292ce808b01141ee86250a261002900c65124025602c67c1d3311963368d38188b1970c7418b80deb193214431758c78b0a182270cc7210ade1cda19fc33f1c315d7e94486cb0d325d7ac62c0ff25e55146367945084230844c6058c388e61682c60c3b9076e037ac5fc4bd0e9d62f689190ab02ce451ac5dc2df05ba0c5c15656d581425b52253c08f012a129ac5cc091012a169ac5bc157214562d60ab8374b16703bc05844098c32102431e58b18f421da2335c66b0e2d62be107940cb15b1ccc33b58ab8c36094431f5711ae220ab2c54c1dd0fc5629e0e681c9021e533ac52c39b1b79628e0f081c4b143186cac643ef8a060fbac4fc39b1ac1600639a9800b13b15dc77d589b87263382c4cc5cb29355ffe8cd90f905724722ad6d7ff1a9d1e563ca90832b5a41c2c4bc40909fa14b2b77c7312ddd6256048809307215636356958c864b030c067832490130f843518651101155560c79554ae6b0e6cb9a589383ca0572c48c05d0c794ad606c92b4855708ac155542d83ce1f8a79cc02d28590cc679c83311e91623e23e861907c6190ac25c3a1309544061ca8e8ea0f741ec887907302d64402c46c1050295622e18f82deb1132cbc898c571165541ee842907b02e244c2842c16502ce4212c43c3a906f9621618f96dd05b10a6e351829ab1070fac23b572b80da07ac08c972b02c562061ba81eb02b925d638a871312e961fe85591d5050a46cabcbd7971931) (ReplayFast.packedGroup 6 0x158c532867d0e323cbc341868f0d1a2e2436696bf29491b363818705086219c43838557099215740f686cd09ce3c9a5c4cb89025237ba797c56314ca1c647978de902522e12797c56314ca15c434486911e5e158c53285750d121c642188b809e5f1c1c38185630aae15740f6867d0e321c1479784bb1e4e5f8c38c871b1eb2138c66b4f2f89ce13947ad4f2780da04843a0871b01be29a695588ae94cb19f438c87050e061c6c383992b1e5e29a47958a650d121a447939925324e3ca2797c67d0e0a1c0c38d87070d061a3c3468f2f14de29c4c948f30b25719f438c87050e061c6c3838941196a250c65d868b0d0232e465b99298862649e2ae86710aae07b426486cd09ce037ac92c7190e3610c479359238e321c6c78a868f195d2d4e38d8b07157a04ac5a958b98e821c1c06898b90bd5648629b853520a161863939860b23f56ccb3086f2ae275c4c23c54db8c2a1af434294dab23b1af436e591b821e59c2c8cc0a105bd1a9e18186a6a7cb1c6c9f252ffa5fe2dfac87c5a927fe158297fcb7b321e4bfc39183bf163d4bfe58592ff16ee183c9b58adca90f521cb56572d8e2e19ec119972cb21b0a841c857e3afc619c2b96c2fd06da09d297fc69b0ca62384baf8b7d0c2e1cacc868b7f15ba1a44585991706fa5cb48eb889b0ec20e8436f8af30d7662ac97f8672b22f2c2c1cd8395167a0ea459759158d6a0b7ac86c65311c25d7c5be9915167a2c2c1d7990cae5b5cb458f5915861a2b72c89c6b50c7d644656083a31615643e585990d872a2cbac85c5b9082a149abafc6ad2ebd46ae2809882a353099c8d5509ba352426c84951a9a3520a141409190a353461414591a8b213018c07582e30181576638d95d8a4bb1c842e1925c825f04140e9812eb20f16ac2db819aab3b16ecace58b3809662cac82c0552915640e6888ce1048e312ac80c05b0a4d63d627b9530a1b31c8ca9c4cd9b1ea336486c58ff8d661912c7ec49300a6522ac7dc10f0226168ac7cc5bb0a5963de04982fb318963d60d690d8aa6712cca9958cf8a6e633aae6c03d07be120cae698f381c601f2c78c2fb055963bec77919b23ae09fc8db58efb1de0a3414191a4b1df46341439180b1db16e4297510f81fe1822884d0cf2212069488758eba192430486584b304420f7490050d9a1be068c86c4f65844e12cc9004cd98352455266bccd71eca335466e867f19b13db666a8c710496315a7b1c243048a37a24f3c9e70dc5335e7b18cd719a61a146684d019eda35a41218d009edb091c1228cde99af1a043458cd69ec71a2434786911ec53d967b68f690d0e3d927b6c6830d1a3db2c74c291010156be01d807aa28f56bc0bb816b228d639e79c8134b1cb00dc04d58e38216052a9f4c5b327d163860858182954f074c0b58aa6b18f16ccc6358df8b12066a32bc6570e2d637629b8578b1b70f842558420b1b300dc03d58d7896e5fbac58c3951a2d624e0f68160b06356ac45650d78116022486b582582ca431abd7c04f04b60954bbcc6b50c795dbe07b81df04350bde11882f704e95c8649e804f019248a2b8ec2f106595bdebe681df038d5bb608a9892ad6b013409d4f599eb23c9c2b88f64acaf12fc1f48432ab07192cac187bf10821a4ab1ad4330842003e007801523fd57a61f685a70b461904af0c3e32fb51b1ebd786c6abbf12d42f855d780ca019c1af55d58d620b62adec5ab0b9e168aadac10d02bd56ce17f827aa65b07ac0b04d31902e24ca2e6c5cd096e1682697c3030dc5313e075932d00f925ce2e185f292df34d433e896f12e6313c344868f0d2234c46978d330d5a5db21f6c7110b46169c1f697daab53130423b4aefab522bcc2b88aeeab633504c188d4eab5315dc2ba8d3a907317140c187a110711f0636e87c10c4d56768fe8526ab2714142ae55178cda1172353c60f10aa219c3538628a9af5bdc35254bd8bbe5ef29e7c565090a609492b53338b1a4572989c6510c96478297cc2e52cad4b560ee809101fe4b523adc3df00921d6a975c1b90335482e0319332a37708cc13c51718126023c16b892ea27700e408381a301d2060cc58807aa1d7076c29a988c952312c49d84a7b81f601ac0f7935894ef024c17b80de94d712ac1f0841e944f120c9e74a078bde07549c049e1822a59c24e9c0af004211e23c4c0390f1124a60eb814a920316b4b1a45398a72269c1ca8a0707360ebc51348c5876a0df229cc653125214e44628901028e56f44f048c58ca624044948539028e2312494c56b13a514e629c890106ae01b449449e18a7224041ab865300da22f42b6814712530df48a345398a7222f4ade8539118b22f41ca83af118914e64808729028e14e449489cd2416224c3ee83af131a0cdc1ae494781d601f2494c9010b0e051c1ab8947125201bc036806b06fa256c83c8281227124a60a389290b761c6c3a2835713c201b400c802506fa44d431b825a93c301bc036806b06fa256c83c91390512452a4a3c9010666051c2b195168a73051c2b183570ca6034c062806d04360dec29c912f066607fca8b8a4291d70e6c475490192020ebc1da8947130d240648089e113b229861df917093c30e6c480c987077e5bb2465c40f0d6a27d219ac76d00f508d63298335120215dc11a88cb0ca60cd448085772b35274e2b688f2920308d4521872d0e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c09a8917074624944909707125e103c487891b13ea11a43a197eb2fd2245248bc3a3122d247e20794992a9523eec9f825d0d1605ec1d192cb123d239ec9f825d0d22239c45a85751285239ec9f825d0d1600a400d881f026a23ec47385770ade2a3caa08a7891f723ec2d9874301a2030c45784ea91f7158ca3c48af8b721054253481f82f64b2a3ced2cb026909760bd83a32596249a0bdc8af127609744a788af11f6025404783a1130605ec53685b927f905ee457825d129e64fc47d88f1326e2a141d089830d6e07c404980910aea13c40948517103e1e740bd839500e6285c1c893bb075e1c24ca191a72ff5253e457993f0d161a444a7893b8d660334061840d09ae568c25348fbb27e272c345868513725c1c4df48af84ba64fc49a88af04ba23ec1cd8a40926f103cbf448fbb27e1a441cd893a915f24dc1078a2111f6006c0148135115e24be2d9858528f123ee00d8029126e083c09a825d0186023c049802b245223ecc4383d72a9a0954556911b2226430c8378291057a24ba47dc0c3003648a40148937041e04d483883d52a9a447414888fa944309745108937041e64fc34583a3123d2886a8c8a9e926f09745288a33126e0e545104937b27e1a4449b4a51b27e24d64e58691126928ce06680c3075e086a12ec0cd0186097410d82152a8e25944bed547031124de1ca8936927f023c04993b884bb654412e9941327e1a3c4dc839b14650976ca884dd003600acaa3820f04ba24fc82183a907a6033c061801b005648a413a8eb111f524fe00d8029041e04d4aa3995109ba64fc04783d711f61a3c4dc88e7123e2944ca9897c91f7006c0148135011e24d447d893f116a24bcca9c1250132431aca8c7190d5a4892ca7c6ad0b6e520a50bd93f142e1a2c5105519aa3264fac9bc0cd01865d9ca9d8214955b64fcc9b869115595d9e2d8802911aa5d9aca6c8d50052006c09d593f948e27441d7993eb0b311a4c2c858eb297553412a5949874623ea88ac2b9056a44529fec40b27f9651e35b921cb28b1c3c38986708d2f00dc34b98f310821dc2a91c08f0126548aca1c01b005204d4066815b01860dec1098794b28324ec1cd8934a2ff0a24148828f22fd64fe1ca8a24948f27441cd8a46b27b42fc31290c8a777024c04893baa6ab0694101488f911e4d54aba593792aa45c414b8936955b260c55682971441649628085a8b0eb00c4017834aaf8b1acc31e57bb89ee11a4c3a886b0d495b5e2dd97e4ad7f0b7416f96d7269d59ce5e18c130f9a2e5ab15d7c5141d588e16e80f3015d545638c95c0a647177c99a46cd8e321b3289fd24d07b130ae6158dbca087551c4b24f75a27e378c3428de69e4f04140ed814a98570fdc6d64b678e1200ac049801b011e6254a92896496a7167c9174a69a69219ca532cf2b048e32ea412c39f17911b3616782568a1f1fdc413435186a205a40b9850f1fbe3ee42e9c36706f9143e2b183510d9a143c2ba96230aee29a438c871b0e7e2994959936101ee2d9c58d8c2b183a2d4caa785d30426037441298cb05bd209638c871b2c5604944124c2b841e0e0422c903c96371c6438d8f1f1966091c6d94a6586a205d47be85f5918a0e02287c17502e605a40908b1b0a1e64945328c2b0e8217d40e64c2b8e3636f438c8f2b1976091c5b383d31ef92d9e9b084591ffd29961c08fbf1fbe5dbc7be450f82421c6438d8a650a1e0e042898fdf1efa32ec6de8f2b26c25eea58dcc2b2d7d143e53283810a1d299610798af0beb4acc7ba450fa07a40cc2298f7c86a31b341a88b6d162a1c6c5b0812b1596144c38c8b8515ce091c534856302421d04c9b862f10ae204c1d095b10a1e529c0e68b51012e122a287cb150e322e145bf8ae7048e18bc42b884b0e061c1c0f8850f0aae17042fa450fa646410a1a8ca690ac61c6c1a88b052ce622f4583951516150d4638d835107360e5459c83af16550d462b8835116ca143c2718b6a8a1f2d9c1a88a65048e144ca7283950e462cb41df8b1a86a315c4287851316ce1b3479392ff06a22de2793c5631e4e29a4a8a4b6794d2158c38c871b16ce238c5ac85712a2a2ddac9dd2ff16f164e69ab8a6ab26f23cca8a56238e363c9c52d55158e824b64a8a83012a9e6312315c20f0c110d46306871f0e72588c44a835110a218aa953d2a70c4d174e2e980de985715d4094812717ad2d4e38d8b53185615d460c81251b5d58563ff822105ca5852c9ac22105ca09aac99c76700f164c69ab807eb25f17b42754497892e106ac96c45d325703d424f9426b25310d421f9048b24f1c646f4812b1879410e81e8439206541066e0839b1d85175e2eb86089ed7406c80490432082412c35186511ed530ae6e5871b1e3204ac6154fd98bce4f6a404cfe31fd63f6c7ec88091fc964962b981291bc1553e381870703c6077c2ad45d38ba6553ac91c68517055f8e790857716b55afe38d8dbd16c2049461252ab8ae215d45bc4f59984a04a45eb4a6982421d0438d8a689e5f15c42ba8b7c925704843a0871b255624ac5384f278e061c1c03680710ab91b363668f2f1e4e2992797c71b32463c62793c7191e4e372c0948b6c9e4f1a3c5c4c57516cd299638d8ad9195e15d466246cd8cfa158c38c8a6517123c9c2ba8adf0d161a0457286cd15c13c9e5c4856314ca31c40948ae69713) (q (ReplayFast.packedGroup 6 0x3f0e25d93da9f6315d42bb8f1e9f3b2c9c1cb839d1ae5336666c95529f3705cc0b690fe9f2b45d4841816f225d3e460b7817502ee43f279bc0e925d134161ca8d0699a32bbcad84cc18b6261ba655c4f730b12c9e1cd83a1072a341253cd649164e0e6c57f475da28242923adc3dd2961017e3ad805f063e115c4d1475b8eb60c7c3ae871b2d6a29e2547c71926c929e61c0924d14ea40e42718a631fe51d7602f831f1345017e18f838109c61d7402f875b0e360c7cc228a7514c62a3a3aec05f00761c6c18f82af0eba0e0466080e30de240f414798f30ed21dd404d81a1027229d453c817520711d7638d8321063e0abc1c08cc1111a06843ae813914e92a861cd8c68942f0e7c5ce4983a0ca414c3289012901314dc1a8475d9f3622340d081ad03523f7cb5d8fcc80bf1d7440482c513061c6438d805f00ba136420d487981c621e202fc75d10120b144c1805f1956285c7d084d92ea5285e3758fa5058a1c143788fa31f2e1c64a8f870306321a8c0f088871f3e19c43248aa109a6285a655c31f0eb6017c4048cd1055e038c655887899a31c6c1c094cf14ea05d40b39039150a3efa655c75d063e32ac660c3811f3532ae240875d10120b144c1831f2ea632ac2418381206532ae1c09036958b014c09e449780ae1c6438d849680bf0c6418f805f01d2038c7eb93031f2122461ab8890955b016c09e449787c6125a404c31f2cf11f2601c97b11f551d7618f82cf2cf1017e03187050e060c6418f86d90de21bac556805f1fae3f847f59303058a00f47c889831fb60bac3ae8fe709b210f4ba986711fca542c24188088ebb1bac7f582eb1f223f842b186eb1fd61bc438c871b055e136426997531e6e285c7f281cf095e120c3ae405f955a1bc4375875b0e0a1c0c18c831f0d620abc3e486730ce201bc25c8a1709b210ac21e805f1fea41149818229282605dc7ce8059111a06b47d8405f839e018c01e805f058e0b3c7f790011ff60bac4ce81771ff2460c03d405f80be08a4a0980592ea60e0453a90371f3605c401e81ad144d017e066806f00e61c6c1578ffb05ba3e4c0bb8231111a00cc0d0813900bd1f260318319158a01bca8582772a1a00c410f8fef0dd64004175808b055e13642699753142e3fe40e786a3095e1f22562caad0de21bac5628cab004a0064a094cab8dd61bc45568ac5058a0c7c18c93031306018c38482af0db213642698479142e073c49a8cab209241947d19059202600f424184af2be532ae655904b202a3e9482d82892b9a120c58d8681195932ae6558b1b051240247ca9003201a0bac1ef848330cd32ae0318a330c9610f48078f95200640340bb98d905d6460a58dcc6b072a323a562c7190e363ffc8008fed1fea192c1448cd1196e13641fb8caa955b1bc437587190e0a1c0c18c84d9086a19c454f82772dce3ffc8008ff71fda0bb41449532953f1c6438d801f26cd29b617682890ef5285e38c83210d624d349a7808f2a411d6e18f838114da285c00e802300520c843ad934d153e03a40718fdf1f36133c0de80ae953f008c014875b269a12a4536810d1f7e043c7e681d70112285c08187410e121c6c1908319063e2a7c7ef816b02720724163839120320f243678357207e0bac9674a9f89aa086a3adc0db14da04347df810f1f9a075c38c965f1fe6285c0318103005e007401180290e821c6c38381ef29e640ec2d181391f9a02243a087190e3606840e482c70156406420d8477044640cc81b875b0b1a1e940c14a6d942e0c7c1c08a750e32597c7f98a6d151f40e453cc31f07021bc481e828f14f2059c0b88fbf1fbe2a160ef92e494f31c6456f8625089240ca53ac3811f5d29b650b87192cbe008c01487410e121c6c383832106320c7c37884d301be59a41c0903d1fe63ebc147817514cb2b3c56b812b1561298e4df8350942f0074190831f142d26fe38d8a63137e15942b58dbc937f298c4df8b1a94c71c645318b1b0ace3d741238cce94c71c6438d85650ad6299252eccb519aa29462b38cc094833f0c8278fb332420d42519ca330c96193482a4a33a02a19248054a2186f23df250bd229134526fe2b38de0914312d445049a387023df24cec4932e8526661bc903c930700c40109524929f004c20f49439276466c8db8281215d24ee49d82890506423a49dd181051e426249ac1e70721249e5628c1f02522f42492d2712ff1246e14182892129245e48d8916924313c4942858e9237246c0ff81f9172d246e64f81f71735245e56e8ad303f62ac2487c11b0331243684d890f22fe243484d890f22fe423248acc5d243e3282487d09b051a0a3c1419096921b0a1c84448ff80b6043409d48fb87260e544cc48e7886a18f246ac6b12aa122be45785670ae229d2457ca5d0ad6298a12ec4ef0ace145a0bdd93f04ba05ec49a479d8d6622ba0bdc17b259605ec12e993f0f3a241446a89a3117e653446a808f012215d440f953b2a3a161a3cec4d904ba05ec014801b026a26c4482899d138a11a43ce481fa1ba442212ec3a304b91e7604a808f0122438440f9157035a436a12ec25d02f6023c048879d038a239a3cec17b0052006c3ce48e787360e84486954711fd207e04a808f01224384883425d82f664fc04780290036024412e8691103e04ec0e29948903f64fc12e868511ce23ec40f88d50052) (ReplayFast.packedGroup 6 0x419ac68c47f08f216bc2d152f3804600a404180e125e5621e08b8115096a12cc25790d1219643349279656aff300bc0118029010612a49a38478a2ff45fcbfc466f8cce19bc38b5867aaea0e0c156506f9f1a19ac86a84b30c8e02248378758aff300b413a5353a6a60b84016827522824d4a335c6650cd54d4e01190c105da435404184bd26a520ae41585c8acab0f441bf501986ce406284bc1db03b242e484b90ba927b12cc25790cb219a025444342ef85de24f2b16c285128d5266180806b010603e41e89499065a1b3c06f560985ea4bcaa7cc0e902ee01ea14dc2eb0535530e17a86d6a67f4ac486450e182da433a494c4392191053e22d845121a64cfc86440839252419c07b90bd21c2433c041879903d642e43e8816d029d4386494845720cd020e40090e121a624a483380832182115c220844d219e432c864864d2ca214cc29b90d103da42e2870d0e1125324a486981e103d6079c0f797f9217a42e4a6190d101d2112c21f90c9219600f4b2a960aa78312c4536c43f219524f61629328925324a4074962c9253020c86082891252432cbfc96bb029d24a604190c1051207bc868843d219e619c04087670f1e07ac0f390b9217614d4a61892891430a241768a6c8d8b0ab423f83832781093e07680eb217a03dc833414f839e07ac0f381ef2172530cb0490d0810707ac0a790b90d8a435404188a1049d020e8a08082849f42e40a781cf20ce5fe4b1680e9049e433c49e94f92d7748ec3b680808d8b036436295f3a28209d2362c0c7003e48a4b169067217205ac12795f3219d093e833814f01d205ac36290d5310e08a485f803b00f21d9c3c781cf03ce093ca61814a8d8b419c0b580e9029e073cb3488a12d76000c002803b259e42fc17382eb218a1b1486156bbaff2053c07488a125b6079c85d493da19e14d4c6b408381b209d40638082829f450406380d904ea007c0a792292ff2419a0a7c0d904ea007c063922901b2053c8a0827a829f5aec49e90d30cb6435433090cb096663440a798d783de4342c68c0d904ea08a485f90c706f2419c863828b07a243120a7d0cb0a7a191c0e78357029d24f683380d9051e42fc86383651279621e06c827731a2432c13a83570c8e073c0f790d1096245fc85c853d029d61beb2890c8abe7419c0e78229217e00ecaf981e103d6079c0f790bd2172530c86880e90a6a01e4957814aabe742fc147828b21a657cc862414f829e1e6440096288b8f14cc54885c710561ff2c33d0cf29aa05dc0ef90bcaff358b40b596bb83d642e2b34c4b32c9310f4865562d83c242f2b14c53d084922861ab80c701b209d417b8229218642fc04582eb1142020c83355f381b6036437495b18cb61b5aa90c435219131161ab82748d8b4a4c1de94ec801b01c40bd80df29920bf417990c3218243140458227001a03ac3629586914307840f790bd11424342127c231218608a485f802b004a5484336824f188a432aa90c531006256c4a9090caabcf19b4ad8c4c70865568e171958982024312ac1c17b2b06455c861558385c60bac86290d5020212f49a4555385ee430aaa8c0fd26d14bb617f84c70dad1ede22390d282a30f8421040f782a2430422c90d301ee4bb486a87b7218a493491490bf00a20a0c22098ea8f6f1edc865845921a61b6c14393610876549685f993d2b054bb686092ed218a1f443dbc45921a60a1c22b90cf089a43241ee864d05ca03dc9149361006a42fcc9e82210f6d4bb617a80f7248a1bac1964151a18e0bf41b29589245500360bd864d0c96432c97690d48017002c00681508f63074c9b3424f849e03ec833424f844608f433690cb0cb6434c32380e1019600ec147807d28421da486681010f624314158824f327a0f8c2468478aa4314f4844529b8a6214f494d540183b607640ea90b92176500485e5519846e0ab2a5dc38f2d49415682a90c6a93305ec22c90d2a8f301ac07c80dea7fb1b64193535385ca0ba4862935321854ee61f294baa6cf431c1b490b8a6cb1d3486a530383da0572974c3d1218d4a6e0b190b8a50b430c85f90c505ae0ac41468c50988b4ed4622527183c258a2922c3d7218d490e1da821aa307116c869459985f6130cb27847908f600c42cc95e5054d45fe1b490c6a2af0bdc8a0c365218d442604595e6a20f430ca5690baa1bb116486986db05da12cc32890fd21ba21cc36450fd850e0a1486990e188b2419a86ec65109664b8c3dc8421002a560284dc48d31ad2eb62cf92448d8b192c14387fb0f7e1fa436286a3219a426c92247d18882432a10fc6db0c960a1c0bd82e5043e0034003822721860be415382ad055e0e3c18990bb0fa21dac03e906721ba434425a81d91759437617c8a7a8d8b1b6c32582e50d89436e36d864b050e2eb40458089001a430c85d9243071e0aa617c82af05512eb6172806723fe4a6c10f8227055e2eb48614a6d8c9625ac536509b839e436c07f90bd03a2075484d50db897e01c432582872992430c3fd92c10ece5d0c24690c9282242962209066a13743442cf90baa12f58b4863508da1aa42263a690d092d7000c006896aa0df40648635055a62e42fa821c10326ed40669fb90bb03a24ce485e4891a452111c00e90cb1122056a806c17b0db6431417988869fd719441ee84b3084d3f8616792dc9fb702840e64fcd81be))) (q (ReplayFast.packedGroup 6 0x93c14291088627046c1ab802d298d054685284a9018242e4011802901060c4c0a894d502d659a485e90d5060203fc06f43138952000c08d8357005200b4041831301920cd48698291051243149a490c0866b1984860828520324312189c08304ea4304144828521a6431432c893d21a905460a880b9010105462548103017a030485c87670f1e052c2988003010610f421f90cf21a614d4868800d218a0a440a884e50bd6522497f85650ad62d820a8c767258212a401180290106037c0a882fd2181054600186470046020c3fd94c9218500360118029276d000e06090b9020600bc25c84330a6210f4220906729aa000c05e80b902964abc32b4003805e12e42209067086a432401e843d0182535421f90d3086614c485c8103004600a4041800d21a2076c0a5800324760384075876d01be431403f82f105124302006c023005200349db90c4801b12e42209067087e434c06090b9004600a4041824f0522000c0e990bd01fe4ed400690d4800700bc25c84330a62030485c9353020605440a5800325a5054608d80c1217205ac863814da68242f208dc4b90182046c91d876d0882419c0a690c1066a431418994d5086e110c0a890c88627093c95898e90625195e21e84350cbd0cd60168083066a0bc432b414d8882419c08d923b0eda1e5c9529353088a053486280b9066905360609353029a0a2486984430872197ea6a933e829b053403e4445850a58b40a6c00704d1046e06090b9005e020c7c68445017a076c0e981d7066a434485e90bb218a03dc08d811d20ce197c8608285029a10cc33180ff21aa10fc00690d2829b030485c81030a621514a6a814c8cbf0bf432f4445818242e40818149088a419c21e94d4888b03dc22290e121790cd617980c121724d4c08180230052020c06f947901c203f483390bd02d6074c0a492cf000748ec00183348cbf00a4011808301be030485c802d1f1a076c0e981d721a242f485d941b023619bc13b4657927a4354336827682a3504486940c18182054432ac30121a905460608151062b0bcc86241518182037408c8117005e00b47c6815121820c54865866f0866055c13c431582a24304127831520ce00b408b81190caa431c08a90bb022e04649a9802d06d241bc13c46559f1a0a4486990c706d209e432f8656862b030406493c682a343f4127831501824d4c0a890d1096a195483390dd21961a4c32587b68d27093c884865d85f2430a32ac31500ce045485d808926a61dfc9718783254a020c32a90cb0ca25604453801506ae109c29881608cab0c5408a90bb01124d4c90588a1007a0c4e49490d282a3093c9a9801d005a054425998872196191c21a8441087e432483390d30db65044a92876f0fa620f418993430d250546033824f062a030408a90bb0112046408b9353005e1e0c952824f01ba032404182f921b6430c869822711225604833815121950c5606080dd0192045485d8119022e4d4c0178023005202d405e81d903a2434485e93b501ee53cc17e90d520ce4314860828502a254cc865415181063e34006855321a6197421940c1804600a4041815101be030410fc0ff2179030610f90cd2ff2045485d81d1062a087c8668cc70052008c041815101be03848bf90c100ce02249a98103005e00b406087a522121b1486143158caa432c18a90d522fe430432587cf887e434a32ac31521aa331c01480230106054406f80e122fe430408a90bb26a619442598654843f0c5486a8cc70052008c041815101be03848bf90c1022a42ec9a984af043e432c32886558caa42f40e896348cab038407b953320cd087e18a90d5095e331c01480230106054406f80e122fe430403381152176046408b9353005e3e343e784330c8e1cac38b865521a64034a9f86c903a221cc85e87b92aa209ac10f90c48f9f0c5486a84af0052008c041815101be03848bf90c100ce045485d8089022e4d4c298924f21a207642c6882b01810c5666380290046020c0a880df01c245fc8608067022a42ec044811926a6040c017802d0e9a43440ec98d1219a12b4a7e80c10f061f3c3d292a52aea0e0c15690c322124a7c32383570dae0f2436c83cb24d60c548624cc78052008c041815101be45fc86084c7a1fa56220a8d17f2182045408b8cc702a2131c87e90c5218e0e449e244c7998e05448618115217604649f790cb098a12fc26390d10b52433486a858d0d4633229f7d17f2182331c0a890c30952019c08a90bb01124d4c08193ef21aa132426190d1219a076406087a5071255d29f7c2270952045485d93532b0219443df910910020764c9090d107c213048664cc7819645fc860811502324bcc25d84b70b525024663906701d603a486290bd09a24fba663d0bb096e433425d90d10b1a12e486a8cc708b219d2663d0c10972432c3288cc6a81343f4862901920ce4f24863501985120616863940921a505460a89019218d0546254917f2182019c08a90bb01124d4c7c680c10efe1e94971986721aa054425f90cb0ca264841ee90c9020600bc01682ad054e0e0c0c2858908fa1adcb065921895210820a8c115217602249a984a922fe430403380c10f4a619c86a877f25c6040c01690cd055a0e0caba90d1098a432c3288150b0cf040c01684c909864344c3390ccb1d711fc86658d781060a1c14490c528f2) (q (ReplayFast.packedGroup 6 0x430c22c90d32cc2597486282d7217e0a341588c528993110422c90d30d7605ec03580030cea132402782290066187433887332529132635d8459088219d4226982d22ae111223fc2e70efd111622c90d3089a64f485f8441219612cc86483dd08421fe496f80fb02f6020c861928504464d2417884b709a6433419482af05350cd6863800325450c56a0082f983b64d9a14cc16b26cd09be8a09660832f0a14172824f0006020c3b587b901021114a6a835702b506160c290c521a6065c85e8455219e10fc22590cb21921d3486893c103aa17bc2e34197897a020c07b80ff20ce065c14290c105fe196c9b74197849e1b9c25e81970532430c3b3826f21820bfcad8429981ee419c03e803d08964322137d2c10ff6191ca27419781ee419c07f86e7097a020c04982fb31ee4da403890b92196115486794d50a6e02049ab8a6b219a593c323909b30dd063e0cb90b902f6093c8628083031e221c86580e9217a038413793d104364b9486885590a7a2364906426f849e4314074826ba48a42f20cbc0e9217a093c862808329aa4914972418f849e0c520a8c08301c205ec12790c52c12435444380df219612dca5883e1219905360ea94fc823710fc869817b00e2020c9a3974281830404b04400d812a05ec86690d3095629b2005c7ab0ed653e2001c02f0006432c13590bb001612a425884ab032e4342005c00d21aa002c844400d801643440a8826b2176008c006936d2189003600190cb02364304328800b21a205440a6800d018242e49a98023005243f400781d3283242f20a8c00d0236430400190cb02a20c0486a865105e60be486290c321fa1fec3df88012a023fac86692232191054632a826b2176002c868859f219a1624006811b2182000c86586512a0a1a8c32e400d801643440a8824f001a43120a8c0032196030485c8537219e14c400590d104d642ec011802902a2074c85e94190bfa032406e922f076e063cb4941518236430400190cb02a20bcc17c8301218a430c86a808b044e194487e958682a3054406090b90236430413790c7028e0d5c00190cb0a6e433c00590d104d642ec032935301061dfc3c2877d0ed61fa496f833508fe098c26490c50e9a0f4486a94ad0792430c1c182990d920abc9fe44c9850a0a1c264447f8236430413590bb018242e40329353005a44248ff90c304420e3ca5594ad217e53b415783cb253a431219ac2670c9a0204264426f801643449b2811b2182000c86580c1217201949a9865104de054600590d104d642ec017808d219a13040a84197a19a05462cf847e829f13045a9414d804600a404180e126b1002e016800b21820bf4622800b21820bf406090b903b6000c865853d04d642ec9a98103029a4b9c04594bb2185053601681510c8e09da005c197029a431400190cb029e435432882f3018242e40ed853d26a6040c0a8800b25cd065e0a690c506ae5954863414f829a431406090b903b6000c865853d04d642ec9a9810301060bd4979819725ce053c1ab90bd07aa03f41e4818d0425065e13590bb005e00b4045808d2186065c866414f829a431417a92f3018242e40ed8003219614f49a9810325a605acc12949920cd053606090b903b6000c865853d00ca4d4c081824f029a419c07b90bd0b92435419a92d30f0a05b4400814f219d0cd6016808b21860cd4c7845c9849e030485c81db0006432c29e9353084f194487e800e866b09ac1c790ba829b093c06090b903b6000c865853d04d642ec9a9802f005a0a14007865121aa0534045808d2186433417d819789860ab40cb847e829b030485c935303b6431c00190cb0a7a040c96992e702d60532007d433001e109a135c26b066913268c1906684d709ac86a80230052020c17a92f30992040406f44c984d6435406090b903ae022400190cb00ca4d4c25484c309921e1486690d11002195a19ac26b21aa030485c81d70112000c865806526a6431412783350f0a20042e484c309924334868865787c214f420f45c98006432c06090b904d64354862874d21a214f412781d726a6022403283350f0a20fc01785c90b121634c75433584d6435400190cb062712c4844426b8236430406090b903ae000c86593530ca212cc1358313218a437419a906686270bcc135c0032196046c8608651018242e408180230052020c189826b01c2093c06f90c5097612dc86390d1219a0f449c7888e84d7000c86584b30236430432880c12172075c044806526a61e0c3c292a5100209ac32b90c521fa4374ac09067002a001c21381472591195e06090b9023643048638003219612cc0eb9353011201943c188630ca20f4436486d92d1109ae00190cb0966030485c81d726a60224032878510021e0c952811b2182194413543138006432c259811b2182194406090b903ae0224032935306ae0544137c7830f0a4a94400826ba75209ba0a8c0032196030485c8103004600a404180e101be12ec25b90d1282e433208dc02d05fa57ca001c44120ce000c323811b06ae030485c9353004600a418990c1218e054405a81db03a6075c0a290d1217a42ec26283d3295a53cc86190c5044e0a1413592c10ece02020a8c313218200a49a980030c8e05442209067066a020c32b88872189195e220906702a2000c3239353049e0a144b5877a866b0bcc17c90c52186) (ReplayFast.packedGroup 6 0x53e2b3974a823716ec294844931f103de1cb8d7c81770c04a78408381e60154058921d0159020608792ea80f303b423f400d801a470c15c9190801b0af415a918a800f079cc51400585ea1bac195400380060d5c04090c1000a001cad19552800702048608335217203dc8338079217a05ac002800701c2000c041800d218a0b9c17190d52186061411898e901761d9c96290ba801b0014003800d2b46430a006c0812182003419a90b901ee419c03c90bd02d6001c0708003010608c405d90bb25b600d401d90bf058a095205dc38f29ea52ac3f185b11fb502068638335217203dc8338079217a05ac00380e1010242fc01d800505ca43141e882e921860034001808306ee0d5c96d90bb071e53d4ac287e28103001417290c505d21962006c005000e032c06480c301ee419c00690c105ca0bb417498d70502431486a90c321a642fc86383d10dd20b141934005800a001c05d90cd0102432c064811a817712bc256908c810312cc258908c800b02048608005001b450400380f720ce4a5485f828b2b11001604090c1066a42e407b9067000a05ac86390bd06ca4ce2002c33521720014006807981fe001a002c081218202ec19a90b9000e038407b906700c64b24002803b259e42fc1ab80788177022c04490c3297642ea040c3352172001c07b9067010205ac10f4081829e0cd485c800701c203dc833818f218a02ec1e580810eda1dbc0a887ad0fa642f418881d3074a3cda040c14f010105461e990c68177053c19a90b9000e02ec0a881d3043d020600380e101ee02048334151829e054400340bb866a42e400380e101ee419c04580890176430c85d960f0f79063e0a783352172001c07080f720ce03f485e81d30f7a431c1ab83d1031e022c0449106831f0cd485c800701fa42f40e9815181c203dc83380632655053e263800680f308a400380c904e9003e2fe814e80131db495840078012001c86580710972020c0c2817b088900360e990bc8013435400390cb001205440c790c105ca03dc833843f087a065c86988730db6192c3644009800e432c0388151031e430407b9067050a093c04184a90012003ca6a94c92186003486a8435219200f403c843f0ece434c960864b0ff5003611390d1000e432c038800d2769089e00390cb00e2020c25a84ad21aa433418092d6801f001cb244009800e432c03880f720ce05440c790c1050a000c041815b02ba0d5c2a990d1096a12b486a90cd030a4b5c17d90c3253e4b043b394112a41001e0018083001202f4003400981ee419c0a8824f031e43041728285001e1d4a003c007275e0022007c651044d0026003806d001e12ac00490cc801f05440c790c105ca03dc8338285049e003c21382278c9a061486a400981064b5c0a8818f21820b9407b9067050a093ca9990d5030a0bec32690c30ff61efc96088010ece108c004962c800f05440c790c105ca03dc8338285049e001c323822721aa0c4c3a9422781ee419c0a8818f21820b94142824f2a65001e85c8151031e430417280f720ce0a141278063044e435432884b3084e26f48ff88a71006001c0a39932844f05440c790c101ee419c0c2864d137a228c844418f85fa01bc0a880f720ce020c96b90cd044e432c0c7828b20a9089e03780830972037c0bd87ce831f01bc041822721a212ec53b80df218605ec0c2818e844f12ac046806f02a2093c07b9067044e061486a82e7062a1d6490586470076541c85f422782a203dc833808302f6037c25e90d50c920b9c84b88a4831f4354351895482a343140a890d3087e063c0a890d32196061486a8227089643241ee80f720ce112c864803d08aa433c259842110021dc4135422782a2434c37882272e3a4302113d0cb02a2434c22590c907ba061486a80f720ce406425992010a76089c85f82ef21850be6179832c85330f8429d418f831e43040a890d325d209bc86a8651219605443e7426f8dd25522135d4f904d5063e323826e82a30544323866102a205ec041864b0c9a435486582f525c1054607b906702a201bc860828912a2431c0a8807100de19f433a80d50e9a0f44944832c82a305ec07b90670006020c7c6815105120a3c32a90c1217e431c9a482f1252608a41b5836909520d8c0c793b9219210bc865940b0532594c85e41518b9243540bd808305f2054486042f98cba05ec07b90670006020c9a484a9085e432c25b84bb2b06433486882f9252642fc212815b031d0be607b9067011a0be43ac8371031d197632e866184de430232fc23304ed109607b9067007612a40018083284201f4866876709821fdc86884252c524d9c94d465d8b9243540bd808302a3054417980de82a30bb40bd80f720ce020c06e84a902a21d4c44390ca82a303dc83380030106063c0a887ff254a4e9c0ad45c982f6172232cd0c30caf53b41c7838d2c75195607b906705120a3c860950b217d03de07d845921a603dc86a817b00d6020c9c145c9810603022e3c0512451132607d9228888b0c0406f40f788b2434c07b86490fa103de22090cb08b2434c07b90c101f605ec035808321ba431486382f307a2037c269963c81ef13244de8441219612cc22c90d3089a43241ee8421100203ec034817b01ee42f4041950d21860bac2e387b10f0a093c862934905e2542c2698277088a62ac19445c7aa1a)))) (q (q (ReplayFast.packedGroup 6 0x6ae6f985411be206ac33c86ad2e8919e62a08df1035619f46f989c1138a5db4bcc43cd879a5b422a0cdf30a8206ae5888df30356377433c8d9703fe15dcb684dd3913a371e42585f69b7317dc1e686e29b531d8436e4d838c1a5abc33f971b0cdd35b635893e4998f651c0c446798cf237ca636d51905ad19e658883af0356377433c8dc70ad657ac44987dd1b0619e46e383b5198d19e60d58ddd0cf235b46f947838e5a5e0c2ab83b730a90e9e1d38782988b082c1ec46798cf237ca3a4c727235119e60d58ddd188a226c44e8761109617c42e086791be21cb43a786bb0e921b72622c6790e921cf2493d2fd2bd519e670881ab188a1ac44e089c5124e374c2d887450e0e1c0c33c85c12d865dcc25b98c10e9e5b548cb8bd3845663c233cc1ab188a37ccbe18db90cf2371c7058ddc9553178c9ed49278cf2371c0d58c450d6237742e18df30356377470593e51b7119e60d58ddd1be635b433c477d8d620c7c493988a8cf306ac622831f138227147678de50cf239e46f986b10cfa1a746f58aa90c1a225442894a10c4e08f41f882df015636a4bbe88711b7119e67678de51be606ac62286b1063e37745e98f410cfa1a746f58c6d1552225444e88511096528411e95d505be543422c845509b21df42fb8679035e41ca7a0c1ab188a27044e28e789d9f06ac62289c1138a1a7c73cca95097a139cc604973a61e069c4b94e0b8e4215c492d4d6d8aee2c42679c273047506ae0d58df2998f35b4135c33724f506ae705826b0b82173c6e985d51b8e13dc39084e3198e1d2439c8895106216440be81ab1b7216cc2ec85db138227146798d970726360c73c85ff039139e605083c101bd33ce10781c901426302663ccf3198e613a0d5c4d71b5209ac2e78dd30baa371c27b872109c637c42e085670e76225440b883124fe053c2c88de503561c645e985b71d9e1d141078e789e6f1adc9f24f13a9b21ce2767c4f124fe1644760c12130e53a1639884312e5d39e63a1873f309e39e435a8da91bca1a2cbbe4e79a44e613a718c4310e6213e42ab462b8b6e18aa711cd2f07b109ae1358df28e9337c42a0c69118d909ae1358d6d076a0efc983426b9c4609ac2c18dc684d7388c2b18b11240a224c410814704d645642c28db884d7388c2a086bb1622051c2718df10ac6481444987dd11361d8420e86dd0e9219f4345826b06b2379413095908a83138c6f88e230ac64b648728deb2e16224c3ee88211622371c3918357028e4cb41ac927b0dfe0cdc2a08d830ca20ebc1bd914c9c4727044e28e230c1238c46cb8209076e4832718cdf3138a2704711910f0c1238c4719c4bd017538c6711860903c20f2c3a792d90e5e371c6b68b1106f605843d7c56f0f5d388e2db8e0a9c230ebcb3d4e0badfa59ea68cc3f72e965c6c3134cc9ad821682663c3af261531166798397074a360c0c48bd29847472c87d82b523b1306e398855c8bc31784660434b822e0d2a602c4e30b0d2d6e2dc852696af15740868d3896a70bf413d4a778d0e618a536c1912f9d297e1ba82fd0cbd28ae8b5913902d64262514c30d23ad20de23488370d49286e1cd8ae893cb0e5468c496b866e22224aac87f10a661824a8c5ed19a125262b595ee927b15acaf549298b760732493c25704b61ac4990491b872a324a453d4951be922960e98202914705c489d48a18a8e624a448c713068a0d0c4ac95d0911f04940948c04910f14ec31092692add21ce39585d910c71b4c3a7483f881a63fa415c3a5073e348a414c2fd277d1ffe06497928fd3249c3f4812702562c3a3f4cb5b024a36da05cc579104e20a43fb87ab083e02f405c82028fa312c42f78533083e143c2bc47cf8ff21da420f80b900f51f06147862500fe572c200400b8016281a3c4c1070f111ef625694d08f73072402981c68f6f016402a81ca8f63507453547a580c60a1417292c88433030c06682188f2f0fdcc2947858c7a1864a31419b821e066a3bec0532e191dee08781dd03351d66078875380a602ba2e8c5d119811ba638192268d930e3c2ce46c590a21f5c50d86288d271a4c8df91a1050242da349c91b213a0a3c8c3466f87ee189a331c4172c39198630b869b1c151976391865d0b931724390872325b2388c1df83b51cf20e4c76045178dee145a32ac4312b2117262e486550e46197671883bf1d0a0ed41c98ece8cb31adc16f46558e3a1954b7485d50862160c2ac855703d614140ad46558daa1b4c36586550cb2175450c83cb0862160cb75855906e24a8c27293d3065a006c52f88df129248a42ba987e8cb31b5432a8721077e0e4c73c46558e4619541da83c7145628a4906465593ca278c70883b92419172638f87231c660ed41df8ed307263a2229dc02f004204d2263c4c7024e04a45ea44c7984604946dd447f88fe306c0928db088ff049c0948bca86d74ab41b585750aee3c4a222c4b7092611ea213d2ab2fc5109604a84c129dd003600690f521ce0ac4878436ba55a3d0495685731e310c4e1898b7f16c215945b6436383d2616a19ac1e90fc50c56c5e831521fe05d483c431582de05a483843138626537c5ab43138ae25a5a17dc67f0c1a1f02177c469289a63d2135cdeb0d0a37c2127d1471f29089e20598ec843f1ad43214197831a0e4416581c4831f0e746a2418582164e420a8c68f197d) (q (ReplayFast.packedGroup 6 0x5e6038817904de0ea41cc83a3131905e61d1898680e32a4c037806d00d623642c1858511de193c0388a7d028e44e483c828902f101c62c285830ac601bc036806b240a01c428c814722720a2483c464f804600642fe813b2b5514662b192050b0a160c0368071028e05e622a914a80e322743cd8895102e17b40368a5b00e2193c0bc8519228505e60a2914903aa05e2327c26f00da01ac09081270f2a083c48945198bda09bc036806b0046006428c9125259e193a8a1c26f22860f548e8407180e201bc036806b227246bc84c91b5028a059c28cc4b10a3123be47788f321b2226c3b0869104de4b9410788ad20e70e8c45e48d9a55e41cc98388ef21b2226c3b088d90d224b96711826e91b309bc037806b041e4c2c46c92e52656563c758532b87aa09ba985c26f00de01ac1ea987ea5cb008c00c8135125d4abe479907384de0064036806b062a008c957824e93674e1483948d9936623642b388d2a59f083c09b52af841e04d28cac56924ad431e2d6948494874b043b3962c90771a144ec45c58b1211da28cd27f0b8a20ec97193b1083e13cc28c4a3f8d6a4f92137c38104dd28e625592f8946b431c29c49d98e3e2762517c6bd0355276635e8f128cb302ac32c49bb816a01ea475d2af162109be13788eb2b35269e2c090c69273161c8ba48eb81a601b40358023003223ac286813b062a4b943ca48eb84de56ec4dd826f00da27ecaed88eb12721ebc4d348eb91d60efc4ec49fb8b02161429c49d98736261a4d9c5750ade296a4cac5232f6124e61cd826f948626544d98a351272444444d8861072a27ec13783bf13b109be1378a3f14ee28e24d9c9b304de4c2c06a80c500de01ac49c832d124926ce13780d5018a0064012869b12720cb412d930b00de01ac758426f84de26cc51a426fa61601c4037826f259e28bc8ca91810ca24672517d32b0d3e28bc49c52cf80320094967932b8c8e5d94985826f00e201bc8c54a618c1a607a137c26f13b229844ca530f89de50c2137ca4326160314037893908ce099c34f826f2b1e5662985c99514c20de2983c5d529a54bfe35d90e4a5fb082cae94bcf80b651aa24ac495179e33ba5ddcbbb074633d2979c71f0e4631ea978c7130e1e1c5433b984332894bb620697c4a5d70474c11485b94ee216c36f52e98b7614ba973c12704b94b8639683c10de61d3c1e1935a9a775e446a285671a754b7e2b88ce6a5b707bc8724181ac060602969c3951a11166e2cd84c131054b3e34f825a94531a4451452c988d25ee26acc307061a3562962c585258716cc29752b1a3fa14b2189c36b06254ab628987d0a557144c023840092931c844a451c38e2e199e28485070065199602792290192541c22682290cce196c33297ae8ccf470c2238666a3875c8402792290192541c11491c304b5199e02792290192541c22682290cce5eba952cebd073636ea951c5670ae232fa94dccdd18ae0c2c65452879dd25e9c77b52858c2a1af4c2c524f9c66182228bc8170a2d491638f94daa473015412d4c03aeb60e6c601521d87320e545eb52019e2e3d847a585651e6147fe0b796bb0295470e34d963ea37f130c23c492d812624b28d4c5351621000617280eb0002313a8d0d70b2886604a89ec2c11fd5310e6218ba50d022e7a621c6830d1e310a032c06500ce44f28c8c3a307424bc28c5d1f5262646da8c3c5cf21c9460e2638ac902562c4a88ad115000545fe29b91aea2bf48f4588515b81160b8c3bf5159a76200f4c985157a11a4d4453550eb8d6a1a7c87598ab12b1454e1fb96cf0cdd451e05586b728c54506c85871128e944ee34e8e78a257160409c51118e3e1a2439c510f8d36463a884d19923aa09fc8d951078c2a618287ec1212a8141ae0b6906aa1eb023c16b50eba1d618f2878c157023d43aea3082530c89439ec55975691cf10fc47350d7a1ae1eaa870cb970d22304a86ec55f310615725aac0cf30822d5286dc0890b1a12b4c3c50d78f262c425aac735258511fe23f8b5502562c2286ac4af25cd434e27c949ca1a3443c10986089eb343447ac8127024a36f2868cb61159604ac58a50cf865a0b5a866d11112f244ca732c71314bd398673085711cc941fe2ba989c9107457c8a9915b2256220c83f50cb9ec215cc7984c038746300a864ce9b07263b92863c2352b6d431622484352145243e280964b2e72079c48750c39dd20e6c6f350c1a7fe526a85fc4590de52ffeb4e839507462ffa85ec5e706c142e685c90bb9af20e645e450b987460e545f950b7873606aa6eec1d11bb938ce07f8e3291470744451400b807a002a852c08b321142760f193d09d9f00b476741098c46042284bc28529f5423625595dc8dd316d437445c98bda1722844c66d25d93e761578f9c800b0404002497daa6e25f2842c0e331b141ce18f95d4a0df0334c5c5067806e63ca82ac16921d52a462998a90a0331604a3e500d8d62622a7f5c5ad28b91d660de87588ef706cc3bd4fd98e5a3f627cac08721ad067e0f2819e9f1b1ac4c424f41868a6172767c01d247139e6ad2976c9be703aca114df182d24212078c0f1284d37ae078961886c7167c1b14de580b24a1a6eec0e526a9365e09a813900b6524a588c1d731c5020e1678082938b0ad4c7249c183ce5322414c133026258c233cc829251115061fb8571290d) (ReplayFast.packedGroup 6 0x5ef49ff9924a76b316c1cb8c48a75f0e9462553a9878e0f149c853a78e2220a408d539189a6139c06f4befad062fba78fc5a10e821c5a0a8c151271e1a3c15dc2bb1e3d4e3e657856b19650546bb885670ae205429c2c3c501bd0ef61dd83bca7074c140d543bd877a037a9b7c37507764f4a5f7cbef18ba1a3c6c9536d8b761c444148528a4730b6491c82da8a9b1c442a68670a56b017c95a536782ae04d29b2d9010a514d6e3a186f2a6b32a1c2965357a6ae2c142b78daea6af159c2ba8b06a6ab10bc33a535383de037a9a7c40300654a1e9a792869e7f4d4c79f856f16f94d4e2bb856b16d527c62ea8a928b97172c4f840d58b5603529a8c56f0ace2d629a7c39b29494d3613998aca6931b5436980dea68f32341c98ca0a68704c400c4c3b98760e8c6f35341873e0e8c6c94f419e8262021d9c3b301bd2e76a5283a318761a445ce4c37873e30da51ac7430a4d140e2818a34a67f16ec9ef5339874606aa995c12131f14c2e1be91ec8d4f16f4353412f82ca04ba983c7dd30114b961f890d38afe434a970c37d14a94b5e05585bd03912956107953714aa18aa232c5bd08c94b5627b93dca59f0b6c91b92388f8b1f14b3152b1852e5b2a957cd6d031149c62b588b2a4d70a5cc34525d920e0b5a927c5b9244d483627c8a34a40f234c2944a9395261d3a380c5b309f65224ade85cf0e0147f63958a4d0e2d47460f093e0a387032c06d8212a313179c06f51438b76522429484ff00e144964b289de90c71cb42f3886280e301c40e55105918a0f6287fc5d90bb60edc4b350eb86fa4b32873c3cd0dc5001e003935ca0f307ac2b0507385b20b74079832c9f9b48dcb734f3ba7ee5bda719c20d01be03d4a064de583ce60126e9cfd913bd1d8eac587631279006600c92b0925b00644964c458032470a333c0190ccd2d5600c92e0952700649274a878032379253ec01921d529be00c8b5494b700648734829803220a252bc0191c65270600c89c094ab0064a51489180322242212c0190849293600c9630946b0064b194a2d80324b5a504c0192771030600c80c08177006405d49fb80323f324fbc01930d927ce00c946093df0064b7849ed80325d7a4f5c0192b3927a600c98f693c70064c6549df80326302108c0190421277600c98c493b3006496a49cd803251424bac01912e90eb600c83ac934f0064bfa499f803250da4c6c0191e75261e00c984092cf0064aaf495b80324d1a15bc019056d256600c93e692af00644ac494d803228224a2c019269d250600c94c892630064a6e4927803253ca489c0192699241e00c942e841b006410648f7803250ea479c019283123be00c93b491c700649db48dd803249aa06fc01901bd236600c920c8067006401948d3803247f2468c019240d23063588e78917b21a442e48b38b86249a456d2271b4921de2e795bd231216923cdd45b01a51d96306872528a51bde9f885a48deb006406092cc8d4f006405594a72efe4b540e540d78d16035a329c3f70a821bd437b955b0c4d137e00c84df099a63022cad77d2d5914e62ba80d68a33091c34195b888cb02acbbf81cb08be1652203c6b701560b72137c7610d4e1b7a132d2bd05b5098e23489ec846b00641dc98c1319631120dbc395035505e62e090e4828b439435d86dc828700b4c2b40d7aefa511206ac0190b9e54ec92780d38b9e1d3a062c5cf0c1101de2ef855a80eb006452a94710542199a038d8a9039901be1b282f680db101c5ad406b8eb206f409a813902261d92013c3d524e10096086815c80470f741fe4019804a14e40128027004600644d3813a804b009403689410b6622cc4ad806b0606035406284e312ae0ca4a8a894d0d1659642b78a19128901b601380230032143409d4027804e009403588b304de0f54ad5406b804a09bc036806b00460064013806f116601c418a824f026a04ec1078a3480e324c4459826f004600642b189fb027601c44a095ab259a04a40f896b70ca501c649883a311ed01be012895a80c317c436e85c130750096012802782f20df2012c071046a009432980d701a60314037806d00d6018401380230032146429c8a2d027656ac10a81b70b7a16c423b81790f3627dc4e68a6f14ae2a1c0949071223243fc890807700ea09941318143028a11923cdc019004628b409d95ab03e21e6c4cf8877130d1e6e06b802708ee01b40358019004628b409d83150ac656ac0f8879b00da01ac18a85632b5607c44ef89e30252519c89091050b1a17ca28cc071046a00943298519145a22f446988f30ae20e8c45685bd0b62234446e84f102f223049029253112a224c30588170fba4c34c0483f72b42238c34d95f890ef15c43cdcdd32409193e2b5925c804b00940388235145a14e2012c26f076a01c40128023003204dc06280d3042a0df4c1895ab20e514660388538804b09bc28c83d304de01bc035802507aa3ac228cc26f00e2034c0118539308e29341d787e2804b0064012851904a901c627180708a33006401294132b8501c60388179876a09ba038c07113ee05e4483851913d209bc10789f30d2201b4035864f06fa2304ad5824f2bc6158c2c299470e7a277cb3f89dc8c9f259c1d089868a3309bc2db89f30d2203540628019004a1c643a286b50d660ca44b380b113de0a9c18498af13b221dc4f5869b0019))) (q (ReplayFast.packedGroup 6 0x1c64395861711ce19c42d4959111a219aa159c2b30a293916a2792d89c5b139421885d525b2160c9d68558830f061c7654e279bbe15c46dd4d1b8e421c8c7134cff8e421c8c7164ccd8d123912606c5b329912fbe3478ccc951710c4c558617306e1952460d3412f1630320c3c39b1b9100060c380010d624f9400093e726a2139c26c84e31182061c00086b1055e1b649f3817b0cfa0de4c8f8d1b17de29f4545840f147200743859439245233fca0288e30e9d33fe10b8925122e33fa68dc00109ce134c1e1948699ff45b486f908322d645bc02182c4989f1604a3d4a39881e609a162c2e5189d0a6633a96a30ce610d467f428988220164297418789b2061a0c9c0590389061e00093e726a2138c0c9800102f6432453e802f09a611e49f3837914720a2468d93e706f20004bf286eb0cfa62ac13c817b14fa1c6426984e70d62521c0c383c331e20b6c1f381c305325204473844d0892477449291b3278a193457042998e221c4c0f5811e851319f400090c931564f9c0bd8a7d005e134c23c84e306f228e413c801d09ce531c4898d1b05320b1491492f10866161c8ee91e5215647bc8d991c707c20a247b252f18bd24cd214cd827089a10d4224894323ba47948f791b30532466251cc67d31561c6427186b127ce191c30b8bb52eba239c226844925e2234438b873128a61bac3358925254647748f290ab23aa28e48d954538d624f9c33e9452a19300049f393511182134c2738001290e0f0c86454c780021ac4bc048c19182000273ed6fb1b2939e61ca839b1cb138f6391871f1c79285e74385c31cf9064e27384d3032506560ca81ef0b49064e0009487142e138c0c98000942f531c00086b10cfa05ec73c8a16a98f05ec4ef419382f629f4bf284d9005e11e40c985bea90f1ac40bd867d1226273437945a98e124bc215bcfd91ba6031c10582b6800300042d494c70e3253b233cc55b086e15822d4d4c728e5064e28485e5032616a2000c4e30002521c0c4867885775dc415d4e298e3e38a2a76c6ad319a3e72a6fc4f12a615376ba1909b08b9536e75c8575168153661d183a1171d5356bcd8db6a92b52545c783a1172152561d18c49874a31225accfb116b119e69da868928f900069f39495000219e49d3c4e3031119e6a6386cb0e5605ec33e8679274e19caa69c5bb299153460c48f9c99f333e41cb839519bd33e667c83a11ab5532639884310b0213e45ab938aa5b7178428095552f450006271800082a32bc41ce8d3c8003531ca4a81890c8e1b649f3817b0cfa27b4365867925b60f2412f867505e610c40a896a308820de412b987f236642ac8ea98510001531e0bd929387720edc9c84d11a52619d2677cd111afe0e5c6774f9d964e3e74c4d8ce29d0b170474254bb9cf615bc59754a3874a0e646705499885e17aaa4ac17b13da521a32ac7310ca9521ea4384950d1e2e3c1d18c48a90f0e8424a83a52e8d52161d0977aa5630cdc9584e298e421c8c714547d976e3cbaa3cc6b727d551aea3383a13161381e6b783951c0d519e67a83971b09483638d920ca8c703d4a1c50ef88d20a5c04c90eea8c350b40c585cf26b9517609c8002a8b70d4cb6d5433977650cc1d28bd4972f31741d18b96989b0e941cf8c4ca8a71bcc9499452a6a30df49a85453886a19d2a28c399072e2e3a460c17b0cfa2302a22c1290aea1ceca0e88950c4a205cadf4d11872a0e846885443821a4c0aa0dc0f30ea54f46a8693d09947328c77753e7876a4f9c1df94429e5b506c3448f2ca887510ca22839318b61a446c2544598ba1a446cc544387365e1a625c189164e3e746258ce2a877015402c81cca7cf05ec9d44d17806627ccc004c4b873a0e4c62586911a2d3bbec0193e699470e6c65186910d123bbaa1bc4152f8950ce1d08bbaa8631ad48d34f2f99e20e5c1d28d8103122f425dbc3a1072a0e8c6898189176d3c8e7978f230aee2d7aa17cdab035611a46ea542387420e545dd81891a2d465627292d0997b4c3456d91951979507639d8895102e1f5cb5e8354a83732dc3428cb8990b31841ca8c84a833044cbd85273a4e631ba9f3cc6b0d0a31ba6aac6891aa9329e01893e6946b190432287111469328e6518ca6a82f1ad452d540981b2031c194540195c21a145724ca38d0a328a620cc41074637b248dc91b18dd4f9e017802125221ad49fe53d1a7ce09da178c2f102020ca29c7cc6f17470e8c5d15359819203742754f179e2e1a44951d2a3271d49de1b2950324ee13aa20cc01d08324f4433e84090e3205ec31e87110e164d6277fc5710ace3bfa9fec17b0cfa255c4f9863ca7e3327c1cd8c669e4309dcc1797d49a37109c3448d1b1e4215dc56b4d1b8ae2346a9f7cd8d072635e29f3c2f105b13c86790868919654f8621d86652b214f7e8ea828723654f6ebed82c0973f0e8c5cf53d182f619f4322863f278f10644f953c5a156448c0b89174a6a3571c0bd867d152b295c54a4f1589c2133c06f4b89a6a22e2478a534787260e6c6bf4c438b0245d25accb770ae22d6261bc403134d285e62193c5142e1a2461b50c9a78e4d1c34490c8a78f1a043478b1a98871a043478c43073e328a9e2cee50d12328212cc031004209629e0c01d01614efe10285b1031628022f0c5010bc14ee621386890d023ec456f53b5a76a0e541d08c4aa76f) (q (ReplayFast.packedGroup 6 0x258459d8b01167e2cf470d8ad292c300041bf8d6d0b0e59f48f6869d00021c8c39b88951e76183c35888171126651c3a285b112c2460c6ca4f3b9e763b124b0c821231e36344b0974b1b11463e391979f26d65e5a8c1c60f0e460ccc9b591c71935386e12389489c2f34bc32c446b9c2e386cb8586bd2342226c14a876108d60b6276bc39f07362efa61fc39f187d3ace93497389d573aac2348eb296bf460c2638b5e9827304c1d18d989da32d149468ed68bc300043918737112a21a440b87d7167e14346c9913f066604a41aa927f28b631e411e8ed12f4a0fc4a7085b10a021784ab281911a521bec20397db2e4a5f3269cc5b70f0110e61bd858123da13e42dd938b2fd204c421c872d1a7146262f49188a27f5b946c947ff8ffe241a892d5ef0c1e58ac870c23d07e2101a85ec0a101bd427643480012bde183cb15977d047a0fc46cf840702124fba7adc3a125393cee75b896d1b252aae5558ebc9e5b1ebc0b095b503be4f12607cd950746303a78bc5852a96524c27e847d07364794581846916113bbe2c2954b292613f423e839b23ca367c2348dbe980f36341d18c069d9f101c6af4e6b961a09ac6bf4a2781c6289a6dcd4d128e51536398854c93e31cb44f84d43875e449203ad56300e9194e2b88652915b16f445649c581c6271267fc69b307928e634f8a388cab1a6c32a4cfb8a425062661c72d217932de07f909c996300bc767491980c624621f5c02f07d51f0601d87c08f4b03ac3d24a278086289a41cc1d9107132be01c939e8f0b1acc3c241978692065a3c4c1750f11328e14292f891231a7c4484c83990636340a38b009907320c9108db91615320e0a38c82990b56d479d4c83a8ca370263ec39315fd31ee4bb928098eb0e8467d497782123e72203c40712ee5dfa629cc4b17862c040fc8d9098970e7cb538bcc981753a40d5482b9056302a5cecb9d0ace15d45964b9d965615bc7354a5b956e15bc5f94931862647b243dc05b083521d610681c68d1f1cc421884f90b0234e2344c16722a110662c391ec88130f0c1e08930856710c439884f916ae51ea000c67d00021a3c62598ab0d6a0acc5ce8eef081221d463e87231e5a19f420c868890eb3bbc9f386850d2231ec3918cb70cfa500420cc1290aea507443d8874881305ec33e840f0b76102420c9343006521d652d8c7d1e5a21d43444a5ba7ce1a143488c7b280232dc43ac7230aea5b6a159c68f18961ad433e887500024f9c0bd86172e0e232c54589f5231e296c5ce83f1080a3b3c6578f17056606341a4963b252a0df42c393df18a50ace000867d27ce312c3478a8b119621d40bd86b50c2e296c5ce8caf1e2e5c1c4fa84051d9e0fc463a8cff056636ec1ca8e7498eb19f49f3868f10ea312c545817b0d6a185c52d8b9d195e5c1c4fa84051d9e0fc44658691190a328c1ca8c911916320c6438c751911328e63181ab18ce317c6328c7588d24f3a629cca318ea314c9024c4b90ea1a3c00093e70cfa2e746618cb11dde0e846254cc3a76a1a44a354cbd872e0e846c24cb1831232be720837d1985328e65e881d113a3d6a62ad451275e2e52629c8951126205c4108cbd15ae32cc658943d195d31369b0913e98973154342869118a521d6347871910ea312c35a91a71739312e00097ab0d222e3e6a1980e90eb000443a8ca285674a2c15948758d1e4f9c33e88750d6a62ac2d448758002312c43a8691189a2e3c1ce90e08bcf179c4ef4d77841e16dcb3698ae991b1d0c38b811125d52b965728ce7072e35da572c3a125a525865828db31b5e50f46d8468f800225846469287173a4f9c7208cb9294a0df45728a5512da160c3475287800232349435221968a0e6c5894e418b0a4b825f7c5851e521eba4b0c00117de39045f7896099a70624978446587e211925f7c00119ae00045ce94a5066632345728bef2442224c3ee8cd324f61a3a669d22111261f7444a87d70e464f9ca698cb9288a04a46698e4905066022646c001294a1a44345839b19420e541d78c8ca5e3508ca3351ef831233ba459c39b1bbe2c4c6e481ff0be622cc2e0897f1ba939768f78e5d1b3147be1c99542a3bb2274425857728c9395e76d839b1bb131e69a38e57072a364a4b0c6910d164f9c63c458b8b1625828e3c7dd24f545b606393be9e871954c1a983c9aab2d143d78eca955735546cc4a9d9556511c54e4d5592da3b2a661c5b72e0e083c9668cc3231e1984a54940d0392043c09d4cc3b14e50ec197c2cf065d31566aa8c548d1f330c3478f429e53057cada84ff2c8138c62c08e3095cb2b943478b8299733ca43478cb898ef1c8c63b4f5babd6481463b4bef97de3d6a722c3af172931261d78bfe8d132e1c3448ae4974f528c6248ba69c5b0ebc62d4bab875e2eaa666cd670ae23582624c397178110062688e2d1c89005e00b87f508012e765ce8ccd0d2253643488c490d222e42864c5710ace37025d4c3a3290a2ea2666c001173a50ca63ed3e7199a31f2720d3e71c821a3c63e4c419b9215bc5894c3b89a213944ef4b9d973a1ad433e98ab27ce16a40008eef18761a143488b9e987700047778c410d122e8a5cec00118761a2c5ce50ab897662fa7b2c3a3072a0ebc5fc4c3b800230ec347938e8cd716cc2c2817b0cfa1cac54985db11b21b5417e82990cea1c4421a954a8b53) (ReplayFast.packedGroup 6 0x173c0a241fd967e00048d081fd1e7522ce59f837f181a2fbc762489f829e00043918737112a214444f8187830e2b4a44fc001028e1c8c39b889510a2283c1f8953d047a183c2db886906fe4684203889f048e3624bbe8d8b2fd22fbc6c6489f8e461cdc44a8851141e0fc43078c5d192e494c3f5c4ed2a950e9e16e972305bd051e000837f029e051c45987230e6e225442883a7030e0f3e1cd912e874f00041bf814f028e22cc10b87230e6e225442883a7122e04e43918737113e1fac1cd8c4b22162d7c18683ce922f04e410b8c13227e386c30796732dea07e46c5812722150e9e000814f028e0e9c1bf82170736312c6218c7c9167085c48b9268874f085c3918737112a21441bf913f172e183cb398e1b03f245d42c08c53180d051e0a78147074e10e4c19922088730e6c56743a7874e051c0a780010e461cdc1cd8db9087222cc186899323ba395a4c9c737113e1fac44a8869224a463c0ff83ce916700043918737112a21a495290c30bc316548928daa88731c8c39b889d109610e4c1988b31cb90e9e0a380010e461cdc44e884b074d15063918737112a21a41cd912518d10e9ea3293f0828f053c00087230e6e22544288da1028e061e59f8b452dea2c020a3c001029e051c00087230e6e225442891a110d2061c0fe91250a8107f62f08eb6830f00040a78da10e461cdc44a885115563cecb7a8f2c828f1c8c39b889510a2368470d91a1055e068444e884b11261f7444d876106fe051c35094d3030e264c1d381fd066e0e54641835c93271c8c39b889510d2449476284550f5d0e9e75696f51b1107f60c387230e6e227442588930fba226c3b08895101a21442fb8c850dba28dc0fa81fd060a1afc7558993074d3aae19996f524f63b1270dcee11db65bd46c84c858dc6061e7658ee91c3636620a3c5bb23da1604642914b028e061c76296f51b1936863918737112a21448d0886911262b4c6508c5d224a15048c14ab987462ac2488c39b073e2e42233cab907462c020a7c4e3122200040a794730d3e0dfc10b9179122e47b47358da108ce0e6c6254da18d3e6354545858688cf0dfcb2e8467181d24460a786ad0e32469c4884c9d8e32589a5a0c133026227ca488cdb90002053c1bf97fb122224e45a08e6b07365a0434f91ed0b0e2a2cb2e84672df52d060a797fb127200041bf8e6b2fca16c42de8001029e0dfc34f8a7d23da00bc2c3847d151647a4b2e8eab0e4631ec2338d9516824a3476949398b761a7c51c8a7d081e62ac129934292235fec00087230e6e225440b814f06fe28fc488909d2fca0e6c2d885bd1272065e2de85b12ff61a7c64e81970242070c28e927f21f2120c6d0509d80020dfc0a78e6b8d3e47b42249826927336c46ce846919392446000814f2ff628fc3918737112a205c3eb8939047a5f942d889110242065e53e818d0692065c1c8957b09ce253264ec69f14fa47a401793da922339246c88b011b1624446c74939829e24e438c8cc69273053cbae800106fe28fc39186ad314209e4bf285b1311e24e463d869f23da609c228894298f72b4c62e928d193924e664c8eb91d56099c8d842c5850a0b1229fc61512d5053e0a789390a7e2f0e1cd96aa8a7f24e40a78c7b17865e145868db500021c8c39b889310421f7429f8dc3213a487c6ec453f8d6226e45868e6b09de051c29f85c1058254bc6e7943d1bb2469c38183c3133d31ee6b68c7a97870e6c0a74939829e00041bf89391786471c391839b250e0e7cb548595178a160cb3e9600a50f0dfc10b8c4b24d345e422a9174a38f00043918737112a214450783f121a60e6c10b8c4b18852f0e63d814f17860e6c49c921f00021c8c39b889510d244948e3909d231d471e58285951605463e6d985951b45427600087230e6e2274425946498bf31842ca8c5e978724e400087230e6e22544288a0f07e221c249cc14f1786463c391839b073e24e45e48147156924e61bf893900020e7cb54909d0b2a58045e24939842e312c49c518f8e360e6c63e85b32bca51ca63ec37f042e31f4897c39f156931f6625882518a7051c996912e9787053c00087230e6e224c3ee889517860e6c63e8f2d231e0424629518f980a471a84ed32d1f7d3cb639180010e6e225463e88690b0e1ebc582859512ee44945814c7da13a36ba3d7c37f0f5e3cb4a5795b52ede4f8a629cc7d04d63384a348c5a978735b44bb414f80021c8c39b889510a20dfc0a7913f2a7a314c8c7813924d22f0c5808d8b024e449c22a9122a31f00043918737112a21448d0913f2a7a1ac49f4821724d22f0c5808d9103f2310a629c0010e461cdc44a814f180e205c428953d18a6463c89ecbc316024b9c6c54c5380021c8c39b889510a2468435893e90e46053c60380010e6e2254428953d24d22f0c6298d91073249649388d730b8244f46c7526987465d3a0a7c0010e461cdc44a88512342053c93485e11d6e1c8c39b889510a235b48d052698e461cdc44a8851234221a4307953d141e08f41f884070a82487e2c191c7acfa589a2a0ca0f07e2183c3918871192e4dac6c88d890a82362a64bcc990b2a325a8d0d7892a7a258690f8915048a338a0a7c72312c2053c59f8d6d1e75053e35880010e6e2254434881710a254f489293e9231e36346c4814f1b15463e12383531932097464d49618002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c1828339067e16dcaac839b1a724d5a19fc5770aea0cee1cd8db28673051c2b783050ac616ec19c833b0b7624dc19f839b13550cfe207892f2a9604cc38889eb04a2087a19dc937067d0ce62dd81470ade0004182837b0342158c2f084d71432061e391800107360ce46e18337030d0ce639180010e7222544188f290736370c6cf89a51352183c0c394e324321bfc19d833907e201241f9954b29261d5c27e8dbf0f4611f4234920f299a45122f0c5770e461ce444a88510ac60cfc27c852707e20e6c5078dd8867f0e6cc054305860a233c0a3833f167234f42b88d3916790cfe1828b0106661c8c0a38001067e28fc0c38b3e867f16ec59e856b167624dc43897c7167d0c160a385770aea1c8c000833f060a362c69e8eb50e72226c43096df1d6e1c643b1962729b629dc75e4305867e051c2bb856f06f61c8c000871b0b76178439c889b10c21f34b13893711960c1453b8ec68f9b24dc76145e18e4600042f087231b225b7c76d433f828e15d464c81470aee15bc39180010b76327c62e8c9b066624dc19f45e1867e0ccc6c98d8d08d74b94a71433f830e286476241878e72225430794e311120fc43f54147828e0cfc0a3818708cf42dc5a1435d80b258da0c3c35d030e051c99c8c1086bb051c85b4187828e06ac1cd81472f42051c0c38ee703561ad438c8723147e3aec946959f1da9061e0a381ab028e061c7798ca500021c8c39b88930fba225440b87d710a20ccc3e6824731921bec72483f12f4a048475d98f909f233f41ae4187828e28f400087230e6e225440b81871dce327449c81ab1dbe3aecc1c983f1da9061e0a380010e461cdc0d58ca5112a1f5c199824706aa04a46b68eba828f051c0c38197962e0e6c57e4187830e051cb9a8c751ab9061e0cb8187028e3b5a0cbc187028e5b846ae4187830e119c0a3846a830f061c000837f08ce3274bfd89390e7a225440b814707360e4c6b08d5b1cd6065cbf2418788ce051c0c3846b88d60e6cc198d6e830f119c0a3800108d635b4aab873d112a21a4428860f030e57d45078d61047a0fc4bbe8ece88d70e6c62c4467828e357400085e108ce385435a873d112a28fc70681290a2e507411e910f08d517860a389db06fe00042338e1512723574706873d0252225428b941d047a39aa233cc731aba061e30782472be9051e0a38187029f0f3c2334147830e51cc2f0814f030e051c00086b50e461cdc44d876110c20dfc488830d14ee0e7c36f86bb111e1a6c4fa910f23da28a421b8d10911f0e6c5e845e1830e51cc0a78187028e00043918737113621842f087230e6e226c4308895102e2e5c53b8c0f02720dfc34d8763224e301c447913c8bc32e5c53b88cb181d0c162d98585126e3ca46aa414f829e5bcc0c3c1470002061c2f08305113e22ce1ce8a1a913f60cc35a87190e461cdc44d8761234e439c56e4305830e0c143d7caed07422c02182c1470e321ad48d38187119a232456985e1034200043918737113a212c44d8761167a1b8c36e8305061e1afc2fb925b03aa4ada2f0c187029e48820c3c147029e00043918737113621841bf81870f5e1784193889f14ee28a41cd869b2f51227e2f08b8e8f5f053c2f097aa83fb0c1c6a4418783fa061c0a3814f00021c8c39b889b10c20dfc2f0832730ca1ebc44f8a7719c63654184869b23ad227e0c381fd0bc231743d7c723074234744b6928d1f3a347cab28d208bc307f40a384398e3250c20fec1fd087200040a785e10e461cdc44e884b3066519463345e18e461cdc44e884b28ca377a21cc1fd030e051c0a78001087236e22a0c3091a3d10e63918737113621846cc8c5d14ee10e43b18d948873161c3d78d8c83fb0e6c0fe8187028e00046dc87230e6e226c4308895102e10e453b85410d6a1c643b1959f0bc11d8e34d8a8a8bc33ae476e98391da515061bf858723da1ebc34d8ec68873327c64c8c7b072a1d8c640981d193507f60a78187028e0e6c38c87231d7a36e4ae28ed0830f053c1bf818703fa10e42f0830d0a820c9c2c291d48bc3051c0a78a3f2f5510e60fe81470e3250c45c74187829e051c0c385bb00021c8c39b889b10c210e453b85e11b2a232cb628ce28bc3051c2dd837f03fa0e842a0893717de347a2a0ca3f028d10e638c95c1171d061e0c38d9883fb051c51f8db8830f0e8451f8d2a828f10e40c381470bc200043918737112a21440fe4147830e10e40a3814f000215042f0c39f2f1515063918737113621844598ee9194229dc7724187830e000421c81470e465aa42ca84d71805061e0008439029e15041e787230e6e225442881868a83051c00084390e461cdc44a8851141e15041cd83f121a60dfc1cf8bef179115063918737112a214450783f121a60dfc5f78c06887310e444f854130662a822a0c439029e430a21cc0010e461cdc44a88512a7a227c0a78439048a0e6c2a098330e6e22544348cf50bc236ea2a0c89f00021c8c39b889510a2283c1f8814706fe25dc2a08f1692ef00043918737112a21a489289768a830004391873706fe051c44f889510a2283c1f890d317de3bba21cc89f028e00041bf843913262aac2a0897695571c8c1cd8c5e93271c8c39b889510a2283c1f8839b21a62fbc631489f828e053c00087230e6e226c430889510a2227c7748ca114ee3b9445981fc922f) (ReplayFast.packedGroup 6 0x1a347b74389906221a41c498209b4f32ec795868d1e613686422887d00c1367ea9b8c3a865f01541974d918aee44c2235c6b108d50e261c4921a9abb43646aacda9113532fe39590e5305619c40f79498926b37f46fb8935197e38126a2cd451ce1352630a8d109a8b39cc73a8c8f1bf134e63b0884b117134b611b96dc9a5715d45974c1f9732307c53b8bde9a433c1c77e857316a1347e74b8e671d3e194c73a4d118d7a11a4a6b48bd88d222f267ece05323a380a661c72d0a02177c99183010dae330c261990e99830c246964c9b992a3aa43468ea09927326ca5d4c919a82352c2b28d4e98ef1c8463b48bd93ae22f453b4c8fa1b2515c53b4c2799263244c8e8c8e860b0c142bb8c26997f11a4b874c7d98fa3c1a650d74d1e55327e2e18e0a993b37f43278dfa993715dc2b58b2c984f15bc613435f8a6a0d7a393c7271c5e1c9472347278e4e1ca47a34c9988d2170c96a4c97874a2e92579cda715e615bc6a24c85990a15dc2b58ad8990b32fc2b78adc990745a489b816b212532069518ccf198a159465d4c7d8aca3c0263dc3091e2531d61dc819898e73cf42b78b7a98d3135c23e4c5f8b7a451a629c5012e712f0e5e18f1098975d0c96d4c438a0a3aca612cd411dfa0264612485987ee216261fcf2b0ae63d7261cc411218d30d62f28cc0982b10b42754c13a22a444a498c587126130462298526926b5f846ff41f783ee24d40ff8c34962f5f3c153819a926b2d1c0fb8c14854f036415389348ba3174406f44918c0217ec24885a083f707ec5654979962e25e483a4c0d981a6132333d5630cce168a607d1ed22f205b48a54c0d872e0e7472f432b85ea0caa603d62305b1300e4c2829714492e362d5975483ef07e40fb8ee2953319fc5c641fb96fe07ec5a348af915e29c454c856514fd2fbe278879697c3432c5c64bc387ee3cc25cbd0af22f205ac8a54b3d89de612259dc55b0886158259cc55106e91a26894868921692c5e866817102d6440a281d6ef0a0600ca57ad17b216605ac8a74ac1a6b62aee52b83d892f325e483e4a3d947a571a555c58d1e652a868d9816f22712a5654a864b0c9a478a54ad1af0c9246e2545d17d216a05ac8a84a3daa8e2a52514d18121d20ae48d14a1b876e27ea4edd091212a1a8c84549ab807200dc00149a98d664faa4d2c53d23c5264e6568469199521de2d58876910b2214371497781fe13aa4aad1e3237219348fa493992aa1b7248fc67f0c1a454a06ac72f01a9244639780d2919f52e452689f686730ce42bb85751d6923366fc8dff1c02194c6fb40c58b56031203bc5010e5a01da465c6fb0a352326358913a91731b742fb85f10dc6577c17381d5257100661298018913f49fc986846582421192447c093011e0b72415c4f916b5209630794e321c254f23f5c69b1e851566b958558830313c493f930d304211a42c78047020e07640c0812c8f9b52f4ba1964c8f5f0e5472647578d6a61ea235c93f1226646406f44679df615ac77c4197a19236bc2b58db2831f183c3138af50ebd061e30792a682a31d5c03c414f89f6498c4804147829e119c0a781470aea063c0a88ebb073e30820a8c18f02a2051c2bb814f030e065c86983f10b66303449b8c3f14e60e7c61c4197a67230ca0c3c14f1dbe30342d990d31dda24dc1f88186831f053c0a385752cce05440a38577029e06ac1cd81470ac616ec27c852707e2053c76f8c0d126e3bb40c3ca731dcd05460a3856f029e42dc764414f82a2053c0cb4151829e051c2ba8151030e38341cf8bde830f05440a385770ade053c0c3818f14320e7c5f2418f8ade0e7c5f041879c1e28647094151828e15dc2ba856f029e05440c3814f313d061e0a3814f0ade15dc0a885bb030e24dc0c74187828e16ec0a7856f0aee05440c38a190ade063e1cd8d62830f38dc71294c92fd25e5471c415193b6383c69c8e12829f053c2358151031e1eba0a8c46b030e053c0a387af02a21f341ce88b91a711f360c48393311105460c3814f02a2051a3d7c46b029e1eba235c1470aea061c0a7981a830f061c0a788b30f5d063e1cf839d1565061e0a781470ade15dc0c3846b031e16cc49b8147029e15bc235839b073a33a20c7c18f081e21c41cf839d176511ae0c381470aee15bc0a7846b0b6624dc3f5446b8f9a16ec4154187911e28640a38563111e15bc412846b03420dec26b8186911f053c6dc4825828e15dc2b7814f00025f743918739112a21443f590d307e2283c94047eb9b1a0e8468f433f9576159c55e4339967215c459e4305958215ac55e414f86720c140a74339860a051c2ba96a90672051c2b783050e4600042d9833f0e72226c4308825126e1ad446587eb0736318c6e28a771b91209639180010e722254428846b21a60fc45078bc288d70e6c412433f8672051c2b7830508d60cfa3f5c69f123d11ae2d98937180d0cfe19c81470ade0c140008723180e11ac89f4339828e15dcb5c8305828e158c1bd830506720cfc3f585b72ab2223c4f89356911f0e6c18247eb87361786582857116150cfe39180010e3616ec19f839b0bc250c458645e180021ce444a88691062158c30794e324320fc411e92e921a65274a4984072b6a2c1c27e8b0908fa2c0cc7a84690a6a451219fc7230e72225442885630736602c27c8527081e0fc45078b0c8673)) (q (ReplayFast.packedGroup 6 0x1d34c04827f050a276c1db8a7a92471c8c39b8895102e20c498492d31a0a248c1ca8d0c8f9b14fc1d08b19172623e40fa853f0002334c5cd85630f9a34ea5cdc7232612323c39b889b113a1d84425984b176e2c76395806091f328e4c5088f91366051a47cc8f90e3207d4356959f319a5d7429f8001163a0ccc1d08395176e3434b9f8d08963b1c640fa86ad319a14fc1d0930891f3653c0fa453f83ea14fc2dd87192b8214fc0fa8b1d11f216ec49b980a9647103c76148f983ea23e429f8b1d0356334c647840f1d865b146784b1d83ea39040a3453f835623e40fa872300022c7435a84390eae2e6c39b8895113622743b0884b1726443c5d08b231b7637546c28ded09e214fa5cdd10f174215c46dd8c8f1b6d2e4e1d781469647323c03085f11ba21cb42e18dc4963b06ac47c81f50e46000458c818928ce323c797872b01ee54e444d889d13ce1d84425830925be018258cc1471b3e07d258bcce5072e35d252dcceb072e35ea491d8211d8249fa47cc147314226cc0fa8147329e5d743568719319a118c47c84e71ba6602a47cc0012eba07d4ca798a104f2399c79782670d3e11248de40f781ee33b226ac4d31a850d7e26a89de83eb07d40a384e71cce134ca13900d1a850a9e3ef835e83eb07d4624814683eb07d415388f9074631646af81ab07462c6438c86b52eb235942348b572e6235aa47ccbe9177e2f745c98ba90e321ad4bac8be308d22d5cb988be6854f07d415388f9163a358247cc8f903ea0e8c6b381ab1d7600042b8873d11361d8435a991d221e35aa47cc1f500022fa45f285710e7a3aec44d86b50ec264748878be683eb2c8c1d182a703ea000439188f883eb2c8c1d1814703ea0e5472241f596461c8c1d181f50e320e844918bb90d6a5d64617928d158d248e59180010e461ce41d1889b10c2051c53b83951736051c591839507420e8c30b869b32262eaa0fac723164607d41d182a7000223e639c889b10c23084bbb8b57183d07d659180010e461ce41d1833311261f74aeb889d1096226c3b081470796248c47c8a5b0ae21b7437185f70be222e425a82e701da07d47ad4923964600043918739112a0e8c19988930fba575c44e884b11361d844308817028e0f2c1d08b9f07e2248c53b8ba30c2e000434d910f32260b0c58b8bb2924730cc4918b16974730c44de8b16973f0004391873907420e8c44e884b11361d8443081471d8600045cf8c33177215c410f870b00c12e7e53b839517370ebc5fd41798d7605e25abc6b5221d2c8e0a381ab1642323c5918bd1221e1ad41d78ba69647051c1cc83a51646443c35a83af19c12c8e1d78d8096432e441cc8e2c963b0e8c5ef4b19874a337a58bc5712b7e22e255ccaff07322ad251ac3a3072a2f62223cceb074a2f2a153c40f1d8628e41538001162e158ca498447128a2e6c2bb8a35043e182c58e8b21164a2c646888b22946b2c5c00082a7081e28e42238ec30ac6524c4a28b9b0aee2aca4a2cd6f1abe35ac0d58d491ac9111e55c840f162e158c51a8ec314720a9c0a38719173e2e8c35a821f0e221c2c29591bb06fa0e8c1828b57088e10b4758831d0ea60b744a2931503de2cea5d1d7692866323c5db4b9f881e3b0c51c81ab174215dc5878c8f16252ae658b840f1d8628e4153800125e61ce444d8a5b0ec215dc55c8bba962f103c7618a39028e000438c8b170d6a087c32287110e1646ec5cf8d2f06061cf444d87610dc631225d0cddf191e376a5cfc0011472103c761873d11361d845dd8b170d6a2e7c181873d11361d845dd86e317452e7e16c829517462e849228b9e97430e8c5d04bbb98de06acc8e8c6a962f0004153840f14723aeca4a8eb90e863b0c62a8ec517762c5a762c52709da494c5db86152ed12c5e1be8b53162e63ba761c69b30593aee5d4977b19bd3ae68878719081e190c388870b2376191451c82a7000252546978bbb86061c8c39b889b0ec231541d086e3177534be58b837d22112c5e22d8b1698ab06aca198c8f1e5d296e52d8c6697370e8c5f24b1786fa3ac252dc3a317350a9e153840f1472552c388821f28650a9e2d982a70ac6103c49789372a96524c388871509fe087c09a801f162e2e9c1d1839514b50a9e1be85b30002103c4978585126e552c51a94930e221c5427f869b043e04d4714801f009a1cdc153827911361d84697987f18a93ade6dd927f1ba92f3675b8bcc95673ae41d183a115653ae657483a515693ade1d283a319d93ace6f68dd51b9235bc30a84f7075e25ac6c24ead83d2037a138d50d04e241ca755cc070ea603241564ea188aa18aa735d0c11675399e34f98269cbf031cc0b4e5785ae08e4b6e4cc199824a6a726cccf15ce15cc65d4e47828608ca70dc09302f6023c70d4e398cb6545a71bce6908d23a3a712c093011e030c06790ce9c3700344869170988f1a346234e1595e656b265fc6cb0d3a32fa709c3c51319383e000873c9c1b4acc92682da9ab32dd42348b508ab315642ab4c85990a2b9c662856d199d2de65d28cad0132315a58fcb7b16f22df46478b1e9983356477b8d59198138163699354854f5f3c15392089bf33abc77a84691db137de91b93ec8acb3a6473b85651d05344e3db982299fb000467e8df7191e5b146894df7ad8a3452625c72d297a177c6254daf995a1a347884da999b6) (q (ReplayFast.packedGroup 6 0x32c40b184e9063a53ac02090e50bc6277c048942a808353ac1e882af03421a845a9846300ca45e481e919b236e47d48a589e32b3e0bb40e984a905920b4c8e490f901160104072933c89d3000412085b1075e0edc00e954d09d21cac87285e313be5b5497e80a10e7e167463644e9837600041ac83af26461a845a98e2917561ce444d8761184e0e545dd43f3a5ee1af458d401d86b206ec000824109d21aec1f983b9075e00749da86b927ca000467c8cd319de1c8c63d86bf16810fce274835903760004120916d0d724f94acf8b670a7e312c1f9453f86fa1bd2274c3590376000412086b927ca0ebc29f84e919dd14fe00082410a7e0ebc1dc801dae3203d4a4584f3003a50b229fc3590376000412093230d724f94acf870301a60fce1be831306bf161c81c4359876a2e8c1ac800104820fcc35d86cb03120d7c29f8e2919f24ed439c8b57113606ac7978861220d14fe0c486cb08c61b021f9c35903760004120818907e60d7c45b878d07420e54c258d15320614fa3c6d8110356183c67c8b1701ee4ed43c68ce119d233ac19b8c98916f06244b286c186fa0ada274c4e90d7f0e841ca984b1a0e194c68444e983562d0467c88b727690fce000824106b20ee40c4896507e61cac55484e88a7f252468543f3800209041ac818906be0fcc5ab93b487e706241f944e993be2374105859487e700049da93231c5206ac67c8f2f0e721e344498ce10fba1d221afc1bb000209041ac91ee86b759dc3a7435980020904a9b84e906bd09061da8240861f1d8436e8e9e84832c8412083af146a2ea4120824704930ebc3918bb684830ebc5d98ba7175206ac30783af0e461ce4a719219112a226c4498bff04920904406853f0ec21f7436e86e3146e0fcc36086bf061e09fc1ad8359066e4aec57f4b9f8ae20182590cb21075e2e7a5dbc739112a2144a9e967a9767356c1cc8bbe97570df4c774ba983762e867b28ba0974f2c7c5d1d54725252e861d79686973f0e8c1ca8b9482ff05fc6c24b57848e4bd45db4b4199da33943298ce6963f0ebc0fa4a7d8ace4c3a2e8d6f51d291736a9b85b70b9a17424d9c3a32d2924d61ca83a317f11f36639856b0aee2da22cac37d07b114fe5e283991ae9109e1fb980d0b29106620c868b1a6d106662886911aa109c639f8e46843f61d4ab841bb83762d5c58f41bb926a1f345a08b1f043e103cbfd81ba843f24d458f86b516821f340a087191366106453e8271043e3894385861b062614fc0ab96dd13e6029c16e4271882610140a087cd14fa26cc58f86b51c4a261c20c8b4104e21cbc1898f23084e0e041ba815712ae27cc11d8295248a4e0a20cc9b3126a2c7c35a87cd028229f420c821f0c360f14b6e82dd05b202841964419963e1f345a089b30002050438c84131c4a112cc89841913e529f61df814093672c7c5a087cd02821c64ac6893f14fa1c2c5cf89b306252e7e5a08b1f127e29f434f958d0f9a0504000871908331c2c29f838102ae106252fc15714bd2e6ea01874e968324d42db9515163f05043e6899f877e3e7247bc8f7133d09c613893d096330e4c6c44a7bb0160e8c1824a0180a63aaa4d9c1570a7f0e0429f49458b825d5249ac7cd02820efcb3a447f88fe2afa491d53711b123e63888b4131f11f361da81408a7f1c44732451d8b760074099807089eb50b49e0971889e7083c2db8a0083eb46445d34179868633ca0a8c89b0ec206240bc8cd281e303c41ec414183ea1c640a085bb09e505060a081f500022c6427a81510eae2e4c7038b57128a0e5449a8e0289eb051cc5089b302a113ceae081518282051c1d78cf882832e4c0a3815102821c8c279800125ee1ce444d87610d6a443cc8e8b1a89e7246cc508f8c82f305e41ca83a1176e647468a4179835664747974151828e05041d793b4828307d429f814102a205e451f85bb031224dc1fcc395192506ee2dd821f168257f20bcc14103ea054447c853f000228fc3918737113a212c44d87610742062466983951a1e33f46ae81790be105460fa81471c8205063e6853f11f22e6c3e686b5221e07d43e686b50e32469c0a085710aea23e458f41418f9a051c47c853f0376087c30b8141072a29ea0a0c0010e461cdc44a853f06661f340dd821f0c16222430b87190d6a248c0fa8141234e13c45cf81511e0a323c781415189ea13cc391833300021cdc44987dd2bae2274425889b0ec2225440b880d0fae14741fc851106aa08fc2fb86e30dba17c451b81d52bbe05425cfcf51191e3d3a28ec51d06a60df48c941bb8f9a14fc47c81bb17370e540a386b5221e29ee1d78d4493b7218c4ef41bb8f9a1ad4887853f07e2000449181f5028e1f3435a8719311e469c0a083cb0342112cc5582790e461cdc44a88172b7e1474986872306661cdc44987dd2bae2274425889b0ec20d4c8cf9185011a099c45c8f4e828307d40a387cd0d6a1c6429f892300021c8c39b88930fba225440b88f906660ebc3a28a7b07e2087c38887130c36185cc5d84630376070c4ed8141023d29ee1ca8e8d261a39d24edc6b50c3627cc05398ba92471f343ab81f48f9b14fc0008b930f9a248c1ca83a1309634242b88b9a92471f3447c8cd303e91f363e681f5028e2e4c4b288f90a7e0e8410785b70e46000449185630c56601cc58953913ce224c3ee930904be) (ReplayFast.packedGroup 6 0x269a5ecd1af096246d25e5cc03155d2f260bd809501262f1eb228aae978b5bb4b129528977f158c52a831294df104c2028a6f12ad2eee20788f90c792ee635a83a694bf1c6438886190e6a261c52f803294df055c5ab8a6f04ed190e35a861b04a2190a5abc73516ad2ede2e1985891730d1445c4bb38e6e226c3b0991c97634f1c47c465f84ee050c32f4bab988e2e92095cd4102562ef2525c40b14965dfa333c71506860d149b285290cce04d25d4c003222a0af488d4b9595aa0fdc56b45438a860dca5abc34531692d06ab8847c964316043338b1b82661044c7c4af3826630e24d3c7110e2a3d0220bc06d134e105c099852e958737d433f8dee950348746c383a3180129f64f28cf7072e361a4f2c3a113c9292e22f97ea8e4b13bc392955c9493305c6f04a379de20e6c6f74a01b14a3afa4f5cef7073637d24b0cde12d0a36f211bc237180d257e50781aa88cf3bfc23349358ade3632482c341119d23363118960905316ec399938b0862160409988290cee09cc33348b98a0a43c245bc093011e0b6a43ac3c71c251476053851c90c30244049808f2a520b7237ac09321e9199e61b89ea8c53028c0a34419a94a0e8420c418d831a0e42308c339073608ba288c449089647b2221ce791cf9109e9889066840b19ec22186728147000405141238bc6630a051c1a70a22048c79b8123034e020c288871b034e048c45680a3040a259431440a38a22048c9d98123034e144438d88ad0a7e16f49de873d11261f741db862306fa0f6419480a32c3e04c421393b5048e34041228ae919c209ac6744511834e048c30883af0cce0f54288466793164afc32c45118b7a1442308c1a70c22199c09146bfa156277a333c5bd2ab20814314c3b712b5184630885948c27178c36990e48c23069c0918611020216f4a2a90ab1a8518460d381230b7a1cfc08093f88bc31e34543451181561adca5381c9021e629c09d801f074d0a4e3668395045f17842ba85771b65048e0d3862305260074124823d2cbe1bd41d781230e3616ec9c684270ac6450c090813304b608bc116835930161be479f44278b761cf490b889503562144362862f02420fc4863807082470a4c00e823d0dea048c35f83af072a39843118d1f119a1c8c90c94e50c1e0fdc7394123803a08f439e9217112a214433386c50c5218bc308861302460a4c39e8895003a08f4333885129420e5444e884b11361d8440b86f5084e0ebc2888e71163a39ba37ac623049200740d386f527ca0b44875478d80625a32091cb4f008e048c0948a4b1492497a333c01d047a199a37ac1a7003a188c124820f0b6e0df4c5382cf25991b366c88d2b1cdd1b0610795370c5603141d790fe8a23188c1ca8d1e89eb2274425889b0ec222544068a37117113ce27a84f28527188c00e951f252509be22584550a4d092612b801c835f188ca5241a7828e000412481a70b721c6c9138b1e834f0ebc70881a70d820e8c391860f072a4dac5ca41a7852607d412486b71c221b0439185112d1e5a2c1cc8739112a226c40b883109b22ffc13786bb0d7a360487285c11502069c0d794e7293e35ec2ef90ba8a233844360872303ea183c1248bc1178e1b3419b872d0e72538c44a888909da14442788bcb0b5e177c9138e6b02723eda149c6f507461bd412485b51c22183c51a839517e21c8c199829314fa1e045f946f5849216d437a86c12d160e6439182930e72225440b8781157255a485d46f5849216d4708860f120a1e04366d81117822efc5e38bc9066e29f2223c44707462ec422346c1946a2eca124c001028e09241d182490b3a08f41cc81ab0c1e486439183af1ab51afe66687231815199e90b81aa849300040a386670b3a08f412483af1469199e0008bbf0e46167411e8c0a8b5328041d3459d803a59d41df859c8a370fdc28d459d803a051a29fcaf30742602a274cb0d07462b0a227c94d24b9100649a968681ef612c07b43f38b62199a0a7c5ad029d05e630f817886b31c6cbfe406d89fa01b2176c69b0b510b262db887484e3076486d424199a650ca11ac4e30801047e22993e0804f0bcc013406b80a601aa041d53709bd01063668082803b0ed40008241003a0ebc0208235063a53ac08f86d305d908d6020801d00020904aa6811f0da60df411a411f80820d641db940280830ebc00e800104820104164811f29d609c439590ab05db0ebc1dc89df0122023ca9496be84e306ec0008241003a0ebc020811f29d6113c1e883b906b21a84231903d13c609c41f982ec889f16ec9f282d300cb01940e442ed9c52000439c889511360bb43b08e2287e71cb4b2d4271ae320b4c8d3411f83760004120801d075e0104164954d13be0fcc43990e510c61704c0384c5023e0df41ec81f1089e098417b82710e421c8c63b98111a3638ac123895e889f5c5c33a871110524db422798f884e31ce444987dd112a20c41389809072a32746ff42718356602c92c8dcd1b8263d46d1411f8002090400e954d075e010416489df07e6439426283b70e56218c13897170e221c4c72b837d014e0f646f58a4d037a4cb408f427185ee09d413882d887e70ebc0dd800106b21a845a9837d31de47d41f9891a85db347c75283951d650b2610596d501421d0ca948065839a043ca164041875e0ee400e83590376000412085b12646)))) (q (q (ReplayFast.packedGroup 6 0x4340ae854f21d21604c22454fa2ba2f648d791b503aa03a40d28037021a0574298808900c6027c4ca91ad27621dcc971854f236107e603981f102ee46cc1528bd9236a07540b89119145604340748063013e02440f293f72dda14c45f290e9010e21e40d081f9264e53d42c491a330f20bac9d691b897cb024490181b901020ef4740875290f35bb429891af021a00dc43c91b1132a46b45358483284921e604396ed0a6207940868063013e26548d693b125c6153e3bf82e11459151e085913886bb06b41ae44db9146457225ad0070e890d762a39118833706942c4819b22b90afe3a68a94854b45ac2a7909884734e8484241f3a12e419a04fc0e101ea03ec8749099006e07cc03d87690eea1d9c3cf80fb213203fc8b580f521d204048d280c9013e44640d69607282a27148c082af23460a94115838329564df48ae409f847246cc3b487750ece1fdc0f9809f237203ec84c80f521d200dc07f916b0202469407080c7057e0d748d784db0902537422591ad152246d42a3809b26e2271415784b48a8f06840d2915d021e58422a1d67122b9136e43c95f7055e0ad425ad1812896468a1aec3e9013e46e426d91be857f1da43ba80fb213203d48748101234a46c415f91af087e10d449291ad0906503cae695f7055e0ad4311918106ba468a15fc23923661d9c3fb809f237229ac29984b4847303fc8b580f521d204048d282bf223210f411c42bf8ed21dd415f9414896b1d348da4239a35e07cc04f91b9018e08e43a68bd884731d9c3fb82390a621d348da894f004a44e211cc41f276229ac1ed91ad236212348df41f381f6426403180f521d200dc07f916b0202469406380c3200e05dc515817118c246cc88c8025021a14c42a48547235e2f648da81d503e61d9c3b587f717ca4ec420f91a3235a0f6c2a1823900b600ca0f9c0e100fa115484b409f81f6426407a90e9006e03fc8b580e103e646cc25a91b5013e01ec2a7ca2b02e2151ca219118813f153c8d784b3096a46d408091a505ce03ec84c806301ea43a404380ff22d603843b3809f100607448ae454f83e610f48d944b583e646cc2a791ad0202469407d909900c603d487480ff22d612d40ea95790ed65044504c455236d07ce08091a505ce03ec84c806301ea43a401b808701fe45ac07094f90ece07cc8da84b503aa200a0f9c0e1020203ec07a90e901fe45ac2a791ad213200dca7c81f30ed21dd48d280c9013e45740d289c50136468c1579448813f1da43ba87670a9e46b408091a505ce03ec84c806301ea43a401b808701fe45ac0708a091006074c89c8115013e120c8d8859f13c2067c0d089c5071e468a04fc09f013a0ad40d094f52345282625984af235e46c426d956c83e71dbc3e987690eea1dac8d282e72132018c75891812c0e57dc9b882bd2232120c0d081a5062246c48ae81f3021e55e4b3884b52369153e08091a505ce03ec84c806301ea43a401b808701fe45ac0709007086a46bc2598449236653e43b387690ede200c3ba87d303aa07440e991b522ba44e42a7918126e20af40f98eb10621153e08a80c327965bb439a836f0a9e2822652c547227131868b59099145605c43dd91188f8b3edc3a24245861209143e24bd3870224c232cc65917a6262a349c693194a24325cccb9918c2049456b4d0798e234161d18ba4946f16f438c9226919728dc68283af1d452076316881d119534161ca8dee934b47cc4d2914c99fb30743148f5899e7196c17f950699e3173c2da87070e06168c06981e706022632232c4f12bd6225440b883104ba119492b47bd8b3e56a23b9c3df09061ef43b9809c99db12ec9a94ac3958637a2609cd95161e07fc6ed4bb789ee2eda530c71f14c25c0a5d4cba91825339e04593c284fb09f401895e699cb04ac67b4ce1a33a476415e90fa99bf095c7ff8cd39eda334c7b197d119ed334e66a8f631aa53336be490e299671c6468b4ca5927e530a64ec23d003932661df814684335fec10c4c7d878e4e125c6c5cf09f652243808b8d28e2365a63dcf9d18ef094c1288032935726ac03d4c7386961c5a637cad1072a2b3a636cc7d1df90d2e116834a98d751b46384619a9021864ba94c5980d20234255877e98ab0b9413f95f0922b07340e4810f2d69233646689151b26090c6924c51823e27d2623c05d00ae0e9a61bcd6d186d30e61cd8247194930debe586290c46095c00e899e920b4eec48245e1aa3e1782619d0ad0b1a4202328c651194530c67a98e3504ce332a617c2570e321ab48d38c2e82db05b40b79086985f06241554c218ad65cda5f6c3a317d9307e0c8959f182f1c241c84c118d665b1a605ce09072a35c2601c39b1c3915562aa85770aea32ca600c0010e71155656b857115b9153e2a78555246d2fe6c8282d50bf12fce02a94632982567a5f8c0c9018e0f225f2c0e722b52f6e2a994ae929f1e3c3fb853d0962253cb054aed828648da247c48f17b50c1e5f2830715d92f8e06c8be297d341ec7c88be91be205cc83b4be99f2241ac8364307861a0c1c57c4be797ce0c341848d1c97cf34fc1838ebc97cb0c241838b4497c7031c196454185a20c9a0fec1fd0a823b2a17cc3a705b203cc17c493f81ba4d12192c0cf01860c9449f832c97bf55c4ba941fd861a07f25eec34524d9116e22d8c109117222c1ec49a78e1a) (q (ReplayFast.packedGroup 6 0x42640a591ad23620f7c00b843f235e12ac05690e9210a120c0b287670a6214cc3f691b508da12ec0f69612815b46c421f91af0956052c8d6809f010221b484c803d00c6023404780ad034206f40dc916b22ba03a4a7c800b03a21d9c8da8803097607b417080de815b014c011821d010346c40a591ad002e027c89c80ad08aa10fc22c91b3235e426429b803d10f2059453590e90ffa20043a9923b0ee2120458894f922ae45748b5858903ba0202056d1392362052c8d691b7015a46cc33a8053009a0164874909907d746044a186252b9902b60a591ad002e115c21e9099235e12ac3fa816514d6456487487fd124a250c91d83eb01591fd601187f4857f46bc00b80e9057e502a33ac6750a6223ae01183128ceb44e48d8814b235a005c33a8441235e29ac3fc87fd0eea48ec588915d11d606840d981b922d643a402180e52bfd23ae00b8441235e29ac3fe923b1622457401196988ceb44e48d8814b235a008c00b9099007a21e445087670f1e2c4433a48a1a132005c03f9085124a250c05690e890f3052c8d6803d002e068451390e9037a06e48b5915d11d653e20a5c0170892113421a91b3213246bc0a591390a6e426c8d8816514d643a43fe992b24760fae0dc83ea8297008c47f40138fee1e3c20f801302951fd629885868fdf008c09c4675ad324572292cb112271143e2998537236a510c89c4299a5a242620fcc1f932462e120fcc6811531009e04f92d08047009c0fc91b10a1e0a64a4991b3235a008c00b85250cea43a42418b4b0ad62d4233ac017004607e48d880270532524c28785252366027c803805309421d4ca4585271ada269c2759829097245fc89c452596922d8a287d1ad07be143400b85312fd21284874804309060ff43f787f50fee1dc45359085235e127622090988533009c8d681f923620f7c011850d002e115c22a9099236e1f048c091b1002e401c0008b511716120c23490e916ea3fac2f18bf283f3008cba981f92366115c84c80170a1a009c8d68023013e12dc22a91b7087a46bc1ee87c1230201642758619273507e601180270ac6524cbd9406da60646d2013d09b0046027c21a91af23620f8422591b70a4646cc292850d002e000401384eb097612f48da91b90a6652c4022c50f0af5009e80380270dca1d12013d1b70cea2a5400088ca8047008c01391af03f212e403685b9235a2d6c38884f9088210cc21f9099236e0a640bd849d008a45aa24ec09f0175009e01191b30a1a005c013916b081646b45ad949307ba13e43e891b5099607bc2f543eb96224572013c023004e07e624e93ea839714dc0b2d9392109009e8d98017235a2d6ca4984f924621decb1291b522ba44e429a915f1521008e240850d002e115c2919099235a00f4013843d235e008c3fa8771210a01ec87480eb252e4692013d1ad08ae4264013916a808b46cc240850d007a53e43b487e707fa0f7cb9d91b0804f03a401e8017087a01ec8d787690fce008a00bc16522d6011484c8027154246cc0ba911926fe04340ef809f0396134400b809103660ef40cc401783f246940b2916b008a42640138aa103be072c268809f1282468c17185ff236a17b48d9817522325894298801721d2038c031915d313209c48d883eb18d1072e0b2916b008a426401391b302ea446404f8aa103be086c1da937e804f05948b5809f0c0e49240b2916b013e115421e8449236e05ec01384d30176072a12cc2af03e70ad415e91a3185e46020e5c4d9235a46bc8db81a1002e43a40229099006e038c8dc875b0ff220043ba8771013a026c8338483055e24ec8d8861904b25d4a013c449235a10f48d783dd08aa46dc0d0816522d6181c00b90e9008a426480381cb03e6009c8d241cb802e43a40229099006e038c04f87670ed21fdc3ba94b1013a46e424084bd09d5011622b816522d6072c2ff91b5236611348d68459088246dc8d78a910ff21f9c9479361223201148c04773a51e45aa0e5c16522d6072c9479118894704e409a81130a4d072e8d9844d235a05948b5809f024205a489c81df245a5dbc97481cb0b7a128c8d88095145a12dc22c935911ba2b02251d1b3002e43a4241907f1a41072e090816522d646cc0b49139245a5dbc00b81cb076a4fda00bc017094605948b58773038212d200bc16522d61dcc0de9119002e42640b3913902ea46cc54283d502ca45ac3b981bd2232005c84c8175236610f48d78449235a0f7422a91b702ce44e45f28a8510f22f640da915d1142077c01c8089020e023c8d2892501d62464905941f05c2277454a401797ca05948b58773036a457404481bd2232041c0e0809f00961134c59845708b211048d692e9236646dc8d7851302d201a41ee9139002e5bdc8d28a3d09d60a9425e86db23712f960b2916b0ee606f488c8607236605d4630477382ca45ac04f92b321322f9410a860723662a840ba877322313186959909897cb05940f0916a97c3161409c4a2b876a0582450c16522d6027c0ef821b03b246d443cc3b511411dce0298f0c854b3c8c5f041f982ca45ac803802682cb027c0fc9099054a44e40b292d12231005e92694f72302468c02486250446005a152c1f921320a9488c81730a9f115c8d942a583f2426404f886c83f305dc8d9843d00e607c451581eb03f201cc0f8817723660a940b891191456) (ReplayFast.packedGroup 6 0x27402191af087e46dc0bd8609022712e40ef936926fe17fc30283b121a1009e02191af016246b404e91b3000a008c2f68017013e044c087915d004e426401e843f11421d9c3b6878f0f5a46a48da84d70bfe1d4c8b58ddd21d1044e002811322ba04dc09e9099009a04d209ed16b016246b404e91b3000a008c2f6801700da1db43d68ddd26ea43a209bc023026e17fc8da41378226457404e91b3004617b400b809f0a6a46a43cc923b105a1db42bc850d0532001400b9085158a43a2089c0b1013a0014089877b292604e2089c113236a02748d98535008646bc05891ad000a008c2f6801722d6110484c806d0eda1fc42bc850d0271044e058809d000a008c9fd949d027101b601e94f8808702c404e91b3000a008c2f68017008614342d98527022601b489c853731ba209c3fb878f129e29ac58891b50a8646c2036c023008616cc058809d0a4e044c869850d235a0f748d980172c4a45ac3e8806c8087010c26b8022808702748d980b1235a001400b809f0ea643a402191b1090604dc89c96392132289c84281650ece14c429987ed2c4a46d4846916b03da066a09bc0432362027c002875321d202748d980170a6e059414c4043813e00143a990e9083a02748d980230bda005c02191390a6e04dc5ec85ff22d604f4c8d915c827b435c6ee4043813a46cc05891ad000a008c00b9639213242143b387f7152246d42ff81ed13c245ac1ae8042826f001404e91b3016246b401185ed002e14dc9d887fd24761fc4588857d22ba16740879646816302748d98005002e10d48d7992b21d202c48d8844d213204dc0b240b1813a113484c8005325643a421a91af00b646cc00b90850ece1db43c787ad0fe202c4286813d021a043c89c915d0a6e2c42058c09d2366001401185ed002e63742bc91390a6214cc0869625236a59c48ae8ddd22d502760118be1000b02748d6800521d206f48b581b922ba074401181a10bda005c0589099007a03a454b82028163110401191af09ae02748d683dd08ae46cc034800521d206f48b581b922ba074404480530342008c04f90070162061499b82cf29ee17e48c091a3236a01241118a910ff21d544368546830b0abc2f68017200e469407682030f564b8c3d98a91236a2fe42fc9181059a012422c91a3236e63bc1119394813b001487481bd22d606e48ae81d10342008c21a809d0297113484c409d8bda005c07482030f561eb43b5809d2b5e460204ed2dd093e401c7f082cb17f246948d18bd9214900160c2915d029645ac04e9099000a46b40ee81f3889246ca0eec0910342005c04f90850ed21db43ba87ad140e46d425d89c111c606fe8d189c5234906160a58097004616dcb99414b813a426400291ad0342008c0d9915d029644e4b1285313132038c03185ed002e17fc91191b523620594138858d235e0b8446f84b90419052e00b81d70bfe181c8da91b323521e443d098e10b12163491191b0813b0014040c44d2359001600280e301ca1dcc84c4005804600148d9809d2272115c0d085ed002e4264303916b0102229204ec0052366008c0d085ed002e027c0869325236a21b484c860722d6075411c40818f56002e3b59084800b068404f80052272002c0408043a2ba158c02180230bda005c0568a27210a12048d8876d096e1eb46ee916b0bfe4dfcb128735235662642af85568017001489c81a1013e06cc8b5809d0902120c8d8886d2132002c8da859f2f6502760218017013e02b4040c86d2131001600285370a6a46bc8da80230086068400b84410bfe42648b5888d073a2a9a002c0230ac6295402181a1002e02043fe8779000a02748d78481090646c42af8589029645740eb818482970684ab681b3236a45ac005849c8103068401185ed002e48ec3d68b11114a45740d9916a800b0f7402185ed002e401c5488423083e29ac8da8647017a12cc8d885ff237245ac45293ab0f561ea415787930eea0014588809d234a457424082b50b32468a011d0070102123c01140ada10a038c9e640238fde068404084b7002e027c27581dd21d2008c22c86f12132469412c888c8047020425b809f09d6077487487ef029646b40118017200e07cc8b581b3037e02b494784b7013e13ac8d990070dde457400b909908ba2494842855f19021d9c298949b0aa61e3c29240ad8dde115c30c8925015907ce8db8081096e027c27581dd21d21fbc0d0814b235a005c1f591af07ba12848d98457213242144468767055e1fdca5891b90dd607cc8d244a1829646b404087ef096e027c0ee83eb0ac6117443688eb23561cb42ae446d8b12601a1f5c1f1034210f4220855f236642642d8800b236a55b40e4421d832e25820eec081096e087209bc5310a1d02b65ca8ade8103052c8d68023013e46c4040810d10da426405691b308aa46dc0ee813700a601641f590e883bb052c8d6809f010221b484c803d2362005c0d081dd21d2421407184832799077604080ad2366043499291b5236210f48d784ab08aa46dc04f886d2132052c8d68017094206f40dc916b22ba1694074858d28162b6c54a8687124a1bac5b940ad815a027c040886d0296158c22e84b903ba43a410ec0532982128425a41dd815a46dc04f8023010221b40a59099235a46c41ef8017144e038c24181a12b9e18948c08059043902b604f808110da))) (q (ReplayFast.packedGroup 6 0x10f409e4009800a446402191ad008e008c00b809f200e002487484b70926181c21e84eb235e115c22a8069213246dc00782e100f246e4b518a950eb612cc4de940b016a011203cc493096e1b941f389d2808b426400b92e310021dfc3b880eb00fe4694197893a801f008c25b843d235e010c8d68095000a446400b809f084a27649b491b517b2457489c853d020e01e4b0540098046115c0078097008646b401180172132038c0228545236a06fc91d8008808b42642988043235a008c0029119002e46bc4d587670fee1e3c9d880bd17b26234652400f800a008c0219119001e45740d48457213246b40238095002e02b424081bc801f010c8d68023000a446400b80452272041400791b5013a46bc5ec8080813b10f40114081ac1614f403cc79910024ec2022c1152cdd010e2248023808a010c011843b2359008e04081a100860fa425f80b922ba01e48da81d9000a4464083802321d246cc00b93930f0e1e7c0c18589092611da040c02321d20114025809f0101010e01190e9008a012c04f80430103124c057404380f246d48d991af008a001488c80b922ba041c00b81a100860202022c079236a02e48ae802321d246cc22f809f200e426411c80eb01d246948b584b70926267419791af008a06840e0809d0dde64ba022c533000a446400b992b0b3a46b42898045152101e603c802321d2126c24c84b480f301e401097da80f357848d6859b0982001488c80b922ba041c01190e92366005c04f9007015e06849c987870f3e01e48b581c108f632c41f685890306075c89c837326ed01e60029119236602e48ae8107002e4e4c3c5807903da044a072c115033e0ef49e540b9804643a404f84b7092602e40d089d28173027c01190e9092612dc4e9802321d200fc8da8493096e46cc0da916b08f217bc0029119002e0f6c1f183e9235a46bc2898533017100fe2cf8444804746cc0029119002e025c01f802322d603940d6832b236a12dc076915d0b3e488c8d68513026e44e4082812f274617b424083630e5a437209bc59f096e066c23d40ed804645ac19591b5000a44640d691b3022607b403c878b01d901e63d58078804746cc04a80052232005c011909901c642140d8915d03521e240d18137235906c60119099002e46cc0d891af210a1db43f887690fce1d9c3fb845f059e46d400291190b3e488c91891ad0a62144c1ee93b12ca215ec95584b30d0229820d8c45f00460b3c8da909903622eb48ae41b187d2001488c81a903b9008e22091af2366001488c8017089a11648d691b70a2606c489c8023236a14cc54887f90ffa4aa43f896050af645749f393f6804717fc91692e9004506c68d783dd000a44642898069007e021c00b809f020a14dc1ae91b503c606c49d89651017a2a54c469399125a1e443cc91a30fce20b411192ab25ea15ea0d8c7f9255206c49c9435da0aa48f4548432b88be0b3c00291192366005c07281d5035a17bc101844d0f5646b49718a9101610b3e84c80e3047308e48d84259800a44640ef81e509b645aa11cc0052232426401c801704b201ec3b387f7213646cc11c91ac84b3401c247423995225d0c8d742098d2232e2100c14b02f6001488c803f002e027c07180ad210a223424087670eda0abc3fb87ad0472469412c84bd01821bac1959503039e0f2c104820122d509668dc909b2362096414cc435235d09661f094b084730abc02e82b52636468a0eec095000a446401f8017210a02b4240855f0f7a16240d1915c837f001488c80170a62152479391388347001488c81a9020e1d9c3b4879f0eea068c0c141bd800a44648ae81a92132041c00b90850ece1da43cf87750346060c0dcc5892f65068e00291190352027c0ec91b50982253449381be8337587c993413d827a115c84c413d827a46bc0cd87670fee027c22491ad08aa46dc3ad91b90602079c516419b81d2001488c8039030b005c03d413d800a446400b8457213200e40748a97235e115c84c80e9000a446401c915d03a2068c2b1845f002e080c224807b114646b43b3876b2fd61fdc3c7807916224ec489c81ed17b103b600291190346041c00b91b3027a4e4c040909880f3027c516807905e6469203cc0052232041c0e887a30306162404f8a2d060246e400b80ed040606148d98079087a46ba03cc1d1011201a42598078830b17b491191ad000a446408384b7002e044c9c985ef0f0e46d43fb85eb248214c48d784b3276104f6002911901d21e248d692230b12228a089c1d1000a44640839139022642640748caf0f121e8c8d68183026f16249114113800a44e488c8107002e11348d693930f0e1e3cc6780b1888246ba04ec0052232041c25880170a6620e42c49223235a010e548966b2725009e4928ae6804700045b04005808646bc05891ad000a008c220843f213200f445040238ed21f9c02191af016246b40028023013e110426b84e3087e42643a991b7007a43a401383db07d210ac8d884831e160ffa013c043235e10fc8db817b0046135c22080272272043405891ad000a401c04e87150e1e1c4c5439181128619042ce862519a9027602191af013e001401184d70ea643a421f91b702f61db43d684b9004e44e404e85ed002e044c8b58ddd22ba4ffc09b855317b64f5c399936e826f009c89c8023021a0794c838005013e) (q (ReplayFast.packedGroup 6 0x1af40948ce124ca2ea2034c3272fe6277a007c011107e06ec38c8e672b1a5d7451c843b08261144388870b214648ac00789f3316e043408a91bb06fa4acc91481c501f23d64c7784e31c9a448a007c0110d5a00a400740478bce4cd2022d89508c5010e27981f480731c7c000873902a207d200bc1471195004e98989548023013c264400f8c8a18fc20985c7018627ca005c2531b71002606482f514d100160058045002646cc00291190022426401c800b001e45ac00491b1002e401c1ef8513097210fc8db87c12302010c3b4908500fe2284874892500aa0f9c197937b2981010e0029119002646cc28980170022426400491b107be002c01c843f236e1f048c0800f22d6027c3f392a907fa120424190e9287206840da80432725004e21e800a80231104005c00f22d600248d880052232005c8d784ab0016004400981a1008e11348d6845723664ba428993b108b21fe48db92a916c24e4c9f39042808f426400291190072004c0d08011001246c48d783e100d2003c8b5808d002e401c0b28a6b0f9e43a440092a9036a1dc48ae807f30d6041c0758755025a469411f83e72302015499b40138016003c8b580130c0e17fc30291b5008e003c8b581df001246c40029119002e05849fb947727ea45742c6847e808f003c8b5809f0016077c1da82128027003c8b5800b03be027c10a40118a62003c8b5800b03be00440b08607001e45ac04f9242802314c4007916b0016077c515800f22d6002c0ef809f235e46cc29991b50436003c2ff916a801746bc89c800b002214dc2a74011802244e400491b1235e004c5354023871e5b72009c0052232041400491b107c212ac00b809f200e1fe43fe8805247611bcb058b11236a457404888ef11561b241c7874b1a59002e89c91af001246c40029119002e426401c800b004629aa005c0472132004489c91af0a6214f429b91b5236646bc007916b001246c400b92310026162424f908d21d2002c4034047800a446484c8039002244e40828009236246bc1f084ab001e45ac00b91ad0102011c8da85310a6e46cc9188589211a201c971876b0fe6636c03f83ff0d062822009c00f22d617f40f191af001246c404f84bb246213ac22a8589236e42340bd8807139a4b8c54a98da8023001488c9139020a00248d891af0956003c8b58017013e401c2408011235a120c8748013213202048da84bb0bfe13ac02385310a6e48bc8d98bf308aa460473391b712861894025c00119a9011e02393b100471ff4400923b0ee226ecc464013800a44640828009236212ac007916b002e012ca038deb08ae06848ae91b303ae14dc9c980130f0d004689c91af002243a40a580092362005c22481cb2365004689c8009236246bc255800f22d6001488c8017200e64ac0da915d03ae00448d2844d213200e407581f30a6e01ec0098766802364ac02b933707cd003e00781d5001246c40029119002e00448d6804700da008c22b843d213246bc074807b0ed63162011d1b3001246c40468011235a003c25681d500da008c84c80052232144c1ef801708821f448d7406d801e026c03690990882115c8d78533236501b604d80b705c2001488c8011235a011c00491b1001e12b400b806d00f61d9c05691af281614cc4a791b32272115403c809d236e46940bd80c1152902b60029119013e10f425c843f236646dc82a817b2272037c04ec009236207949998258813702dc04d9099000a446400891ad008e00248d8800f095a005c03d87670eda1fdc3f893b1235e10f48d985ef2989026e00491b1002246b41ef800f000a446400b844108ae46bc95691b280f3027c17182e7234646e404993ac80db48ec3b680b7000a446400891ad008e0612008c01100da4574048807903ca052c00491b1001e12b40ea80052232005c04f8063007203a403d87670eda1fdc3f6814d0f5a0b8410180df097a12e48dc91af07c229acc6d85c30d8611c203cc00f000a446400b9139089a426401c80e900f61d9c4a7829880db003c00491b1000a44642c688a3029500460029119034206b4c9590e8801f00248d88011095646bc0078045886a46b2007d1b5001e00248d88011095e46e48d980052232011484c803929f21da43f384a9013e144c1ef83fd0906118487488a3011e45740f4830101bd011600491b1002212ac058402380c603a494c806c8023003c8d991b5001246c40029119013e07bc25d8941234600448d680470a260f7c011909900c603a403687670ed21dac3f687e707fa120c874808f11de46e4673889903a2074c2c4915d01ca44e2011c0052232003c8d98011235a144c8da80092362005c04f8023237248d447790e90122120c9d18043820e4572011c005223200448d68047236a07bc04f84bb1282468c0f8800923620bac01188e30122023c8ae81c519b243a445484830f69008e22c91a523460bac00491b10d4646b48db86db01621d6c32486c68023052c0748005223200e48da81ef013e12ec4a091a3001e46cca7c87690eea004487481ad013627141578a29234a08041799329236d00463b492a90ece1f1c0029119007207bc04f84bb1282468c00491b1002e023c96e992b11de33b415781a1237222ac170829b053a0044925400fa36a112400491b1087a46bc25591ad08ae115484c82bf236d0026004916b0046) (ReplayFast.packedGroup 6 0x15dc0d7873d113a212c2f985c110e238c41f88a731bd905466cc812f1bbe15acaf5889d10962c4c0ff92710be637542e084fb28e23972097c12f143231020a6c1ab0002538a09bc39f17a904be0978dd50b0a2e32097c12f2de6045c0978bd51432372427b81371066225c70741379b5606ac90783af02fd04be2d9812f026e052e6f3813d876a028a09bc5b3025e083c9f28a191b9213dc08b8dab2a2a06ac000873d112a20c4907817d140a03d40e4412f825e379ca8a97aa825f39741df8628822f045c38d994719ea22b465e412d8002193a08bc5b90e36489ca1941158e7a48149f38d6e820f041c589411382b6045c6214107820e02f41da8107917e2c543148b0d13da2c3c57e8acf06fa04161338b53000903e6133800481db0ed405e40e584ce0df400240bd877e29e205cc3af016902de574839715fd02d64598b0081630c3456740ad89e2227a04fcf751585027607594b300761f2a04dcdb330be026c5c98f2481370ed419d8eb4812f1af4186885a80f34fdcc4998290b45019e19382572f5601b403383a100f20e048c6407986160c2462e406780f25f4c03397ab00da2e3c12b83270702466c8c6830d060e348c2bb8455233101e6be9806d171e095c1938079012e0e048c6919917ce15d4183409780f2095cbe997ab250201b45c78327070246348cc830d060e338c2b786f921fa07f203cc06d2f56019cbe982570b0a158c39e8895171e0c9cc0d85830702463418681fd060e34c4671406daf562334036830d171d01b6bd597d300ce2e3c4f38723133e3402034c5b50b6e1672033c4192fa5011e5d58c3c806b083400ac30101a5004e10589de801f44d4847816b22cd000e0238655008a003c38c835716ae0014033801500264f9c65388cb0c9a025c0368c7100d243b483490f7253e01e496080330ece00d402c807f2032000c0948cba812f011c5ab804500ce004c6538c7724a101a60238b57008a019c00786550026329c63b93e718ae0014465864d0c960d5c3118069214e427c858842d253e0ad43df90a110824e74a6140698026011c002865527ce232c326864b16ae01140338ca718ee0d5c311869700d21b648e591c5085a530c8e08081876a330203cc735045a2ce491b4013802a011c0028357001e42bc036801321f201a48e44015801e011c022806716ae1cd438c805513e6505c9488255130e48dc1ba854b0aa24b7422e401380da003c85780470caa0114033800506ae188c115931d14de43e48ed803720ce195cae687670ed2475c8f492c10fce0b941368269002a0ffc24086192e86593c009406d80f20564023800f124a019c03682f3272101b603c8047001e2494033806d31565fcc179810127a501b6033804716ae1954022806d04a6297ca0b406d808e003c036892480f3011c007892500ce2d5c39a894b06ea505c448806d876a0c9a033c047000a0d5c00785310122024c042808f012a05ec87c90af239247a48b280e305d201a4492806700da452c8fa81d702164352034d38920cd019e00780470caa01a4002809302f6472417490af011e43e4071809122ca02548f480670a6224940368013179259142a4855311da47b48f8857704e101b60238655280901a604a817b0126254c5518925280a5912023c0450a6208a4023864708621fac1ab8069012202540bd91e923c24594c6d87fd247655cc1b8914a80d31c640238617008a08a43f5800f2fee5c1c67f8957282e09345da84bd077e49dc7ce40479102011603480472b1a186c73384050d5a5d7441f81bb001e3f6423c8f211286243402283c700da23741c0406d8126023c0bd8aaf14b2547454493bb05ba11a45e591cc808b01a400780470d5a5d74ac6861b1e42250c389837709ce01146e94069808e56347338413147220fc0dd800f12ba27cc21a844909ce431411a98b72e12374c086837f196e2b9c72693c4808f20fc0dd8719008e01a466d8cdd195a315c03688cb0c2a1af403c86410c8a1c44389870b0e8624dc65d8081199613c441b817d2a12565a040c83f00d201e4320861b0e26011c0408a6d276902060dd8d0680f320fc0dd806900da232c0238c5700f2325c28081bb0b6257a40c8959680f332b41f88cdb19ba264c4eb886f10261212036c83f037601a40238c5700da443c3a183a5174a1e04638818913c901a60348655221e198438c8617107e06ec036873119fe0bfc761840500f21c542818273008e1d0c591800f0da6020408080c72916277467d837d039a3d6488b911d051641c2040c0df13be0f0c606407993ee55da034c047001e01a441f81bb008e003c4868b5306ca0ed466090a123ae0a3c8c64069864e0bcc1da83d104f6250a023c83f037601b400798ab2b2a644c35a83f10826255c305861711964f44034809700f20b6460380f3196202044a1809b0d76011c1c0409b92860f44349408199b6337465689930d7a52343524079812e0a54163890d19b63374656981310de204c24540698d6a62acc89861727a206ec1d3806918e20ebcbf3406992860ebc1df8376801f004441f81bb001e01a4036c093011e003435a82dc801b05ec04780932a1e00344c240698bea0044034844d0c823b0c30d987c80d34acc0078011107e06ec32a88cb01f648a42e386410c8a56543a18937009a01a4c778ae719b6337465d8c5718e2))))) (q (q (q (ReplayFast.packedGroup 6 0xebc0c0819b0b4211e40178199018e277a0cdc50918e906062e785ab2b7a16941ad8507242a46fa0a2ca2f1be9041e1d7910081cb333403ac18914f900662b18585003205140838b5100ea03942c080b503022dfc2dd8b6d171617c44228395166e20c447a98f516ea0e6c0c885e50bc62d1c97e83ab01bd041e2c280e50032041a0c0c3a115f5041e2dd871b244e041a03ac0e50b0a00645bf858116da158c03a845f1fd62dd40ca8a4b020f062457d8397166d01d605a80e50b0a00645bf858116da158cbf58395020e2dd459b8af300e9051600c858516fe03942e0858116da170c5ba80b512fe0e5459b40e5833600660728181035e0064592814515920e7c1d48b44828b06bc0c080e500322c941a0858116d605140d88b83081e23c438d88f90396147c39787168397431c0968b72803303940c085630b022dac39081b11706000439b88950fae103c47880b506660e8c56485bb11f206fc11e83a106aa2be40908643003106fea3a81ba836306bc0d883a901ca060491041b181ca06040519220835f06040729318830300040d88581035e060455e41af836206bc0a284e90d5a193c05a83a32bb22afa0d8c1af0b0a4abcb6b8d6d19dd06be26c81450ac616142c081af036206f69578a788363158c2c08145035e1cf444a88510b0a4abc05a8c9d2a7a4c020d7c73d113a212c44a883110a2167411e953d16d22b1c1d28af712e65f0c5b841458b0a03945be814516ee2384356869f177664420c0c3a3016905162c299170c5103962c285810ac603945b295eb11361d840008b7b323a64ea072c5810ac6039405a88d711b6000439e9659113622741e683a31a71039639080e50ac600046aa8736820f02d41d081cb15d503b61cd80b481cb158c07280ed0b0a02d438d83a1020e1af45a6924f28f9041e38d8b4f249e2bda076c0010e421cdc05a839b072a03b45a183af166503b644d87610dba1af41d188e909e903962b1872100021cdc44e884b11361d8458e40bd898a0d8205cd0ab09d502de380862b0bb6522cb8c40b58162041c24081ae816302c458681bf162902c60588b130d3e02c458988bf13da2c3c35680b9016a62ac79080bd016d02e645f80b1162627b40d88b0e816302c458a40b7959e039457e40b180022c0c05b80b9160a06ac05880ed160e4d5c27795eb112a226c40b88310ec214541f889f50d6a2ba41d28397122e060458440ed828a1c8c0768afc828b175439c889b0ec20512058c1ab161e20ec0588b0103630ed40de40b7816e08bc5818b0b117606c40d080010e7a596405884f483a313d439e40b7816e04dc0d841af962a06fc0d78b0c8397062455941bf8c5204f405e41bd95fa191c58a80a3161a06ecb2e80e5159d06c655c83cf075e2c0205cc0b703761c642d9939721a502de05c81a1000202dc5838721160622ec585980b0e6e13d444d80b12e3d02e6583872103762ad4207800101722c2cc05864f0e6e2c2444e85ad2f82431c1cc884b026a2bfc4a285f08173103c2d9892f0b0a016425140b78b6e545405c80b6835f2c0c0d79707161e1c7c0d88bb3035506c60d884d7301506c62b188bf276608bc2da89f0835f1a143458b0f2e0e2c320d6c02b0036652a0d4c3ad077a051a0d1c3bf076a59d20cdcacb07462c520cacd5917150616c48863e83070f441c0417f9c6e3a9a0b2ca95231505466698ff2814b0294357815102fe064460b98cc82a305442d786af02ca0b0405287450e125f3c0f782a324ce05fe1d7947282cb167c16041518d5e16bc0a8874482b73dcc7bb8a631f090546383838f285102960a886af0b5e1d143838d292fca23540ca80a5053e3c52052c05f11aa1abc16d80a5099e0ef41d68159828e5c120a8c1510d5e16bc2cf84730e8a1c240f7839109c225020a8c2c10b5e1abc664414d8626448a0a5c4310e621a3c2c09592826f16ec49b412fa86e10543ce88f8822f3d64a2e41158e9e13cc38685cc821306ac09b8d85022e36ec0978dd509e2042438c8cbd17fe33d4beb86b51b5650bc8d38ddf1c4e045444a88310712163c8fc86bb0b824cd46e44137875e3262097c1090e3204dc6ef85ab029604bc65e97590d6a33d20a5c7192b8250ca097c1371bbe16ac09781090376064492a87b70b9e0fca09bc1090e3217b412086b5026e3614acf83af2de504de08485ed04821ad438c83832b3e2ffa097c5af02121acca414109822e36ec4e389c91bce04bc6e4856709de1c84af588951126214440b88692e9636ac31493e7026e16240a581ab029a183ca9e882507f60fd43af8cf5021208946c2829724d60cf4c3886aa8297052cb794137829636646f3812f1b92045c6dd85672bd6225440b974b1b5637541ce8cf508ca04da097cde702a237b4b818895022e36ec6f3812f1bbe52940a88ded0c1a21443378dab139616d43c04151a94a04bc6ef8de7022e36ec2188583027a019c58985750a721cf46d588950c52205c41885cb1626375475b80ad098d04be0a58001022e36ec2b88de70e7a225443488510ca636ac0d5860f2a7a283c11e83f12de6101cbd54117822e3124b794117825e045c6f385bb2a2a090208bc117025e377c0a881591b92028c9f3801d047a25240d5415982a2028c9f3812f1bbe2c4c2bb873d112a214443883f112bd05460978ddf1b3205446e48b1303fe) (q (ReplayFast.packedGroup 6 0xa666c68395077e39420c7d4790b66183c2b1873924322254449823d10a2063c2ce834d0d8224d405a427b852e09ec36c862304e2135c35c93e8852f602c31483bf07f109ee138827b1e7e0a5c6b6827b0a7d0a5e53d827b8c1e09c42b180010b6609ec5f58739243222544498851031e0d340ec427b84e216cc314871b078e1cbc1e287450d620efc4b288f684e309c45c4862926ae0e541cd8b9d075234f2138c27b26ae0c4c1d183a104e20cfa13dc5750ade4d5c18983a307423064138c43915e109b6301951483f307e45c38b810d16232a134c1cd256625e2133c39b006909762b6884284b31d0cbda424d83560004a9e42358d5a1c64c66422f966e08bc11a8b3084833f6463e422f966e02d41178897074226cc5758a3f04821b347074239a7ce1ce2117c0b5166e00041178241005d08be2f68b37045e21fc42382390e5a02d446383a114f226cc5758a3f06fa1b3415b8061166908fe18686e2847302d411c8b31047e09061d089b308722baa11fcb37192600bc11c8b31165a1c8405a893d112a205c11f8b2b09de0e8c28a83f100022adc44a8817293e13bc44980b511860e841cd834f15d65f5c3af86b51652182c27a863d0d3e2cd211fc239166202d41d089b3147e2baa11ccb37046b08bc0518a78845f0ed453c40978d0e025a116d1410375049e5cc812702522e42112c24f1d62074605a839515a20e6c56981d115be2b9c101c3a90c51074605a81d107460e845588439159907460e880b507420e8c5668a3f156107465738add0aaa089456a820303022b9c45880b507460e6c00081d084072b9c1128ad50aaa1c6445a86ad13da02d457083a30e3e2ac439d889510d20e54568959f15b6080c34f8ad916aa1aec06c8ae2844b02d41d197d71561080e573853115ba080c56b8721190a000439b8895113a205c425825d024217dc32781f115b62994ad38c6e8407006420794930002193c56d4201ae0e5eca04ec28b013907fe628910e83fb1c8461041f38b76105a0f1c61f2699048e2d7812283bb38a439341d9821237d20e9c7832669072e253895a837f1a1c49c41b59f6230fa0d8c581056506060c09272835f16dc4f84181875e246a0a0c03b14863152062c0c50069035630a872481a73d7c71d40c5872a00ba01ac0c5006a034c6ef8de118ce03546b380a306fa376451e8699020a376a06cc6152a69034e0d580d301ab0ed401a40d398ce37840698dd91ace323c6ed869b1ace37840698dd9191e376c06286b531a6034c6ec8de11ace323c6ed8617018a1ad431e83f121b2225440b8763013637040cb9256815b205c41880ac81a718a46f04035806a051c6f040c5979a062407b407989f22c8201ac3bf2dc500be01780271d2100be0178e9700f200d46be4027804e3a62017c02f1d32009c7488a1313d9009e03c8026805f322c03c8d7d005e3a4a03cd877076a395200ace991afa0054b4780791d2e35f42dd8c8b018a4e2c49b81212d923a42062ce9700f2322c59793e71afa39ec70c889510a2031409080d30ba23a42069c5bb1426103cc4b88f931f206fc27f8c7701ed031603c8e97191616ec38d8d7d2d923a44ae080f680f33a5c04d93e71afa2cbc36681290e7a03dcb4888951136145c3b0941d047a385c00e403599162cbc6ff8e9921b222543eb83a11a1e1ad40178e9307462fdc51b8141047a392409498d3013500be74c8dff04ce44449838892804f35f4051801587363952003c007005e005400bc1a3028d0056003802f2e09001e00b80150e5654ec43980352b4e00bc2e7802700f221d4249800680f3005400b91870daa21cca9d887703ce38ca013c0150b9e461c36a953b0b5616940f3801710e638ca00bc079002e005439580270e0e1c5426b8bde80f3005c2d585cf31f60054395802f1fd6169409c819128c1009e00a91870daa173c395802f2a7656f40f3935d131a5d240d74017802a461c36a953b078e236200ad53b002e0f1c397801511b1005e01395b3002d009e06a80c508aa005c0d8802701b2138c36b4027802e54ec06088d9005e0dec0c080d5018a16ac00a872d028e01e422b8795004d005e2e78911005e034c38681b506f64b642d585a12cae2d4c0b28016836b035422a80c48363173c2d584b7097a1e6a0d7c53b2ea5060606a80c50b9e16ac0c0870d0e06168425b849108f2631cb924181802a54ec0c081e711b1060606984bd002a173c5cd84dd10ed03560c0860701a9066e57d8cf7025235020c0c02f0302051c2e785ab119607840d792d901a6066c38687030b420b04b2b83c905fa0dec00286ed262506bea9d8a568337078401781470b9e16ac96c80d30e1a1c0c2d095bd0582595ca5794ad17e253ac1e480dd06f6084c0d79627134a308c6a5418181fe0784017953b0b9e060405d830109860f24a978212830307840c081b1005e173c2d580d30e1a1684ade94ad0336037410981af036a262c16b878d08f106d601780668337173c069870d2b7a00bca9d819b01bd06c6017953b127e249a0d7c1b50ffd066e06e91c3032247420c0c5ab2a2a00bc08ac1472fa500be2728115005e350a08ac02f0b9e0ebc2d580dd0196036c25b84cd097a045437b402f8b9e0ebc2d581810362066c2d084b7036254ec0d7802e836354ec0c0818b076e23620d7c5ab19e2489a017c5ab0b9e) (ReplayFast.packedGroup 6 0x2a6c0ca8895053a06ac44a880d011a021c24389c3146e294a14ec869011a022c355981328b21bec37e89bd0d7603cc05188310fca0224046808b21ca17041d78597071628344c78a150eae24220cac0f3014622540ca897b072e0ebc50a4195853a0bd44b197d703290bd61d283a12fae240a14ec29d12c60e544c0429d901a023404383a1090e266a134c9a1286a26ba11bc869288e06da112c3b5034d08661cb8962834f08641df81a68433051c0794157aa7a523ca2340f3939e055c1cd8a4481df0f1c04280df06ae02240458f9522c2241c07780f306ce0d9444141b7836e28720fdca15072a26da0e9d43514cd06c61cd89b6834f27f41ca8996832b0e8c47e4157939e0ebc1ca8a2282ab09a49b08688829704f41578db882270ec41d940c7828e4842014d2cf05b1004600a84f90e36004420780c729a61cc434794c9029600b4014874302aa218c06683af13c634b491c40f1812605ec5e340c7818e160400a84f901e20c7c18b831d03a60ebc231918881e3031c3968011081e160400a84f90e3603c40e985e9022610d42ae40f1818e0044208840f276600546b6837d01e21df209ad32105bd031e0638d6d2e0a00540a340c78022103c1f88015018e0e6c09a81471bd104d60ec81471196051417d40c78022103c1f88135242231e40638a731b2904d600a8011081e03341f893b3303a051c77a88cb13d63abc7758ed90d7a19fc13140cdae0a069c46040c7a42231e45398e78802321c40638c4f09f2160402c957f021a14ec09a801506fe434c10b9493276611f40668011049d04d609a97e9002a0df41ec80ff111504d662780c710e2491c00a81b121a616049d9924d02ae0c7c18e81350d4218cc1ac415790e2313c2c09493018e493402c801509f2434c9d9821706fe14ecabf847d021a093c066c37f042e051c0ca81f722e5031e00a81b12fd21d0c9d98c4f10e2031ca0d82dd23f6434c0668581292614ec23e941b053a040496840cd818e21c49d980150362313c8698581063e0c743a980cd0d424b4409acc1508b9033632183af1771031ebf4874310e24ecc62780150362160416c82df23f6501c3a98759018e1eec1be82248153257407c89f880f300cc4ac990c802b005438d807903f602a439a84f91f9902a6627887100b22a94443858109f24d9c9b1401583f601e41da80a910e20fc40668a1906b235b430583bf026a00549088c7914f2189c539857710ae39e46098dc6826b4f9c90840cd815213e458d80cd026201e438d91fd076a0c9437a40a9819a160427c80a90a4e4d9409a40a9819a4ecc39a84f90e361d0c1df80a8819b16049d981fb00f21cd427c871b27160bd46278aa5136a1d0c2088157111e483406640a9815216a20fdc4f9081e552c0224015802a00d209ac1fb026903363108df70153007c11b407980f208641a28343068216046278871019a04d203cc219068a0d0c1a080790b721adc25380a92bf600cc09a83e92efd01e610c8079068a0d0c1a0871309f216e435b84a7015257ec019813507de4b5c23a830485f31e341d3421984320d0c1a2934f081e0d0c1a2821900f24b2c09a83072715086603c8343068202a402d805d00ae311c3a181cd05f101e61a0834300f202a42c080cc815313e435b80a90cc601641d340cd89f24d943a185bb188e51ec92385a880f3033403c857f0b66199a03cc343019a0ed403c8216819b03341da8218860f1d0c12d888e819b033c06683450e3655042d987452a2a1ac4183892302690c1e1a2873509f21c6c2f08e24860b0d141a0833528fe1f8a17cc59d15010bd62018c4e853b167410b838103ee00148b79167210645cc86f8281090632b20f4cf592215055e39a815703f622e4282867903d2177c1df819c83f744ac09c840f0e36055c39a850526c62f720fbc1f703f505b6545816d05390bae2ef93b714210666a1694bd033101161da8044831f06ac1ca8a1e808b002c47d93bb13220e6c0c7400b876a01140058e67077e3e7435a86432dba0be2005c3bf076a011400586431f3900561ca801480170ed41e383c5008a0bac0d1830512b6002c38c97f70e5e32cc17a8032860b1cbc38c85010bbe314ca5e83732bda2cec976974285eb1c541b7842907de601c2b042eb9b72185c30d82530702297a174c39506aa2b94094822e85c3104c20289870e3210c434d861703c6140a022c3bf0e320114bfb8405076a31ec20681bb2421011631a863100890b5e17f86d6859f0ed42ef80772c9a0ebc9fb8429085a4edca7f84788583028c5ac42bf9f5e1d120e0c1c107b101462978051240d0ace000893085470e8c5fa429f82724acc9478914853b41f40bb9132853729dc0d54289816a0e54117427b848e0fdc1aa87d90fb6215440e4271acbe533a116c3a3072a2fea0c7d3bb13fd02de0c782710ac609ec11684d7053602dc2ce86c1075e33ba05bc4d70b660a245d086c1016d0a6e0a38297877e31e2116d3e90b6608b4b0b95150c76527496184ff00b204d405b899f028d09ee2c5980b07420e8c70a8a3f060902de1d780b6831f063c3e6856303560e841d1839b04f615bc6a38c290d823b2213dcaf7158e1b045a1418f8c52063c1cd8393016a15bc1df8d78831f09c413d82970c5200040c7872105360efc85c429b800209c414b827b031e1c8431485630d82))) (q (ReplayFast.packedGroup 6 0x5c1c30b87190e66067410b81e3315a000cac68ec3221e19845919913080a49840068957130e27dc08e8111191a1424be7912701662d0404397ff0255000e34d8617042e62b400191e104060674b8386470cca42bc25e8081081e1444bf791e931b620043b88149011e29fc53890f90ad242120a4c69b042e47843238203097a5c1c0ce80812fde47a4c6d87fd2476104c2028617315a199485781e30e321ccc4ab814913ed020630b98ad2ef25744178808123ad085e34d819d04065c1cba191e90cda1a6cb8386170c46110421a90af305a5de4ae891db320a43e4ae68483124a2964a0480c08407067434d97070c2e1ccc339963f2e8610d4c1697792ba20bc4c8292612ad659146ab41d78232044418a80a4833b067467f8216833b080c35d8617033a1a6cb8398ad043247b422497792ba2476c178990524c255ac87c873d2522226cba9876123d21b742418d3282930d5c0818119023a04448a59165224e075c0b3814884331a6c00180b684071a6c0018202842f1a6cb1f8203887a080a104c601271a52fa101c0b723d907ee1fb824704f61bf437f862d2e36146a0fcd51f10c107de32196dc828754640a182ac827b35946e88c650e9235ea013c027027a375c1ca8e8f075e5c9a0f4c4e31b7106d636883190de504f60f481b5027a07dc5d1823503a6296a0fbc1e9036a2e8c223413d827a07dc0fc88d512fa25920fcc3b501460df46e78b6f056e3cd44b68f1b074235b46a641f783f6373a0f4c1b5075e37541ca8e8c836b32647298e3e804f07a40fc8027193206d40138e52819303240658966804f06d41d7820303ee0e5474380270d16322411782470aee485c74541f784060ebc0da81f7005e082411e83a319121a4450583cb17ea28fc51b8e6d1cc615c439e817309ea1c74094941c841306ecbeb82a284070ebc0da8971040654542db83950545080e2e483951d0e183c9b58c8883f70e8c61641f9ae4e07dc1d78e8e83ef0e540da41e983d20e840da41e983d25eb40da41e9836a0ebc0e9c395074234320dacdd718ca1a440da8d8f061a074c32e89e683a7363cc198d270ae215ac6d880111b7d06d66eb8c650d2202d40da80350aee1cf444d889d0ec2212c030872f0e56074c6b2837d01f237420dac9b1187505ce44e884b11361d845cf414d86a23eca093c12705720af480b41279fde0ad47f8412586a23eba08bd847027102360ef89e880a307e415293b9036a19fc465404d8b0e0532023cf5927ce33f200dcc4d024e4acc51e83d9063a07a42e39229003e006c010804d008e1d0c35b81cd003a01447ac8117224e445c88f94a5048e5d4c78484832241014622b8050808f4acc1ec831d245201342e381e9062e049c51e82dd08ae02340fb8173294a049409481fb044e4ba400e804682e745e40b991ec83f708246d341f7a24e442c88b912305063e6c002837105ed023651e80b5014a007426b86a7011a07dc89391230d220a920fbcb5f183a1a44123919a824f07dc0e88a3d03f60f6418e8317249a07a42e39229003e0134a52844108ae080c0928129024e00745d292e91975049e3538227024d080e88b911f2246189466a93e7003a15dc2ba88d109ae2d6c04d41fb83f607420fbc1d103ee07ee8bc83d9063a48a4026912702e6115c8f641f7947a335c1ec81e9863a49342e39594835b06b470d41d38e5e1cac5a941058e56232c3978379020906dec8e8d8083631cec44d8761072a309c51a8bfd191e08b20d4c6bd2f19069e2d7937881a7232c61880d30b8638bc07c8cc4833b30440dd4195a3e219348ef415789763ab2083c1571bae041cb938157a61a206c408848481e716dcaac89f081df087c23c40a581da2d1c1d7828881330e0404c4077800e158c18980772c9601149fb40998272085c0fb81e8811b0064113408b9b5a2f5c04c8cf6810f06ac6d68bd71bae361c8778cf6810b0234052808b01e60004a23815710d608f444b884d0b3a1cf45078563016e0fc4042933f010d0216045944710d6225c04240a5811603cc000808d288e21ac44b884d0e7a283c2b180b707e220ac042808781e6021c1cd89a10ae200d2046d0b7010d022e07980870796051c046808b014a225443480ef137a0efcb3281b681df021c0d880f3010e0f2c0a383c5077e0b0c07783650c2e03cc000808d01161a6c9768e052e225c4c8e640ef81e60004045869b2e224722052c0f3010e0f2c0a380010e7a02dc04280f3008a0292042c0f3010e0f2c0a382390e3e26f4000873d016e158c0428007078e27c42db83bf078a21cc0ce8069257e03ba052c8e50aee2a32043c1a701e60894043872313120ebc1ca89d4810f03cc0438c00811302dc39e4087834e2254434819504322a740e98087046e080c079408781e60214044808d010e022c4db81fb014a0e8c48e85b103220b0c3a28f8f2e823f447e484c1146206a416596d483a7225441880f30112023414e82690752028c0e98a82853b2254418886901e60bd414e80a285eb02240458a8315365f2c527920f0df654b214ec869288e0ea40db426990620224046826905ea0e5414e42f59062280c1ca826884330ebc44a82f5060a0e5410c430592d20e844c742f5ae7a1ad44188089011a4f943ab8269072a280c14ed435141909a6044808d04d106560d38225112a065414e80f30146) (q (ReplayFast.packedGroup 6 0x1da04dc1c929220732032c3b500ee004c04d83af076e42ac032820b29d6277ca8f844e80cb42ac1db81f901be0284032874302465b5204dc3af076a03bc07880010e3a1cb404d80a300261cdc4498821018a496c50b83951ad2373c6e1943d0161048e1db90ab257a465c4ef409b876a028c07780770b7a0ebc79b80ab0002004c078873d112a2274425809b0bee07c4032409b9e9a02b404d40f1816e004416040ef80ee03bc1dc953700260ebc06486bf00ee03bc36083b90026083c1d79513014e02ac2db870304120072077c0772a6e137c1244077875e0ed40774013876a01dc05183af00261002077c0a30801004ebb380ef0bca178c09589e300264412077c0ef075e04ac03b83b501460004091870d0e061c74396872b016e1cdc44a840110d216c4bb995e508be0e54078412381de0ebc0958001076a028c03b874f0d7610042d8814f2ac6048a0a7c6bb0002184c26185dd0d9e38f405b873711360e5418741238b62028c1d7807713be082c0508fdb02420e54700872306661ce444a889b0fae1d841aa86dd047a403474f40ef82560ed405183af00ee26e407785af244e1c1c38181230b461d3c4ef831d296a1964b4d40ef876a028c03b83af1afe35a419b87230356001c01a812b000210040778db50ae21cdc0a781591b85053e44a8db5137213bc44486151bc623243958173021103be0d5812b076a028c1d780770e365f0c7f580110212117c05b970f1bc61cac30980ee82570ebc03b83b5014633ba03bc14f0e32001c0c281990b625f5c3ab959f22da01dc31b8001031232c4a6781590b0e05740d3812b02aa02c20d3c1850e320664acf8001029e16c403b8637000e5f5c0ac8587261506660c2814f0e32001c0d38587076a0ebc2ef85010332243c3a181b483330ebc30b819909b2330a0ccc20107724c8c1d793732a363ce40cc4201876e14042ef93230e5a0ebc1da871917461ad493e8763036a4dcc36b842d05d506d60da872d0e3218f438b834b0cf106d639687190c6631cc59d41a7829e04e40d381b5118a448a0dac14f036a2e9c5af41b5829e069c000873d11361d845ae991d0fd2053c0d380030d364c2a0d3c007059e0c4a0c2c719034e06ea0a7c14f135206ea0a7c3af2f8216b4a8a814f2912524c31d93e531cd053e0a7840f218d05661da8c4a829f13ec0c28c352fae056400097c10b5a545438c858100320094bef92910e5e053c1be93f3189a2e5a0c2d7c10b5a5454c734159af8216b4a8a86370c724f94c7390c681e33a7c74d89d71d39031e5d180a9018d034e5d1967501531a7c35a81b501521c4cc4a83c3272102a60ac8ba3077e051c35a869f01a60ddc7ec971501521d340788b5481531a7c1df8ba306ee3f6439683c30d6a06d4c558275030a5de438c9289119602a40ce891313de0f9407a838d05b5034e0ac84e30786034c3a58fc30bd5034e5d183bf028e05641e186b50d3e5de431f81b509c64a24069874f280a55349c840d3886a034a0acc3bf0eae2e8c0ac41e3a8be00d20eec1dd0e72224c3ee83950402193c0f18c8724f237ea100cdfd191249e4744413d83d2170c09e41e983c635e463187491ac5078e0f18ec7073637120f1cdc5072a0ebc73f41d783ae051c75f41d79b160efc72741bd8bd241e206acd4b01aa355a0d1c4e31b72139c26a419d9f86037c4e682f30de5065e1e2872f13f5065627183b51b7105960cb81e881a71cac465872f0e5a0de4b2e8165000a1d1c0698194832f0ebc35693e503e905269488f390a1504ae1ca8b9d002a22543eb823d072a205c174822f0dfe5e945724003876a0e04001412598b608fc6b9411f963235d208cc035032e005444e884b11361d849f3806081e7018401a40899812495a00ac08901e6286408c80f3002a01149d982488233011407980150232019a079d3e70e7a0ed430893e70e7a158c07981a2823b0b844fa411982324f9c39e82390e3e0ed405b978f077e110a08cc3b5023202269f380888233047408c93e70e7a158c11c871f023e0e6ca6a411f8d964a2434e8431147615341b88c1a823301149f3873d0ac608e438e84f9002a046408f8577276606f42ce411f84ce047602293e70e7a158c11c871d023a13e400a81192fba15dc9d9859d186e2cfa08ed3e706721cf208cc71b246e4a0c93a852a810b02143d24111810a482a059c0850ea90206042875080ab021494e400d824a40e2001c6170c461ccc32383570d36000c9f3800d01025de4ae8863d077e0aac1da8055000a564466085412382559c3df88410d2a110449240558c2e1a6c040863d00060ed40069779077e57449f3970704e64a44660854104aa473c02a90f30166474c100861308f102ce241896f072e39a2043c7950149020634d80810826078c0068255080a000c0bd8413130e1ccc38c86170d3602040f193e7001a047c17094b70c764ff408c811103ae103c052858704da1e52040c00302f61ccc38c861727ce10dc006811f080a104c4c394b703ae31dc1df83b51f39003600193e702f61a6c30b87190e663b0c3309913080a27dc00684370876075c4ab8179077e097a006c00302f63b0c88784050e32185c33089f7130e1a6cc898b2327ce5c1c39981e3315a255c6229261023a04446468b412f9e02cc043800d25de2ef2006cf59222e090c63540038d36) (ReplayFast.packedGroup 6 0x19404b81e32da6397453c800b004e60e408c40978072005444a88172da631e472e8a7901ae009c27880ad2f4a047a003c03900ca001c00b85b709c601d4a8a8077014601849f38015078e225444d80970ec202c41df80c9078a037c2ec874f0d765b4c434881709e249fc53c81291cba06ac63c8443036e61a41c2962081630f1c00383c510e60efc4b340a3800e009a04bc563035e02da03bc5b72ab101d603083bf00723e7200bc039002d0196397872b00c2025c0588cd700ee004c00380a300ea1cbc030872b1196025c032872d1e3a1c7405280bd02523d247a280b90f2e1ba478040bd80c202944998395102a5e7c1d78e08817338bc7a48f45109e352a058c4e30025028e00980b90e5e01840d580971bd21cac4658013000e375c6b8867f0d7a02f43748cf7048a31c203ac72f00c2025c00980070e5a3c7439588cb00ee1c7438180a30db201d46f48dd70356366c0a2809f073a33dc05880bd9856098c6d6407580c25be403088cb00ca001c33f809b06664a9c1fb97d3016201d478740b1b28e0332051c0130e0602c490980a28163004c05880b989c60762058c0130e5e0184003872b1196025c032872d1e3a01dc38e80a301623dbc7b48e4b1e963d5c7888bc3066611a4bdd8107030e22249ee864b054d02c600987032c4e1cbc03080970199028e3978114813701846014097812e004c27181d92fda138c0ec84392e01025e04b96170025025e04b8013013606ac6ab84392dfd026e0098007012e1cb478e872b11961cbc38e809b1ae2375c6d688bd18e1026e30a80070172340c21c8bec80eb185419987d510ce01d44eb40978026001c3968f1d0e56232c397871d055e0e846b88dd703561854b0b8dad08d24ac4ba88d8680ef01dcc0a80770072606a03bc72f00c2004c03b84392ec501de00980070e5e1cac396807711963c746de8e211e56146465d40778e5e018601c814680271cbc0308013028d01d61cd8df880cb183430a8f6680c3018439780651b7a01d40ec80e500ee031c6f4407798e21cac465872d1b9618343418d1909b236b203ac72f0e56232c0328c711ae21a1c03a8cf7061201dc43f81a90dbd01de63888cb10a60a6a03ac06518e21cac4658687006a36f43968dcb0e5e35c4030871d00ea361c03b8de901361d5c6eb85c30be2025c423409b80ca01d454040978fc21d2203bcd87066e13bc3068d830eca25ac6d6823d150221f470b4075835631c439588cb0e5e35c404b96cc80cb1cbc0328e3b199e0e5403b802e80cb0194ba88a7c80cb1cbc051806500ea018404d87570e5a5a8401397eb072a05fa04dc07501361cac46580610e5e1cb438e89ad1e3a02c47a48cdb1eaa1a1c2e18885061a0ebc77a40b18d7a185405880b98666217c444886b10ba275c53b8992816338bc71a8bb71c3d01d605883a300ea5dd2058c0650e5e28dc051cbed1a0a01dc540409b80ca026c798872f018e5efa04dc72b11961cbc396871d013606047258f4b066613bc7b7861511121f7c93c409b80ca1cbc04d80c713c9026e032809b03120ebc04c409b8e5e031a032c0652c5e33543978e4300ef0ebc0824069ac5e0ebcb7c406580d201dc65d872d198a0ccc03080650e56232c306871d287d01de39588cb0e5a146478e8077135a5d8427796b280ef1cac465851900ee13bcb5840778e5a5a82034c72b11961834030872f0e5a1c0c63f8e211c5e1a0c68c8e1f17da331c6054065995a1c0c1ca83a3192a22b45d240618e5a0c4a021c46718d900e61da83af00ca00e4a8a801300d2094435a84e509a20bb423189de8027004c1d783b500ca00e4021807704a2094c0308563016e026c3b1846281370c741dc83b713c6462405e855880c301940218039063a2e8c00983af00c22ffcbeb80b880c3000439e889d1096226c3b08013075e0184062407780ca00e4009804307721ad444790ab13c5010e1d780650072545435a80430376443416f84a503ed010e1da859500ca00e412883af2a2a0f4c02181c12dba5512021c3af0072019412886b507720edcb6e82db247e241a009c013004e019401c872b076a0ebc3968001016e1cf444a889310621f7402197d7147e031400081dd035607a409e98f51c163672021c0391746000439680b70e7a22744258013076a1cac44987dd112a20c401383af17fe5a3c02181ab03d225cc27b944117a22f041c3981880870ed401c8ba300021cb405b83af0e562ffc38e81b08073019401c97d7163d00e601c8013075e01dc06580db008501de01c83af12ca08441dc8065002606ec0fa85b72e3250eca454039875e07d41da806503760ebc79c9527047a00e404d8bb1034601da04dc01300ca06ec1d780011e7200e438c942d01364f942dd86370f6e344cbef851f09f202dc985409b86fa004c03281bb075e3ce4a93823d00721c6403b82b715da0524ab0407780020a4c39e8895113622743b0884b00ee03cc08440778fae0ba41998cf880730ebc0fa80a300ca01dc0dd8039002616dc1d7943b0772522c04d40a38072083c58f407780ca585c01cc3af03ea0004396806500720594397872b00265f5c0c48cf928fa03dc572807703562c5c05183971af2327c6bd40a399d633a423481fc80ef00040e9839506660e8427896211a2900e6395947d075e00e2032c3b9076a028c03280ef23de)))) (q (q (ReplayFast.packedGroup 6 0x1204afb8fa2802f011c02080090e821cfc3238049087e10d4c9490311ffe011414580eb00fa1da43f380172cae10cc82c802107b600b43e2851307fa12042418fa301ea02bca458de512820b62016c71b2e49005e0208049086a0114023843f1ffe0024818828b01d601f43b787d30ed21dd4c94864700c61d0438287090e7e14c4032842906a21f1402d80f500a6005c016905920260f7c1728141044202cc1ab8103133200cc1e583ad04760aa4188405b9ffe002481887190e7e0b7c7d1806719a6092424095f6802f002481880eb051600b480982e502820d5c4cc83cb0622005c15798fd1f4500b6383987d005a55fa024c047008200243a0873f009240c47ff845d20a60a2c075803b019214c41a887b10f8a416402d805c8193012422e80411ffe191c00487410e06006c26b8a9f30fa06b4064874d152501263238048808f1c647c480470c8e1a82037cf811f0a1c1438187090e0e12dc25d84cb1f063e1c2ab8f1f016e14cc19840479f1210fc7c0844b1efe01047bb8f8500123dec38c87050e06011c7bc969f060201bc13f961480df5944c6d8a91137e3e0c7c384e503de28b2023c0411eee002438c873f01da135c7be806f06ca0b64023837881db1c647c486a100823ddc7c287070036056c9b1931f1ef901fe0049029326a402a03dc0091fe203acb16807b1fda05bc7f9837d06d23eea035c00900fa53e403f80cd1fba05d40358fac81cf191c004905f1f0a40b4827844b00760a2c075904500fa0f743b387f72582108425990610cb6403c05fc221017d038e00480eb019a40a43ac853306a23eb2069c28b084e57da066c00901d6038c7cc40498e321a82022c0451efe01247bb40c99466260a060c71919ad02d63238cd6816348e412b40738e9a4192020c5f50081017638c871b07c6123420d4041808240cc02e80090e321c6c39f82570f1a504c20d849f0269010600487190e0a1c0c38d951f0f1a40947be803d00e640f4350843f08aa191c81a90390082001433d82852c5a328c3b384ab0fee40dcb2885311902135c8df40418012409407587410e7e33cc020903f057e12cc0ba940a80e70024812829103021b6c81f805f0e3201cca5240ad99760fdc656407380025f9a02fc0091575011e1248cd2808b00f401d8ff480132d9c004404180b22a3a014c2bb1941006e38c871b043a32044df824705763d12004c02900120f5407e80c90425002601480090036116402289a307021c6c22a90391a7a03b43a0873f02de05d47df9625057d006e022871b07ae006a014c7410e3600a402092b3122901060c180450e36010400380a4808302c40204029801200a438d8139008e001c7ac404788b23dca014c71b0272002433e83030e32011c1308029016a074402f8cfd183a091c073405f816a098418187410e7e3ea415f8a7506fa0da41e580e71f4e00ec1d18aa680531c6c09c87410e7e00a47d482bf02d60df41b48fa680531c6438d8cfd02ce05c40148fde808f011c05180a4808f01cc38d8139008a011c2c383131fce05c47da40478e3604e400487410e321c1438186f108aa18245f481ed01825a7a020cfdf0e821cfc7be80ad02e2009415f401b841e2efc1af40098e36001c02080c907aa010405287410e321c6c004805f04ae035c669801b1eee4d7c14f89151eb23eaa00dcfd706fa1d0438d817101de3eac0f28153022d002602080c9014a04040048047003602c60f580ac808f0f440644041814a040438c804119a6017c17980df065a0f5446287190e0a1c0c81e801b1fbe335c7be80ad085e4cec0584041814a04043a087190e361cfc07b805f05e60cb402083d7207a3fcca528da72cbe034a020c2f301ee017c0528101008a1d0438c871b0e7e037c08280412cbe4e1ca6798a702ba011c7ac80cc820b1c647ff8cd7085e030424440f782021c6412b80092cf20c6c9c840b98cee335a004c7190e0a1c0ca0497f3065202e40048cd681e7092cc9340f183960072077c7190e3605c40b58fa704e23eea056c0ad1f7d039e05281d125f6005206bc71904ae0542066cf7302d63ea2058c7410e7e05c40b582bf0f763efa022c0b116ce0114066831d13b5034ea678129057d0336058871904ae028c66983d11fe5032695a8be2808f1c6438d8fc7008e3e9a058c2f32d12017cbb540458e32011435080b0818f1d04aa785d6817b1c6438d8b5902962bba058c0450e32335c05883d1207902e638c8cde8163011438c8cd7070240f2056cf7d02d63f7a051c71b000d01963848093012a033c068817b312a408482c86d720ca1a8c0c7404d99a63eaa022c04500be0404a65404580be1c64384832304ae00e46e98cd3012662545e58fee80530da47dc401781ce0af4188400b80c2034c0ca4007802e018400380391b72001c01c861100161ac41e2800700725fec1df802904823f641e38321014209942354029801600e41c083bf008a1ac41e280072ff601942c382b32072567c0a180291192197a014d0390d620f144d39331005101169f380070072011434f8bd280170efc01c800b1cba005444d876127ce5b4c63c80d7009a08f470b8097823e0e6c3d7404d802a225442893e7049a54f4982400b812e001c01c97fb00ca28dc0dd8cb10702094c09d96d31cba29e400581190252013204bc00700725fec00a8895102e) (q (ReplayFast.packedGroup 6 0xdc0228f850ab600b2023c3a31149011600b871b180a00dc020c43d2c3500de00480170e7e00dc7c284e708aa1bcc7c4803b82f64eb201bc0091ef6005c38d873f005a14c41a88f73021a6114a678f7105be3ddc15e84e319a100b638d84e30625008600487190e7e08a405840178012010400b867d008e008422e802d1ef63e147bb8063051a00da016c047002e19f4010845d00820024016902d1fe2409c1478625006f1c6438d8cd719aa32d42188a50805b011c00b867d0042117402080450e321c6c075829100fa1d9c9608037005a335c32384311902135c01d8cd51b4e32b41fb8ff5326a402201dd3e7003a0de403d402d806e0104010804501d6005c148807d0ede20f4023867d08ba1c6438d802d0c8e38e421881810db64004825862517121a5201bc041008e3fec00b8021208a189414887190095008602380212136415c02380211f0a002481680411ff600ec21a904f002e37cc323802c8043005c21a802100ca05ec004804900aa015c01b805d01d23f7447980e3205d00de004873f008200dc96e82d9002e19f421a8047325a068407a87190e36015c3e1805500920084032817b0e0a1c0c036803b00b601ac3b687ad00de01cc8288a41140e3f8c9b4808d09a219c402840738976055c16484ea80df1c6cbd8406d886a1c6c7fb87c900d500de02b80550092010400b8435019a01740368ff71f2600dc035406d8e7e002416f87190e361f0c01d805b0ed21dd40358f9f057a4dc40d08aad0b3a33947d9406b8e3202d46f9405d8082005c004871920523fc4147803b016a508202bc0550092010400b8435004201940bd80090e321c6c24084d70996127c4ad80cd039e015c8148ff1051e00ec3d894210a62480433f802880af033414880571fee3e4c255803702221ec4173853320021d347fe40578076016c3b487752bee3e7c6f986470c921b5c7d240558092010400480550902123424f8ff92056034c7d040558092010400b843500420194023817b0cfa002438c871b00aa03d4c96849700ae06848268ff92056106c01d805b07b61d9c3b687f70f5a52c482d84bd09d6037c2f6820d039e4e047f240558e321c6c3e180490082005c21a802100ca002439f82df00aa2ab42ce805d1fe23e647d68c25011603cc672405d8082167439f800905be1c6402e8cd31f25017600b8291008216745bc4055819a00240d080551ff240ac7d0828d0cd24c449b840558e821c6438d83e300ba21ec03540498082005c21a802100ca1d0438c871b00923e0c1f18497091a017443d805500d72f3c4ec81cc80cb19f4382870305fe19c406040498092005c023843500de05ec33e874100ca03d4c9684eb01be08340f7860880cb012421a8f8100823ddc0048f7b002e1c647b8805503424dc43bb92e3016a636a02acf7700123dec7b882bd0e7e0b7c38c871b0f862ab42ce8ce51ee5012621a8f8107c2011c03780411eee00247bd8021002e120424f8f712bee1ddc97194b131b63e2c32382d6808f0104004873f087a008402384bd00920b7c16c80f500a9018e7bb86251efd015638484092d49012621e802124c2011c25e8049087a005c0bd804100121c6438d800714ae019c66983cb13be3fc47bb8ff71fae3fbc7fe80e101ea0b8c031829103aa12c402a80538012049c7cc8f9305623e5a023c43d002e19f438c87050e06011a024c43d002e19f438c87050e061d34023c67119ad00b606080168043005c33e87190e0a1c0c05c40178082002400b843d0892115402290491f1240c47ff905300b61d9c3fb80210a624ec425884b300e6418a010c01708aa3e240208449008a00248188fff00b61d9c3fb871b004217ec2c34021887a1154829844920920f743a0871b0e7e418c258841f0a7a3f1c0f580250f8a1aa41808007125623642c340178e0642ac0208719002e417c7fd843f01ce1a8200bc0470082002400b8021005a112c022804900a60194036876700d63fc4b168fec80d7002402d9005050201aa036c0090e7e0b643fb92c100da027438d828b326a01fc80490032ca22a441588531202225442ff80b71a9d01b60048ff11fda3fbc14287fa80a701b43b387f72582014c0048081013b40a4802902707ba0a0405f4081851664d403f900907ba2a44210901109661d3480a407b80123ac40028ff3326a4092024c041008e005c010802d089601140248231258e019403687670fee3f7c0748177206a40cca058a91096640ec3a6903e80db0024a7c8fdd00b63f5a032c0ff1299012617e844b00121cfc16c80490ece01eca7c80090e821c6439f805b1fba078466980f100cd016e14589468093002439f82d908961fdc02980492036407454883dd203e1084259874d2045014e7fb8ff507ba2a442108ffd09661d3480040498fee018c0048223009240a481383dd2ca20204298853702063ef41b8815e80931c6414580eb05c60ac403e876f0fa60c441e5806c805b00248188fff08ba414c14580eb007601f43b387f731b6426c82c4021802e011c0208009087e10d48188fff008a0a2c075807d0ece1da43c792c10eea64d4809802d20420274844802120ca1a8c82c402d85fa3ffc00490310e7e08c401680ff01ea3fa416f8fa329564dc40d28fd4805b024c67693d3129a27048318fc702da46a47ea4021801210fc81894dd133a) (ReplayFast.packedGroup 6 0x1a020c041004d01462d0802680472404013401f85b6008c0e2400f8872003c9599195315d003e1079105062e0c74a9b820f0b6e007c16981c9001e055c315400f862e16dc107801f05a60724029802702fa62bc6bb82d1063e006c2b185830b0a2f14007837d003a0ea4052804f132a0cd402a8ea115ea0144641400fb15e35dc1078995003a029400780510eb901566d38da9259236ba029d53703162362028c23d003a013c61582470159013e0348de8809b0e6c025403f89fa187401f404b9d9a0a640a340098012087a024c0091209011e0048b40808b00248fe40438012233a020c0092b3d00fe004972c807b00248d3403b80125792018c009046500ae004922480434ecc01f80270086008426b802b0082008626b840b0b7200c4297802108aa04ba01bc5912fb217ca010c03f008616e420580310a5a13fc0108071015600da018c021007e00ec018840b18be0184072403b881600fc01d85b9007a129c0f984550f0a04cc09880330086008417c8036807b010c35b86b3007900ee010804301564fac359803a806f00dc53e4043801222b401093eb0d661adc0208629092901069f586b7199900fe01094970b0a0184a3c80e4807b008401dc0e5006f18a4677402da3d642b40bb91768057031409690b880531adc00f4021a8f200242dc93bd001216e49bc83b500cd007e004874480370024ca340178012484a006d53d1215002600b87410e360a7c00f801b001a005c00487410e321cfc22c84410de6122466b90531f8e20243e2401f802e1164006801700121c6439f86f301f611042448cd7279240f200dc00d002e002439f90bf002e116400d905f0e32335c0069061001240b482f86db002e1c1438186730cca3fec14681808037115c00b400d802e1c6439f800d009e095ca09822b1c19003600b84570036007c1a885310242028c006871b1eb20c4c00b92b3315e0e0200fc0a3002e002438c873f1ff6334c95982de8037005c3a0871b053e1cfc004801b05be028c38c804c80374acc00b400d802e006c22b9039002e1c0c38d8707062614c400696b5021a11042ae401b89c6005c38c87050e061164220903d0172005c22c903d02f61134819845720720024812866505fe3fcc46c828d0c4a031c38c871b14b9005e0168017006e1c0c383802908aa15742e980091efa40943818017006e1c1c01684550aba14c400f8021207e00ac00240178036005c271906f09b2139c25d803b00121d0438c87030e361cfc38381ef2752286c4a085eb000e169cba9803106f248e406b403b807a006c01f803a807b006c01d859f0982005c00487190e7e010401e82df0f1a136423b4041803600ec2cf8017175e0d8a01ec01b0076167c38180370e0e00f42ae819f13c24e9c00b403d803600ec2cf845f0b821c6c2b18007004e00f46a0819b124100f638d803b08be006c2e0817d0b3e005c01385931066213400380a5006e1c14381801f2696232c2b1871923ee2484094979d1bd100ee00b803b003612ec27389c08077006c3a6801b0122005c01b87050e06007c9a586d900121c6c39f86f30896139c0ab8007078a0edc7b58a2106f200f406b9025000a0abc162402b89661942010c037209e053498f9034803f1c6c00b84e309b2006c00487190e7e0084003802b20de44ec13c91fb1196007c11482d92916014c6818d411a6a354c67b8c9106660fdc06a402b8042005c271803700361c143818707037a177c65f827900560bf49c84021802e138c273801b004241bc0f781968043002439f801700521bcc34e950d00420b6422a84e3006e1c0c383855d06d240e405e80d6805b002400d80170e7e00b201bc01b002e002439f843f005b1d3437940298e9a006e01d801700121c6c39f84e70036115421e86f3180a0104b0d401b8e0600a400b801b07e21174373874e80371c1c38180290aae1c6c00b84e309a6139c01d803700121cfc0168043043a0dac457801b0de6414c8319031008202ec0758fc71fd2253c2f787a7008d006e27180090e36112c640801b204e0a147fa93172011010e822844b20bd00b6014801709a6139c01b80090e7e19f40bd86f3275a02ec0168fc520ba40b47f3904f052205ac021932e805b00a400b87070e06155c0164043929e1d9a014c037002e002439f8435087e1bcc022830100523f04c949047204e41140ed817b0a6a03ac148939123fe079c0858fce80531c0c383855b087e136427187190e36012482f90631f8e00a4021853507ee001c78c404980121cfc21f86f306021c0c383855b09a6136427184e70e8205ec05d9391039e079c2d1855f009240bc7de902d1fba3f2c81585350bde2aaa024c4d90e821c1c2d1855f007a1c0c2ad80090e7e10fc379829128221d9c3c780491f8a41747f390571fa605ac25692a1010a0d5c13e900e80931c6c2718c80808b005c004873f087e1bcc273803b00830d9ca8893ac8077005c004873f008240ec02280491fbe139c271804b207217bc028843f0075014681c903b0e061c1c81a85570a664102025c4e700121cfc22a803b8de600ec81e4049802e010402281df01fe138c10d404589a6138c00483d901fe07ac3a087030e361cfc38382152ab2017c08986f3265a115421f855680831c0c38380450082156a022c017005a005c38d8c05207100de00b87030e0e))) (q (ReplayFast.packedGroup 6 0x58948a580230b0a552c8f6844d02de42ba011c0230976035a011d165004647c42c681b923d1038606d820701af00344bb40258b7609bc052811b0262008406b96ed2606009401180db23e245942c680cd23d1035e06a845b08aa093a06acb9708ae303a043c08700131cac3a780510da60022069c019013903362c4847a804f168c01340c98b4a009a05ec5a7004d029e2f18026813f064401340978a0e009a044c5b1004d00fe2d68026807714040134013802602ea00ec82929a50066053801b001601ac01d804f011200d404f80190d7600740138469007e004403997eb00cb15b4052403f80d6002c013846900be025c27893cf017a5edc0398563101e202c426882f141e163c33e8e84803b0ebc00e981d00fd007600e8073011200d401d804f00d600fc02f8097279d00fe04f80190d760ebc03f84fb0e5634a44bf97db2e8600fa00cc06b011200d4005803b009e183c00e882310de204c425848507e2025c0088073176e009c1d7949300ca158ca328018803b01ac04480350016117c2348027075e01941cf801d1a5254bc1df981d09da1704030807304ba029204fc00d03b201ac005803b009e183c05c809f0d7a0bec68894d7012e009c22f952b014f0ebc03f408980fa02161e083c311b100ee35a803b014e02e404286bb0d6a634c2f686b500fa032440b80930111032600681d90e560ebc03280150c2e1ad443e823f0cfa239c33840858d6a021401dc035007a0ebc01d4085875e00340ec806b0bda029c05c86b500160214370887d101a205c03f80c9004e3024bdb40c9b03a634c044c0730112017a053c015001a076400586bd0c2a0efc0df80608113087404440938d6a04743b1408788be275c05c400d802600340d14059805e01d45db8054807700741cf80648057177c013401f872a01aa009c0b7174602d2006c00d174635b403f400d8d62003402c82d906420b74447801f01a600ac5d1803b07860efc00980c9139a0de4489874f1fb22aa4c0384c50b7e024c12c80a70386058c1c8808708a625d202ccba300fe00343588c1f1746007c11e800b0152013c013805902fa02bc06384f110b101665d1807f001a00ac1c88059014e064a049c34903190166054834704b5007e00d80cc801b016400f82c700160e3c0158ba30152013c06681c9038a16ec2d88121004e024c006806b17de017a006c39b001a01a40fd81d681270334015801f058e0e3c0e485bb0642024c06986b10cfa03261e18013033901661c7802b25ae033200fc0a9054200ac35880cd01920b2c12d8059003d032606680d30d620b7c05083c30191034e358803d019b2e8c03f40c7818e01a2015c02b03c22e8c07f821a8193548c1e08d6d002627ea015c6b10055031e1cd806a818b25fc0134001800236ba027c001009d030600097e68133000404c40bf8002039205ec001020d021e0008086814b000405240bb8002229a05cc001119502de0009210816b000453e40b380022eaa058c00113d502be0008a00815b000452440ab8002291a051c001199902760008a80812f000461540918002326a046c0010ac9022e000921c810b0004919408180025f4a03fc0012e0901f600089d080f700047a5407580023a0a039c0011b9501c60008ee280df000477b406d8002387a035c0011b5901a60008eae80cf000478840658002366a031c0011b0d01860008d7080bf00046de405d8002387202dc001199d015e0008f6080ab0004734405380023aa2024c0011ced011e0008a248087000472540398002325201bc001198900760008bd6802b0004638400d800232a2004c00908f1002e00081ab2db20004b9481aa800f5554013400389f6009a000c061002a226c3b080390002001c00183bf07260e6c0928e5c800f003400396d70015000e01c8061001a000c1df8e5d00c2005444d87610072000472d801d072a64746ca401db23a3962006c06100720a5c01c862927ce005444a885100a600742ce823d001900763148015113a212c44a883110a24f9c003804309f6009c27c84ff09da01d42dd805b003a54f431783f1049a1b141cd8121258a012401b82d5075201c200ec053047a007403a8047047a1bd418186292776016c358801511361d849f386e31cb9011e0218715000e08f403a805b0d621c3402984fb008e18a400a889510d220c49f3802709da015c311805500ba183c234920f2a5a05f41c08295072247a428e86a102f2234a02ec1ab0c520efc982405ba7ca001a01bc0b7006d0126021800709f202dc2dd8629002a22744258895106221449f384fb004e13b4a9e862f049a0fc4362839b02424b1402a803780963b7c2e18036808718a402d8015112a21449f3800700a6017c2ce8063026604c4021957d07e2283cae4804880870efc003805300be16740318131132a04cc02e807500b6005444d876127ce01940d5954b2ff61cbc6b681d9323a1b7422186bb149a010c1b6820480cb091c9ea406380ba001c029805f0b3a016c00a889510a24f9cc7c83f1141e30e40d5405f847a01769f38015112a214431783f1000e54f402d824d0d8a4cac485405b802a225442893e7000e014c00e823d0c5e0fc402d98f9049a0484362405ba7ce005444a885100a6007411e953d075259ea024c1ab260a0e6c0248eec80af00e464c8053012d015600e80538042) (q (ReplayFast.packedGroup 6 0x42de8029017d000e04e83af01310006000808b00020e0c05a800f000e14c400185ed00020c4c1ca806b00be002402097f10015002600686b5009e529459e800a800f000400980190002007c00083950016007400383b500c24cd435d800301a6017c03e806b001202e430a81bf0029002600e83b707724cd435d80010706218c4f180230012004402799152a2a4af4aa2401187ee0042004c3b500760224004401188d25edca378822800f000c02f807d00d6170401584f10016537c94288350172204404980072f6d000e00080110006007e1ca8072800700040458001003e000c3ef80270149000e017800f003a16ec052856d00020e0c0068869004a000c1ca81d90be21704005802d076a021a017c0a5108e1f84013c001072a007400083b504d60182012c831001e170cc7a800a80270e0c009401d803a0002007c001001e00761c180b6801f0064007801d0069006600c8000801f0e54000c001001e0ebc040400f816a000600080b70002003c000806300aa0034029800b005e027401380b9004a185435e881b109202940188049002228fc03a805919ae15b400194d70be2117c2e0802c806304a42b99839123e0224a8a804e804f000402a80270022012403180470072024c027803103f5009e395800b0002015404e800d00a600bc0318075004e013c01c80912dea21440328da0804f01d40179515147e022404697f0804b1d8405c991d0d0e00e2000c3af000201fa008c011000a004409b80a2800b02d400280a280330e0c05a400787ee013a002c0050002001c00686b90079001e0008da4800b0624000c3bf00360f0c1e083af0002001c01285bb2ff64f94013800503921ee40e382cd004604c41c884c1098a01e42018974800b009400883af000e0014027800b0c1e006401b809e804f001c00083af2ff60f044794025875e001c00083c3078200140058019001a00fc04f8089014e008c4bb81c88047023c85e400780020f041d780070bb202ac106400787820f0c96588d88003009400880070b6e0ebc00085850a4e1c3438a9895152500061bf80010045009600380770109001e1d7800b00320014019803f013e02240138025000e025c04a807908f255ec3dc403f809e031c234839b03ae13c41fb8485101e213440c964306a6146a019c3af000a013c0058019002200cc0624037809a0114234839b09ee01749378070806700cc1cd80ad0b86012a019c60f07360174034804b066611a439492d4806304a40524005875e0efc01980a9006e00c401f86b5146e006400580430196036c49f82d900a202e48fd800480a34d24872404380661ad4028804305bd01461e080a9007e02841e180de80871ad40548a37007a540a019c03700621ad401e8a370152002c00c8251006603741dd80cd06f2030402b8043017209e407c4033806e00c435a803d0032002c51b80330196033402883bf00af0de41cd806900e211a48f385c30ec6012a021c04300da0174234830d2a06474a028c251003202e413b83bf06f2030407c809a8067094405480370d6a28dc0058019006602e413b83bf000b0de4060800501f201b2019c72b077e0cb41bc80c104ea07fc34d8924800b0de400280b90c2a00cc07c82871a22010a01fc6b50186033c45b83af065900c601883af07e2170400c800b146e28fc0228469015e51349ec4031875e006400580a900a200fc35a80d101ba032c01889f5017100fe0288a3708da1ad401e8019001602a41c0803e80a328dc00c8045873601a201fc4690c861ad49ac950309d627d413b91d301f600148548285018100de0449514806700cc06c886910fa1b8405840338d7a02c2018c5c1231200c435e839b00dd00c630a8cab0099009604f80890191003e007809c803b003c0694017802e028a000c0250cd6003401283f100420074000805700ce01ec01885c305de002a018c00d004a007400080310066027c05d40338006112401f8529004a003401084110806397c018810f02f604fc4ac8044806300fc001909b017900760bd867d002200740514001801a103c027868d089200dc01084eb01ea25dc72f8001000613fc290892931be02cc642881e8003003401b840f086a100c2088449004a05ec33e83f1000200fc294909b017a043c3958a4d006600c433b4001809e008472f961300160084000860f2f6e11a4405886525fe1a9201bc00d081e013c012867d07e212dc25d84b9097a014439986710e22002c0108e31005a0004bdb8469101620bc06a868d00b647e401b40d580ae47e403d4051896e12ec0288521005a12e4291802501b61eec60d80a5089a0034207804f00420004005846906fa035a028c44d014a009425d80db089238c40b0837d062900b601f8050804b00342078cd680470084012800309fe13f406a802308aa112c22c92e9014a035c070824f2dda4c0c0168c330b1a45540bb916281c306ccb1293a501c230cc0b791eb0b1a458a070d12d0b1a452206bd1e5215205dc0b791732c4a4512011c021004a000c27e80d5004647a206ac4b70b89008e011802509fe000c05280d72dda035206bd1650b1a47c498180d4804700840708023004a13fc052815d224e452c0b4816723da115c8574023804a13f400180210366459401184d10bfe17148f8858d23d100962dd80210236029413780250366) (ReplayFast.packedGroup 1 0x300420002001c00300020014beb80a28007000c00080290b7a034a001c0070002005c00140078006000404180010036369459340038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40468 : (runProg 6 (evenMask 217) (s40468,get4 s40468 0) p40468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h95 h100 h104 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z6398,(R u1 Z3 1)⟩,⟨Z779,Z4380,Z779,Z779⟩,⟨(R Z1736 u36 36),(R Z4977 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u104 Z2491 104),Z5425,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R Z166 u36 36),Z3829,(R Z6769 u28 28),(R Z166 u36 36)⟩,⟨Z973,Z4622,Z973,Z973⟩,⟨Z1924,(R Z5102 u84 84),Z1924,Z1924⟩,⟨Z2668,Z5556,Z2668,Z2668⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4058 u90 90),Z7049,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z4786 u76 76) u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 Z2121 121),Z5216,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5723 u124 124),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z620,Z4243,(R Z7491 u28 28),Z620⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z4889 u76 76),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u100 Z2270 100),(R Z5335 u90 90),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3386,Z6002,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3716,Z6486,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4412,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),(R Z5017 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2556 u117 117),(R Z5471 u124 124),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z287,Z3866,(R Z6829 u28 28),Z287⟩,⟨Z1054,(R Z4694 u117 117),Z1054,Z1054⟩,⟨(R u104 Z1965 104),(R Z5121 u84 84),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z5575 u124 124),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨Z440,Z4104,(R Z7131 u28 28),Z440⟩,⟨Z1224,(R Z4808 u76 76),Z1224,Z1224⟩,⟨Z2171,Z5239,Z2171,Z2171⟩,⟨(R u57 Z3021 57),Z5769,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,(R Z4275 u90 90),Z7566,Z652⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z4917 u84 84) u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2342 u125 125),(R Z5365 u90 90),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3443,Z6078,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,Z6602,(R u1 Z41 1)⟩,⟨Z868,Z4460,Z868,Z868⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5048,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2610,Z5496,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z317 7),(R Z3990 u76 76),Z6888,(R u7 Z317 7)⟩,⟨(R u30 Z1093 30),(R Z4744 u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2018 71),(R Z5159 u84 84),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2829,Z5617,Z2829,Z2829⟩⟩,⟨⟨Z493,(R Z4150 u84 84),(R Z7249 u28 28),Z493⟩,⟨(R u121 Z1274 121),(R Z4833 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,(R Z5275 u124 124),Z2213,Z2213⟩,⟨(R u126 Z3205 126),(R Z5800 u124 124),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z693,(R (R Z4298 u90 90) u117 117),(R Z7633 u28 28),Z693⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z4938 u90 90),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2401,(R Z5383 u90 90),Z2401,Z2401⟩,⟨Z3509,Z6202,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z88,Z3789,Z6698,Z88⟩,⟨Z917,Z4562,Z917,Z917⟩,⟨Z1873,(R (R Z5078 u84 84) u90 90),Z1873,Z1873⟩,⟨Z2649,Z5532,Z2649,Z2649⟩⟩,⟨⟨Z334,(R Z4024 u76 76),Z6940,Z334⟩,⟨Z1129,(R (R Z4763 u76 76) u84 84),Z1129,Z1129⟩,⟨(R u104 Z2072 104),(R Z5194 u90 90),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z5635,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4190 u90 90),(R Z7333 u28 28),(R Z544 u76 76)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z4866 u76 76) u124 124),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2241,(R Z5317 u90 90),Z2241,Z2241⟩,⟨Z3335,(R Z5850 u124 124),Z3335,Z3335⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4334,(R Z7752 u28 28),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u1 Z1672 1),Z4957,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,(R (R Z5401 u90 90) u124 124),Z2440,Z2440⟩,⟨Z3575,Z6318,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z6418,(R u1 Z7 1)⟩,⟨Z794,Z4388,Z794,Z794⟩,⟨Z1746,Z4983,Z1746,Z1746⟩,⟨(R Z2503 u128 128),(R Z5429 u124 124),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,Z6793,(R u7 (R u1 Z205 1) 7)⟩,⟨Z980,(R Z4644 u124 124),Z980,Z980⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5107 u84 84),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2675,Z5561,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z395 1),Z4067,Z7064,(R u1 Z395 1)⟩,⟨Z1195,(R (R Z4791 u76 76) u90 90),Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z5225,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),(R Z5741 u124 124),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z628,(R Z4255 u90 90),(R Z7502 u28 28),Z628⟩,⟨(R u30 Z1455 30),(R (R Z4896 u76 76) u124 124),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2295,(R Z5341 u90 90),Z2295,Z2295⟩,⟨Z3413,Z6022,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,Z6506,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z4438,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1793 100),(R Z5025 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5476,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z292,Z3898,(R Z6842 u28 28),Z292⟩,⟨(R Z1073 u117 117),(R Z4704 u124 124),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,(R (R Z5125 u84 84) u124 124),Z1977,Z1977⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5584 u124 124),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z456,(R Z4114 u124 124),Z7168,Z456⟩,⟨(R Z1231 u84 84),(R Z4815 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2185,(R Z5243 u117 117),Z2185,Z2185⟩,⟨(R u57 Z3034 57),Z5776,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z657,(R Z4279 u90 90),Z7586,Z657⟩,⟨(R u95 Z1580 95),Z4922,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R Z2347 u125 125),(R (R Z5369 u90 90) u117 117),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3470,Z6110,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,Z6622,(R u1 Z45 1)⟩,⟨Z880,Z4513,Z880,Z880⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5057 u84 84) u90 90),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2619,(R Z5503 u117 117),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),(R Z3997 u76 76),Z6893,(R u71 Z321 71)⟩,⟨Z1106,(R Z4748 u76 76),Z1106,Z1106⟩,⟨(R u71 Z2023 71),(R (R Z5168 u84 84) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2850 u63 63),(R Z5621 u117 117),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z514,(R Z4160 u84 84),(R Z7254 u28 28),Z514⟩,⟨(R u121 Z1280 121),(R Z4850 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z5282,Z2224,Z2224⟩,⟨(R u127 (R u95 Z3255 95) 127),(R (R Z5812 u117 117) u124 124),(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4303 u90 90),(R Z7650 u28 28),(R Z702 u94 94)⟩,⟨(R u95 Z1600 95),(R Z4943 u90 90),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R Z2427 u63 63),(R Z5387 u90 90),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3519,Z6246,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R Z6721 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z4568,Z938,Z938⟩,⟨Z1879,(R (R Z5082 u84 84) u90 90),Z1879,Z1879⟩,⟨Z2656,(R Z5540 u124 124),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z339 7),(R Z4029 u76 76),(R Z6961 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R (R Z4768 u76 76) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2076 104),(R Z5199 u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2911,Z5640,Z2911,Z2911⟩⟩,⟨⟨Z550,Z4199,Z7409,Z550⟩,⟨Z1375,(R (R Z4872 u76 76) u117 117),Z1375,Z1375⟩,⟨Z2246,(R Z5321 u90 90),Z2246,Z2246⟩,⟨Z3352,(R Z5860 u124 124),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),Z4346,(R Z7757 u28 28),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z4962 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2446 127),(R (R Z5406 u90 90) u124 124),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3613,Z6342,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z6438,(R u1 Z15 1)⟩,⟨Z804,Z4394,Z804,Z804⟩,⟨(R u100 Z1753 100),(R Z4987 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2515 57),Z5435,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,Z6800,(R u71 (R u65 Z231 65) 71)⟩,⟨Z989,Z4654,Z989,Z989⟩,⟨(R u104 Z1953 104),(R (R Z5111 u84 84) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2684,Z5566,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z421 65),Z4084,Z7080,(R u65 Z421 65)⟩,⟨Z1203,(R (R (R Z4795 u76 76) u90 90) u117 117),Z1203,Z1203⟩,⟨Z2145,Z5229,Z2145,Z2145⟩,⟨(R u121 Z2961 121),(R Z5750 u124 124),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z635,(R Z4260 u90 90),Z7520,Z635⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z4905 u84 84) u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5345 u90 90),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,Z6042,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,Z6526,(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4447,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1799 100),Z5037,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2589,Z5481,Z2589,Z2589⟩⟩,⟨⟨Z296,(R (R Z3977 u76 76) u84 84),(R Z6847 u28 28),Z296⟩,⟨Z1077,(R (R Z4733 u76 76) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z5149 u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),Z5608,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z473,(R (R Z4126 u84 84) u90 90),Z7198,Z473⟩,⟨Z1235,(R Z4820 u76 76),Z1235,Z1235⟩,⟨Z2189,Z5263,Z2189,Z2189⟩,⟨(R u121 Z3058 121),(R Z5786 u124 124),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4284 u90 90),(R Z7591 u28 28),(R u30 Z669 30)⟩,⟨(R u95 Z1584 95),Z4929,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u126 Z2384 126),(R Z5374 u90 90),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3489,Z6138,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,Z6642,(R u65 Z65 65)⟩,⟨Z897,Z4532,Z897,Z897⟩,⟨(R u100 Z1859 100),(R Z5067 u84 84),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2632,Z5512,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),(R Z4006 u76 76),Z6898,(R u71 Z326 71)⟩,⟨Z1115,(R (R Z4754 u76 76) u84 84),Z1115,Z1115⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5178 u84 84),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z2860 127),Z5626,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z519,(R Z4170 u84 84),Z7288,Z519⟩,⟨Z1296,(R (R Z4857 u76 76) u124 124),Z1296,Z1296⟩,⟨Z2230,Z5300,Z2230,Z2230⟩,⟨Z3317,(R Z5819 u117 117),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4308 u90 90) u124 124),(R Z7690 u28 28),(R u7 Z707 7)⟩,⟨(R u95 Z1637 95),(R Z4947 u90 90),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2431,(R Z5392 u90 90),Z2431,Z2431⟩,⟨Z3547,Z6270,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R Z6738 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,(R Z4584 u124 124),Z954,Z954⟩,⟨Z1897,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1897,Z1897⟩,⟨Z2660,Z5546,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z362 71),(R Z4040 u76 76),Z6980,(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z4775 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z5203 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2923 104),(R Z5645 u124 124),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z557,Z4211,(R Z7446 u28 28),Z557⟩,⟨(R u95 Z1384 95),(R (R Z4879 u76 76) u117 117),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2254,(R (R Z5325 u90 90) u124 124),Z2254,Z2254⟩,⟨Z3359,Z5954,Z3359,Z3359⟩⟩,⟨⟨Z758,(R Z4356 u117 117),(R Z7766 u28 28),Z758⟩,⟨Z1712,Z4969,Z1712,Z1712⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5412 u90 90) u117 117),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3633,Z6358,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R Z6454 u28 28),(R u65 Z19 65)⟩,⟨Z808,Z4403,Z808,Z808⟩,⟨Z1758,Z5012,Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z5439 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,Z3861,(R Z6808 u28 28),Z267⟩,⟨Z1044,(R Z4668 u124 124),Z1044,Z1044⟩,⟨Z1959,(R Z5117 u84 84),Z1959,Z1959⟩,⟨Z2693,(R Z5570 u124 124),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z428 65),Z4094,(R Z7097 u28 28),(R u65 Z428 65)⟩,⟨Z1212,(R Z4802 u76 76),Z1212,Z1212⟩,⟨(R Z2160 u58 58),(R Z5233 u124 124),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5759 u124 124),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z646,(R Z4264 u90 90),(R Z7527 u28 28),Z646⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z4911 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2330,(R Z5349 u90 90),Z2330,Z2330⟩,⟨Z3430,Z6058,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,(R Z6554 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z4454 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1847 100),(R Z5043 u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2602,Z5489,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z306 7),(R Z3984 u76 76),Z6884,(R u7 Z306 7)⟩,⟨Z1082,(R Z4738 u76 76),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5154 u84 84),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z2821 u117 117),Z5612,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4138 u84 84),(R Z7217 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u57 Z1250 57),(R Z4828 u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2200,Z5269,Z2200,Z2200⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5794 u124 124),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z683,(R Z4292 u90 90),(R Z7596 u28 28),Z683⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z4933 u117 117),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u126 Z2391 126),(R (R Z5378 u90 90) u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,Z6174,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,Z6666,(R u65 Z69 65)⟩,⟨(R Z913 u84 84),(R Z4548 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5073 u84 84) u90 90),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2645,Z5516,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z330 71),(R Z4014 u76 76),(R Z6922 u28 28),(R u71 Z330 71)⟩,⟨(R Z1124 u94 94),(R (R Z4759 u76 76) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R Z5185 u84 84) u124 124),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2878,(R Z5630 u124 124),Z2878,Z2878⟩⟩,⟨⟨Z538,(R Z4180 u84 84),Z7303,Z538⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z4862 u76 76),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2237,(R Z5310 u124 124),Z2237,Z2237⟩,⟨Z3322,Z5838,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),Z4318,(R Z7696 u28 28),(R u7 Z720 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z4952,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 Z2435 127),(R Z5397 u90 90),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3568,Z6298,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z162,Z3825,(R Z6754 u28 28),Z162⟩,⟨(R Z967 u84 84),Z4600,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5096 u84 84),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2664,Z5551,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z366 71),(R Z4051 u84 84),(R Z6999 u28 28),(R u71 Z366 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4781 u76 76),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2112 121),Z5208,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),Z5708,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4226,(R Z7451 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z4884 u76 76),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2264 u36 36),(R Z5331 u90 90),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3376,Z5978,Z3376,Z3376⟩⟩,⟨⟨Z771,(R Z4364 u124 124),Z771,Z771⟩,⟨Z1730,Z4973,Z1730,Z1730⟩,⟨(R u104 Z2482 104),Z5421,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3644,Z6378,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z6402,(R u1 Z4 1)⟩,⟨Z780,Z4383,Z780,Z780⟩,⟨(R u100 Z1740 100),Z4980,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2493,Z5426,Z2493,Z2493⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3830,(R Z6783 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z974,Z4627,Z974,Z974⟩,⟨Z1931,(R Z5104 u84 84),Z1931,Z1931⟩,⟨Z2670,(R Z5557 u124 124),Z2670,Z2670⟩⟩,⟨⟨Z387,(R Z4059 u90 90),Z7051,Z387⟩,⟨Z1182,(R (R Z4788 u76 76) u90 90),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z5220 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2949 121),Z5727,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z621,Z4244,Z7497,Z621⟩,⟨Z1447,(R Z4891 u76 76),Z1447,Z1447⟩,⟨(R u100 Z2273 100),(R (R Z5336 u90 90) u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3388,Z6006,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,Z6490,(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4415 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u36 36),Z5018,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2560,Z5473,Z2560,Z2560⟩⟩,⟨⟨Z288,Z3868,Z6837,Z288⟩,⟨Z1060,(R Z4696 u117 117),Z1060,Z1060⟩,⟨(R u104 Z1966 104),(R Z5122 u84 84),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2735,(R Z5579 u124 124),Z2735,Z2735⟩⟩,⟨⟨Z443,(R Z4107 u117 117),(R Z7133 u28 28),Z443⟩,⟨Z1228,(R (R Z4809 u76 76) u117 117),Z1228,Z1228⟩,⟨Z2177,Z5240,Z2177,Z2177⟩,⟨(R u57 Z3022 57),Z5771,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z653,(R Z4276 u90 90),(R Z7568 u28 28),Z653⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z4918 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2344 u125 125),(R Z5366 u90 90),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,Z6094,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z6606,(R u1 Z42 1)⟩,⟨Z875,(R Z4462 u124 124),Z875,Z875⟩,⟨(R u100 Z1852 100),(R Z5049 u124 124),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2611,(R Z5497 u124 124),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z318 71),(R Z3993 u76 76),Z6889,(R u71 Z318 71)⟩,⟨(R Z1099 u54 54),(R Z4745 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2019 71),(R Z5162 u84 84),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2838,Z5618,Z2838,Z2838⟩⟩,⟨⟨Z496,(R Z4152 u84 84),(R Z7250 u28 28),Z496⟩,⟨(R u121 Z1276 121),(R (R Z4834 u76 76) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,Z5277,Z2219,Z2219⟩,⟨(R u126 Z3207 126),Z5804,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z696,(R (R Z4299 u90 90) u117 117),Z7641,Z696⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z4939 u90 90),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2402,(R Z5384 u90 90),Z2402,Z2402⟩,⟨Z3512,Z6206,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3799,Z6702,(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z4564,Z919,Z919⟩,⟨Z1874,(R (R Z5079 u84 84) u90 90),Z1874,Z1874⟩,⟨Z2651,Z5534,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z335 7),(R Z4026 u76 76),Z6942,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5195 u90 90),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z5636 u124 124),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z545,(R Z4191 u90 90),(R Z7358 u28 28),Z545⟩,⟨Z1369,(R Z4868 u76 76),Z1369,Z1369⟩,⟨Z2242,(R Z5318 u90 90),Z2242,Z2242⟩,⟨Z3337,Z5854,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),Z4338,(R Z7753 u28 28),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z4958,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2441 127),(R Z5403 u90 90),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3579,Z6322,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,Z6422,(R u1 Z12 1)⟩,⟨Z798,Z4389,Z798,Z798⟩,⟨(R u100 Z1749 100),Z4984,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2507,Z5432,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,Z6794,(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,Z4650,Z982,Z982⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5108 u84 84),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2677,(R Z5562 u117 117),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),Z4070,(R Z7072 u28 28),(R u1 Z398 1)⟩,⟨Z1197,(R (R Z4792 u76 76) u90 90),Z1197,Z1197⟩,⟨Z2131,Z5226,Z2131,Z2131⟩,⟨(R u121 Z2955 121),Z5744,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,(R Z4256 u90 90),Z7510,Z629⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R Z4899 u76 76) u117 117) u124 124),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2306,(R Z5342 u90 90),Z2306,Z2306⟩,⟨Z3415,Z6026,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,Z6510,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4440,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1794 100),(R Z5027 u124 124),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2584 u58 58),(R Z5477 u117 117),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z293,Z3918,(R Z6844 u28 28),Z293⟩,⟨(R Z1074 u117 117),(R Z4711 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R Z5143 u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5598,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z459,(R Z4116 u124 124),Z7176,Z459⟩,⟨Z1232,(R Z4816 u76 76),Z1232,Z1232⟩,⟨Z2186,Z5244,Z2186,Z2186⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z5777 u124 124),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4280 u90 90),Z7587,(R u30 Z658 30)⟩,⟨(R u95 Z1581 95),Z4923,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u126 Z2377 126),(R Z5370 u90 90),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3471,Z6114,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,Z6626,(R u65 Z62 65)⟩,⟨Z882,Z4515,Z882,Z882⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5059 u84 84),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2620,(R Z5506 u124 124),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),(R Z3998 u76 76),Z6894,(R u71 Z322 71)⟩,⟨Z1108,(R (R Z4749 u76 76) u124 124),Z1108,Z1108⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5170 u84 84) u124 124),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u127 Z2856 127),Z5622,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z515,(R Z4162 u84 84),(R Z7255 u28 28),Z515⟩,⟨(R Z1282 u90 90),(R Z4852 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2225,(R Z5283 u124 124),Z2225,Z2225⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z5814 u124 124),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4304 u90 90),(R Z7651 u28 28),(R Z703 u94 94)⟩,⟨Z1606,(R Z4944 u90 90),Z1606,Z1606⟩,⟨Z2428,(R (R Z5388 u90 90) u124 124),Z2428,Z2428⟩,⟨Z3521,Z6250,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,Z6731,(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z4570,Z940,Z940⟩,⟨Z1885,(R (R Z5083 u84 84) u90 90),Z1885,Z1885⟩,⟨Z2657,Z5542,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z340 7),(R Z4030 u76 76),Z6969,(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z4770 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2080 104),(R Z5200 u90 90),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u104 Z2914 104),(R Z5641 u124 124),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z551,Z4200,(R Z7413 u28 28),Z551⟩,⟨Z1376,(R Z4873 u76 76),Z1376,Z1376⟩,⟨Z2248,(R Z5322 u90 90),Z2248,Z2248⟩,⟨Z3353,(R (R Z5864 u117 117) u124 124),Z3353,Z3353⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4350,(R Z7763 u28 28),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1703 65),Z4963,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,(R (R Z5408 u90 90) u117 117),Z2449,Z2449⟩,⟨Z3619,Z6346,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z6442,(R u1 Z16 1)⟩,⟨(R Z805 u76 76),Z4396,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1754 100),Z4988,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2516 57),Z5436,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,Z6804,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z992 u28 28),(R Z4658 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u104 Z1954 104),(R Z5112 u84 84),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2689 u36 36),Z5567,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u65 Z422 65),Z4086,Z7083,(R u65 Z422 65)⟩,⟨Z1205,(R (R Z4796 u76 76) u90 90),Z1205,Z1205⟩,⟨Z2151,Z5230,Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z5754,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z638,(R Z4261 u90 90),(R Z7523 u28 28),Z638⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z4906 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5346 u90 90),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,Z6046,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R Z6538 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z4448,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,(R Z5038 u117 117),Z1817,Z1817⟩,⟨Z2590,Z5483,Z2590,Z2590⟩⟩,⟨⟨Z298,(R (R Z3978 u76 76) u84 84),Z6861,Z298⟩,⟨(R u30 Z1078 30),(R Z4734 u76 76),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1996 7),(R Z5150 u84 84),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),Z5609,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,(R (R Z4127 u84 84) u90 90),Z7200,Z484⟩,⟨(R u57 Z1239 57),(R (R Z4822 u76 76) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z5265,Z2194,Z2194⟩,⟨(R u121 Z3059 121),Z5789,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z679,(R Z4286 u90 90),(R Z7593 u28 28),Z679⟩,⟨(R u95 Z1585 95),Z4930,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u126 Z2386 126),(R Z5375 u90 90),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3491,Z6142,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z6646,(R u65 Z66 65)⟩,⟨Z909,(R Z4539 u117 117),Z909,Z909⟩,⟨(R u100 Z1860 100),(R Z5068 u84 84),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2635,Z5513,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z327 71),(R Z4010 u76 76),Z6899,(R u71 Z327 71)⟩,⟨Z1118,(R (R Z4755 u76 76) u84 84),Z1118,Z1118⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5180 u84 84),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2868 127),Z5627,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z531,(R Z4172 u84 84),Z7295,Z531⟩,⟨(R u30 Z1305 30),(R Z4859 u76 76),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2233,(R Z5301 u124 124),Z2233,Z2233⟩,⟨Z3318,(R Z5830 u124 124),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),Z4314,(R Z7691 u28 28),(R u7 Z710 7)⟩,⟨(R u95 Z1638 95),(R (R Z4948 u90 90) u117 117),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2432,(R (R Z5393 u90 90) u117 117),Z2432,Z2432⟩,⟨Z3550,Z6278,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z6744,Z141⟩,⟨Z958,Z4594,Z958,Z958⟩,⟨Z1899,(R Z5089 u84 84),Z1899,Z1899⟩,⟨Z2661,(R Z5547 u117 117),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4042 u76 76) u124 124),(R Z6982 u28 28),(R u71 Z363 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4777 u76 76),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u57 Z2091 57),(R (R Z5204 u90 90) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2926 u128 128),(R Z5647 u117 117),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z559,Z4212,(R Z7447 u28 28),Z559⟩,⟨(R u95 Z1386 95),(R Z4880 u76 76),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2255,(R Z5327 u90 90),Z2255,Z2255⟩,⟨Z3372,Z5958,Z3372,Z3372⟩⟩,⟨⟨Z761,Z4358,(R Z7767 u28 28),Z761⟩,⟨Z1718,Z4970,Z1718,Z1718⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z5413 u90 90) u117 117) u124 124),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3635,(R Z6362 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,Z6462,(R u65 Z20 65)⟩,⟨(R Z809 u76 76),Z4404,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,Z5013,Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z5440,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z3862,Z6816,Z268⟩,⟨Z1046,(R Z4679 u117 117),Z1046,Z1046⟩,⟨Z1960,(R Z5118 u84 84),Z1960,Z1960⟩,⟨(R u100 Z2695 100),Z5572,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z430 65),Z4096,Z7107,(R u65 Z430 65)⟩,⟨Z1217,(R Z4804 u76 76),Z1217,Z1217⟩,⟨(R (R Z2161 u46 46) u58 58),Z5236,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z5762,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z647,(R Z4271 u90 90),(R Z7529 u28 28),Z647⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z4914 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2332,(R (R Z5350 u90 90) u124 124),Z2332,Z2332⟩,⟨Z3437,(R Z6062 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,(R Z6558 u28 28),(R u1 Z38 1)⟩,⟨Z859,(R Z4455 u117 117),Z859,Z859⟩,⟨(R u100 Z1848 100),Z5044,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2605,(R Z5492 u124 124),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3985 u76 76) u90 90),Z6885,(R u7 Z308 7)⟩,⟨(R u30 Z1087 30),(R Z4741 u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5155 u84 84) u124 124),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2825,(R Z5613 u117 117),Z2825,Z2825⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4140 u84 84),Z7220,(R (R Z490 u76 76) u90 90)⟩,⟨(R u57 Z1251 57),(R Z4829 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2204,Z5270,Z2204,Z2204⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z5796,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z687,(R Z4294 u90 90),Z7621,Z687⟩,⟨(R u95 Z1590 95),Z4934,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u126 Z2393 126),(R Z5379 u90 90),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,Z6178,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,Z6670,(R u65 Z70 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4554,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1864 100),(R (R Z5074 u84 84) u90 90),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2646,(R Z5517 u117 117),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),(R Z4015 u76 76),Z6926,(R u71 Z331 71)⟩,⟨(R Z1126 u94 94),(R (R Z4760 u76 76) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2885,Z5632,Z2885,Z2885⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4182 u84 84) u124 124),Z7320,(R Z540 u76 76)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z4863 u76 76),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2238,(R Z5313 u90 90),Z2238,Z2238⟩,⟨Z3323,Z5840,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),Z4320,(R Z7746 u28 28),(R u7 Z723 7)⟩,⟨Z1659,Z4953,Z1659,Z1659⟩,⟨(R u127 Z2437 127),(R Z5398 u90 90),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3569,Z6302,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,Z6760,(R Z163 u36 36)⟩,⟨(R Z968 u84 84),Z4602,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1921 u117 117),(R Z5097 u84 84),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2665,Z5552,Z2665,Z2665⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4052 u84 84),(R Z7000 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1171 71),(R (R Z4782 u76 76) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z5209,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),Z5710,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4231,Z7466,(R Z572 u28 28)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z4885 u76 76) u117 117),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2266 u36 36),(R Z5332 u90 90),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3382,Z5986,Z3382,Z3382⟩⟩,⟨⟨Z774,Z4370,Z774,Z774⟩,⟨Z1732,Z4974,Z1732,Z1732⟩,⟨(R u104 Z2485 104),Z5422,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3645,Z6386,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z6406,(R u1 Z5 1)⟩,⟨Z787,Z4384,Z787,Z787⟩,⟨(R u100 Z1741 100),Z4981,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u104 Z2495 104),(R Z5427 u117 117),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z194,Z3831,Z6789,Z194⟩,⟨Z976,Z4640,Z976,Z976⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5105 u84 84),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2671,Z5559,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z389 1),(R Z4060 u90 90),(R Z7058 u28 28),(R u1 Z389 1)⟩,⟨Z1189,(R (R Z4789 u76 76) u90 90),Z1189,Z1189⟩,⟨(R u121 Z2125 121),Z5222,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2951 121),(R Z5728 u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z625,(R Z4248 u124 124),Z7499,Z625⟩,⟨(R u30 Z1452 30),(R (R Z4892 u76 76) u124 124),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u100 Z2279 100),(R Z5337 u90 90),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3390,Z6014,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R Z6494 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),(R Z4416 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1790 u36 36),(R Z5019 u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2576,Z5474,Z2576,Z2576⟩⟩,⟨⟨Z289,Z3875,(R Z6840 u28 28),Z289⟩,⟨Z1070,Z4700,Z1070,Z1070⟩,⟨Z1968,(R (R Z5123 u84 84) u117 117),Z1968,Z1968⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5581 u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z452,(R Z4108 u117 117),(R Z7134 u28 28),Z452⟩,⟨(R Z1229 u84 84),(R Z4810 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2180,Z5241,Z2180,Z2180⟩,⟨(R u57 Z3032 57),(R Z5772 u124 124),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,(R Z4277 u90 90),(R Z7578 u28 28),Z654⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z4919 u84 84) u124 124),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2345 u125 125),(R Z5367 u90 90),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3446,Z6098,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z6614,(R u1 Z43 1)⟩,⟨Z877,(R Z4463 u124 124),Z877,Z877⟩,⟨(R u100 Z1853 100),(R (R Z5052 u117 117) u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2612,Z5500,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z319 71),(R Z3994 u76 76),Z6890,(R u71 Z319 71)⟩,⟨Z1103,(R Z4746 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R (R Z5163 u84 84) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2847 u63 63),Z5619,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z499,(R Z4154 u84 84),(R Z7251 u28 28),Z499⟩,⟨(R u121 Z1277 121),(R Z4835 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2220,Z5278,Z2220,Z2220⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5805 u124 124),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4300 u90 90) u117 117),(R Z7645 u28 28),(R Z699 u94 94)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z4941 u90 90),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2423,(R Z5385 u90 90),Z2423,Z2423⟩,⟨Z3515,Z6218,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3800,Z6710,(R u7 (R u1 Z99 1) 7)⟩,⟨Z922,Z4566,Z922,Z922⟩,⟨Z1876,(R (R Z5080 u84 84) u90 90),Z1876,Z1876⟩,⟨Z2652,Z5535,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z336 7),(R Z4027 u76 76),(R Z6949 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R (R Z4765 u76 76) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5197 u90 90),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2907 104),Z5638,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z547,(R Z4192 u90 90),(R Z7360 u28 28),Z547⟩,⟨(R u95 Z1372 95),(R Z4869 u76 76),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2243,(R Z5319 u90 90),Z2243,Z2243⟩,⟨Z3339,(R Z5855 u124 124),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),Z4340,(R Z7755 u28 28),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z4959,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2443 127),(R (R Z5404 u90 90) u117 117),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3591,Z6326,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,Z6426,(R u1 Z13 1)⟩,⟨Z799,Z4391,Z799,Z799⟩,⟨(R u100 Z1750 100),Z4985,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2509 57),Z5433,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3839,Z6795,(R u7 (R u1 Z207 1) 7)⟩,⟨Z983,Z4651,Z983,Z983⟩,⟨(R u104 Z1951 104),(R Z5109 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2679,Z5563,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z415 65),Z4072,Z7076,(R u65 Z415 65)⟩,⟨Z1200,(R (R Z4793 u76 76) u90 90),Z1200,Z1200⟩,⟨Z2136,Z5227,Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z5745 u124 124),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,(R Z4258 u90 90),(R Z7512 u28 28),Z631⟩,⟨(R u95 Z1484 95),(R (R Z4901 u76 76) u124 124),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2310,(R Z5343 u90 90),Z2310,Z2310⟩,⟨Z3417,Z6030,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,Z6518,(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4442,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1796 100),Z5030,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5478,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z294,(R Z3974 u76 76),(R Z6845 u28 28),Z294⟩,⟨(R Z1075 u117 117),(R Z4712 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5146 u84 84) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),Z5602,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z461,(R Z4123 u84 84),(R Z7178 u28 28),Z461⟩,⟨(R Z1233 u84 84),(R Z4817 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2187,(R Z5245 u124 124),Z2187,Z2187⟩,⟨(R u127 (R u121 Z3056 121) 127),Z5780,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z663,(R Z4282 u90 90),(R Z7589 u28 28),Z663⟩,⟨(R u95 Z1582 95),Z4924,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u126 Z2380 126),(R (R Z5371 u90 90) u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3472,Z6126,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z6630,(R u65 Z63 65)⟩,⟨Z885,Z4526,Z885,Z885⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5060 u84 84),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2623,Z5510,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z324 71),(R Z3999 u76 76),Z6895,(R u71 Z324 71)⟩,⟨Z1112,(R (R Z4751 u76 76) u84 84),Z1112,Z1112⟩,⟨(R u104 Z2058 104),(R Z5175 u84 84),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2858,(R Z5623 u124 124),Z2858,Z2858⟩⟩,⟨⟨Z517,(R Z4166 u84 84),(R Z7256 u28 28),Z517⟩,⟨(R u30 Z1293 30),(R Z4854 u76 76),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2226,Z5286,Z2226,Z2226⟩,⟨(R u127 (R u95 Z3257 95) 127),Z5817,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4306 u90 90) u124 124),Z7676,(R Z704 u94 94)⟩,⟨(R u30 Z1620 30),(R Z4945 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2429,(R Z5390 u90 90),Z2429,Z2429⟩,⟨Z3534,(R Z6254 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,Z6733,(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z4580,Z942,Z942⟩,⟨Z1893,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1893,Z1893⟩,⟨Z2658,Z5543,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4036 u76 76) u117 117),(R Z6972 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z4771 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5201 u90 90),Z2083,Z2083⟩,⟨(R u104 Z2916 104),(R Z5643 u117 117),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z553,Z4203,(R Z7434 u28 28),Z553⟩,⟨(R u95 Z1378 95),(R (R Z4874 u76 76) u124 124),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2249,(R (R Z5323 u90 90) u117 117),Z2249,Z2249⟩,⟨Z3355,(R Z5866 u124 124),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),Z4352,(R Z7764 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z4964 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R Z5409 u90 90),Z2454,Z2454⟩,⟨Z3620,Z6350,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,Z6446,(R u1 Z17 1)⟩,⟨(R Z806 u76 76),Z4399,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1755,(R Z4989 u124 124),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z5437,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,Z6805,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z4662,Z1023,Z1023⟩,⟨Z1955,(R (R Z5113 u84 84) u124 124),Z1955,Z1955⟩,⟨(R Z2690 u36 36),(R Z5568 u117 117),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u65 Z424 65),Z4088,Z7084,(R u65 Z424 65)⟩,⟨Z1207,(R (R (R Z4797 u76 76) u90 90) u124 124),Z1207,Z1207⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5231 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z5755,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,(R Z4262 u90 90),(R Z7524 u28 28),Z641⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z4907 u84 84),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5347 u90 90),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,Z6050,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R Z6542 u28 28),Z35⟩,⟨(R u65 Z853 65),Z4450,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5040 u124 124),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2596,(R Z5486 u124 124),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3980 u76 76) u84 84),Z6879,(R u7 Z304 7)⟩,⟨Z1079,(R (R Z4735 u76 76) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5151 u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),Z5610,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4128 u84 84) u90 90),(R Z7205 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u57 Z1242 57),(R Z4823 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R Z5266 u124 124),Z2196,Z2196⟩,⟨(R u121 Z3060 121),Z5790,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z680,(R Z4287 u90 90),(R Z7594 u28 28),Z680⟩,⟨(R u127 (R u95 Z1586 95) 127),Z4931,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u126 Z2388 126),(R Z5376 u90 90),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,Z6154,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,Z6650,(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4543,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5070 u84 84),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2642,Z5514,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z328 71),(R Z4012 u76 76),Z6900,(R u71 Z328 71)⟩,⟨Z1121,(R (R Z4757 u76 76) u84 84),Z1121,Z1121⟩,⟨(R u104 Z2064 104),(R (R Z5181 u84 84) u124 124),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2869 127),(R Z5628 u117 117),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z532,(R (R Z4176 u84 84) u117 117),(R Z7297 u28 28),Z532⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4860 u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2234,Z5304,Z2234,Z2234⟩,⟨Z3319,(R (R Z5833 u117 117) u124 124),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4315,(R Z7693 u28 28),(R u7 Z714 7)⟩,⟨(R u95 Z1640 95),(R Z4949 u90 90),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u127 Z2433 127),(R Z5394 u90 90),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3559,Z6286,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z155,Z3823,Z6746,Z155⟩,⟨(R Z964 u84 84),Z4596,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,(R Z5092 u84 84),Z1902,Z1902⟩,⟨Z2662,Z5548,Z2662,Z2662⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4044 u76 76) u124 124),Z6990,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1165 71),(R Z4779 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R Z5205 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2939 57),(R (R Z5648 u117 117) u124 124),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z561,Z4214,(R Z7449 u28 28),Z561⟩,⟨Z1391,(R (R Z4881 u76 76) u124 124),Z1391,Z1391⟩,⟨Z2258,(R Z5329 u90 90),Z2258,Z2258⟩,⟨Z3373,Z5970,Z3373,Z3373⟩⟩,⟨⟨Z765,Z4360,(R Z7768 u28 28),Z765⟩,⟨Z1720,Z4971,Z1720,Z1720⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z5415 u90 90) u124 124),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3641,Z6370,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z6466,(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R Z4407 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1765,Z5015,Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R Z5441 u124 124),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z3863,Z6817,Z269⟩,⟨Z1047,Z4683,Z1047,Z1047⟩,⟨(R u104 Z1962 104),(R Z5119 u84 84),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u100 Z2698 100),(R Z5573 u117 117),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u65 Z431 65),Z4099,(R Z7118 u28 28),(R u65 Z431 65)⟩,⟨Z1222,(R Z4805 u76 76),Z1222,Z1222⟩,⟨(R (R Z2162 u46 46) u58 58),Z5237,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3018,(R Z5766 u124 124),Z3018,Z3018⟩⟩,⟨⟨Z649,(R Z4272 u90 90),(R Z7530 u28 28),Z649⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z4915 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2334,(R Z5363 u90 90),Z2334,Z2334⟩,⟨Z3439,Z6070,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R Z6562 u28 28),(R u1 Z39 1)⟩,⟨Z864,(R Z4456 u117 117),Z864,Z864⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5045 u124 124),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2607,Z5494,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3986 u76 76) u90 90),Z6886,(R u7 Z315 7)⟩,⟨Z1088,(R Z4742 u76 76),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5157 u84 84),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2826,Z5614,Z2826,Z2826⟩⟩,⟨⟨(R Z491 u90 90),(R Z4147 u84 84),Z7225,(R Z491 u90 90)⟩,⟨(R u57 Z1254 57),(R Z4831 u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,(R Z5273 u117 117),Z2207,Z2207⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5798 u117 117),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z689,(R Z4295 u90 90),Z7628,Z689⟩,⟨(R u95 Z1591 95),(R Z4935 u124 124),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u126 Z2394 126),(R (R Z5380 u90 90) u124 124),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,Z6190,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,Z6690,(R u65 Z71 65)⟩,⟨(R Z915 u90 90),Z4556,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1868 100),(R (R Z5075 u84 84) u90 90),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2647,Z5518,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z332 71),(R Z4018 u76 76),Z6928,(R u71 Z332 71)⟩,⟨(R Z1127 u94 94),(R (R Z4761 u76 76) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2070 104),(R (R Z5190 u84 84) u124 124),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z5633,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4184 u84 84) u124 124),(R Z7322 u28 28),(R Z541 u76 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z4864 u76 76) u117 117),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2239,(R Z5314 u90 90),Z2239,Z2239⟩,⟨Z3326,(R Z5841 u124 124),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),Z4326,(R Z7750 u28 28),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z4955,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,(R (R Z5399 u90 90) u117 117),Z2438,Z2438⟩,⟨Z3572,Z6306,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3827,Z6762,(R Z164 u36 36)⟩,⟨Z969,(R Z4614 u124 124),Z969,Z969⟩,⟨(R Z1922 u117 117),(R Z5099 u84 84),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2666,Z5553,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z368 71),Z4055,Z7038,(R u71 Z368 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z4784 u76 76) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2117 121),Z5212,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),(R Z5715 u124 124),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,Z4232,Z7484,Z599⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z4886 u76 76),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R Z2267 u36 36),(R Z5333 u90 90),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3384,(R Z5990 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z776,Z4371,Z776,Z776⟩,⟨(R Z1734 u36 36),(R Z4975 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2487,Z5423,Z2487,Z2487⟩,⟨Z3647,Z6390,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z6410 u28 28),(R u1 Z6 1)⟩,⟨Z788,Z4386,Z788,Z788⟩,⟨Z1743,Z4982,Z1743,Z1743⟩,⟨(R u104 Z2498 104),Z5428,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,Z6791,(R u7 (R u1 Z195 1) 7)⟩,⟨Z977,(R Z4642 u124 124),Z977,Z977⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5106 u84 84),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2673,Z5560,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z392 1),Z4062,Z7062,(R u1 Z392 1)⟩,⟨Z1193,(R (R Z4790 u76 76) u90 90),Z1193,Z1193⟩,⟨(R u121 Z2126 121),Z5224,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),(R Z5736 u124 124),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z626,(R Z4254 u90 90),Z7500,Z626⟩,⟨(R u30 Z1453 30),(R Z4895 u76 76),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5338 u90 90) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3412,Z6018,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,Z6502,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4434,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5022,Z1791,Z1791⟩,⟨(R (R Z2581 u54 54) u58 58),Z5475,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z290,Z3881,(R Z6841 u28 28),Z290⟩,⟨(R Z1072 u117 117),(R Z4702 u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1975,(R Z5124 u84 84),Z1975,Z1975⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5582 u117 117) u124 124),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z453,Z4112,(R Z7135 u28 28),Z453⟩,⟨(R Z1230 u84 84),(R Z4813 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2183,Z5242,Z2183,Z2183⟩,⟨(R u57 Z3033 57),Z5774,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4278 u90 90),Z7584,(R u30 Z655 30)⟩,⟨(R u30 Z1521 30),(R Z4921 u90 90),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2346 u125 125),(R Z5368 u90 90),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3469,Z6102,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z6618,(R u1 Z44 1)⟩,⟨Z879,(R Z4464 u124 124),Z879,Z879⟩,⟨(R u100 Z1854 100),(R Z5054 u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2613,(R Z5501 u124 124),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),(R Z3996 u76 76),(R Z6891 u28 28),(R u71 Z320 71)⟩,⟨Z1105,(R (R Z4747 u76 76) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z5167 u84 84),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z5620,Z2848,Z2848⟩⟩,⟨⟨Z503,(R Z4158 u84 84),(R Z7253 u28 28),Z503⟩,⟨(R u121 Z1279 121),(R (R Z4836 u76 76) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z5281 u117 117),Z2222,Z2222⟩,⟨(R u127 Z3254 127),(R Z5809 u124 124),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4301 u90 90),(R Z7648 u28 28),(R Z701 u94 94)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z4942 u90 90),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2426 u63 63),(R (R Z5386 u90 90) u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3517,Z6226,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,Z6713,(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4567,Z926,Z926⟩,⟨Z1877,(R (R Z5081 u84 84) u90 90),Z1877,Z1877⟩,⟨Z2655,Z5539,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),(R Z4028 u76 76),Z6957,(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5198 u90 90),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u104 Z2910 104),(R Z5639 u117 117),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z548,Z4194,(R Z7401 u28 28),Z548⟩,⟨(R u95 Z1373 95),(R Z4870 u76 76),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2245,(R Z5320 u90 90),Z2245,Z2245⟩,⟨Z3351,(R (R Z5858 u117 117) u124 124),Z3351,Z3351⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4342,(R Z7756 u28 28),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1695 65),Z4961,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2444 127),(R Z5405 u90 90),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3603,Z6334,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,Z6434,(R u1 Z14 1)⟩,⟨Z800,Z4392,Z800,Z800⟩,⟨(R u100 Z1752 100),Z4986,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2512 57),Z5434,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R Z6796 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z986,Z4652,Z986,Z986⟩,⟨(R u104 Z1952 104),(R Z5110 u84 84),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2681,(R Z5564 u124 124),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z418 65),Z4080,Z7078,(R u65 Z418 65)⟩,⟨Z1201,(R (R Z4794 u76 76) u90 90),Z1201,Z1201⟩,⟨Z2140,Z5228,Z2140,Z2140⟩,⟨(R u121 Z2957 121),(R (R Z5748 u117 117) u124 124),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,(R Z4259 u90 90),Z7518,Z632⟩,⟨(R u95 Z1487 95),(R Z4904 u84 84),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5344 u90 90),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,Z6038,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,Z6522,(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4446,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1797 100),(R Z5032 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5479 u124 124),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z295,(R Z3976 u76 76),(R Z6846 u28 28),Z295⟩,⟨Z1076,(R (R Z4716 u117 117) u124 124),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5148 u84 84),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2812 126),(R Z5606 u124 124),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z462,(R Z4124 u84 84),(R Z7192 u28 28),Z462⟩,⟨(R Z1234 u84 84),(R Z4819 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2188,Z5262,Z2188,Z2188⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z5781 u124 124),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4283 u90 90),(R Z7590 u28 28),(R u30 Z664 30)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z4927,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u126 Z2382 126),(R Z5373 u90 90),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3488,(R Z6130 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,Z6638,(R u65 Z64 65)⟩,⟨Z887,Z4531,Z887,Z887⟩,⟨(R u100 Z1858 100),(R Z5062 u84 84),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2629,Z5511,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z325 71),(R Z4000 u76 76),Z6897,(R u71 Z325 71)⟩,⟨Z1114,(R (R (R Z4752 u76 76) u84 84) u90 90),Z1114,Z1114⟩,⟨(R u104 Z2059 104),(R (R Z5176 u84 84) u124 124),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z2859 127),Z5625,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z518,(R Z4168 u84 84),Z7270,Z518⟩,⟨(R u30 Z1294 30),(R (R Z4855 u76 76) u117 117),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2228,(R Z5296 u124 124),Z2228,Z2228⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z5818,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z705,(R (R Z4307 u90 90) u124 124),(R Z7689 u28 28),Z705⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z4946 u90 90),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u127 Z2430 127),(R Z5391 u90 90),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3545,Z6262,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,Z6736,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z4582 u124 124),Z943,Z943⟩,⟨Z1894,(R (R Z5085 u84 84) u90 90),Z1894,Z1894⟩,⟨Z2659,Z5544,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z361 71),(R Z4038 u76 76),Z6976,(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z4774 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5202 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2920 104),Z5644,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z555,Z4210,(R Z7445 u28 28),Z555⟩,⟨(R u95 Z1379 95),(R Z4877 u76 76),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2252,(R Z5324 u90 90),Z2252,Z2252⟩,⟨Z3357,(R (R Z5869 u117 117) u124 124),Z3357,Z3357⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4354 u117 117),(R Z7765 u28 28),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1706,Z4966,Z1706,Z1706⟩,⟨Z2461,(R (R Z5410 u90 90) u124 124),Z2461,Z2461⟩,⟨Z3632,Z6354,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z6450,(R u1 Z18 1)⟩,⟨(R Z807 u76 76),Z4400,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1756,(R Z5008 u117 117),Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z5438,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z3860,Z6807,Z247⟩,⟨Z1032,(R Z4666 u124 124),Z1032,Z1032⟩,⟨Z1957,(R Z5116 u84 84),Z1957,Z1957⟩,⟨(R Z2692 u36 36),Z5569,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u65 Z427 65),Z4092,(R Z7085 u28 28),(R u65 Z427 65)⟩,⟨Z1210,(R Z4800 u76 76),Z1210,Z1210⟩,⟨(R (R Z2159 u46 46) u58 58),Z5232,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z5758,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z644,(R Z4263 u90 90),(R Z7525 u28 28),Z644⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z4908 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2321 u61 61),(R (R Z5348 u90 90) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,Z6054,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R Z6546 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4451,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1846 100),Z5042,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2599,Z5488,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z305 7),(R Z3982 u76 76),Z6883,(R u7 Z305 7)⟩,⟨(R u30 Z1081 30),(R Z4737 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5152 u84 84),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z2818 126),Z5611,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4136 u84 84),Z7213,(R Z488 u76 76)⟩,⟨(R u57 Z1248 57),(R (R Z4824 u76 76) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5268,Z2198,Z2198⟩,⟨(R (R Z3092 u58 58) u64 64),Z5793,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z682,(R Z4291 u90 90),(R Z7595 u28 28),Z682⟩,⟨(R u127 (R u95 Z1588 95) 127),Z4932,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u126 Z2390 126),(R Z5377 u90 90),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,Z6162,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,Z6658,(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4546 u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5071 u84 84) u124 124),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2643,Z5515,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z329 71),(R Z4013 u76 76),Z6920,(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),(R (R Z4758 u76 76) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5184 u84 84),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R Z2874 u117 117),Z5629,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z535,(R Z4178 u84 84),Z7301,Z535⟩,⟨Z1341,(R Z4861 u76 76),Z1341,Z1341⟩,⟨Z2236,(R (R Z5308 u117 117) u124 124),Z2236,Z2236⟩,⟨Z3321,(R Z5835 u124 124),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4316,(R Z7695 u28 28),(R u7 Z716 7)⟩,⟨Z1649,(R (R Z4950 u90 90) u124 124),Z1649,Z1649⟩,⟨Z2434,(R (R Z5395 u90 90) u124 124),Z2434,Z2434⟩,⟨Z3564,Z6294,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z158,Z3824,Z6749,Z158⟩,⟨(R Z966 u84 84),Z4598,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R Z5093 u84 84),Z1919,Z1919⟩,⟨Z2663,(R Z5549 u124 124),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z365 71),(R Z4050 u84 84),(R Z6994 u28 28),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R (R Z4780 u76 76) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R (R Z5206 u90 90) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R Z5650 u124 124),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z564,Z4222,(R Z7450 u28 28),Z564⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4883 u76 76),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2261,(R Z5330 u90 90),Z2261,Z2261⟩,⟨Z3375,Z5974,Z3375,Z3375⟩⟩,⟨⟨Z770,(R Z4362 u124 124),Z770,Z770⟩,⟨Z1729,Z4972,Z1729,Z1729⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5420,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3642,Z6374,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,Z6482,(R u65 Z22 65)⟩,⟨Z811,(R Z4408 u117 117),Z811,Z811⟩,⟨(R Z1787 u36 36),Z5016,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2548 121),(R Z5462 u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3864,(R Z6819 u28 28),Z270⟩,⟨Z1051,Z4684,Z1051,Z1051⟩,⟨(R u104 Z1963 104),(R Z5120 u84 84),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u100 Z2704 100),Z5574,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z436,Z4100,(R Z7129 u28 28),Z436⟩,⟨Z1223,(R Z4806 u76 76),Z1223,Z1223⟩,⟨Z2166,Z5238,Z2166,Z2166⟩,⟨(R u57 Z3020 57),Z5768,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z651,(R Z4274 u90 90),Z7555,Z651⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z4916 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2336,(R Z5364 u90 90),Z2336,Z2336⟩,⟨Z3441,Z6074,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z6566 u28 28),(R u1 Z40 1)⟩,⟨Z866,Z4458,Z866,Z866⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5047 u117 117),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2608,(R Z5495 u117 117),Z2608,Z2608⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3988 u76 76) u90 90),Z6887,(R u7 Z316 7)⟩,⟨(R u30 Z1090 30),(R Z4743 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2016 71),(R Z5158 u84 84),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2828,(R Z5615 u124 124),Z2828,Z2828⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4148 u84 84),(R Z7238 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1256,(R Z4832 u76 76),Z1256,Z1256⟩,⟨Z2212,Z5274,Z2212,Z2212⟩,⟨(R u126 Z3204 126),Z5799,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z691,(R Z4296 u90 90),Z7632,Z691⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z4937 u90 90),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2396,(R Z5382 u90 90),Z2396,Z2396⟩,⟨Z3506,(R Z6194 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3787,Z6694,Z87⟩,⟨(R (R Z916 u84 84) u90 90),Z4560,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5077 u84 84) u90 90),Z1871,Z1871⟩,⟨Z2648,(R Z5519 u124 124),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z333 71),(R Z4020 u76 76),(R Z6936 u28 28),(R u71 Z333 71)⟩,⟨(R Z1128 u94 94),(R (R Z4762 u76 76) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2071 104),(R Z5193 u90 90),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5634 u117 117),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4189 u90 90),Z7332,(R Z543 u76 76)⟩,⟨(R Z1365 u28 28),(R Z4865 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2240,(R Z5316 u90 90),Z2240,Z2240⟩,⟨Z3327,(R Z5845 u124 124),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z736 71),Z4330,(R Z7751 u28 28),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z4956,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2439 127),(R Z5400 u90 90),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3574,(R Z6310 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3828,Z6767,(R Z165 u36 36)⟩,⟨Z971,(R Z4616 u124 124),Z971,Z971⟩,⟨(R Z1923 u117 117),(R (R Z5100 u84 84) u124 124),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2667,Z5554,Z2667,Z2667⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4056,(R Z7043 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1174 71),(R (R Z4785 u76 76) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z5214,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z5718,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,(R Z4239 u117 117),Z7490,Z609⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z4887 u76 76) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2269,(R Z5334 u90 90),Z2269,Z2269⟩,⟨Z3385,Z5998,Z3385,Z3385⟩⟩,⟨⟨Z777,Z4372,Z777,Z777⟩,⟨(R Z1735 u36 36),Z4976,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u104 Z2489 104),Z5424,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3649,Z6394,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40468 ok40468)
