import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s42067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007677) (lf 57349) (lf 57349)) (node (lf 12819112095) (lf 1008923973335646294) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 117659958689846) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711885015) (lf 7231889363602151653384) (lf 16711885015) (lf 16711885015))) (node (node (lf 1155085) (lf 3522845) (lf 1155085) (lf 1155085)) (node (lf 819750800901554310) (lf 8265060165114212745244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 8486421118188385828936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345490649) (lf 7453277316283856453644) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 5570224147) (lf 3539277) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 1080969471201902632) (lf 16040583343) (lf 16040583343)) (node (lf 59928551710733) (lf 8486511196778003169364) (lf 59928551710733) (lf 59928551710733)) (node (lf 6778593321) (lf 7969714100451206758426) (lf 6778593321) (lf 6778593321))) (node (node (lf 12416458889) (lf 3539325) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925142) (lf 8412580083304722071596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 720652914447876108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796782) (lf 909828291610361904) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 1335429) (lf 3195139) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 15704342539) (lf 10805829789) (lf 10805829789)) (node (lf 5570601027) (lf 7379562422871689527354) (lf 5570601027) (lf 5570601027)) (node (lf 14966939803) (lf 7305766411889671651336) (lf 14966939803) (lf 14966939803))) (node (node (lf 918820095555379332) (lf 3309867) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816082665643) (lf 8486511165991677591580) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466157489772093574) (lf 123158724870216) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772475619) (lf 6125039689778361270292) (lf 15772475619) (lf 15772475619))) (node (node (lf 10537312403) (lf 3211609) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849709) (lf 1053954470104891432) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854107422429315212) (lf 8412724221582542372950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411962059) (lf 8781442900588476366880) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 102815008792731) (lf 131948911853579) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 8855355984270085161004) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641470535) (lf 101166210834470) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507124990128) (lf 999903583229689918) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671624773776) (lf 1026906483658653724) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55530505183301) (lf 8855464078357723643962) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810637) (lf 6272559594774731063308) (lf 1810637) (lf 1810637))) (node (node (lf 1695889) (lf 3522875) (lf 1695889) (lf 1695889)) (node (lf 11068316686594672508940) (lf 963864884028997672) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 729161) (lf 8265096220299510841420) (lf 729161) (lf 729161)) (node (lf 61029808365639) (lf 828750302432985110) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1237015) (lf 3457381) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 1117010363385823272) (lf 1466515) (lf 1466515)) (node (lf 14966972615) (lf 125359358771296) (lf 14966972615) (lf 14966972615)) (node (lf 7584194605) (lf 8191147093527231856678) (lf 7584194605) (lf 7584194605))) (node (node (lf 18143888187405) (lf 963872583899070522) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124061) (lf 8855464070661142249516) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068487) (lf 6124949611188743929864) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 8781623061066245931070) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1237127) (lf 3162391) (lf 1237127) (lf 1237127)) (node (lf 1876141) (lf 8412553052910864777244) (lf 1876141) (lf 1876141)) (node (lf 125908377215173) (lf 116561118134336) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321423) (lf 7453178237092054122508) (lf 15101321423) (lf 15101321423))) (node (node (lf 3288604689) (lf 3342661) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1080963973643681832) (lf 7449485359) (lf 7449485359)) (node (lf 99740291179273090748661770) (lf 8855464088253328293964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 8781442895090918227990) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805764245) (lf 3506547) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957911) (lf 15435874344) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396716473472877395984) (lf 9150666049822886068324) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 62129856929895) (lf 7969885243834116915238) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 990879889489084556) (lf 1008916274136809483) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691405471) (lf 7896107283534492270646) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526426882121) (lf 828747002958528520) (lf 66526426882121) (lf 66526426882121)) (lf 16577781975)))) (node (node (node (node (lf 548869) (lf 2105565) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 1035951068658057312) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 123157516910646) (lf 141300197744817) (lf 141300197744817)) (node (lf 14564368585) (lf 828759097586614280) (lf 14564368585) (lf 14564368585))) (node (node (lf 81000834017446539126980612) (lf 3277089) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 112160655638556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497987) (lf 112163608428616) (lf 118210990497987) (lf 118210990497987)) (node (lf 1153045214564942040) (lf 999900281742016524) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 14161191059) (lf 3260753) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688745) (lf 954873077803057192) (lf 62125695688745) (lf 62125695688745)) (node (lf 7315496973) (lf 123159530176596) (lf 7315496973) (lf 7315496973)) (node (lf 8120770601) (lf 1071957876719599642) (lf 8120770601) (lf 8120770601))) (node (node (lf 828750302433935496) (lf 954848891969896476) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 7527172396562072010796) (lf 12953526455) (lf 12953526455)) (node (lf 121510599237829) (lf 855760903269236748) (lf 121510599237829) (lf 121510599237829)) (node (lf 1076488969238724782) (lf 7969849220534656024624) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 15100813471) (lf 16643981319) (lf 15100813471) (lf 15100813471)) (node (lf 13356277955) (lf 105565599039546) (lf 13356277955) (lf 13356277955)) (node (lf 122060556288154) (lf 7969876220142187741192) (lf 122060556288154) (lf 122060556288154))) (node (node (lf 253969) (lf 3506477) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 8855464061865049227292) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166964805) (lf 9150611991234194735176) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442787) (lf 828759098391920660) (lf 15772442787) (lf 15772442787))) (node (node (lf 117108525670547) (lf 3162463) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 963886874261880872) (lf 132503030833297) (lf 132503030833297)) (node (lf 647239) (lf 9150593984532266614870) (lf 647239) (lf 647239)) (node (lf 1071986469458690250) (lf 999900283084193824) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12550643867) (lf 900814492534374444) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 8265096202707324796972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511405016791359471638) (lf 101166881923120) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007735) (lf 972886383511928902) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 1116978477548240924) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 8855491099955487916090) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304989) (lf 7231790286609372577804) (lf 15101304989) (lf 15101304989))) (node (node (lf 1433759) (lf 3309887) (lf 1433759) (lf 1433759)) (node (lf 11068532865974057410572) (lf 1080958476085461032) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 119310502125765) (lf 8855392030659290234956) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526599) (lf 7969714098252183502870) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10256777044238822162438) (lf 3309929) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 1053965465221333032) (lf 12550824099) (lf 12550824099)) (node (lf 6510207053) (lf 126458870415456) (lf 6510207053) (lf 6510207053)) (node (lf 16175177963) (lf 891813892429758502) (lf 16175177963) (lf 16175177963))) (node (node (lf 85837127663781805736280076) (lf 900825483422728199) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 8855473077860397006892) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571270) (lf 7231754255613330292744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 8781623065464292442182) (lf 958565) (lf 958565)))) (node (node (node (lf 9740061023700435124228) (lf 3293463) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 30239321546787) (lf 7379562406379015110684) (lf 30239321546787) (lf 30239321546787)) (node (lf 117111747289221) (lf 8486511185782886891584) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 7969714092754625363980) (lf 14967038159) (lf 14967038159))) (node (node (lf 10805715085) (lf 3260743) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 918836583665713192) (lf 4228243495) (lf 4228243495)) (node (lf 129206509478091) (lf 8855491109851092566092) (lf 129206509478091) (lf 129206509478091)) (node (lf 6913040425) (lf 972878684648833046) (lf 6913040425) (lf 6913040425))) (node (node (lf 10805764233) (lf 3424633) (lf 10805764233) (lf 10805764233)) (node (lf 101717107859607) (lf 1117024657037197352) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 128658296356966) (lf 14430150867) (lf 14430150867)) (node (lf 110620845065368920025317422) (lf 855785095679164458) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214846491) (lf 13422362635) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 109963377180726) (lf 105015911309471) (lf 105015911309471)) (node (lf 66526963769417) (lf 828750301493461000) (lf 66526963769417) (lf 66526963769417)) (lf 2039929)))) (node (node (node (node (lf 286731) (lf 17249018081) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 125356540198966) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16711885001) (lf 7969786148149640167432) (lf 16711885001) (lf 16711885001))) (node (node (lf 95118293082253) (lf 3227943) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670217) (lf 8486457122796149047324) (lf 3288670217) (lf 3288670217)) (node (lf 127008023060679) (lf 9150539933640156676168) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214430691488) (lf 8191210129628363997196) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 12013756563) (lf 3391829) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 1053952271081603112) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793849485) (lf 8855473099850629562452) (lf 121509793849485) (lf 121509793849485)) (node (lf 1925227) (lf 7453232291282698944544) (lf 1925227) (lf 1925227))) (node (node (lf 972878685320429704) (lf 10470088732) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 136902151184567) (lf 8633977040986658373676) (lf 136902151184567) (lf 136902151184567)) (node (lf 990910679573217428) (lf 1071933685383413772) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584210993) (lf 8781532981377116962864) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15100813469) (lf 819740897712603164) (lf 15100813469) (lf 15100813469)) (node (lf 13624729795) (lf 9150539925943575281722) (lf 13624729795) (lf 13624729795)) (node (lf 6510321749) (lf 8191246156226359771144) (lf 6510321749) (lf 6510321749))) (node (node (lf 385035) (lf 3244337) (lf 385035) (lf 385035)) (node (lf 837765199746654370) (lf 131951865233436) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 4899528713) (lf 126457259802696) (lf 4899528713) (lf 4899528713)) (node (lf 13134604257418382426180) (lf 7969885233938512265236) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 14295474325) (lf 3318163) (lf 14295474325) (lf 14295474325)) (node (lf 1080961229026328720) (lf 1053958868151468072) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6375989323) (lf 8855473100950141190230) (lf 6375989323) (lf 6375989323)) (node (lf 1071985919098699946) (lf 7969849211738563002400) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12550627475) (lf 11543085067) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 116559775957036) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653084887) (lf 909823890007081008) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007715) (lf 999917876880851032) (lf 1007715) (lf 1007715)))) (node (node (node (lf 13221666949) (lf 3260687) (lf 13221666949) (lf 13221666949)) (node (lf 12013854883) (lf 7379472334386467536924) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853827) (lf 9150485886046581620800) (lf 117111478853827) (lf 117111478853827)) (node (lf 1826911) (lf 8191020978444014092300) (lf 1826911) (lf 1826911))) (node (node (lf 1187857) (lf 3440961) (lf 1187857) (lf 1187857)) (node (lf 11879686285) (lf 864791188308672552) (lf 11879686285) (lf 11879686285)) (node (lf 118760746303684) (lf 8855401037858544992332) (lf 118760746303684) (lf 118760746303684)) (node (lf 135805726941351) (lf 7231871356900223533078) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12282159251) (lf 3211631) (lf 12282159251) (lf 12282159251)) (node (lf 1515669) (lf 1035953265466703912) (lf 1515669) (lf 1515669)) (node (lf 7583932489) (lf 131956428636256) (lf 7583932489) (lf 7583932489)) (node (lf 16175177957) (lf 1071957877524906022) (lf 16175177957) (lf 16175177957))) (node (node (lf 88521223397517) (lf 1008911876090232843) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 128654404042796) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076798002144061472918) (lf 7305577260705321746440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8121147479))) (node (node (node (lf 9740205152083120300038) (lf 3244315) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 56628540203047) (lf 7527172387765978988572) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 125357211287616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338137) (lf 7231871351402665394188) (lf 6510338137) (lf 6510338137))) (node (node (lf 11879587985) (lf 3195211) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 1080966172666970152) (lf 11879702695) (lf 11879702695)) (node (lf 13893198019) (lf 136353133035596) (lf 13893198019) (lf 13893198019)) (node (lf 8121016393) (lf 7969849206241004863510) (lf 8121016393) (lf 8121016393))) (node (node (lf 14563860617) (lf 3187075) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841239) (lf 8855256905078282829868) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761491) (lf 9150666053121420951658) (lf 1761491) (lf 1761491)) (node (lf 132507192090855) (lf 8191210146121038413866) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2080595991) (lf 963886877550231636) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299262110) (lf 7896161326730020814902) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12691900407449987481672) (lf 7010510420318724866056) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 140754200477880)))) (node (node (node (node (lf 548899) (lf 17248821441) (lf 548899) (lf 548899)) (node (lf 10625612834976808796176) (lf 15301640203) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1153027619828400288) (lf 128655075131446) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832787659) (lf 909828288926007304) (lf 14832787659) (lf 14832787659))) (node (node (lf 112710479093893) (lf 3162411) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 8265105201110486532124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023109831) (lf 9150548940839411433544) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504023779) (lf 6124994653782087483412) (lf 15504023779) (lf 15504023779))) (node (node (lf 1243008891726479364) (lf 3539285) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 91882494582086001678942224) (lf 954875276826345512) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1062970472097464516) (lf 128657088397396) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 109412288167125515646877738) (lf 828759099197227040) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10404098780955983101962) (lf 123154362794024) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 2039993) (lf 7822338316140471222316) (lf 2039993) (lf 2039993)) (node (lf 1761367) (lf 747685507328426016) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 8781623053369664536624) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 4630585349) (lf 4630585349)) (node (lf 12953329809) (lf 918820090991149084) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 117660227125306) (lf 15235375299) (lf 15235375299)) (node (lf 6241820701) (lf 5534689831825006821388) (lf 6241820701) (lf 6241820701))) (node (node (lf 81605370723245044590002182) (lf 3522871) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944579064422562) (lf 864785690750451752) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 598085) (lf 9150666034429723279432) (lf 598085) (lf 598085)) (node (lf 1892455) (lf 7010456384819777716246) (lf 1892455) (lf 1892455))) (node (node (lf 10537312389) (lf 3490145) (lf 10537312389) (lf 10537312389)) (node (lf 3959873587) (lf 1008923970718318632) (lf 3959873587) (lf 3959873587)) (node (lf 7449862223) (lf 131955757547606) (lf 7449862223) (lf 7449862223)) (node (lf 7315742797) (lf 828755801064947750) (lf 7315742797) (lf 7315742797))) (node (node (lf 18143888236557) (lf 1008906378532012043) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 8634085127377715462188) (lf 104466155389082) (lf 104466155389082)) (node (lf 135804250415255) (lf 909834885123358788) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 7969885257028256448574) (lf 2023651) (lf 2023651)))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (node (lf 1417379) (lf 94568469331996) (lf 1417379) (lf 1417379)) (node (lf 125908377182403) (lf 7896161332227578953792) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913153249393488019486) (lf 7010438364923710062604) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 139277) (lf 3547567) (lf 139277) (lf 139277)) (node (lf 1433647) (lf 1008906378532012072) (lf 1433647) (lf 1433647)) (node (lf 118760746303624) (lf 9150593979034708475980) (lf 118760746303624) (lf 118760746303624)) (node (lf 1108016365720846502) (lf 7010555464011580047382) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14429905047) (lf 3309935) (lf 14429905047) (lf 14429905047)) (node (lf 34638307581975) (lf 15301640232) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396716473472877428808) (lf 126459138850916) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 15906676909) (lf 8191210143922015158310) (lf 15906676909) (lf 15906676909))) (node (node (lf 121506840682637) (lf 963880277192015879) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732417495893667069982) (lf 8855274924974350483510) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 48934106603593) (lf 7010438362724686807048) (lf 48934106603593) (lf 48934106603593)) (lf 7986667575))) (node (node (node (lf 106507) (lf 3375389) (lf 106507) (lf 106507)) (node (lf 88859811120685952419553286) (lf 8855337961075482624028) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172896167501956) (lf 9150666030031676768320) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6510321697) (lf 7305676342096147333132) (lf 6510321697) (lf 6510321697))) (node (node (lf 1812111379) (lf 3375437) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 954868679756480552) (lf 12819226795) (lf 12819226795)) (node (lf 1679437) (lf 8855401042256591503444) (lf 1679437) (lf 1679437)) (node (lf 7584129097) (lf 8781623039076013375510) (lf 7584129097) (lf 7584129097))) (node (node (lf 14563942549) (lf 3416479) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322647) (lf 8855274919476792344620) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728659) (lf 666609718516678668) (lf 1728659) (lf 1728659)) (node (lf 132507192058031) (lf 8781623050071129653290) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6375596055) (lf 1080980466318344203) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 116560447045686) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622509769) (lf 8191102041038283653128) (lf 123709622509769) (lf 123709622509769)) (lf 1007723))))) (node (node (node (node (node (lf 90117) (lf 761917) (lf 90117) (lf 90117)) (node (lf 14966595743) (lf 1035945571099918422) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 8486511180285328752694) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622493385) (lf 7305676339897124077576) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 42334217805837) (lf 3178785) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035923583015338118) (lf 8412634117704157593628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 8633995070778330677320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179297) (lf 7969786150348663422988) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1116998268757737512) (lf 1450033) (lf 1450033)) (node (lf 6241755205) (lf 8634085149367948017748) (lf 6241755205) (lf 6241755205)) (node (lf 8121098313) (lf 828753601236353050) (lf 8121098313) (lf 8121098313))) (node (node (lf 14563942537) (lf 3383707) (lf 14563942537) (lf 14563942537)) (node (lf 9076626847213796245654) (lf 8855301941074556616748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 747674512212148236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8855513644349823500462) (lf 972878686393663536) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 1117024658043895920) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644342851) (lf 8412580091001303466042) (lf 6644342851) (lf 6644342851)) (node (lf 14161633435) (lf 7969849198544423469064) (lf 14161633435) (lf 14161633435))) (node (node (lf 918828891648401540) (lf 3391789) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129204361732267) (lf 8855446047466539712540) (lf 129204361732267) (lf 129204361732267)) (node (lf 8486466157489704943750) (lf 8486529204579442917448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 828750302298767380) (lf 15504007363) (lf 15504007363))) (node (node (lf 1220755) (lf 3227993) (lf 1220755) (lf 1220755)) (node (lf 132504104607919) (lf 1080976068271767592) (lf 132504104607919) (lf 132504104607919)) (node (lf 1062970472097415308) (lf 8486511197877514797142) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407411962027) (lf 855785095008075808) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10671595675) (lf 136348502523944) (lf 10671595675) (lf 10671595675)) (node (lf 32439015923739) (lf 9150503889449974857772) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232641372183) (lf 882796794684669990) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011731837104) (lf 1071961177267748926) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 1035913683047612444) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 125356808634426) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810589) (lf 6493920523659648335884) (lf 1810589) (lf 1810589))) (node (node (lf 1302663) (lf 3162431) (lf 1302663) (lf 1302663)) (node (lf 11068532865974057410602) (lf 1026915279751708712) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5973286921) (lf 8412670172889455689804) (lf 5973286921) (lf 5973286921)) (node (lf 56631493189671) (lf 7010483406417541988374) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 47832447049751) (lf 3506533) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550856883) (lf 14362001448) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 8634112177562782056544) (lf 16040714439) (lf 16040714439)) (node (lf 7315693645) (lf 8781442903887011250214) (lf 7315693645) (lf 7315693645))) (node (node (lf 33537319477269) (lf 1080966172666970123) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362575917) (lf 9150611975841031946284) (lf 4362575917) (lf 4362575917)) (node (lf 122609976533143) (lf 6493884492663606050824) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 7969885260326791331908) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1368199) (lf 3211543) (lf 1368199) (lf 1368199)) (node (lf 15369347205) (lf 8855274910680699322396) (lf 15369347205) (lf 15369347205)) (node (lf 117111478853765) (lf 8265105220901695832128) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321375) (lf 7969687071156861091852) (lf 15101321375) (lf 15101321375))) (node (node (lf 270353) (lf 3162439) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 1116992771199516712) (lf 3154468903) (lf 3154468903)) (node (lf 12175328513094859710474) (lf 9150611993433217990732) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7584145509) (lf 855785094336987158) (lf 7584145509) (lf 7584145509))) (node (node (lf 10134659209) (lf 3252619) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091751) (lf 1080992560946429992) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396716473472743178256) (lf 131956697071716) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 62129856929839) (lf 8781559997477323096102) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 990878240020267148) (lf 1117002667811340360) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691372719) (lf 8265042165009354391606) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332287332425) (lf 7305604282303086018568) (lf 53332287332425) (lf 53332287332425)) (lf 16577781943)))) (node (node (node (node (lf 155655) (lf 1941725) (lf 155655) (lf 155655)) (node (lf 12819095703) (lf 1080987063388209163) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744801) (lf 8486529194683838267446) (lf 141300197744801) (lf 141300197744801)) (node (lf 16711885013) (lf 7010555456314998652936) (lf 16711885013) (lf 16711885013))) (node (node (lf 81000834017453136398098442) (lf 3326241) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26940786663433) (lf 7896161312436369653788) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007083520195) (lf 7896161336625625464904) (lf 127007083520195) (lf 127007083520195)) (node (lf 1013431976714764448) (lf 1071957875780075532) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10403111059) (lf 3293521) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 1008916274136809512) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939107644646129676) (lf 8855464092651374805076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282196226605658701896) (lf 7305766421785276301338) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 972865490509791368) (lf 963856091224653852) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1515703) (lf 7822320301741961707564) (lf 1515703) (lf 1515703)) (node (lf 119311307415701) (lf 882782501033508876) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 8191210149419573297200) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 123708011454623) (lf 16644104312) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713411) (lf 109963645616186) (lf 13624713411) (lf 13624713411)) (node (lf 120960373571738) (lf 8191237149027105013768) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 385041) (lf 3522861) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 125354795368476) (lf 102816082649251) (lf 102816082649251)) (node (lf 40136939708425) (lf 125357748158536) (lf 40136939708425) (lf 40136939708425)) (node (lf 8634112179769926238370) (lf 8781442893991406600212) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14295408787) (lf 3211615) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607889) (lf 1008922871206674472) (lf 132504104607889) (lf 132504104607889)) (node (lf 778319) (lf 123159664394326) (lf 778319) (lf 778319)) (node (lf 1071986469458690218) (lf 1071957877122252832) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 102815008776339) (lf 918828887084204043) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178115550791936065562) (lf 8634031084182186917932) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110882003) (lf 855780694075883568) (lf 122610110882003) (lf 122610110882003)) (node (lf 974947) (lf 999907981276201030) (lf 974947) (lf 974947)))) (node (node (node (lf 1155205) (lf 3162383) (lf 1155205) (lf 1155205)) (node (lf 1466531) (lf 10469310492) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 128655343566906) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 7305577262904345001996) (lf 14832804045) (lf 14832804045))) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 1116987273641295912) (lf 11879686315) (lf 11879686315)) (node (lf 110514274869385) (lf 9150539935839179931724) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526567) (lf 8781370837496880168982) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10256777044239291965446) (lf 3359083) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 1080987063388209192) (lf 12550824083) (lf 12550824083)) (node (lf 6510207049) (lf 8855491120846208843872) (lf 6510207049) (lf 6510207049)) (node (lf 15906726117) (lf 909828290939273254) (lf 15906726117) (lf 15906726117))) (node (node (lf 85837127663780156267462668) (lf 900825483422728203) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738356244535) (lf 126455380754476) (lf 35738356244535) (lf 35738356244535)) (node (lf 8191327264458147414166) (lf 7305541231908302716936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958549) (lf 8191327257303536304202) (lf 958549) (lf 958549)))) (node (node (node (lf 9740205138888510980100) (lf 3326231) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724216359) (lf 8855301932278463594524) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311429) (lf 123158187999296) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 6494001588452941152268) (lf 14967038111) (lf 14967038111))) (node (node (lf 11879456909) (lf 3293511) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 954865381221548072) (lf 7449468967) (lf 7449468967)) (node (lf 13758980291) (lf 9150639015030982262860) (lf 13758980291) (lf 13758980291)) (node (lf 8121098343) (lf 1071957876451164182) (lf 8121098343) (lf 8121098343))) (node (node (lf 12416458903) (lf 3449251) (lf 12416458903) (lf 12416458903)) (node (lf 135802102669479) (lf 16107044904) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745107) (lf 9150666050922397696102) (lf 1745107) (lf 1745107)) (node (lf 13503521126143666798638) (lf 972878685991010346) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2214846487) (lf 1117004866834595916) (lf 2214846487) (lf 2214846487)) (node (lf 7084410014100092207262) (lf 8412634131997808754742) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12691792317210438565960) (lf 7305631303900850290696) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1693419988264583256)))) (node (node (node (node (lf 548875) (lf 17249018049) (lf 548875) (lf 548875)) (node (lf 35736342749213) (lf 15033171979) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620231119024) (lf 8855473083357955145782) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9150593986187843240136) (lf 855785093397463048) (lf 9150593986187843240136) (lf 9150593986187843240136))) (node (node (lf 112710479126669) (lf 3260711) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 8855392004271011168284) (lf 1400875) (lf 1400875)) (node (lf 118211393151171) (lf 116561655005256) (lf 118211393151171) (lf 118211393151171)) (node (lf 6913040483) (lf 7453376395475658784780) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161240211) (lf 3424597) (lf 14161240211) (lf 14161240211)) (node (lf 35737416572945) (lf 1080973869248479272) (lf 35737416572945) (lf 35737416572945)) (node (lf 130305886871693) (lf 126458065109076) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930564976683) (lf 8191102054232423186464) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 972878685320413320) (lf 10469212171) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711622839) (lf 8855337969871575646252) (lf 16711622839) (lf 16711622839)) (node (lf 972894631594852500) (lf 792714906532446228) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7584210993) (lf 7969885249331675054128) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 106113677893777) (lf 837755296490520604) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 116560715481146) (lf 14161600707) (lf 14161600707)) (node (lf 6510321741) (lf 7969903241739952013320) (lf 6510321741) (lf 6510321741))) (node (node (lf 385055) (lf 3309873) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 136349911810076) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 48933166964745) (lf 8855491107652069310536) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369789637) (lf 5903651740395191353366) (lf 15369789637) (lf 15369789637))) (node (node (lf 1220741) (lf 3342687) (lf 1220741) (lf 1220741)) (node (lf 8855301943827497320592) (lf 1080980466318344232) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7449731147) (lf 126458199326806) (lf 7449731147) (lf 7449731147)) (node (lf 1941613) (lf 7969885240535582031904) (lf 1941613) (lf 1941613))) (node (node (lf 837756402579759250) (lf 954863185621057590) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 102816351084699) (lf 8265105209906579554348) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610110881943) (lf 972874284790382640) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007699) (lf 1071975470918910040) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (node (lf 15235080355) (lf 8412490002516081475612) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 109964048269376) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690001999) (lf 8781316788803793485836) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1140957193) (lf 3473729) (lf 1140957193) (lf 1140957193)) (node (lf 15906250925) (lf 918834384642424872) (lf 15906250925) (lf 15906250925)) (node (lf 972888033719779464) (lf 8412724216084984234060) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407143297191) (lf 7010528442413815775254) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429642899) (lf 3244399) (lf 14429642899) (lf 14429642899)) (node (lf 12349489300) (lf 1053967664244621352) (lf 12349489300) (lf 12349489300)) (node (lf 7584096333) (lf 136354475212896) (lf 7584096333) (lf 7584096333)) (node (lf 16175177933) (lf 7305766428382346068006) (lf 16175177933) (lf 16175177933))) (node (node (lf 86322065875085) (lf 1116998269764829248) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148527) (lf 9150666019036560490540) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076798001593970114710) (lf 7969660047360073564168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121147447))) (node (node (node (lf 13490004101) (lf 3277083) (lf 13490004101) (lf 13490004101)) (node (lf 88858040197222780681601030) (lf 8265042150715703230492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 8855473088855513284672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690018337) (lf 7453232280287582666764) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 792721505079361672) (lf 3244363) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819243183) (lf 1116994970222805032) (lf 12819243183) (lf 12819243183)) (node (lf 15772278987) (lf 8265105231896812109908) (lf 15772278987) (lf 15772278987)) (node (lf 8121016361) (lf 8781505945485701529622) (lf 8121016361) (lf 8121016361))) (node (node (lf 14564139159) (lf 3219847) (lf 14564139159) (lf 14564139159)) (node (lf 100617327796375) (lf 100067101294636) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134467) (lf 131957099724906) (lf 14430134467) (lf 14430134467)) (node (lf 132507192090831) (lf 7453376411968333201450) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 4228112411) (lf 1008922873824018516) (lf 4228112411) (lf 4228112411)) (node (lf 864796144030826654) (lf 8265096208204882935862) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 119311441764553) (lf 7231871349203642138632) (lf 119311441764553) (lf 119311441764553)) (lf 1153058410315055288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157561459784024256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 15436144742) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 9150666024534118629430) (lf 1597507) (lf 1597507)) (node (lf 14832722075) (lf 972878683709308936) (lf 14832722075) (lf 14832722075))) (node (node (lf 112711552835717) (lf 3195179) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 8855401011470265925660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7896134315035445444742) (lf 117661166649416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772459235) (lf 7010438369321756573716) (lf 15772459235) (lf 15772459235))) (node (node (lf 10182981046450943836164) (lf 3359063) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91882494649641645491191824) (lf 963882476215304232) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990904631520952460) (lf 9150666041026793046100) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407546245323) (lf 7305703374689027883040) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10404224882845128286218) (lf 126452897726504) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16711688377) (lf 8265060173910305767468) (lf 16711688377) (lf 16711688377)) (node (lf 52232775721031) (lf 882793496149786656) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419363505) (lf 882809992917844030) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 1409392645) (lf 1409392645)) (node (lf 15100813457) (lf 954848888546983964) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 8855446063959214129210) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241755165) (lf 5682263784414951669772) (lf 6241755165) (lf 6241755165))) (node (node (lf 1187975) (lf 3359035) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 900814488306286632) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 131954818023496) (lf 4899512329) (lf 4899512329)) (node (lf 7449927751) (lf 6125039690877872898070) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525670533) (lf 3514795) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499315) (lf 1035945568885194792) (lf 1499315) (lf 1499315)) (node (lf 13893198023) (lf 136353804124246) (lf 13893198023) (lf 13893198023)) (node (lf 7315742765) (lf 828759099599880230) (lf 7315742765) (lf 7315742765))) (node (node (lf 33537319477275) (lf 12214919222) (lf 33537319477275) (lf 33537319477275)) (node (lf 102816283967642) (lf 9150593961442522431532) (lf 102816283967642) (lf 102816283967642)) (node (lf 122609976631495) (lf 972885279906660420) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 8781541996272953114686) (lf 2023635) (lf 2023635)))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 15369347235) (lf 8412535038512355262492) (lf 15369347235) (lf 15369347235)) (node (lf 117111747322053) (lf 8265096213702441074752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1576312652513787934) (lf 8781325796003048243212) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 2214731785) (lf 3178821) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 1026920777309929512) (lf 3288719403) (lf 3288719403)) (node (lf 118760746287240) (lf 123158993305676) (lf 118760746287240) (lf 118760746287240)) (node (lf 1071983720075411622) (lf 7305703369191469744150) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 118209782145171) (lf 3342703) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 1053968763756265512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12396644405983100600336) (lf 8855491123045232099428) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 15906480301) (lf 7969876236634862157862) (lf 15906480301) (lf 15906480301))) (node (node (lf 121506572181645) (lf 963880280480464968) (lf 121506572181645) (lf 121506572181645)) (node (lf 11732412989545260630046) (lf 7379562420672666271798) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526426882133) (lf 7231799291609604079624) (lf 66526426882133) (lf 66526426882133)) (lf 16712130791))) (node (node (node (lf 221195) (lf 3391773) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 9150485866255372320796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 6510288929) (lf 7453250294686092181516) (lf 6510288929) (lf 6510288929))) (node (node (lf 3422724115) (lf 3391821) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 963875879145439272) (lf 16040452267) (lf 16040452267)) (node (lf 5167996997) (lf 9150548947436481200212) (lf 5167996997) (lf 5167996997)) (node (lf 7584129065) (lf 6125039693076896153626) (lf 7584129065) (lf 7584129065))) (node (node (lf 12416360585) (lf 3441021) (lf 12416360585) (lf 12416360585)) (node (lf 135801968320663) (lf 9150422824656682041388) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 666609718919331852) (lf 1744981) (lf 1744981)) (node (lf 131407411994831) (lf 855785096081817648) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6375858207) (lf 1117009264881107028) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047702576) (lf 8265105215404137693238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101272279) (lf 8781397851398063046664) (lf 15101272279) (lf 15101272279)) (lf 1007675))))) (node (node (node (node (node (lf 155653) (lf 14020074998952721350716) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 1117010364392734806) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 8855446061760190873654) (lf 141300197744825) (lf 141300197744825)) (node (lf 136904298930389) (lf 7969759126551875895304) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 80999653353768227677749252) (lf 3211553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981061849222) (lf 8855355975473992138780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 8855355999663247949896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345490593) (lf 8781442889593360089100) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 12885426216) (lf 26941189365801) (lf 26941189365801)) (node (lf 7315497029) (lf 8855446078252865290324) (lf 7315497029) (lf 7315497029)) (node (lf 8121098281) (lf 828759098794573850) (lf 8121098281) (lf 8121098281))) (node (node (lf 14564139169) (lf 774704900767711243) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651826838) (lf 9150449846254446313516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400518164) (lf 792710508485935116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080995317913600174) (lf 999900284157935664) (lf 1080995317913600174) (lf 1080995317913600174)))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 123705863954589) (lf 16107233392) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 8855301948771138011194) (lf 5033746499) (lf 5033746499)) (node (lf 122060556353738) (lf 8191210127429340741640) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 918828892453732493) (lf 3440941) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102815948431523) (lf 9150593952646429409308) (lf 102815948431523) (lf 102815948431523)) (node (lf 1646665) (lf 8634103157169387765832) (lf 1646665) (lf 1646665)) (node (lf 15504007331) (lf 7969714097152671875092) (lf 15504007331) (lf 15504007331))) (node (node (lf 14295408787) (lf 3277145) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 1117004865827602472) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 8634085150467459645526) (lf 1695823) (lf 1695823)) (node (lf 131407411765419) (lf 891813892027105312) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 102814874558611) (lf 1105960) (lf 102814874558611) (lf 102814874558611)) (node (lf 94905178124558541550665770) (lf 112161729380396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151174) (lf 882798993707925546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753663541424) (lf 891820490707484740) (lf 140753663541424) (lf 140753663541424)))) (node (node (node (lf 1122437) (lf 3260685) (lf 1122437) (lf 1122437)) (node (lf 2886000675) (lf 1053928081825529884) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 8855473085556978401338) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305045) (lf 828743704692031500) (lf 15101305045) (lf 15101305045))) (node (node (lf 1433735) (lf 3244351) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651596) (lf 1035922479140667432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 598025) (lf 8486457149184428113996) (lf 598025) (lf 598025)) (node (lf 61029808136231) (lf 7305631311597431685142) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10256632915856606773254) (lf 3539301) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 1026943867054456872) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 8855473106447699329120) (lf 16040845519) (lf 16040845519)) (node (lf 7315693613) (lf 855785095410728998) (lf 7315693613) (lf 7315693613))) (node (node (lf 51129505521685) (lf 12483354682) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362575901) (lf 125355869110316) (lf 4362575901) (lf 4362575901)) (node (lf 135804653068439) (lf 828739306377019400) (lf 135804653068439) (lf 135804653068439)) (node (lf 135255098540210) (lf 7969903275824812474438) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 1630343) (lf 3227927) (lf 1630343) (lf 1630343)) (node (lf 1876101) (lf 9150422815860589019164) (lf 1876101) (lf 1876101)) (node (lf 125907571875973) (lf 8855401031261475225664) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025162959) (lf 6125039685380314759180) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 12214255656) (lf 4228243499) (lf 4228243499)) (node (lf 12175328513094792527882) (lf 125358016593996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121016421) (lf 891813891356016662) (lf 8121016421) (lf 8121016421))) (node (node (lf 12416376981) (lf 3375481) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091735) (lf 1117021358502264872) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 136354743648356) (lf 5839167571) (lf 5839167571)) (node (lf 62129856897071) (lf 828759099868315690) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 990879889489035404) (lf 13422362631) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691372703) (lf 8855337975369133785142) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526963769429) (lf 7969687068957837836296) (lf 66526963769429) (lf 66526963769429)) (lf 16577650871)))) (node (node (node (node (lf 548871) (lf 17181802716) (lf 548871) (lf 548871)) (node (lf 14966579351) (lf 1117015861950873696) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 8634103147273783115830) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101272265) (lf 7231916385199915925512) (lf 15101272265) (lf 15101272265))) (node (node (lf 86321394720901) (lf 3162407) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288670247) (lf 8265096193911231774748) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 8265096218100487585864) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564941984) (lf 7305766414088694906892) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 12013723795) (lf 3342673) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 1026930672914726952) (lf 35737416605737) (lf 35737416605737)) (node (lf 121509793849541) (lf 9150611997831264501844) (lf 121509793849541) (lf 121509793849541)) (node (lf 13282160192310947151912) (lf 828753601639006240) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 972878685320429716) (lf 1080949679992307723) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711622839) (lf 8265042159511796252716) (lf 16711622839) (lf 16711622839)) (node (lf 121510330671253) (lf 891789700288266252) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211053) (lf 8781505959779352690736) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 16643981323) (lf 10805813393) (lf 10805813393)) (node (lf 14161584323) (lf 112162668904506) (lf 14161584323) (lf 14161584323)) (node (lf 122059885199514) (lf 7453376393276635529224) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 647185) (lf 3178801) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 8855473069064303984668) (lf 129205167055019) (lf 129205167055019)) (node (lf 5973286983) (lf 8855473093253559795784) (lf 5973286983) (lf 5973286983)) (node (lf 1876069) (lf 855785094202769428) (lf 1876069) (lf 1876069))) (node (node (lf 10537312389) (lf 3244383) (lf 10537312389) (lf 10537312389)) (node (lf 864788446912544912) (lf 1026937269984591912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 909391) (lf 8855464093750886432854) (lf 909391) (lf 909391)) (node (lf 1071986469458493610) (lf 7305766425083811184672) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10671579283) (lf 1008900880973791243) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 8855392013067104190508) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441748167) (lf 855780694478536752) (lf 119311441748167) (lf 119311441748167)) (node (lf 974931) (lf 1071965575314260038) (lf 974931) (lf 974931)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 13221601413) (lf 13221601413)) (node (lf 1859747) (lf 6862963500321660567580) (lf 1859747) (lf 1859747)) (node (lf 97926681115943860034904068) (lf 136351925076026) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14832803997) (lf 7453151215494289850380) (lf 14832803997) (lf 14832803997))) (node (node (lf 1695919) (lf 3375425) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 11543085096) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 116561923440716) (lf 119310502125705) (lf 119310502125705)) (node (lf 127008828350631) (lf 6494001593950499291158) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 84023517546408279781031942) (lf 3457387) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515699) (lf 1117015860944044072) (lf 1515699) (lf 1515699)) (node (lf 7584096335) (lf 9150639026026098540640) (lf 7584096335) (lf 7584096335)) (node (lf 15906726093) (lf 972878685722574886) (lf 15906726093) (lf 15906726093))) (node (node (lf 85837127663781805736230924) (lf 918839882200645639) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738356244527) (lf 8855491092258906521644) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076798002144061571222) (lf 7969624018563054534664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 8781623067663315697738) (lf 2023543) (lf 2023543)))) (node (node (node (lf 79791760605864921497911300) (lf 3162395) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 9150449837458353291292) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377182341) (lf 8855464081656258527296) (lf 125908377182341) (lf 125908377182341)) (node (lf 1008928926440472734) (lf 828753600296828940) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 10805715081) (lf 3342663) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 963872580610506792) (lf 7449600047) (lf 7449600047)) (node (lf 129206375243971) (lf 128656551526476) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584145481) (lf 7305766419586253045782) (lf 7584145481) (lf 7584145481))) (node (node (lf 14563942551) (lf 3506553) (lf 14563942551) (lf 14563942551)) (node (lf 135802102669463) (lf 16643981352) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916739) (lf 131956831289446) (lf 14295916739) (lf 14295916739)) (node (lf 13503521126143398363182) (lf 1071957877793341482) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 4228128799) (lf 13691314252) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299327662) (lf 8855355989767643299894) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 12691900403601495457864) (lf 6272640657369000624136) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 136905775325369)))) (node (node (node (node (lf 286739) (lf 17248952545) (lf 286739) (lf 286739)) (node (lf 53330676293663) (lf 1080989262411497479) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231119008) (lf 126456051843126) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14967087307) (lf 882806691161735176) (lf 14967087307) (lf 14967087307))) (node (node (lf 112711552868493) (lf 3309863) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 9150539909450900865052) (lf 58827831877675) (lf 58827831877675)) (node (lf 127007486173379) (lf 8265105225299742343240) (lf 127007486173379) (lf 127007486173379)) (node (lf 7181475939) (lf 8781541968785162420236) (lf 7181475939) (lf 7181475939))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 1117002666804314152) (lf 62126769446953) (lf 62126769446953)) (node (lf 121509793800333) (lf 8855491114249139077204) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076604459) (lf 6494019613846566944800) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269787) (lf 109960223064104) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 9150485875051465343020) (lf 1581241) (lf 1581241)) (node (lf 990909030104334484) (lf 792716006044074006) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 925805) (lf 8781541988576371720240) (lf 925805) (lf 925805)))) (node (node (node (lf 872488965) (lf 3211529) (lf 872488965) (lf 872488965)) (node (lf 123705863938193) (lf 864776894657396764) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 8855401027962940342330) (lf 15235342531) (lf 15235342531)) (node (lf 6510321693) (lf 8191327221019652587528) (lf 6510321693) (lf 6510321693))) (node (node (lf 647199) (lf 3359031) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 819749693805658152) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 4899528713) (lf 9150639012831959007304) (lf 4899528713) (lf 4899528713)) (node (lf 15906676933) (lf 6125012669280108625942) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295408773) (lf 3408225) (lf 14295408773) (lf 14295408773)) (node (lf 1080969475564880016) (lf 1117009263874179112) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6375989319) (lf 8855491115348650704982) (lf 6375989319) (lf 6375989319)) (node (lf 7584194667) (lf 7969903254934091546656) (lf 7584194667) (lf 7584194667))) (node (node (lf 1286173) (lf 963870384875814966) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 8855401020266358947884) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804250415303) (lf 999895882554654768) (lf 135804250415303) (lf 135804250415303)) (node (lf 679987) (lf 1071978769453793374) (lf 679987) (lf 679987)))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 12013887651) (lf 8855211860285916020764) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 9150503900445091135552) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690001951) (lf 6493929530858903093260) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 2214731789) (lf 3506497) (lf 2214731789) (lf 2214731789)) (node (lf 15906218125) (lf 954863182198259752) (lf 15906218125) (lf 15906218125)) (node (lf 110514207752328) (lf 8634085144969901506636) (lf 110514207752328) (lf 110514207752328)) (node (lf 135805189808295) (lf 7453250300183650320406) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12282224791) (lf 3260783) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 1080989262411497512) (lf 1499191) (lf 1499191)) (node (lf 7584096329) (lf 8855473108646722584676) (lf 7584096329) (lf 7584096329)) (node (lf 16175177901) (lf 7453340380972290916390) (lf 16175177901) (lf 16175177901))) (node (node (lf 121506572230797) (lf 12886007872) (lf 121506572230797) (lf 121506572230797)) (node (lf 96111964126363120197550110) (lf 136350985551916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1777753) (lf 6124994647185017716744) (lf 1777753) (lf 1777753)) (lf 7986798679))) (node (node (node (lf 13490069641) (lf 3293467) (lf 13490069641) (lf 13490069641)) (node (lf 88859811084653856798556166) (lf 8486403079600620503068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 126456722931776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338081) (lf 8781397853597086302220) (lf 6510338081) (lf 6510338081))) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 12482723880) (lf 16040468655) (lf 16040468655)) (node (lf 15772246211) (lf 8412679184486756958292) (lf 15772246211) (lf 15772246211)) (node (lf 6912811049) (lf 7969885235038023893014) (lf 6912811049) (lf 6912811049))) (node (node (lf 10805747849) (lf 3375485) (lf 10805747849) (lf 10805747849)) (node (lf 105015642742935) (lf 7084387488397454164012) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 136355146301546) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 7969885246033140170794) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6375596059) (lf 1035944471588290644) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 8855392018564662329398) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136903762043093) (lf 7305658325498614562824) (lf 136903762043093) (lf 136903762043093)) (lf 136905708208312)))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 15435874315) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 131953610063926) (lf 4765294659) (lf 4765294659)) (node (lf 14967005387) (lf 999900281473581064) (lf 14967005387) (lf 14967005387))) (node (node (lf 112711552966797) (lf 3244331) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267570048622602) (lf 9150548916650155622428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8486430125394151096454) (lf 8634085142770878251080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789635) (lf 828747003763834900) (lf 15369789635) (lf 15369789635))) (node (node (lf 1243039678052057092) (lf 3490135) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 91882494649641645491159056) (lf 1008918473160097832) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1062962225558880396) (lf 131955623329876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307900334283) (lf 7453277327278972731424) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 10404224882845061103626) (lf 131948911853575) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1531963) (lf 8412634126500250615852) (lf 1531963) (lf 1531963)) (node (lf 52232775720983) (lf 792724802137096230) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753663541484) (lf 891817192172601406) (lf 140753663541484) (lf 140753663541484)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 4630618117) (lf 4630618117)) (node (lf 15101075617) (lf 963856087935942684) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 9150593969139103825978) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 5903624713299868942348) (lf 1843421) (lf 1843421))) (node (node (lf 1302673) (lf 3391803) (lf 1302673) (lf 1302673)) (node (lf 33538393350187) (lf 918828887084204072) (lf 33538393350187) (lf 33538393350187)) (node (lf 48933166948361) (lf 136352864600136) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 6272613643467817746454) (lf 7449927719) (lf 7449927719))) (node (node (lf 14295474325) (lf 3375461) (lf 14295474325) (lf 14295474325)) (node (lf 1532083) (lf 1053959967663112232) (lf 1532083) (lf 1532083)) (node (lf 14966972619) (lf 8855464099248444571744) (lf 14966972619) (lf 14966972619)) (node (lf 7584194661) (lf 7010555472807673069606) (lf 7584194661) (lf 7584194661))) (node (node (lf 51129505521691) (lf 12214255627) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362575931) (lf 123156845821996) (lf 4362575931) (lf 4362575931)) (node (lf 122609976631447) (lf 999906877670932548) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 7969903271426765963326) (lf 2023603) (lf 2023603)))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (node (lf 1876131) (lf 100066027552796) (lf 1876131) (lf 1876131)) (node (lf 125907840344261) (lf 8855392024062220468288) (lf 125907840344261) (lf 125907840344261)) (node (lf 12913153249393488019486) (lf 6272586616372495335436) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 3288473609) (lf 3195205) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 1035927976698888232) (lf 3288719399) (lf 3288719399)) (node (lf 1663051) (lf 8486529206778466173004) (lf 1663051) (lf 1663051)) (node (lf 1108012517094375590) (lf 7969786155846221561878) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 118209782210711) (lf 3482023) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578646) (lf 1080990361923141672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12396716463577138528272) (lf 9150639028225121796196) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8855504637150434525356) (lf 8191237165519779430438) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 720662262378037388) (lf 1008916274136809479) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405495) (lf 105565330604086) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332287348809) (lf 7305586267904576503816) (lf 53332287348809) (lf 53332287348809)) (lf 16712130775))) (node (node (node (lf 352267) (lf 3440925) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 109961632350236) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687899719) (lf 136352327729216) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944728738600517664) (lf 828759097855049740) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 5570207763) (lf 3457357) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 1026926274868150312) (lf 12819226791) (lf 12819226791)) (node (lf 5167996941) (lf 117661971955796) (lf 5167996941) (lf 5167996941)) (node (lf 8121000009) (lf 828750302701420570) (lf 8121000009) (lf 8121000009))) (node (node (lf 14563844233) (lf 3473789) (lf 14563844233) (lf 14563844233)) (node (lf 7010591510958326464662) (lf 102266124582956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133264076869) (lf 675616918174089228) (lf 51133264076869) (lf 51133264076869)) (node (lf 131407411994799) (lf 882806693846089776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805829787) (lf 14228185172) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047702560) (lf 8855401025763917086774) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136903762043081) (lf 828755799051681800) (lf 136903762043081) (lf 136903762043081)) (lf 1007725))))) (node (node (node (node (node (lf 286725) (lf 2105581) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 14362402902) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 9150593966940080570422) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101272277) (lf 8781415865796572561416) (lf 15101272277) (lf 15101272277))) (node (node (lf 81000833945388945089052676) (lf 3244321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981531652230) (lf 9150503880653881835548) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113812943986883) (lf 9150503904843137646664) (lf 113812943986883) (lf 113812943986883)) (node (lf 141302345441441) (lf 972878683977744396) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 12013707411) (lf 3244369) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 918844280247222312) (lf 35737416622121) (lf 35737416622121)) (node (lf 5167947789) (lf 9150593983432754987092) (lf 5167947789) (lf 5167947789)) (node (lf 7583899689) (lf 999900282681540634) (lf 7583899689) (lf 7583899689))) (node (node (lf 14564139145) (lf 819740903148535836) (lf 14564139145) (lf 14564139145)) (node (lf 9076653868811560468630) (lf 105564659515436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307530437) (lf 101164466003980) (lf 119311307530437) (lf 119311307530437)) (node (lf 1080995317645164718) (lf 1071957878195994672) (lf 1080995317645164718) (lf 1080995317645164718)))) (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 12953329823) (lf 16107044875) (lf 12953329823) (lf 12953329823)) (node (lf 6644359235) (lf 9150449853951027707962) (lf 6644359235) (lf 6644359235)) (node (lf 122060556353690) (lf 7305793433487435923464) (lf 122060556353690) (lf 122060556353690))) (node (node (lf 918828892453707908) (lf 3457325) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 129204227498147) (lf 123155772080156) (lf 129204227498147) (lf 129204227498147)) (node (lf 4899528773) (lf 8855464086054305038408) (lf 4899528773) (lf 4899528773)) (node (lf 15772442819) (lf 828753600833699860) (lf 15772442819) (lf 15772442819))) (node (node (lf 10537312403) (lf 3342681) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607917) (lf 13690830888) (lf 132504104607917) (lf 132504104607917)) (node (lf 647243) (lf 8855446079352376918102) (lf 647243) (lf 647243)) (node (lf 129207851638955) (lf 972878685319921696) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10537361555) (lf 327691) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 7896161321232462676012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151126) (lf 101166881873968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753663525040) (lf 972885284000301124) (lf 140753663525040) (lf 140753663525040)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 1080949679992406044) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 126456320278586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305037) (lf 7010429357724455305228) (lf 15101305037) (lf 15101305037))) (node (node (lf 1695879) (lf 3277119) (lf 1695879) (lf 1695879)) (node (lf 11068532865973856059404) (lf 1053936877918584872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5973286921) (lf 8634031101774372962380) (lf 5973286921) (lf 5973286921)) (node (lf 65427854647335) (lf 7453205264187376533526) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10256777031044682629126) (lf 3228009) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 1035951066443415592) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770998051014) (lf 9150621011627589025888) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7315497005) (lf 882806693175001126) (lf 7315497005) (lf 7315497005))) (node (node (lf 85837127663781805736280084) (lf 12482723851) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 8634112148975479734316) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 7010393326728413020168) (lf 135804116066455) (lf 135804116066455)) (node (lf 991349) (lf 8781560015069509140550) (lf 991349) (lf 991349)))) (node (node (node (lf 1122313) (lf 3277079) (lf 1122313) (lf 1122313)) (node (lf 125355869618308) (lf 102265050841116) (lf 125355869618308) (lf 125355869618308)) (node (lf 125908377247941) (lf 117660629778496) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025162911) (lf 828750301761896460) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 9731940489) (lf 3227975) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 864793387331960872) (lf 7449468971) (lf 7449468971)) (node (lf 13893214411) (lf 8855473095452583051340) (lf 13893214411) (lf 13893214411)) (node (lf 6913040457) (lf 909828289865531414) (lf 6913040457) (lf 6913040457))) (node (node (lf 14563860629) (lf 3408249) (lf 14563860629) (lf 14563860629)) (node (lf 135802505339063) (lf 15704342568) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839151123) (lf 8855491124144743727206) (lf 5839151123) (lf 5839151123)) (node (lf 13503521126143666995246) (lf 8781442906086034505770) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1302559) (lf 13422878792) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 9150485880549023481910) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526426865737) (lf 6125039683181291503624) (lf 66526426865737) (lf 66526426865737)) (lf 1117028512710705334)))) (node (node (node (node (lf 155659) (lf 17249018097) (lf 155659) (lf 155659)) (node (lf 14966841503) (lf 1117015860944044043) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 8855464076158700388406) (lf 141300197630113) (lf 141300197630113)) (node (lf 16711950553) (lf 7305703361494888349704) (lf 16711950553) (lf 16711950553))) (node (node (lf 112709673787525) (lf 3211559) (lf 112709673787525) (lf 112709673787525)) (node (lf 2751782921) (lf 8412670146501176623132) (lf 2751782921) (lf 2751782921)) (node (lf 127007486189767) (lf 8634031099575349706824) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564909216) (lf 7969849200743446724620) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 14161207443) (lf 3375445) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 1035937872303685672) (lf 62125695672361) (lf 62125695672361)) (node (lf 112713566560397) (lf 125358553464916) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196226605658472488) (lf 7305658338692754096160) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 972878684649324680) (lf 1116978478555529244) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526455) (lf 8486403088396713525292) (lf 12953526455) (lf 12953526455)) (node (lf 990910679573217476) (lf 972854493581082636) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 925807) (lf 7969876242132420296752) (lf 925807) (lf 925807)))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 12953329821) (lf 774704900767809564) (lf 12953329821) (lf 12953329821)) (node (lf 15235326147) (lf 8855392020763685584954) (lf 15235326147) (lf 15235326147)) (node (lf 1810525) (lf 7969885227341442498568) (lf 1810525) (lf 1810525))) (node (node (lf 253963) (lf 3211569) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 126454307012636) (lf 129205167022243) (lf 129205167022243)) (node (lf 598087) (lf 9150620998433449492552) (lf 598087) (lf 598087)) (node (lf 7315693637) (lf 7305766418486741418004) (lf 7315693637) (lf 7315693637))) (node (node (lf 1286293) (lf 3277151) (lf 1286293) (lf 1286293)) (node (lf 1080969475564880044) (lf 1035944469373550632) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5302214727) (lf 125358687682646) (lf 5302214727) (lf 5302214727)) (node (lf 1062978719843958954) (lf 7453340377673756033056) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12550660251) (lf 1080958476085461003) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 9150539918246993887276) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110881991) (lf 891809491497566256) (lf 122610110881991) (lf 122610110881991)) (node (lf 974899) (lf 972888582535184458) (lf 974899) (lf 974899)))) (node (node (node (lf 1220741) (lf 3244303) (lf 1220741) (lf 1220741)) (node (lf 11476983971) (lf 7084324429206577840156) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 7527172407557188288576) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832738461) (lf 7969660049559096819724) (lf 14832738461) (lf 14832738461))) (node (node (lf 927837191354318982) (lf 3408193) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234445) (lf 837769590141796392) (lf 11611234445) (lf 11611234445)) (node (lf 119310502109321) (lf 8265105227498765598796) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941383) (lf 828753600967917590) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10671546515) (lf 3162479) (lf 10671546515) (lf 10671546515)) (node (lf 1466517) (lf 15033172008) (lf 1466517) (lf 1466517)) (node (lf 6510190665) (lf 9150666047623862812768) (lf 6510190665) (lf 6510190665)) (node (lf 15906726061) (lf 999900283486847014) (lf 15906726061) (lf 15906726061))) (node (node (lf 88521223397525) (lf 1008911876090232839) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 9150638997438796218412) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076770979996205891734) (lf 828743704423596040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121147495))) (node (node (node (lf 9740205152082650513412) (lf 3195163) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 56628540153895) (lf 105563585773596) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670172896167502018) (lf 9150611986836148224064) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 7010510422517748121612) (lf 1843297) (lf 1843297))) (node (node (lf 11879456905) (lf 3162443) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 1026922976333217832) (lf 11879702699) (lf 11879702699)) (node (lf 15772262603) (lf 9150666036628746534988) (lf 15772262603) (lf 15772262603)) (node (lf 7584145449) (lf 7453340372176197894166) (lf 7584145449) (lf 7584145449))) (node (node (lf 12416376969) (lf 3539321) (lf 12416376969) (lf 12416376969)) (node (lf 105015642841255) (lf 8412535047308448284716) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916691) (lf 136354877866086) (lf 14295916691) (lf 14295916691)) (node (lf 13503516619794991923246) (lf 7969849217236121141290) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6375612447) (lf 13690830859) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299327646) (lf 112162400469046) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12691900407449987498056) (lf 828753600028393480) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 140754200477912)))) (node (node (node (node (lf 548883) (lf 17248952513) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 1080989262411497483) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231053472) (lf 8855491097756464660534) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14967087259) (lf 891813890416492552) (lf 14967087259) (lf 14967087259))) (node (node (lf 95118293049477) (lf 3326247) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747488291) (lf 116558702215196) (lf 32438747488291) (lf 32438747488291)) (node (lf 127008023044291) (lf 8634040106774604464200) (lf 127008023044291) (lf 127008023044291)) (node (lf 6778806307) (lf 8781559983183671934988) (lf 6778806307) (lf 6778806307))) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 13422362664) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130305886822541) (lf 9150639019429028773972) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133265261609002) (lf 7453250305681208459296) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 85231410240267290920763402) (lf 117656804573224) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 109962706092076) (lf 16711688377) (lf 16711688377)) (node (lf 990910679573102740) (lf 882787998591647766) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 925745) (lf 8781560002974881234992) (lf 925745) (lf 925745)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454621) (lf 900805692213231644) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 9150548933142830039098) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 8781623031379431981064) (lf 6241820749) (lf 6241820749))) (node (node (lf 647215) (lf 3424567) (lf 647215) (lf 647215)) (node (lf 1053944578930204834) (lf 837764092583575592) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5973286981) (lf 128656283091016) (lf 5973286981) (lf 5973286981)) (node (lf 129757741859012) (lf 828747003898052630) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1745045) (lf 3440993) (lf 1745045) (lf 1745045)) (node (lf 1080969475564863632) (lf 14227767336) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 7449731143) (lf 9150666042126304673878) (lf 7449731143) (lf 7449731143)) (node (lf 7315742821) (lf 8781623044573571514400) (lf 7315742821) (lf 7315742821))) (node (node (lf 18143888236565) (lf 1008906381149601846) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 9150548925446248644652) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311441649815) (lf 891820486613844036) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 7453376422963449479230) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 73735) (lf 3178773) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 9150359765465805717532) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 112163071557696) (lf 125907840311491) (lf 125907840311491)) (node (lf 1576312652513853518) (lf 828744804203675660) (lf 1576312652513853518) (lf 1576312652513853518))) (node (node (lf 3288473613) (lf 3522881) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 963870381587218472) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 972888033719779464) (lf 8855446073854818779212) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108016365720846534) (lf 828759098526138390) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14429708439) (lf 3285391) (lf 14429708439) (lf 14429708439)) (node (lf 34638307680279) (lf 1117018059967332392) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510157841) (lf 9150621013826612281444) (lf 6510157841) (lf 6510157841)) (node (lf 15906676941) (lf 7969849215037097885734) (lf 15906676941) (lf 15906676941))) (node (node (lf 88521223348365) (lf 12885426187) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893935505438) (lf 8412553067204515938358) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287348821) (lf 828744803935240200) (lf 53332287348821) (lf 53332287348821)) (lf 7986798647))) (node (node (node (lf 900799099506311300) (lf 3326235) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88859811120682653817520134) (lf 8633977032190565351452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 8855491103254022799424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321753) (lf 6494019602851450667020) (lf 6510321753) (lf 6510321753))) (node (node (lf 1543675923) (lf 3342667) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 918839882200645672) (lf 11745452199) (lf 11745452199)) (node (lf 1053955576194228418) (lf 8634040113371674230868) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 8121098341) (lf 7969903249436533407766) (lf 8121098341) (lf 8121098341))) (node (node (lf 12416458901) (lf 3391869) (lf 12416458901) (lf 12416458901)) (node (lf 135802505322663) (lf 8412553061706957799468) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 136355548954736) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 7969903260431649685546) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 4228112407) (lf 1080980466318344199) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 14564384981) (lf 7969741112153366380552) (lf 14564384981) (lf 14564384981)) (lf 140754200232120)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516225552) (lf 15704580202) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 136351656640566) (lf 5033730115) (lf 5033730115)) (node (lf 14967005339) (lf 1071957875511640072) (lf 14967005339) (lf 14967005339))) (node (node (lf 774704907479523460) (lf 3260715) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884532267569981440010) (lf 8412724189696705167388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486466154191170060422) (lf 9150593976835685220424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789603) (lf 7969687075554907602964) (lf 15369789603) (lf 15369789603))) (node (node (lf 1243039678521843716) (lf 3178841) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 106114751783085) (lf 1026932871938015272) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097464460) (lf 136353669906516) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307900137643) (lf 7969786161343779700768) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 87421711769747) (lf 131950455947304) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064422427) (lf 8633995055385167888428) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106488855) (lf 101166210785318) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837104) (lf 972881985465417790) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454609) (lf 1008892084880736284) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412161093) (lf 123157785346106) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810645) (lf 6124985642184786214924) (lf 1810645) (lf 1810645))) (node (node (lf 1433745) (lf 3506491) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 954857684640038952) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899512329) (lf 7896161338824648720460) (lf 4899512329) (lf 4899512329)) (node (lf 6912794663) (lf 6493974572352735019030) (lf 6912794663) (lf 6912794663))) (node (node (lf 14295408773) (lf 3424613) (lf 14295408773) (lf 14295408773)) (node (lf 1466531) (lf 1080981565829988392) (lf 1466531) (lf 1466531)) (node (lf 16040714443) (lf 9150612004428334268512) (lf 16040714443) (lf 16040714443)) (node (lf 7584194637) (lf 7969786164642314584102) (lf 7584194637) (lf 7584194637))) (node (node (lf 15944730714125) (lf 954865384644313146) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124077) (lf 8634103141776224976940) (lf 4094124077) (lf 4094124077)) (node (lf 118211661586583) (lf 5460866824533992112136) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 8191327250706466537534) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1122439) (lf 3326229) (lf 1122439) (lf 1122439)) (node (lf 1417349) (lf 7084387479601361141788) (lf 1417349) (lf 1417349)) (node (lf 112713432342661) (lf 9150539929242110165056) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321431) (lf 828747003226963980) (lf 15101321431) (lf 15101321431))) (node (node (lf 139273) (lf 3227973) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 1053942375476805672) (lf 4228259887) (lf 4228259887)) (node (lf 12175202411205714526218) (lf 8634103159368411021388) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720617126) (lf 8191147084731138834454) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7896026205551422750854) (lf 3359091) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 1117019159478976552) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396716473472877428752) (lf 128658162139236) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1957999) (lf 7453376409769309945894) (lf 1957999) (lf 1957999))) (node (node (lf 990879889489084564) (lf 1008916276754251848) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691405487) (lf 7527172402059630149686) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526963769431) (lf 7969669054559328321544) (lf 66526963769431) (lf 66526963769431)) (lf 16712130743))) (node (node (node (lf 614411) (lf 3490077) (lf 614411) (lf 614411)) (node (lf 127005875364007) (lf 7822338307344378200092) (lf 127005875364007) (lf 127005875364007)) (node (lf 98530627489893313900199942) (lf 8265060189303468556360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212121) (lf 7305703363693911605260) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1812127763) (lf 3490125) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 1053947873035026472) (lf 16040452263) (lf 16040452263)) (node (lf 42336231399437) (lf 8412724220483030745172) (lf 42336231399437) (lf 42336231399437)) (node (lf 8120999977) (lf 7010483408616565243930) (lf 8120999977) (lf 8120999977))) (node (node (lf 14564139157) (lf 3506557) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651925158) (lf 7379562415175108132908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972254741) (lf 693631316683603980) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796814) (lf 891813893100847152) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10805829783) (lf 14227767307) (lf 10805829783) (lf 10805829783)) (node (lf 1441187618913386528) (lf 9150548930943806783542) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14564384969) (lf 7010528434717234380808) (lf 14564384969) (lf 14564384969)) (lf 1007709))))))
set_option maxRecDepth 524288 in
private def p42067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45a625d855aa2cf01c48b2d0f5043d45760f9807b22b9458e3378560a2c30fe4534515f86b242a28aec0ff06b243ca8adc249056d45660608334a2af00d40445155906e22728a8c52700ae10948a8515380ae45462588480a297452c05c514f920615728a6c2fb0571452e427883700d9215642a80b8a293015c0a351478e2a13928a2c3cb0431450e1aa8280a28319d47ff513f906e241a412c057104944f642580b8a13b427413a43d99122258c46283d8a27704f42ca5139906e22c289bc38b070144d602b8039097e01aa899c3f9063944c633a8560a1ab0fdc19a50a980ae4354498889504e6005400390a8a1ab015c41d886921a9432e8658278918f255c46350b1817242c410f512fa19e21c2450c931114144b617a878891bf258c46f48ed919623b2895c93110e9438e87180b8909b213405c4fff817215847ff884aa2530bd43ce5127806e015c06d81b700d6449642c8118a24744241ff512181d60cb288fc05701a60214035911d906e210a14cc3a10531446e031908aa2330bcc1f8511780fa0a6288ac3c3061a0ffa889c2f1065922f64bc88bca223433c443489f92ae227a887c90d11962122423c8a11262211a886c0eb05a20cb2875c0eb05a243aa885c23d0d2144264b488d0905320a44865107849e0bdc15c510585e20a02881c80512ce25e44bb51018ba605b42e4416582ca058420a482d905a245a845c2f121154106820867c919b0c541fd48bb9176260c466496992d625a2429c853017124464bc8910a1ff04bc1a9483187f620c445d50fd840e0fd287dc419218b03a4862485990b225cc41a50c781ce431a85cc29b113702e485c889a913325c444c50f9848a1b1413d50f792c6224287ac887106f258c41b50f380b202e4866814ca1e3039405c50ef930622ea876c0cb07e921064b988409fe3425418c495f8f6e20147f8895ea1d7012c04f50e992e6226a865d0cb1121439e11b8418a1b3016c86c50e583d206e405c808721c7212c4b8883ea1c3013405150c78082027a446c0410086078a415c8ed105302e44158854903f223444a881f105220cc47590c691cf213c05c48258172212c427881f104a20cc47390c7a18e01b286fc0b90902213c86ec96311cd436e44a893111d543661228274a1af10942d18484a1ab01a40028144a193432405c50d385fa018c1b1908aa1a3433405c4827904e02e2867c96310c9433643290cb92c6213a413c82710a14326429831b116720a445950c780121202862c1d7212121864b88860a18701a4849c0b9212620ca433c95710e5209e413886702894296852888ca18307c40a250bf82ea0d4a85ec971111921be4b9886e91c725c447150bb817221bc85cc973109942de20383f091eb21cc4ab88f4a16b207c859c883043542c68498882a15f0fd41798418a15b02f4196482381722134411886f033142ae4338957112542a60a28069214f2184852c9711065428e44290a192e6216284fc8291129427644a80b91052214a84dc843104a216c08c5099848a09ca84bc317212b02e4456909392e2212a848c049013d423e05e80bf07e9423603182fd2117091c1405089871a1fc21f7c06305fa091c14143ed87de03241f648b981960fc2417c82f1171094e12882530f8920b6416896c919b23341fe508782b20e0a842c0930a45420e11681e4a0ab415445d508186760d4a83fc7df071a1fca83ec80f0fdd41ee40183fca0f305642e75077a03600c2418c831119941d6124804b04cd41ce097906c916b23344c188b4a0e30334336506f841e0fca836c33d20d70e641a95069878a419e10b83fca0cb15a42fb90638c9a04c42c850618ae217dc31f81370b2141761ca905ca0bf0cf482ec13706a51fae3e387eaa0b7190440650598fba180440983970fe5244e4b58912a0af013c133505593062592829c0f10659246e4c1891aa0a30edc1dc83490565413e1958323019d41363278093046a0782825c25705f60aca824c2f90561411e17b82b2a08b1d34821c64109de1462820c96912d624da81fc6b71016163a81ec01f005a11c281dc24b04920eea81cc3b7077640de124903585f20aca819c5c30b760452818c4c1095e3cca817c4c1095e38ba816c8110fed40ae18c9029911a25c445648c392e2230a813c065093a1f8424d5025801200140008529095a167c23f8147204723a4810c95710cd407e0638030a03b201449f896b12f5406e125824d0f89172e3f085cb00ca14ec24e501980ca14ec24d50178f3a1e9c17a90158a8a033a809c6470a3d404640987f6a01f1f6c3fa500d8a4e157a805c42d085e0d3c3e2492992e224a2804c6470a45401e05d80c3048140160648240a007017c0778076a003238c7ffc97112053ff6091825900613fee17a87868ba317443dd85ca9ff315cc2ba8ff49fef20141fd897712f2233a7fac26504ba00c27f9c64f10193fc64c189749fdf0bec15a4fed849e0ac27f5c2c31fd32014453895d12f93f9e3ad8fe58c8e20327f1c8110726183c3f94d278f7e1eec36e86d705fe0a0267cccf91a0a176c6934cf98bbe179467c4fe18f8e1f4c3f54fdf9fbe0ef41e28a629fbf29ac1e08c249fbb0f141e38b829fb729ac1e18a549fb315b42b780309faf1cec5b14fd58ff60ce41e583bd07493f4e12782f705113f46188874105853f3e2a8855519b1) (q (ReplayFast.packedGroup 6 0x1aa48d75241805a041c08484a3247f1b2436787c48d571aac3e2523d8c9a203291dc64f014548e621a84330f89226e03e82e50742226a91bc4b50d7e01bc852d0a504e948d6207880c881b1034406523385e603c4203832ca4630cc440b8414a45f0e741fa522d8a82128a915c52b127548a6030820b019d489e01a84bb0a0e01ac912d11d010d488e41e890d0ac1488617a83330ea61e6c406521f8e9a1cba90ec8b507f542ce43090b2a4371a6c35b521984160bcc200836507d5485e17a832ca33701848cd521585ce239a909c753101948461f883f306860eea907c3e1019d48363a98ff2a417083c80a52098cf6156a903c41d08fd48163b980cea407040c0af520180a611c28ffc6b9093947f610d808723f7210444251f9a28e11d28fbc637100947d613a8019090147ce2a291caa02b0c0480a51f18d361cba8f7c85b108547b635086dca3d742ac13c51e98e921cba8f3c4c30cf601c487a821aa3cb150424d51e38a0e021a8f0c67b0435477e0a390ab04f5477605f80bd07e10b5616a880ca3b70e241fa51d9885211c28ebc02f08e547562618070a3a7406c133502b85ba1af43c8902b04e947462d1814ca39f24ec859514f9276453a8e6c57f0235472e1808786a393051c897d12f0331471e498876aa38b10a425151c3867a0eea8e0c2bb0145454e15f803522a546fe2cc86b9094546f641b806ca377150c214849ca24f03742619126a3731afc8dbc41d0901463646b8804a3030c048a1517da1ee241a8b4c9030ab5459e3a6880ca03b4074358515d8602033a48ec5a50f6f24743db5157906e01c28aac42908e9454e14d915500d1452640288d707f9451e217842d0f8944f602582d50a2e028a899c1f5127544c685390c0a24f1e4c296855ca23f0c041f950f98d0a20321c2c80f0fed0df61be87bd0709436e86d8480909f018c42750e580ae459a871c07921c5427602d909ca197016c86550d781aa43927fec0e523193f762979180903f017440f45cb8b9617327edc1331ff9224602d8890853301f414c4fd181be45a24c1c52b2261260616f913292ff01fc8a3497d80fe45f24bcc2e922b925de02e90f892e714c486b497181f2449a4b5c079223d258e0f5914892bb14a48a9495b80f2455a036c05700d901a602b806880df015c037406b80ae01aa038c05700e11c663fc87188e2f1fe438b46b18f921ac20cbc07b032d09ce02d8272811301e4044429b80fa0a6a0ccc07b0331067603d819c89030174240408580f20212270c07f09c111fe02e847e890b0174242448380ba120a0cdc07b033509de02d827684f7016c13d427580b609d213cc05b04f1053602c814c828f01640a3414980b205220a5c0590295051602c814489bf01fc26f44e380fe138a043c079010d022e03c808a8b0b1f2c2c245838f96160a272c07f09c90e963fd83a487571fec1d543a98ff60ea21d3c7fb074d16063e58580853b01f414e49599fba3f6a4abc3c31fa122de4b588b6927f25ac49f494f92f225da47dc97911f5228e4bc88a290f725e443d494792c6251a491c9631245216e4b1885a927725c489e481d92e22072477c971129d23664b888ee91af236446b48c191b22302455c8d91155220646c8880927324ec49c491d9276247248bc93b122d23fe49d88fe90ff24ec43f494d92ba253247ec95d11f925064ae89409297260c4a548cb9196256a499c8cb1265249e4658926921b232c48648e191962382498c93112b125264988948925f255c497492592ae2492444c9571111006e4b9801a91bb25cc46e4805930220124bdc97f100925de4bb880492eb25d4402496192fa2012410c97b10091ede4b087b68037208400d481d903a006a8dac3a103e60b941ea517b80b645ea860c0ff00b243028d8c1e92361441603191048503018c140428980c60a22142c06305090a0e0318282850f018c143449d80ca12720afc06102bd01de02f8076893f019424f44a180ca128224dc065093541f63ed907ca03310c480c5003808a400a7e9c0631fa546ce3ab880ca36301ec07c81b7032d459e33d84c322cd46be3538030a35b206c40648a792ba229a8d5c8191fc946a62fe91a78fba1fba8d2c8191fcd431615d90c4a3471d6c28c429f80f60a7a8d0c86911920f6a251c065094521ce86788c4853f0674439829ea33f19b4895c5710c55227e3a782d690e7227c43948c99262232244ad12b11294266404841291230ba40f983a121320f6c4488963118943c60b1835291ef232c47b50b5907e21b64b8886c9097038403f90f10cf642d4425508b80c60e2c845519d805a11da8cdc1ff019d46660a88114a32f091c133519582ae173a8c9c4910b9d464625790de9137226c14f518f85f61e22428c05f008a01da05cc85101710e1e0b78386a1e3149c87850e3a1c602228a1c543019d219607780ce90bb04644ab885c909f015c05c8057109e258c432914302894636258918b8f2615728c4c3f90431461e3b08b6aa30b01f4879518391c620ca8c0c05700fe20ac8a8517f90de2392888d111043d45f62129146a197432c05c517b85c642624afc63b12bd45e647288f192e623c28bbc2ef019d45d602b80b9109625c4419806d000e42728b9c329019d45c60da916f809a02828b6c05722d9433605c90cd028d45b6035800908fd45ae03182f1019d) (ReplayFast.packedGroup 6 0xf560f683d4a7f30b7484e481f903e09d285ac0d903ea06fc8f190b527c94fde32181e4a7eb1074254847ea7e70bac13a53f18ab646f68de8906a7df149c27d93ed89be111c46f88f2a7d7407c24e53e98a8612729f3c0c1017e1e229f2c0f9037e06629f1c2e101ae239a9f0c2530501211e1d082bf27c2065c0028015108d4f8643a88671142211414c800701094f7e0fd82ed07b5211e16d8846a7bb07c407f814ca7b701640fc8852a7b315cc9ebc4390f894f5605d842b00a200c23d2c2e304f51e863d088070f494f4e08785bf02bd4f460e992dea79f07dc0a653cd8c82139c93051c983e203fc0db91c8a797039c03b53c98f8a4f1e29f8721087213da9e2c56927871f943e253c18ada11ca9dfc6490d194ef61c59080a777080499053b9901607840ef804901454ede2778520a76b1a6435b53b391fe250a9d8c6b700a64b329d7c75b013a0b5a9d6c45308ca00c28cec01f23394eae3a283c3061a0b229d4c607258d4e9e02680a6a74b3ce47a587151ea14e8e3ed93a190261fc29cfc8130c161fca852d0a500d94e7676b8f3b06b23dea8b3c6471032459a9cdc7db0fe14e663e18352a64b4c9433e5397847a10629cac23d08294e4e31b938aa7231d444064ea38c9e147a74ecea31d3a06e47224937926e19f29c7c6030b1d4e363b6893110a5072e402888103954e2e93f8820a71315ac31552979016078238bc295252e1c5a9b8c7fb077e4dc20b2c80902c94e1e3fd9370a70b1f4c9c2510b9032442a9c2c35d0fd620bc4b75383a006106288ec03500d644744ad5381845e10529bfc12f03b94df63ee87f2a5434a8441052cba5961602734c1bf1cd14dee17b824f05054de689a9377a14e05129bac0f126e6091c88287e305e20cb4203833b06a605841c0537385e24daa9b8c73b052a25d487783a484af095412b87c4a6df1f1412b83baa6db01f416d8852a6d7091c1415369a2f213929b3c6830cd94d963628482a6c703fc866536189ee4d7e32092e0a6bb01fc298893aa6b70ba40fd88e6a6b319c432e535781d60b340515355840e0ec40d9535381e24d4610080cea69f03c49a6c203019d3e9e25d8fa6a697150c250534985de0b2c9a3c24905614d1637e86f719594d0e37586f10dca329a9a0c3c307f94a9e2b892a6a67f1a54358533d89fa13ec724533b8f8e3f841e19102a6730f0c1888ff6a66f3a5c23f53358bde249c41e5333806a13f40434847857e02144239116a6631b4c144532f90ce2114043532d83e203fc0cb532b85e60fca994d13f0ab94c9e88e8084a64b24e44bd532381be149c86651cd807e4732990c2f9019d4c7e3a6872a90b312f42bf885900d54c761d783eca63703dc07f8e3a90b3216408d531586aa100c98a5319803620d2866c05921994c5e0298030a62b0cf41f653138d464c463f187c487b30b94122835907b209ea987c09505ad4c3629b86bb09014c2e06680c10506008403b53098f260c72983c5b7260b0814085815ea60716bc980c54109414b4e29d92d2a1a307ac868814aa5ff081c1d882f907d54bf61d89048a5f70f2414983b4a5f30fc41d79210866f03ac051432f866e02fc19752f787ba0d0c1da52f58c9e02740f252f385e60fd2978c5451ff54bbe307902ca5db15942eb8582a5d70e6420a52e9873243fa973c81310194b96322880ca5c719142c752e18ae2189a96fc105036524d643d8934a5bb0be41f952db8ad6163a96cc605258d4b5e3a4880ca5ab15143c352d388621272968c7510f4d11e6407880c88df11bc0118478a59f013428792cd885611c2965c91712f54b26408880ca58f18fc2b58590a4a313bc92851c38352470a962c637088a142a961c56b0b294b060d481e2a57f05643f285d2a57b1f941c052bb88c2165a95cc8150d2125364b0894d0e314ade3df86b700a610b423852b58ad21642959c7e502b20e02958c2a907754abe34d8728a55b19042778624a557190c95352a990fe25ea953c1a90c4d4a96230903ea547245c4b687eaa543244c2c1529f85f20fc294ec817101924de49a8937122225a42c187ad0fd54a6e09d8594a5331a7c34e8030a50b18d49425297929625d28b9c56b0c4944261909172846b44241fe4225846a0894067529592d23f82949c3110589240648088ab058d4a46154872aa51f05fc0ef47a9900a1ea43f5528d85520ed2945c2a925130cf41da528784920aca942c07b00f24a0e1e29281842e072293fc9690fd549f640c880ca1fb0be41d890fca4f7016c47590dd213e239c0088274a4f301fc299893aa4ef03a406752758c8218aa939c4290992126a938c84111c93e2e0fd81f91db13b7e7c581f71dbd49be240918300d949b602c85a312e6408c0a6526b90c220fa1eac2df07f20f52934c03901ba0a4425f806ca4cf1a8439452658c920792255c0390956120474bd18300d53a4e74b86c51d25498e02080a0a4c319a42b88624a4bf081408581b2a4bb030405f91cb24b71a843c252598f1e1aec3b4468f8c1a1a2e34788090d1547ee04291fb0435495e088833d03654956808902d0481494e0fb83590289454e06e828b05c609148a952518ae218f432f8624a49f057c2d98192a49b04140fe81cf0365492e133833f06a5492621485c323c9491e06c803d0a0e02228f8c74b23e149160d981130c49490e107866ca35f))) (q (ReplayFast.packedGroup 6 0x522ea448ca90e0a2c32a44c7070e062d5aa43c6e30df21bdc657534399524d0c6515327806a4c9a80ac05f01ce4052a42c4c30cf61582a41d0ab0295498e0739262a9030924133547f8ad6189aa3ec20925bd438e06c852d21c551ee3e2914728f31a940185477902e1e8aa3ac41f09f6137aa39c3bb07e951c63929360a08f093c823532781a64c9c034546f86ca43f2a36c80f07321fc2a35c74d0d4e13b43945469865a1d5419a54678c92519640a94448f03082c1f9477f8efe03343c0546385e20a0aa30c2df1fff03943cb8ffea8bf0b34500c04d013d27ce50089f30bbe27c2500c5e50bb628029f9c6c527e548ee05d801d2476027aa2ec8d909bd516e32781e4a8b3192c2ca545783a20282a25c03b289551563b886da8a9712bc2a55453a22e22849b6545186aa4bfaa27c40107e5254e4a9876c9cc707040db8e62a89b23bc3b6544989f211c2a20c061031d484e0fc8e318b46051a701d2c708e127ae0fc8144933f0c441e183fe932b15ec238454b898a152a2c6c6410a3d152e032805f0b1a385c4ca84c11c5e267c6f5854b0cde017c03280611bba07ac07b8147219e221c435893301760074071821b036a07046e580a1013e18f43ad880d0d0238c429586588a97017c03280611bba163470b8995133e37ac0f580f7028e433c44380e313d6086c0da81c10a96372a4f5c67513d5152e02f80650176007404f82bb0a96484c701454b81c6017c03280611bba07ac07b8147219e221c43190e900c637d4061802500fa0b8c12290cd222e152c1ce821b036606dc6f150b5838242d2909c0bb003a0b3c04f50b581aa021a4cfc06500be13040c28e2e932b163402f806500c2377408b84a5132a267c717859d096e38c47139213216a045c40692c72881484e030805f0d0a062a85ac029003a1914a24499f932a181c307899e944700fc85a499f932a267c40a8a230c8e484aa25c1c123f9288e2528029003a11c4a25499f94461c24381899e9447288c38389a2a3df00ec06a91ee932b017c0328e1700c237744ca8e2f030a37aca26867514215136032805f0b32031c061866d1c6126562ce85dd0bc22654506544b80ca017ca23c4af0972389aa1fc4a71c2950f603280630fc21b72a1cc18503c91636257858c905320a42af4dd1a87221522c6c58d00ca017ca1e458d8b1a05fc6e8541f852a3f522c6c58d283e017c6e880610962373c6eb81790b4637a433a8a110bf6281aa1dc86b287324cc32e541f80be0194a1754138fa21faa6e8d41306a23742758c0dd05160b7449d90cd1066001403449978b460a2c4cb4dd180ca374425884c31d613746032805f28763742a09c065288e12c42618fa88b1b512c258858c9f57091484e458da83e50e47d5944b2826130c03284a51f5212ec2c68fc2a1b30b8c86c541390322054a0984b100ca50fc2618f92a82712c4a09828b1349512e7d5941f06a2511a2c6c58d02ee1a422c6c029003a1634a24c64708e1511e032805f1c2e12b470d54458eaa2032a21d0f704e946ce0f5821e9f573eaca0f805f236605fc70e543f818a02ec19a51b3a83e50e47d5943f094a017c33f8681094e05fc30391b31c2950fe7d5943f283d3eaea1c941f094a01947d5867f0d0205fc30391b324e15106014801d08ea1d5c2384fab80ca12c40bf8faaa36700a400e8475236611c2a1cd439142150fe032805f02fe385aa09c06500c6504c7b0541f80ca017ca0f943d898a3742a0fc4b1283d50ee2568dd2a87319bc4f5543791d2437481088e7001e051aa1ac7bf0f72173a4e9c98f042e274a86bc07b21ad1b7e174915e8db71b7c3dc86daa86707ac71c5431806a430a4f5c06500be12bc4f5942f898a385a8f7c1c123dd50b64308144a1a313bc39449eb898a27aa707c35905d243424f5c4af0a9e2654032805f1c1e17542f485e30cf617744f58a0513f637ac32581772569383e257805f00ca38c4a16854b0aae031c0618e2f02fe06146e88deb1c1e16643364e0f80be01940308ddd03d603dc0318df5018a030c86682e305d20b747018e211c1e10041f883b12392378aa16c05f00ca01fc03d8e2d0c42378aa15c75b013a148a89dc64d227550a621284dea6c707c49b154278c7e20328f7c08723de046aa12c7530e9213daa11d2711c2d508698c806aa83f019402f84af1ba149be318867c93eb0064003926e932b507c4fa8995018e030c300866ca83f279c3088994a83b08440c4541b8ea21ada224c03900d6112446e8834a82f1d6c82d540f864e1062938c4b109763e92501d271010d0e463ef8391274127d6032805f095e131471849b78eb220324cad40f132926662b28580932b26541cc8fb0932b0194030805f136e2664a0785d1132e177426c8994936f506c1cb88130fe61f6c3de937d28324174a0b8a03136e175c4fa541b80c2017c1cc8191031e04bc80354198fbe0e34a00541780c6503c7a75415862a0ffa255c41d0955504e032806300be12b42618df4a81b44e418c4a09818e030c0328061281a19b24fac9f504de26ca4dbc9b704de2822a08c8dd088d280e50189b504de265aa07c0c701860194030866d0fba50362b885cea8173eac3628fb4a813190c0d481dea80f03dc866540585960cb2a01c64310195006031806106760e0a9ffc06500c64ff634c86dca7f720e447484b122d9) (q (ReplayFast.packedGroup 6 0x176c2f38c94ab4f126c36d4d29993e176469445dd99f6177464847cf8fa61f3c60a55a58f8e4e2aad1c8070d6d568610081deab3f0bbcacec0eb0661566e1db959986920d2c018532380fe4c8aacbc22d03ca039c0c55595819a030419847a992de1ea2ac9c2ef0565412e1da904b0f89564608d90a30435563e233842b09ed56361cd87f697432e8439c8ced8e762e925d0cbd10e8e33b25cfcb9f0e721cec39a8ba099d333a439d873517a5562eac587390e762e8aac5cbcf0e8e33aaac4c64d026218242cb558787ba0e3ca5955858dba1b64ac1c54309354146064820f20a154163ab9504ab030bfc3c2557f92ae229c46983faaafb08440ef557b8c22403aabcc94f119e0ffa674cd710e822f3a5e6c7c320712e7e5cf8ce90e8e2f325cfc73f0e822e7a652d5790dee1c0c65255799ab61bf46594bbfaaf21d0439e8bbeaaf3356c3a28bcca9b318d4a6c55778fc61a943e2557581d6027aab9d047076940d61dd9035076d55c63e083b4a08341043f5556f8dfe292aab6c63f0ad6163c963842b00a211caab5c083250155a63a893b4aacf1f843e2556586860f9c1da55638c121642541d5630c6618d45414a3f8c7628faab1ccd30c762a7a544ca8919b618ec5534a898c6618d454455618c7e15ac029955f809e1652aaec30d1fed550e3a89542aab70d0c3ef87c4a9cb1d54a725559a8d21e82aabc745129d42163279084a7b31f949ec55558a7e1e72aa9c6470d11554630887f6a25344a43d3512da25a1e9aaa7c3432a9b1f8c1c151a78c02469a965c7cb2595552e07587a0aa931f8424885c8a767142c9d986b0aa8f012c053493f927e2082a5ec64329794f5e21b93d6aa8b09bc73a5543901e1e72a4ac6db0f42525488d4d218bb617946904b9d8e6e2e72780c0830a1524fe49f8f00aa830c0c3d3553f86860f741db4cdf99be1d143a18b9e99bf2efc3a38cde973b1cec39c8b9c95033fa416348ff810625ec47f850a94ff2a04a9f8a7f0c662a32a9fc6350c763302540c6370c6218e4540553d80960282a9dca950c76332aa9cc217229154de39c873719c554d610b9122aa6715e40d88626aa631f8436b552f86864c4aa96c3ad0f8954ae218853b09ed54a6268804709b1549e2ed8a98aa4b1e5c742552382c21742a90c7db0dc1547e38486f116a154760929198aa37032c1f955198dee1be465a529b8c9611a494d5517879608d24f3c54b13cd278e2a589e2a99b1f44a665515840e0fc2a89c5730061448e89187eaaa231bfc5b3550f8442033aa86c7e10b91542e21c842b0d6d54262ba8030aa0f1bcc599550588ba4ed2a81c5db2715540634c8f84839b085c0e654ff8fba17f42e44f858fb61b5a78ccf190cea3e12a7ec22725d5322e2ef85e9191553ee018834b29f315d43e254f781ca453aa7acfa71c3553ce40a868ca38347040c854f18ec2344a833c8cf20cd53be0298522a9db178c2eb8c96a9d7117c2914235846a3f82a74c45d09a9539e0fe80cea9cb0c9ca3b54e388d6148a4a6c7f91299538639e8804a9bf1cd46b054dd85f61e82a6dc18d099e0622a68c7c929a1536610b81c699ef177467b54d7817e02f415c802b036532662f185e50bae3262a6ac1fd0481534e39a8737155153463fc87370d2a2532a67cd710e7a3572a66c5df27154fc606f93f0908f0b7c42351fb81aa47ea927c20d249d48de1479236a3cf037c8f3489b83e6226a872c0df21c9047601f811ca90b037ca4254718a7e51c2a25c0d528954fee06f93faa7df107c9f753e380f24f8a984c0e526114d6e02d935aa997036c10d43d983ee0f629acc52b26b149b60fc926ca4b314dc92c52418a864902815c28d20553ff62968ffc9fbb037c7ee4f018e6e3c022d4c7d10b514ede0fa819ca6cf19049db53658a6e4d929a2c6e52689478e06c91e2a6a70bcc9a94f8b84064d9a76fcf8b1dbd532640a87a6a98f1d4c3d3522781b2489a14cc2e50531260e0718982930303844c054bf8a6625fa4bec52f12f925de173897692e701744b9496b806a25aa9c7c645271d52ae32194be84a30944a5554758a4e51d2a2fc0eb28bd42d601d90b4a857193ca15540f902e503a99fc737267d4e7e1cd939ea6630bfc99854c5841e447a976c63125d94a9e32192a692b7034c4ad52af8e964abaa61c12f27794f2e02093caa0971c8c8254fed85ee3fb2a5dd4bb0146008401182b3019a13daa60c6c5103d52fe0d48628a97b06a431387c3077552ee05f80c1056600bc27b54b98a8a0bec06753bf8a8216bc9394237846e4efaa5bc247050152d67f482c4a9670d0c1bf54b18be6163a971c6030ad64b8aa57c5ff0ba152b61788286823b15fc08e54ab86be0a124fac247050909de4fa8276a9531f0436e54a78f860e0aa52d0a700d5528e19e83b6a383480c0c947838a7e0bec3928782903f27d440f4215920e1e4c17088e70ac2157410a84f923820c6a3d2c2450f493c06222933e9cd339a4780873f0e7a337a780ce691ab61d0c6744e698e6a1ce439b8ce08b53176c2b285a89cc7398c7348f00a94319142c8549f8faa1f446b7549d81e21a2aa44c6f92911526e3f287e3093d526637c86ed0e06355aa4bccb10ec232daa4ac7e30d321b5aa49d4930dd61c145875493962a1bbc657502f898a40baa48c0ef0669523e1dd82cb207152363f285c30705) (ReplayFast.packedGroup 6 0x59d402693cb005200b42148457085a52548708777017a03a4927866d2cb5493e3f085cf28f617241a6834f0676493a614c3bf078630a24d4c04d2b1e09844d4967f88ce116487080bb04ba59a2910cff52d0e5ab24d4d58f04c259d434c804d27965a3423880931352193c8869221019a0bc4b3f49a9ab1e09844d487512cea4f2c12e968d1fea049c026847101261e843d387790eee20240cf568d88525a32b3fd4952c96126aac7d675009a5acc326846708b2162c2c3826121c202ec06080eb0f421dc4ac794e32d2a00ac125947b2cfe5a7ab5ac7e32cfa1f12b59d6750d32184c3f096b305a203ac196877905e21b62b59d6750c261f8434c943d009a0974a6187a10ef20a0436e84290b5a5a3eb4387c4aceb1d44b4782bb2cea2054b58c7a722524482b56c12706a559d6b4782bb009a0974b56967527965acc075832d0146033422b849d2d615aceb4782bb009a1acc12e96ad259e5a2c8f8967527961e849f380a308ae4fa4b58d02f2d5f32c458b86f319795ab6026864d08ce116409e90e129c602ecb4ac1a7006159d6026968f05760974309967501d60cb405180c50c9e115cb4380312d2a43fab3ac04d2d1e0aec96786b304ba5a2c8f887510f421e9c9f388090146115c967804d13ce00c4b3a9680ad5700dc03556a98e8e0b22b53ccb10de62c5ab52c1eb21995a8e2149686ad432b9457a83cb16095a2e3a882b72d164abab4fc56b2cb55a7618682c0ad370e0c08787c4ad3359f41bf56979aea0a54626568f809a4f2c130968f01d6028c196864f08ae0314066849d2d0e3fd409383532d1a5a560d3928ea85f12bca1756938fca53e2b47c261009a1d443d388092d1e4b3c215850f21c202ec09e8ff5034e538ab48c72f04925a2ab47c75104c21e9c40a88090f4201349e589a904ba1accb4593e70146119c22b8ff527d259d4b4086132d1b40bc5cb568b8e5e1dd41585689824e00c25c5cb8d0bca2e2ab3ac1a72ce95a1e19f834100615a165be8bbd17aa2e1c5d087fb077a33349c5c7c70f9e4e2ab3ec3452cf9178e5ca8bbb0bc62ebab41c20d03215a062b8965aacff15acb3c567d868e00c2b3dc2ff050559e6321862b034619b4b3bc5450f4159d62a2919f01921e22758c05b1d6159ce33a8f2aace31bcc5b342218cf63c8a0cfc031019e08840cf81deacdf069c3154ccd8c6218cc666423587960ef411a566d833e0772b35c7e50aea0d1c3e256698c9a3f6401881290b213266b3596691931421e3f29086a57f4afc309566b997a347c2f18d52acd3179c2f28ca09e4f3e7c7c183f91e4d599e04e8ea2accb041c08487c4a8731934a1c8590acc7080c336550f845a543ab30c20107e1597eb298f3b051e3822b2ed493162632b43798cb8acb7190c3125659945626943798a1aacaf091444d565581220782333c5790c4d0576333815d0ba5594e14682911bdd5946331868ea7271f1c2ed939291332264441520f87be483ab27c64924f958be40a86492c5d5936118868eac971f8436c5649825e077c03b9647a60a062ab22d2872511590e0fb9460983b1f4c60e49a98a9626a2b20c1a90c5558fe3c98828ac7b02fc05e83f2ac7710a424f56398dce35aab1bc6fd0dfe1bdc589493f8e6e18dc49f56358bf25812b19c6ff160158a62229628ac63183495c562f84621a42828c1a120a158b640a8649101958ae4788904ac53110c64356278c9a164267ac5df19e953363e394cca5f74bec1fd5625902e413c20c56238baa3f82b10c7e10f8a51e63519478ac3f176c695561daaee00c2b0dc1a9076d586682386daac2f1bfc5a7561588aa1652b09c05308e658460178266a8f71f84a3d560f921a222a5d3c5df0bca2e9a953c1a9254e19ac96e560d8dfe2d0ab05c6ff15f5582637f8accac0f0fcc18082fd0db5581624884d0ac071d4c29156019146233aaffc5730d46559aafec57326252f3e3a28737179d57ee40b920cabf3443c2ad545385b6514a49fc7c90ff224faafbc3c3231a4d02ab9c3432ae652caa2dc1390132516aaddd5bb1aa117d62fa92b4abeb0d2c81a55eb8c9e57aaaf9c80f21131f7c84445fd8bfa1fd25dfcbbf0e6a1cec39b8bc0abe32134af7c8f128e957b6098860b0b2157ae3a98478a6df4dbc81a55e991562512af3c31129694e260b581dea28701948a14cdf8c9a06a49c44b9d973a337aaf2d2390945578e08b85d50b05578617f93e0abbf030433655dd83520cf481c55db87924a22161c30d100a3fdc45583c92ba60b0aaecc5731fe9575e188830f15f157561e495d385264a22ae8c31516fd573e4679114ab9b0cf4ae5c39521fd57262b987c4ab8f428447255c5871a4202ae1c61107370e6c80855c1a75a1adaadfc3930fe94b761dd92dd076d4a3e0c2928eab7b18dc66b55bb8ec23522adcc2470db956de17783b4ab6b1fe46ba55b38a7a13daad8c7f9129d56be34c95a8aafb0654abe55ad85fe0a02ad5c49109b1564e1249592ab531244a9855038fa2540a663c58111fa24525d5ccc70e8e1ce45d54cc7998e1cec5cc54e383be078c07480a2a6230084017847099ab1a649884bb997721ce439d8b9a977333543a38bb89a53193c3ab809929c5326668485e91925323618683fa991714f433645dd991a326464585dc99e756641da4c8d991a56a46944c8d99e6341c2f08c8cab53)))) (q (q (ReplayFast.packedGroup 6 0x11faba0c0f903d20662b9fc67303de532a42cc03710b15cf60f881468817102c40651d183f24742b9dc41d09525ce62bf8446ae6f1a6c395547f8c7e51fab9acf4d06b23e7ab99c0dd00d95cc641c806aae5f1a84948572d8352169e3e183b68acf03dc2b385a6ae571f9450357299f461b147ce57278e4a13daab1c64d0262558ab92c609258d5c8e19c835a8b4b15942d2572181b6086487a806aae3f1184a0d50418c6217948205319a63201b2b8ec5a3266d5c6e19c83cb06b55c661a1928cae2f259c4888998ae2b1f8ca00525b8fb6496c36e52918e9e4a42b89c7512e2311849da4a0d8b3227cc4fd85d714195c3e94e94c4adb71b4cb3d54d9878a5362a7ec81329f94fee29493faa6130b8498456418c865b6a889c749222557b63219640a86f1934af64237903208da80ac20f20294d9e3a693668ccf190c33352db8c7e4b6a7f1c7df1fc5085645882149c1f016c707482780b2209a28ec059286d146e28e880b0a35436e36290db27e55c360f591da9127224c41c8069000e09d299bd3fb096240844b18017000a4cda9b1c07b26c55c2e0229076aaaf1f24aab5709892217fc26c5707864a0c7c06757058d46126ab81c3151fed5c0609b96faadff014423856fd82be0d041a956fb8c0e5282b7cc2f5269d19f610b86350cf944b6896879cadef5bdc6b8873f19d55bde39a873919dd5bd606480cb0f095bce2989428ade359f4b4956ef8f761ef408a56ed81ce028ab75c69d08b21adab74cd3b197a176468f56e783ba4c140c456e58f821ee41c056df8da21f12b63c7510d364ec4b4856af841e0fc2b30d66103115a7e3f186dc8053098401454cd8c665332b42c6bf161d58beb4f8c7cab9308040ee522180620694acd4d078fca57224f1c2652441277e123908693b70cec98940299a0e175432187512c5e04f495a962d0052278c2a589df0bbe276ab17cd070baa58bc64c8d06acf304c49d4565b88fa34ea683cd070ea258b2683c9e70052341a625c7fb0ff2312a014c643027a596c927802903ca11b412e9221030a59a2b2dd24f0b2a15bc7fa524f88b215b42ca51138ee21caa683d6c70c8600a488989e318fa347c6a98b6d0f9618c492794f92ad21dc4683826504ba4abcb6c96c2a9f32db465e86f51add493e5ea830d07865774ada8d75189a1cec7fb83cb2986307a7f6c7e129f1341e34d87510ee25a443958fed2dad336666c8d070c66332a66cc6310c6e3362889c64300521d44927826504ba279cb6f851f0ea24adcb42826513ce596c3e086b70f425abc3bc9112acb7596cab496aeacb700a43219685249e09943a892b704ba279cb6f86b3207a1f14b2d96790fc25abab71d3e70f415b7e3a896df27621a74b71565b9fea15dcb2d4cdb825e0792666cccd1a1218dc66d56e389ee5b6c80f524f8d36190c014875113ce493c35b826504ba5a44b6d96c2a49f279c32187510d3600a4b6c82650d6e0974b61924f0061420e0979082adbb083c1db56d9834a049c0f156d18c622cdab46d67d27855a1632196c700521d44b6896c92dba5b64406851f2d0a1e6cab49495207a10a47fa5685a15a147c95b95dd2d925b8c34e965b0ca219b4b4687cf2d0a1fac4b6896f1272235c09781e504225b946359115169d5b96666867cadc75b74132825d278a3fd2b6cc7512db25b7eb6f96e18d3a115c35b56dfadb63fd2b6ec0bb018a0cb2b6dc127034e078ab6cc4f70d3a4ec2b6bc6db2c964062b57d6af2da71c243788b608ccf069c33353c38ae24f0aad3d64b2b4d5b2606696c8ada3190cb6380290ea21a6cb6896d520a60cb405d851f09da0784b6981e4adab0bbc17a872aada704147fa56d18d361d44406879b2d9f4ec495756cd80a61ada856c0c921595b2e1de8b7ca42f4f9c90b56c981820cb28f1c03d23c55b1e40b875128055b1619e8352ad8710ac018523b828e003c49d51db81ee051a014d6c3005208bc130804b102e1d4440688170c9e48ec05180bf017a0304075962523b6105ab61d5cd00515b061378b16ad7f1c5414d55d9abb25a32b4ec3c32d395766b4995d8991b0f0c64656bd9c363e0c1458f4cad771584b5cc11921422412b58c12f031d5a560ac9087257a4e2617e828280535a5401495690c86012cb588ff52d0e049c0d3857927120d4ab5bc3010f115ace2a0849cad63152cb575389a7120452b4bd69717a95ab62d19362ad3f31341e58c1ead231a6c3a89691255d5a5601487510d3a1adab46c33b278559fe2758518aceb13d495756498e762d9aac7c64f09da1462a3dd3e90f414f163218579034e4f149ffd5b30c554f16321965b0c4e13dc0d3901e8347068c313419f8f7a4ffcacc4029833e116423380290ea258b402682612bba438434d80bb017a0304acc864d035215ac31392dd278a19b2a1ec771255d067e96780290ea20984aee869b255e1dcc3ba872f067a5ac440490ff2bba0abc0268351287a11c404989e7033d50f6967924f885a59024d4c747164d00a63a88029102a0984b584029809a26a415d958f2cfe00a2889c7bd06765a1c9f084290db900a64f3958f009a59d44d482bb005211c4327924f0d3209740498ff52d0e049ca1e87bb2b0a51ec88987a0a8f7193c3bc8777033d50f6093835319aa59240e8816b0229493e34c943d0fc23fd4b4394f880534b3cac789a90576) (q (ReplayFast.packedGroup 6 0x14ac86641a38c86068ac39c64f0a3161c628384fb1c9946f606f91bd2ed961be2a196db0da600bc251586d83d6167c0a5586b8a5219ec2568560b0d3008c24e583f80fa60fac33c05308ed4476069911cb0cb13ecbb68715120a23c4270576d89f65db2c31c2eb051e45d2c30c1f110ce0662c2fc0df09861584c2ed13f00d5053e0a78114b0b7443c2ae5859835e528ac2bd0cd0a3a615600b847eae3b3c347a78ecf1e9237bc295971cb0a70eec10383b49cd708a43454dc39cd6370c1468dc09cd70a3c1488e6ab09f1f043919472a9fb1f141d6872ea28b04440d94fa597f230cc1e58c609bc730e460083cb18cd0b1e3a382c68fdf1d24b6a87750f3d16264078749101a18f44078749101a16243f787dd0f721ef43ce87730f4e19b430a96dd26921cba6e5c7fb185516263a48dcb24361624407879d0ee232c465586e9162d29461e183c514a1372e3a4880f0f3a1dcc89487a70c1e182c300866d017a083c6e5984f0c8253f4237940523e1065e07f8843107e2114867886d111243048a281968b13203c3a4879d0ee2378c25785889bc74c0c98085c10fdd16263a4880f0f4e16246f18e2d81de37ae02380769bc737ac0c38de29bd7130425c8fc29bc712e47d2458993ce1d24407879d0ee644a43d3934f205e13146f584b91c4e162423c4dcb89de4f1c47ad3b108dd162638885890c2a38b429386430c82185c2378de323e207a402990eb269211c46e5839d083606e427288f503356146010802f08e9613e3a48478aacf15a4ab3584d8c9208c4b18584b8f8e3fdac24c80b0f4d4e4e3e89392a5cb15942ed8582a0ab3f8482a8fd49ccf20549724e639cc6399ac23c603257152c623094b0b08b191430192bab0871d4c3ce5841873217f2c1fc2e5104d60f631e880cb0771ef43e086d6a6731d0499c55798c6a0f043fd82172af160e621291909e873d0c35f8f94a9531ef4a54583787321fdac1ac66d306718f431558318372086ac17c58b08e9464602e80d9232160b686e8480a2ff23b4be348478372211a4b9c97322fe4edac15c5710c5960a6969851eb04f1d5c35b58258eaa11e2c11c7f90e7218ec4a75821805a15dc93a981faf361892c0ec6350c622a3ac0dd819054a33cac0cc0310362566ac0bc4e70cc21892c0ac3b30f89604e3fc87352b496046b62804f2fd9603e1e38635129d6036344980b90161e72af4c745059257a4358580986021caac03c23d0c25601607b81f9028d600e20194c4b00303dc0a45183a3065d0abffc84121695ff6419806891b7238c46d4a0381b25d0c27e8a02aff707dc8ed57f981be44d2bfbc9f314095fd62a286d6afe75be43ce57f18ef21e7ab9dc03f2e7542560729094afdf1a8439557ed85520abc1335779aef252b43cf57eb8766187c82557e987965f9e3fd83bd1fed5f962d79018afc70bf49f057e1854a0eea8ebc02123ad5f7e130832e9f1f12ec7c756f1ade200c2b7cc5452df15f7627794aaadbb0824b6e572384de5c8a6eec05700b201746ee57db81ba0a443cb9794afb319d410e57d780ae037416d80b8aa3b15ac1a181b12a3941e63f29078afab181c2cb559181ee07acac8575d8c9a5d72b76c0412dd95f363a782a907720ed43e086210e5d444e2a297b89dfb1a848894e5faf9a3bf472f57d3820a042431357d18c9a1652a58c56929615f3e3b89266af9b070472f57cb85d209e2a60c53729815f26069806caf8f07b40718854af8b1f5c137971aa3db3f541e588309ec7192c2cb4f5f8f9618e44a74ea59d4a3d7c35d8f629d4b1afc35e8fc69d3f1e148f687869ccf393c74f81b91d49397e73381b71cbd3bf60df8efcaf835f0cbe08b5716d21b8c5af57c3af865f145aa86eb16a15f1637286f716b95f0e37986ff0e0a3552be0d7c11ac21bbc6ab57c18dd21bec6b557bf8e023582bdec35108315eee1488070af730c043c257b7806a0212bdac0ff028d5ece37f8a46af6303fc0cc57af84ae0ac2bd6c20707624912bd5c1eb2e415ea612b9048af4f43d403457a585be42c275cc1ed1d715e8e444821eaf4310942978480af3f00d40354be18fa61f445f0579d821e057abcbc01f2f2d0e9e19c83a6af3708240d9579980fa01ec72e509585c242549845797805a11ca888c1eb22220512bcac2db06395e4e4708848af231d6435b578f90221a428f0c0e323c15e3612782f705015e2e29d843109455e268cb978786760e240278352af0b49ec24097838026006484e578185ea45647fd5209895a4822bbfc42b2b655cde3a59736aefb14e43b7577b89de49d2bbcc2ff050d5dde907928922ee104abbac159032145763b9915caee70374a06806caee32664bb7c82d28255db6293855c8bfb1f742fe576bad0e00c40918352aed30e64aa8c80f2aa15d9e35184970db9277e1c5833b13be5a52bb2c1370c12164a21cc7bf0c4e18ac21c95b2aec7190c23c5761827a4b1abafc12f2b2d5d767ec858eaeb713d4312575985f20fd2babc5750b9d5d561c49080882f205c20b5281867218d41e09281079621e487783a6aea7014cb61569587165a52ba8c75525392c8639f8b20ae9f35743a18ceaae9b0ab415095dcae9707f40d9518b81ca462a85bc201216d452e02b914a84a3094425195e5005e0dac142574983f216748ed57478a6a4fd2ba2c5290b3e4fd2ba1c52f084a) (ReplayFast.packedGroup 6 0x632e0f581ed1c720dd47235163a2c619b2c64c3f72c79631e20094c4b18b166471e85ff1c9e062c33d85c31ca214ac0f7865cb18701d407958c18b8639428a0c52b228162fe107872530695d661d8820f2eb1212e1d8806510964d2472150d3a1a63912425d035317e0ec430f8541041e4c8406882f900b201fc293885511ee212c72793bf0b5e392499e849b083e138401794d78e220ae2425c0d100b2149c03f80b911120ec433d884b043e06d41fb935529ae4bfc00f802d0d425ad2c5fc05925a65acc9818e4d005a393c9aa81b5109548ee4838903219e48ea432c05f10c962f672898bd0b3662d472758bd9ca245b4471969901a211fc00980091c8a01ac1b48365106e38fc9ad8e46b17707b416f893ab16f01f417288e6ad335a64c5a98b7317305ac722494b815a02d429485270a5614b47258e4d1ca2394cbc596f91296390ac5ac1731c895a660b7815900c214a4293852d1c96393472984312f164064c5a87e30da601ccb4c58b79b7e064c1b48e3f051e36fc0ac8355015a1494727819306da0d841b28e470a52130c72580712bca20cc35c90bd2f9562d629285290a5614b47258e511ca610c424d8075241562ce72283691c7d4c5e8a39316b16307dc41558af81ca129c48398ad8f2e5db2c55c71109c962a62a28784b14f1e1c72958a5b10e38e2c51c0bf01821e1ac50c4ad24b9627e0b88e4eb13b05b4727589b88023912c4cc52d1ca5625e07287970ac1625625884ad1b7e060c72758938e4a1e22c48c3691c89623625284af311950161779404b11f0d8c722588da032392ac44d0c11c75618e212841f1c963924bf1c4cb1bd5006602d8855213a23dc00c84e49f5701f47d5546f9c82518697f8e3aa62b060472242bd8d8a14dc072879322be36fc72281870302393c71e986b095a241c86e84810906109415e859b1c9a23e647c8e50a6131b1429b90dd21ee120400c93f2a4bb393c92cc1871c89457e07282eb051612c4a60504781c207bc15a502ba056390486c889711961da438a90358c423932815c541041e017c17c9321076203b430f8e3d03d638e42e1925f260a185c1bc98852f5d1d9e35e828d21b2225c46587670e2a411c72647678f221af416e8766856b1e4435e828d05ba3fc403e807b0022390471d902b04ea0ec417c82bb112e0ad446587110ed13fc616e805b213a214c7f88243048a24c415d8e410ed24bf48248711075a40d2852c6bd12a6618a823c28d0e331e4435e80b503ce0b7418d8e4b00ca14ec21887191c8e411c9908e4121b2225c48688cb23161da427c871109ed1c660fd81f30e323942823c31b1c9614ec032875f06061e843c882dd208e38ec0f481f103ea38f471c8e510b865e2c0b5816d0476403c72792c719f22da2823c6bd016a188472881f903de38e471e810b208e4d5472090d9112e232c3b65047817e543a4a9c003002242924a5c6b90406150403286d31c7e0b74146894b019e03b46df84c5219239348238952a19301fc2939174a08f12441018541047619b24a9c541040601944a580cf01da36fc3698e3f051a0b7480c85c30b7638e447e923f2152391c98a8e4492971b4c71f828d05ba1ae418082fb0efa391c720807d048a436484e8897121a252c2938e4d1c8a40642e1818111fa36fa4a5c2030a821294248866d0cde1e5c29385631c9a13e4a9548fda2be38e247cc1e90e33188471d42bd80260b843c980e50a52017442a914f121a232c2b082bd0ed5109e9bd8e40857b18cc212841d084e006400980e50a5201746bc8d7b0e72142c47c88fd1296258438c82bd21920ef4a29431b85c21e4c072852900ba12bc92e895326120a441468dbf1c8a38fc0c090d31c7a391c0f6831b261a106c009842510aa51848a78e4d119619d427c92591ca21c44ad9431ba4ba254c98482911b7e39140c08e3d051a38fc8698e4703da1e4c07282e106360aec294805d11d6437449888e724b201f438890471c81254e4a98291051a36fc7228e3f0302434c71e83f91c8d254e35d84af05c21e4c2948953090223aca26c9310ed9254e3c982e10d7614a44a9841d1c920064004879305c2039492e831905761aec257883721ee251c03682750e1a36fc71f86ad008e465a92ec6bb05c21e4c294944d115945b672290db82de05cc6df84b31c9d3a5e180984f2d6d25dec4481e703d207bc0f68e3b1ca2391c982816f02e616642e18dbf1c9e392c259897721ba20dc8b64977a60a16f42e288b112ee5f8c71f4977a60a170ca378e411c9605bc6df81731c9e12cc2cc85bd0b8a01844bb8e530602482ca6283f507ee10041d78e430f8a0a2c18e878b24b925de4bb936500123a5a4bbc5370d8a091403e82eb00c2016c86d8481051623ac86e88ed1c86427c41e897706aa622c473816b095601ac71e8e49006607a40f781ed1c763944723810b260a17142de840120364c748a38030b117036cc44c16b1c792556176852d093612742cc85c30b6e1ae47288e4f03f61db49ac892f12a9621e0b78e44b10b02440f253b98ea64ee29c3c4a7096238a274ec3bf06724e1a72fce5f1d39305663a8c4707963052c41cc1118e20f2c62158818b6a16b43e24b73970e2dcc1e58b7c84a716ec2e08252b0ff318463585e518f961f65ea8bbd0bca2ec2c3dc0db043161e656686f3179561de2e387c4b0eb))) (q (ReplayFast.packedGroup 6 0x5f920ded8eb1c7e06ec2958e51041e391c1068e3906b2080c71e8209263625e472585271c9a10c42968e53214a19ec929911110d65294486878b0ac613e4a9587710cd65a120ddc1e7037a391c1058207041e38e498d8e510376393c2ce814710d624cc9ac41bb8376639a0ded0a51c1e06ec6df81bd03fa38f4c758e3f00b6079c17480b9111251c471c820d1ca219d48a0878b043e529605e80c907ee0fe419a8e42a8e363ac71f805b214a06f40f382e911ce43dc1ac827b002a209a0ded0a512f2392cc758e3f019601fc03d80b11c9a38ec2188205040e082471c8e471ca2634c2cc859d0936133472741bba14a63ac71f81bb00f6000c0078e3b040a081c71c8e47294a494a0ddc1fd1c7a429470798eb1c7e079c6bc8d7b051e64048ba8e5105d20b7433a8e470416081c71c8e3b263601c441c883d11126184486821f037a06ec4c187951fed46e6486855a83fb4294c758e3f03ce07fc0fe820130da38e2852c0df01c663da707c6b912f2392cc758e3f019603248528dbf262a38f470784cb099a392472786bd0cf6394c8dc89791c9663ac71f805b03ce624cbc5859928e202e4497866b0cb23942a38c9791c9610c4c758e3f05d20b8c7238e41040e083ca385893b1d638fc02d81e701923934c38841f0ab6241448188f11276138417182dd0e223904721988984925cf616582b29c1f4c5471e89791c9663ac71f80cb093a128496984330b32393403f81571c72383c7238207041e18b2852c6b912f2392c065973d214a127421498931c915cf6c758e3f05d209c41368e47214e6222852c6b931d638fc8528e4f051e5cf400198feb12763ac71f805b03ce00e489a98ff106609bc430893b00f6003c71d8145040a38e2852c9791c9663ac71f81e7019603242648e49051e429401c8e53229646e603e807f1c82624c7264e3180d600242404979b1d638fc4bc8e390416391c17481ff1c7a038c7188dbf096214a4c7786c52372394ac77c28f103d46e64bc8e3903fe38f407182051c7601ec0f398eb1c7e016c1058e4705d208347288e311b7e12c48a0878b0196032435c87869c6325e471c8e3102e246e2c53c4a7240d46e64bc8e3903fe38f41068e510cea393c34584ad0b36055c64a4e318a5225e471c82051c7601ec0f398eb1c7e016c0ff8e3d01c6082c72382e911ce43741068e510196032425291410f1646e4727859b09064d9435c98a692f314a4c758e3f03ce25e471e80e31c62168c728820f041261b67238e3b26360ba41ac98eea373129426791b91c9138c64bc8e3d0a52038c99b8dbf1c6249724bcc52931d638fc98a81fd040608046df8e3b1ca2391c06f85a312f138c629498eb1c7e167c7188e3d262a07f41008dbf1c76391c06f89789c63167c256852901c619ec718886b11da2434493848330d61bac2f74e31b1d638fcc368e3131f96416c438dbeb2073fec72950a7a14e01c28f6c3bd23d95cf6c758e3f051e640472884c700e220cc41b886126b6391c10582071c7238ec2ce931b2e7963fec758e3f00b6079c861807b1c76081410398fea14b0a3c17590a484af095c15c5901b1d638fc0f3820d041e38e436f8e46b1ff23f472358fd86b2391ac7dc2b931f30e740ce58f5898a63d2c7bce3d262a36fa718c1e70416081c1078e39263638c472858898416081cc448e38b1eb14ac8a558f38f163feac78c6450b2963be03d8826b1db004c72084850d724deac75c0c9277a52dabfec35505014fe684e91819276001cbfe476780ca033c99082fd05e6390471f8e4300fa09148c080dd27f213143b3476d85d614943b658e981be452ac73d2591b7d5a162a184a2a117082c0af427786aa019c02e852901be422c419883711c642f4c7396851c7209dc71f836326f6391cbfa8e4084ef12d414786bf04ed5a16033908b1066238cc7384b508f60da40b98e3f09b20a3cb42508b8962037cbdd80711c860a3c8458e3eb1cf14a46df80df0d7212c402e895d22a2120c0098009002e39342cc806b106620f4430886d217a2434c7398e91c72168cc728e51028614f449d98eb0ac219bc310866d1c76083c0ce83d31c8d63ae3cb878f1c86394cc638e4724a60b9471f978d1c8163a66df84b101be1ae44ae800900d620f448691511c9a106c29484830956392423d817302d6393c26c8e3d2412166cc3584f91ca21e3cad98e530d421c6c96388f4b1cf0d54c728e3906d20d9471f8e47051e5f2ac72c59f028a393c0f581851c79632e29e8e50afeb07dcc5b54db9c724c5471e98cb01de0bc41aa806305061ae43f1804500ee1294c72818d29b613347248e4b083a14a424088e9204243040a581451c76168c07a8e510062082435197f510c9639607782f105061f8c1aa835f071e061c19a8e4f0f164c5471e98e731ca392ac73c0e330da61ac486886ab1cb018c91c86cd006215e43e258e381e2466ac70c52731bf107c27058dd884a12028f5d1eb0295636e25284bf093a10a472451818d7e1af472591811ca5636635c98d785ee390403e82f11c860bfc729805905b203942968793271963561d0819c92ab394c3c9852d01ca1ae416c80cd0b3212444aa8e3900b207dcc698e3f05ee3904a26936cb1a707dc02c835923be239c87990f7002a09ea8efc00f0022477ac68c2fd319f0af471f4955892e2552c66c79329ed) (q (ReplayFast.packedGroup 6 0x535a00cd6df1c7e016c0858e3b00f6043405580f500560f240f98e31214a641c43380190a4a150c2a2853f10aa392c7288e4d11ee4edc21283a13206139200cd90710ce38c4852810b1c7607cc1e496df1c7e01ec087810d015600ac0dd96570d7248fc725991131aa3904c8098ab0e221c947288e4d0a6a0062c6ac1f301ea6352c88c1bb051a0a3c72188651b7d62aec8087230e4a1f143f09834acaf641c4338e31214a042c71d81f307925b7c71f810f021a03d4016802b30ee62ac72696573202635472058ab805a38c4c88990b1c9642940858e3b00f602ac0f996df1c7e016c086810f30ee215447b842531561e22c88ce31214a042c71d807b015607ccb6f8e3f00b600b4086810f30ee215447b990710ce0f2407a802b1ca2644472693b707423904c8087230e221f1427284251c96171cb4259119c76595cc87c4f70c82189ab2bc05b0e221c94b2b8e40b0ef643c72885350a62392c7269361ad0a4d84c3b590fb21664362948e4ab217170cb4259079c6242940858e3b03e65b7c71f805b00f6043c08680ab017214ac72885290a4e392c72685c3247e5e2a718d0a51c61640e38899011c8138c6729990702a6042c71d807b015607ccb6f8e3f00b6642442989311c62394435e80ab2efa1c44c814e31b21200b49168e4b1c8a5b7c71f86c500b6042c71d807b015607cc473883721ba05bc86d8e311b7d6426086810b0a7214dc2998e511c963934819978ab20f394cb6f8e3f00b6042cc81852d0e221ae47298e3b03e601ec055885312621dbac81c10b1c7607cc1e496df1c7e016c03d810d015603d401599011c820e8429680b910ce0672c80c3b705715b7ec4896deb1ff1b3436a87c4a9af13941ce94d681570b6401580ab050263fc72980ab068e64042bc8324b20302ac16c802b050563fe05582d900560a041768e47311e02aab6fc02b050149b625898a11b7d44469368e38864b1b2cb6f40ab85b2009401581bb1c7e0bac16e82e31ca6390c72080ab064a0acc8848784864b38fc1718e4105d2391c19283b1005a009400f959901560bac729802b0e46444472898fd0aea53ec2e28114b1fb15e4c5f51119c7e0b8c72082eb1ca61c94726871105d2391c19283b11c760e7416e8e4303760b6405588651b7e00949a98e3d016e02cc07a802d0cea4edc4388877106e23dc49984e50cb2002421285991c96560c2529482864b38fc16e8e4303760b6405582e91c8e009406782e31c8200ac8248325253d02ae71f82e31c820b7472182e91c8e0bac72980ab05b203d401581bb0a8a3944c7e83f5216e0fc415c8355068e38f41fb84010e4619d4b4d8379222238e2c7ec2eb1ca614fc72685431c9610942a28e51004a0b8c72082dd1c860ba472380b701ea00b400f839d2b320ec471d93b710ee23dc2728711291d48be91793b6a6c314fc3909360b1df02cc0fd897706ca391ac46cdbf098619c4c4698ef1c8563de4948658b1df4294c77807126370a3c98d58ef8a7614ac852883d121a15843c5878f320562366df84c30ce214ac85297bb228344fcc4b48cb83de45023b6c6bd05d60a3c13a889711961db29f0c7151c814f4e3f1827d0db1009e01581bb004e38e40af93d30fc2406a013c52d214a1ae40178059004e63bc71f82f1049e1b549f08e4100fa0b9c3c78853127624c448187690e221c54726853b09ee15c427c988d0ab963be01398ef00fa092472058ef85d6016429690a5048606ec47390f704f60d647228e4705e6513a013c02703f207ac0fb8e511c7a391c2a09352b0df07dc41b8059214a62dc720883311c60504007801712760ba416f8e3f1c8661bc6df937b0d721b4c4ae8e4ab0df093ca6d978c884f07dc02c90a5312663bc419883711c621840a581450b32003c00b97a51ca661bc725852912ba62dc35c8426b1df4294c75c4c500d5624e0fb8059214a000c0048005028a21ac867937311da1ae44ae8e4b0da6394cbd2c52d05da239ab99c28b2e654fd672586bb1c96107429484a509024374483878f13051e0e4768e49094a19ec852986d1c960174294986b083a4fd43c587930902166c72986b91ca21e0c8f98e411c8e01f40f683f92f4961b6252867b30da39442959896b0db10c403284a50cf6175485284db0f2e625c2b1852d09f2394c9e3861d008a61b4b429687247d61b603285c12e160d043e25861a14a3934c3885270ab55f2e2a181bb2d7f0bd443254a58376513aa41c0db00d551c617396bea6374dcc71f451d8a3a11fa929c55b23d757bc482484b909610c42148e490a3661c492c84b9262a38f4727867b18fe400c7218797190a2054c2486909097150498a8e3d2d66126c2cc85af0b86393c71c884b1c7e1b4c72989791c1f14b4707497983760b6417089789c1f07ac02c90a50cf61e3c260923b0ac1212e7078541262a38f40dd81fd10960b6416e897990ca390a425d6b30d72150424d85990b8638e40f589791c8e42947d593631c82212c71d4e0fa62a38f42a0849b0b8638e40f585bb0b325acc35c81bb016e14b4729923f03fa25e4723830123d60d5419e83f492f30d64a4197ca83fb0a340ded0031c8506ee0de8dbf0376129405e8e45030e393c6f584b71c9106f626281bba14a63ac71f81bb0a5639440de8dbf051e64020dec1bb0a4e39342958e5112f2392c0de8e4f099a) (ReplayFast.packedGroup 6 0x7dc05580f5005a0d640a688c507b5053686790f7029a46fc3d24299803238e40fb80f5053206721ebc0191c7207dc05580f5005a00ac251859921e60a7e1aa82848533006471c81f700fa0164055887110ce433c05c82991c7e0a7c17f9898853f149400c8e39005a00ac14f839f8da6626214fc28909460d542cc93dc853321d446488a110e243dc1228359053209cc18691b4803302ac07a802d021604340878e3b00f600641cf829f1ca60bd418082fb05fe390c7238e411c7e03941d0805b0d8e0f5c725990b1ca24d8472693b70a6242ea1ebc019053e394c17a8e4305fe38fc3b7810b1c760c0472382fb1c820e84072839f015639140b78dbf21b605ac0388e3d10660fe446183d68edf0a2cc8246c780320a7c72982ff1c7e0bec720824505ea390c1808e47021638ec05586b9051a635444a8274853f006414f8e4305de0bc47208e3f0d8e223c3b786b921b2621c1478dbe8edf1b1c00c829f1c860bc471f805b021638ec1cf807b0156642442698871c8a622c6df46c7821638ec00c829f1c860bcc72382ef1c820e841cf80f50d8721bc0ce429f80320334087810d005a00ac14f8e3f0d86392cc7f84a302b60a12361c29f1c7e0394c438dbf0a6e0a44722810b1c760e7c03d80ab00560da414286b921b6209214fc28d01ca0e7c00c810b1c7601ec055829f1ca214e43618dbf0d7a4c5471e805b01ca214c4598fab1c820be43638e468d870e7c02d810b1c7601ec0558853213e1b0c725918127e51b0e1cf805b021638ec03d80ab11ce20dc00c80cd0d851c662638e4e8d8700b40a98071094a126a14fc52d00b603941cf8019021638ec03d80ab10a622cc84f829f1c8e1b0c6df93151c7a1b1e3c989808d870e7c02d810b1c7601ec05588e70032033401686c31c9645b498446c38b86128c24d86b9094a45d214fc0cd017e0be47208245310e4fcc6df829f1c950e7e00c80cd017e042c71d8025016a07d40f481f31ca238f4723920b262a4d4c17e8e531b7e390c71f828b053e457c725429f83761d9a00cc10b1c7600b4b6f8e3f053e1b0c1cf8e530d8e39344578e4b0ede38f4c718e43003207d472885c30936129438c4019804a06ec14f80cf0ede38f41cf8e5331c6390c3c9852d0d86034400c8e472dbe38fc0858e3b00f6257c7f8476f873e394c296810b1c7607a44af839f1ca61b0c01281bb053e033c06896df1c7e016c03d80ab01ea00ac05c885310ce24c47d5876f1c821c44c7d495f873e394cb6f86bd1c7d22be1cf8e530d8600940dd829f019e0344b6f8e3f021638ec05586c50a6e22bc71e81e912ed22be0689315312a53046df46c7873e394c299802503760a7c06780d10032391cb6f8e3f00b6042c71d807b021a02ac07a86c71c9622bc0ad903307ea39441ce81f521764eda457c6c71c960e7c729853309ba1b0c01281bb053e033c06880191c8e5b7c71f810b1c76043c05580f5005a128c35c895f306a3942363c39f1ca65b7c71f86c51c610e7e36181bb0032391cb6f8e3f0216043c086802d213a45f47269219073e61dc3e28723309e39041aa815b22f6223c47886c6873f0a7c90c87870f1606ec085810d0032391c84e86c3004a033c0688e3b015603d41bc839f07ea0fcc1ce83f7209e390c18e88af10de4edc72885c531f948660dd810b021a043c00c8e47213a45f472686b9247e38c4725517d8e421c941cf87c4a13b1b0c01281bb053e033c06880191c8e5b7c71f810f021a042c055802d2d6e1e1435c923f0f16392c7188e4d321e13dca12861509f25c3c1aa8529095e15748be82789c631b0c01281bb053e033c06896df1c7e042c71d80ab0a5e25dc0f48e3d262a625440f8dbe92ef45b4bc2495f80b601ec0fa90cb01720d54433922e8e270e749db46c78e221a842729685084a392a361c29f2dbe1686c888e3e87470d94722439f86f251ca14fc0191c8e5b7c71f805b021638ec03d810d015603d46bc8d7b0a4a42944bb8e41053e392c3898e530a8a14fc7288e4d03ea49b421280b911ce215443390dd11ee4edc0cc98ab2e86139426f839f07461b0c36385a08e270af47218e450776486214fc7132dbe38fc85289771c82091429280c10032391c02d810b1c7601ec05580f50a8214ec2a18e511c9a394c0fa871510aa0a7c47b839d297e618c6df828b1c8a486472147138216043c3898e4b0a8214ec3164713adbe38fc85289771c820914292805b021638ec03d80ab01ea35e46bd8e311ca6151429f8e511c9a07d493684250172239c42a909d10ce437447b86c30d8e4edc0cc974309ca137c1cf83a30b431684389895e9c630914292810b1c7602ac9f986c5112e3eac47681f531563944212853d1c9925de29280191c8e02ac7188e4506ca25da718c5250182006472396df1c7e016c0858e3b00f602ac05c885310aa219c49888f71c62394cb2b853b1c961b1415e8e432e7a1c443b4878b31360cd2b9ec02b2e7962ae29298aaacaf042c71d807b01561494b6f8e3f00b602e4433885511ee38c472988e721ba03d40158e4d2cae0ae41ce93b71ca2150472586c5084a62ae8b68480acaf3934292807b0156016c42a88f711ce20dc38892af0a4a00b400f84e509c6109420f84f91c96392423984a50996535e6df828f00e138c629280f50056150c2a2853f1c96394472693b7084a))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc3d28e4506b2391c1cf94a48f4b05343d28e4a873f05347258537003238e40f8807b015603d41aa90a5104d0a7e015839f053e0394a318e42853f06541cf88a100560a7c38c48a1829a392c00c802b0a6e394c17f8289068e22562bc811491270bf4434d88f0501212e1fb94c48f4b14dc38cc0191c7201ec0f883d781ea02ac413439f803205340ca839f05fe1b2c016801f004a00ac2bc96b505010e7eb77983b0dae1efc08a42998222044cc7f414d8f4a36fc1eb86b9029a0d5400c8e39015600b401282991c7e0d647238e45073e02a40fc81eb03e2394471e8e3b0a82100c97f93531c82390c122828b04ea42f44198071094a126c2d78718873f006471c814d053238fc72283591c8e1e946df839f07ae1ae41aa80ab0376212c4348875a89e390a434c0191c721e946df839f07ae1ae405580f5005a039414588690a86224c81081470b32126c252895322e921a605580e5073e0f5c35c87a51b7e0a2c7d58e41003238e40a683591c8e0d5472988751fe221a403d83f728c121d63c98e5290d303947f8831d0022510c458484b85e60be47218e4101ca0a2c7d542998f4a36fc1cf83d7029a0d5400c8e3900b200ac36991052f1a0a047298e431c820bf43c880e50522391c0fb829926da0f2c45997948f4b0f5c35c814d06aa006471c802b262a38f40f5884b0f4a391a425c84b003238e498a8e3d03d60e7c1eb80250376123c03a80cf214a0c0417982fd1ca6390c15a8e3e90970064016801f109601dc060849b204e15d492c85cc873f21a41cf8e4690d302d41eb86b9029a0d5400c8e3900561e961ac8e3f31ae0a021cfc39f1b7e149401281bb0d8e033c18098988d8f01d442586778a5639421cfc39f0a4a05341aa802b037619dc05f8291051e390c8b58e3e8cef0a0444a439f8cee02b405a852507ae1ae400c8e39015603d40168071094a126c2cc81472042224c1cf8e3e8cef019c05a8525029a0d5400c8e3901ea00944198861217a051c2cc85270a5a14ac4a58e4d1ca639443638e3f06b20a3c33b8e471c8a631c079467787ae1ae40a680191c7200940dd835921b2391c9908e4087af00b41eb849d094605341aa80191c7202ac01288691ca216bc43a87a5016a07ac0fb81f11c7a391c71d93531c865d6433b8e40912f00e48de90348cef36fc72790a5094a35e46bd97bb0f2e0a4441d883d11662434bed83190ac215743a386772bed1e9601683d70946006443a8dbf214a127425285991c7202ac07a81470f4a4c8c8108e4d10721b1c0388895851e38fa43ac02d07ae128c4348e510b5e393c24e84a50b32006471c80ab01ea4c542658e3d1c9207ac33d8e0f028e394c43597cb121a390cc36986090d3429401683d7093a129425185750b32006471c8059015603d432881f90a561e946df9315099a38f472785cd0d16433491d89830ce61f7450e86eb141d1e9601683d7093a12942518599003238e405580f5028e433481080032e611e0e1d88e4087af006471c80ab01ea14942a0853b1ca239340fc807f214a433485280191c72016429285411ca207e4055853b1c9a01fc49d8833005a16642ce849f1c9e13242668e49226a36fa0a6c14d0a82394400c8e390a4a07e485280f5015614ec726807f104d053601683d7093a1ae424d80ab214a1e0c72885af1c9e212c6df87a5112a130c72188692042053484f88391c7e01ac003827a8f4b00b41eb849b0f0639442d78e4f112a4084261883910491e0e852802d07ae127435c849b0aea166400c8e39015603d40fc852b21e601ec8ef8e3b1c7e0444c7f43d7894a0f5c81088390f0636fc3d28e3f029a390c412c0e52f751b1e00c802b0a5a14ac7298e5126620d1c310861d02290536015814d05e21b1a3d2c7831b7e0f5c810883910d2427c25280ab104a1e9472180ad02991e0e1eb886b121a129498a84cb099a38f47248e4f0cf661843c18e43029a5f2cc4c47a5894a02ac14787a500d9209614597330f4b001c13943d7894a006471c87a51c8e209405480b503f207ac0f8814d1ca238f471d8e43262a04440898dbf07ae38fc1458875112b006471c80f50b32052243ac14d1c8602ac01681bb09461ae491f82791ca6225c3c9890d22c5214e337866c87af0bf41eb4825803238e407a81448f4b006471c80f503ee05121edc28f12a6432a0a6c0191c72016405580f5005a0f6c17882f305de38fc7238e4103ee01f40a690a511cd1dbe85587a487b7006471c80ab01ea00940dd80cf10ca03440788dbf1c7a07ac0a288272042000c41c98ea87af006471c802b03f207c47288e3b0c3e0444c7f8282853301f400c8e39015603d401581f70532390c1eb8e3f05e20f6c41386c78a5a394c369828287b70bc401597fc87af006471c81f700fa0164055835907b614942a085430172394472988c727bd0a6600c8e3903ee01f402c80ab01ea00b43638e4d053238fc1ac83d7029a149c47343d78a4a15042a1936d1ca21dbc7294299853238ec0898111003238e40fb8059005663fc1eb80cd0a4a15042a1828926da394472983550edf23249ef43d7853238ec088811331fe1b1c726807d005a00ac25183d70b3214cc3b78e5306aa4cc2363c2991c76044c088802d005614ec3638e3f31fe128c2cc829f0edf006471c81f7015603d48d093ce8d8f14ec1edc0191c72) (q (ReplayFast.packedGroup 6 0x7a47238e3b0f1e40aa15ac979262a38f42998e4301ca1e4442789811c8e14b415a484f80b6017c00c88b1115a43dc93c82751c9a090c2188045006114ce02f81bb01de45dc4328e4105e6391c2998359314914ce86c888f11e203bc4488e3b0c423934299986312fd1e9616e8529095e1afcc4b890721ba43dc8fa44278a5207ac256859f084e004cc2b4427895a109a3b7c53f2d7d1c6671e81ef11f1121698a8e3d0cf6627a213c1eb0b3e147215ec529094e46da14fd3151c7a14a42a28e51314219d4c4b414d9c9638fc16e90a50a4a0af4729853f0a8a3934728926d029a1afcbc2414d83de07e471e8e39262a05346df829f2e85094e1eb84271c9e130c2a08e43090a128c2cc85c304a638e4412883310c20a14141835505fa052c0fb8e46890b109c72784c3214a00bc20d842908623924726852726f659ec7208e530f266192213d3bf098a16bc724978b007239341eb8e4305221e5c8de43d7a95a0da6722836386aa0da41b18e39084e391a1eac28b01ca455a1cfce3903ee23f20a6c59b3139050e1788868815707bc9ae4019829a392c29480ab003238f2055c0ab214a05347259315312a36fc0a1829f91da20f40384143829a392cc4a839f1ca2050c14f8e3b2e8640d2055c4851ca61e9471f839f1ca2009400c8e3d262a5be46df828b1c8500661eb84851ca60f548528143003238e405580f52d4912161cf8e5107ae42940a1814d1c96006471c80ab01ea06ec2428e430e3238f40f593371b7e219429e8e4d00fe433238cc3d7073e394401284851c86050c00c8e390f4a38fc85280ab029a392c36298d31c8e4d3c20380f1312a14f4b64833526ca39343c588eb12620b2c9f08768890b053472587a5319d0f5e0a187a51c7e053472580191c7202ac85283d71ca61b14c698e4705e6634472143d782861e9471f80191c7202ac07a830105f6391c72081f706b246120a1d0a5029a392c00c8e390b3e393c2cc87a51c7e0e7c728829f1c7603d41eb81eb028638f498a876f1b7e18847298e4d0d8a10944ae88e92042639472243d78f4a38fc0a68e4b090a391c1eb82f30602390c15e8e5287af1c6400c8e390f4a38fc1eb8e4506aa1214723814d1c96167c7278059015606ec4738837109e228443a828b115d22863d28e3f053e38ec00c8e3900b202ac0158fab1c820ec497e92ff26920aec1fb90971c85213e137847d00e2639a242c0191c721e9471f835907af0e7c728829f1c76121400c83d71c711e963d2839f1ca20bdc72082ff1ca601f405582f11c86039400c8e3900b20bf472381f710aa23dc14f8e3b029a392c310897d1c991e96852829f1c76044c08880191c7202ac07a802b0f4a36fc98a8e3d03d6213c729832507aa0a241aa8826909f0534725801900560a04a6d831b1c851e9600c8e39214a02ac07a802b0e32213c0fb8e47005621a23b7c5451f151c661cf8e51053e38ec242c07f20690e7e015839f1c7e1c6417e97fd073e38fc38c82fd003238e40fc814d1c96168c14f8e3b0226044405580f50056474443588ed214a43cc03e807f00263904726848507621ae488382890e4e0ddc3e247199c8e053472580f5003238e438c91d110d623b4867839f1c7e07e42d180590156429487998b731d91c661cf8e3f06aa006471c81f900560a14c6c8280873f006471c871906b20e7c7234719829a392c38c8e530d8a006471c81f90b4602ac07a90a523be43ca1cfc39f1c86053472587191ca61b143b781bb06aa513c722476f829a392c00c8e3901ea0bbc1798e411c8e0d643b791d08e330e7c72180191c7207e40a68e4b0b4602ac07a82f5214a43341eac29f1c7600ac03e807f1c821e94726439f803238e40fc814d1c96168c05580f501ca0e7c6df93151c7a1c6472990cd005601f403f8e411c9a0f54439c72522991c660a682bd1c950f5614f8e3b029a392c00c8e3901ea0e741d88e4706b2474443983d4873f039400c8e3903f2053472585a3053e38ec055802b05160e7c3628e530e3201f403f8e411c9a0bec3d2c72503620ae238cc0191c7202ac0fc814d1c96168c07a90cc873f49ecbc18484853f053472585290e32391c1cf8e430f4a06ec07280191c7207c403d8059015603d4426886f053e0d54c7c83f4853f01ec14f8e3f003238e40f8839f1c86039445086b9029a392c05580f521e63914865859f0516393c457c1871b7d1c661cf8e43053e38fc00c8e3906b21c621cfc39f1ca60a7c71f80191c7207c403d814d1c9602ac07a90a50a523914b5688271ca20d541ac98c71c8d22861cf8e53003238e40f8807b029a392c02c80ab1c860394457885511da228429f85451c9a394421285a324da11fa450c0191c7206ec0ca96ef073e394c72187a511420d5414f8e3f06b2391c4618e5101ca07c4055807b00b222bc426886f01ea06ec91748c3804a033c016801f00564f9c74b83f52b3253ecc7e83ba915f006471c829f1c7e22841ac8e4706aa390c3d2839f1ca606540a68e4b005a007c01281bb0a4a14bc0678e4d27ce1c941fa959928e52286721871981ca1c640a6990c8f4b03941cf8e53053e38fc00c8e39029a392c1808e4706b214a438c439f853e38fc0a68e4b11420e7c14f8e3f003238e41798e4706b242943d2439fa14a0534725829f1c7e0e7c450c2bd1c850e7e00c8e39053e) (ReplayFast.packedGroup 6 0x2c4a178c6b9029a36fc262802701ca0c6c729853f1c9a4544476883d2f75009e0138e42857b63bc0fc8e38853f00e425d91bc850b5134485427b897661c48de841f00de1d8441988d909c109de2618671244601ba128d18716cd009e0a68dbf004e1ae414f802703761af435f8e531c9606f617a9142804f05346df802700c638fc147899b004e06f43f1806500c652a403083831c96053413b8dbe837b391401381bd018a52920dec14d1b7e018c71f828f00c2429472382e9073d009e0a68dbf003206ec013828f04f638fc722916b2236091c1b5852506be429498b8e49097e06f42558e4a837b392429d848f0a3661c46444027837a394c0a68dbf037609440138e3f0db60a148bb80cf1c824294179807d21b2391c87b90bd106601c40a68dbf097e131c7248e4f277e14b49ad8e50804f09440de8e53037645ac0138e4b307605346df84b50032446c12387e3262e392415e803911da20f403740278a4a00642a0853b092a123c7288e4d05e200cc80f827d004d0bc603f814d1b7e0bc40dd84c50f1e429402b806f237a20ec41e88371c922524486870d130615842ae86ad1c7a19c427c846f1c9e161cc7f816d1c7207e48a597a505ce391c720840706de0eb41f54251829a36fc128829f87ae38fa128c1bd1ca605346df81bb05d60a148bb8e41214a436485e8833053e392c29b8250853f05346df98db029a01c46df428585d605346df8525214a094472585410a763944726878f098a43243b681f503f6091471d8e471c820ec49a44251896a207a0dec14d1b7e06ec17a80cf214a13142a1853f1c9639348a888ed107a09449b981bd1c7d09ee0a6931b1b7d09460a68dbf0a7e39342a18e4b22a223b441e85451ca2131485281bd1c7e1b44035814d1b7e006400280391c92446c123931706aa0dcc88841bda9ae05360dd805f037a394c13d86b9064a053472182f5050a1ddc067414d864a09ec35c82511c9606f4729805f037614a42578797029a0bfc067853f053e39344838485884a60b2192c27b0d72094472581bd1ca6017c00c80bf01de390c29484af090a38fc3688e45008a52dc123835f00620c9498b841b086e39242408e4d21ba62ba242c2511c9612bc29480ef1c86034406080bf04f61ae498a8e3d32220b7424287a484f7094472593151c7a09ec71f86bf0e3202fc06080d101de644472187a505ba14a42578485890a50ccbc2471984a2392c13d8e3f0d7e06f472993151c7a017c0dd8719029a390c17a876f019e393429484af0a8a109472884812002260a0a6ce3f04a2017c0dd828d109e0534067484f851a094472586bf037a394c98a8e3d05f60c047208e4721b240a44c0471984a2392c13d8e3f0d7e1e2c14287971c850a161288e4b037a394c98a8e3d00be06ec17a876f066a033c72683f7214a14a42578545084a394424081ef0cea5e8c474427b837a394c17f936a84a309ec0de8e532f96390c12880bf01ca150c98a8e3d26d638fc02d82dd050a621c71c81eb00ea4b4c2508e4d0b32149c91d428584f606f472997cb1c8609443cb80e50a860a1403a849c8d8f630471c453380620a1621484311c92393425c976c84f709ec72081bd1ca61b3c00c8e4500be01141248031069a48e213dc1bd1ca65f2c72186d31c7e0a3416e86b904a2039498a8e3d310e38e40f586c71f5509460de8e532f96390c2a193151c7a017c0dd80cf05b20bfc17d83011c7e3904723828d048a094435c827521ee22c43cb898084a34c5471e81bd1ca60c0472381ed05f6390403e97cb1c860bfc71f828d00b60b640728797130222c445690f7127645ec293852b06b239347288e390862642a0dec05f003206f435c86bd0d7638fc725937b1c824294296878f008a091c9b58031017e106c214843104a2392472684a530c9094603b930b30d107f617088e6837b49740de8a1d03fa392c257878f214a14dc02e93151c7a61ac483890d21ba120424184250b36393472887190a7a25e442a41bd83fa392c18d8e4301de12bc3c790a50a6e1d7c98a8e3d03761b6c8b581bd04a239242678e4f30d6241c86e8481090610942cd98cb1c9909460fe8e4b0ebe1b6c0de81bb0636390c077916b095e1e3c85293151c7a0af49fa90dd1ca2241c29e976d1c9906f618d81bc83fb094413d8e43050a1d7c128878f04f6390c42793151c7a150472886750a66351434584cd03fa4c2c71f45338ebe094498a8e3d0a82394433a85331a91213e98a8e3d0a82394433a828516ba2d1c299d4f3056b2054c054285891e400a13dc2510a76393403f93151c7a150472881ef0cea1e3c852852501821d7c18182e10f4209ec5ae899d091e20a46f5933c84f70304066828d1c7e4dac247885084a3017c00c82b504f6390c1468e3f1c8a01141238031086610d41a698ff0f8a0a143f2825084f725e498a8e3d00be06ec077917710ca45ac72082f31c7e01f412298871c8e016c71c81ed06b209ec85290f72f490ad60dd82b51c7e14cc72180ef22d514ce15a8e3f048e4c5471e88931c8e07b41fc852d0f220c0c3af87a11342267484a42b592f24c5471e82b51ca207bc2998e4710d2390c0728791109e2602434c2b51ca24c5471e81ef0a7225e402f81bb01de45dc72090a51f5514ce29c93151c7a06ec8238e4305e6219215ac979262a38f415a80b503da))) (q (ReplayFast.packedGroup 6 0x20ec0578889116638f418b831d03d661ec10f8741127618d41e3807b039509d6136801101a205346df806905e2000c13d40af8806391200cc2791c8609b401980271c72004405f814d1b7e06ec057827b03e207e471d8e5105e220cc85e80191c96457c72994c506aa0fc48bd8782803300440138e3903f239440f88e3b04da030405d814d1b7e006430f82bd04ea39243cb889684eb014c21480310486406c13a85c10d72471215ec0271c7207e4728814d1b7e12ec26182bd1c910bc600880271c7207ac71e81f91ca203440a68dbf226a01c472498950986392c15ed3bf1c9d09ee13c8e4304da009c71c801101a203040a68dbf00ae24ec47390c31d6220cc87b80070b3201c413a84a508fa1ae42508e4a815f009c71c801101a205346df807d00f602bc7208e3b28a242a213cc26d0066009c71c801101a205346df80f11c7a07ac8548e4506aa100413c807d00f651ba13cc0271c7200440788e3d03d60344060814d1b7e015c49d90c31066001401c807123aa433472484b11c9e16649398e4a84db004406080bf322100ce0138e39002203440a68dbf1c8e07dc13680331c7d09b61368273848e0044138c0bf050109b6723826d1c7e09c41398e49003201f4720824f00fe393400880bb2ea509ce138800f00060d540138e3903ee0044068814d1b7e12ec9bb806a84e3009c71c81f7002203440a68dbf00ae24ec419827104e6390c9348e4884e7004405d80191c8a0d7c1b58247262d09c60a683691b7d09b60138e391c8e07dc00880d1029a36fc019c28f0dbd009e01381590065094e33a865c806700cc1398e3e8067004401980f11c7a009c13c8e4b0b8639440f7852b0b6e393c33d814d1b7e130ca4e825301a2015c136827b09222c2c5f189e104e109ee5a38c03143a09c6135893a84db004401980f11c7a009c13c8e4b0b6e393c33d85c3293a394412980d1029a36fc02b86b9311a3934055826d04e22b6213cc25311c6009c2cc814d1b7e12c429486bf090509ce88d803284a7009c008814d1b7e00cc1298e3f07ae1f8441980d10176006489a8e492236091c1b9931684a720cc0a68dbf051e004401380d1029a36fc8ea8e4f0b6e392c2588070804f00640dd815f3166094c72180271c9600640dd815f00220344060814d1b7e0a2c07984b1047601c4419866d3179094e00c81bb02be094c1d18e4684a7009c72580190376057cb4c835504a638fc35f801101a205346df82e901e238f40f684b107b5094e00c81bb3122057a013d8b51c9e00640dd815f2d320d5400880d1018205346df84c3004e390c0788e3d03260d8c1b2836d06c238fc72395e505d207b435c83da80df177c2f28c588067390c013c14d00220c0cc5c80f28023009c07282531c960bdc00880330a820af4728403384a6392c0a68dbf004e00cc71f828b002201bc71c81f71c8e0bdc0dd806507a901be17882f704a6392c0328027006638fc16e814d1b7e0a2c00c81bb02be0d540378833217a45ec13982791c82001c35c978b238a033c7268e4905f609ec729406f85e2094c725814d1b7e009c0198e3f0516039403780711c92129418dc42909350bc61788e4700220bdc1298e4b00ca05346df8027006638fc14581bb063638e41eac1f91ca2482c3b38e5286370bdc1298e4b006638fc013814d1b7e16dc2e18e4f1ca2130c33883d5120e625a178c01104a6392c0fb81fb0d8d004617b82531c96019401380331c7e0b740a68dbf051603940dd84bf1c820bc47248039097601bc8a58953106601fc00886b9217a24a472692d32f1609cc29d93211c8e0d647228e3902d66312178c4bf1c820bdc1298e4b00ca009c0198e3f05ba05346df828b01ca015c0dd842905e2239c03f8e4d0a764c840678e4705f6394c18d86b912aa254c2529018863700cc71f86bd14390bc625f8e4104a6392c0328027037612d4178849d2642033c24d8e4705f62552178c4b521ee094c725853b1c9a01fc178849f0d720c6a178c14d1b7e015c01380e505ee00cc71f82dd04a6392c29d8e4d00fe2134437828b0a8239449ae88ad0a86394c3c9831d07ee033425f8e41037616641788e4707e64a7c1aa839d076209cc71d801503390bc601380331c7e0b74072814d1b7e015c17b82531c9614ec726807f10aa24cc14585411ca24d7445685431ca61e4c4c093591c8a0bc471e44bf85ee094c7258027006638fc16e814d1b7e0a2c072805700fa3eac9b688e70d7224c441b806f1c9210a425a92d327d2393472987150f261daa25ac14d1b7e009c0198e3f094a0f52037c039097601ba18dc2f7004e00cc71f82dd029a36fc14580e500ae4fe217bc52b1ca2009c0198e3f05ba03940a68dbf05160bdc1cf8e4704a6392c032852d2416394a17bc2531c9600640dd969902be170c33b42f1830a393a129c027006638fc16e814d1b7e0a2c07284b10a521afc40f403380660bc417f8e53004e1e4c181814d1b7e1e8414884c5162500ce17882ff1ca6009c3c9852d05ee390403e82fd1c8e0b6403180e5029a36fc00c81bb048e12d418d8e4b0066394412986b9092209fc0af8e3903ee635a019c14d1b7e015c00c81fb31ea24ec01989030a6512d60a68dbf0522009a192c8ef0ed50af615e8e4485e3018c0dd80cf26d605346df84c5004e1e5c148830305e2392c369848f0f42) (q (ReplayFast.packedGroup 6 0xb3c83a530b8c965852984c63d302d4bae069979ea56700d4be450b785e642da950c7e12ecd49ee2cd9746a4db06dcba051738c7e45ca4cec1d71339486e3a5921aa4bb1d24be7525980f25e6210ac0e1042948f602f970aa45f1f2ca81522b868e5a6a3d4c7c70f51488e1e1956aa4331d0c9d95205803e4f128fac1312871477e320967e82bb1f940ae4345868a55da8eac6fd2a3d474604794eaa37f10a42198594a37b50ec8ed51b7a032147a8dac0e922dd46860749456a0ef013c83b519381aa60c28c7c50f259e4194931518783e25ed213cc2d104f1461629884fb0cea51d4b158fd0a3030afcbdb517d809a10ac2878472a2f7081c9905175881220328b6c2fb0e4a4a1a8b1c7bb294d457e0fd938c9c4f1ddc24794948cef19dc25693868cef19dc25b84c31c4d19de33b8fc2a2af1ee43e0897ea2a3191c8a5c75708ba14628a1c8152aa544d692a91c08b4304dc2d051318eaa48f24bac97521de0e9a3ebc7d72e45444640b832b25a144363ed950127fa441e17f94b6a20b01d404880f290bb217405c50f78ad6558a879c69927fa1b5c17f98a8a1b71f2c95050d38c8a18147f1979d24061642868c4510b1d418e3039062a00307bc80050cb878a5c0a864c9310ed142f62a2912ca17715acab091d28d8f205c3634fd385123f4c1da50b9946e1bbc53a50a98b1244b23b0cd6f1aee1d846ba50a580f2015c0699430a1471f842e7509f87165dac0999080a13b4bfc3984fe9878e020c31d8fe90591425e32181a929c542562b887c4a08f1a8435282b8a06b1a6c014903388ba506a815c72f0e520bec3c35029afe61e9a800c07d21713fc6028982e844308847cf4e51901e39427f2c2f3066202f4979428985fa0a2245ad78d25120eec17e820707e50d6e45a835a9f5704bc0c94eb18a52157274bc03d088e5e4c0434e5386c21efcbbd4e518c024df2727c5df28253936106866c9c9732f4724cca10bbe326a20bd04f082d391e8d791e89c8b1be4721c6f71979336e3218cda9c8315148f9895f2d6d38fe29493369c7b07ac10d4a5f8f361e6440643178d360d849b3824900960b3c18b4a4f90264baa526ca5f149e0ef45264a5f87860efc52f4e3b80ca5a8a71cd239093538c602891f89c5f03a40524e0f89de254c822858d0f8201348fc4e09872a5b126dfc0ed277535ee2f5891f1246238c443847f016a02b410d4d798796314a08fc57f023d355625e973f21ea520a645d1e12146473262cc53109bd2d460f0804903bd2c2e027804b03c52a0608495128ccb19943454a0fa31e5adc1da49e18676276cb0e49a18e861ce46af499d81d2266e02480a092ff48e424f4979962e1bfc65549778af215dc7fa495f902a4b5a4aac5ff2325252e4a586e30dda2c324a5cb0f0df22d420a1c1432932252c37e86f11aa9252ea4c894b1ac1068e33181a292a71d34868494b8d5a5264b1c48ff805e0ac415b82fb28d523f6354836091f3382425d8f7c91df00f406a81b911db4cbc0cc48eb8eaa4ee2464c02b003e099a463c7fb07825692462c753102a3f92461c6110fbe1fd2458c7712e5d22be40b8755064e1e9a456c775240922862349458912f0cec1c592b291271a8c24b86d6912300c409193bc911f0cec1c5908690eb0d7c13e9693262d21a624893fc909f0cec34c95d8903f0cec1c48413082a4dd41bf478384761a3a3b6c53d26991d9e40384128e331eec3e183808dbf59ec39546c7864e104a33bd387097638ba32ec5af0a82490a2d0c5f7256914ce1e3874711fd131e1e38747010618ec54043d586860f5225fc45b1ec512d623085930f7e506a202c85b0235100e0d283bb059e0772200c74b055e4eb490d43f18dfe2ce21edc5db0aca111431b858087ab4aac1ea95ec87af1d4c27797ce87ab5b7464543a38786555a1cfd6171a81049e00f812729c50dae3a782a90e5d0d9e1b3840507e50da69b3845506cb00c41b1c6a9055e0d86277921e862f027c05f904505650bde40488070a310bc63ad9666857b14ac0fd893a84f70c049a8427981d6012c05190eb0c9e443494e833083fb03840fe427590120792139c2072b9109b6071922a83771d6c0a6c6410a45050e9a19345290e32e2057c04d2d8500ce3bf87870a7e1cba013c4e900331d34933401180220d540dd82731c7d00460a68033002203cc0dd8e3f0032391c1238142803300440dd8e3f015e009c71c814d1b7e006405b80b301a20bb4c498e5300d220ccc37942c83974d5497e8643310906ee722801905d2391c16e8e4308020b8c7208011015e009c71c814d1b7e034405f81bb26920ec471d83f3098a0d548988070815f004406080bf0b4200640a68dbf21a6391c16f8e4306d2446a019c01101e2390c00c82df1c8e0b740574019804e0044068814d1b7e00640e5826d04f214ac29680331ca2394c71f839f1c8a600c723426d84da390c0a68dbf051609d471f4279829a09b4079801084eb00cc00c426d8396006405a80271c72004406880c1017e05346df852d1ca614ac0198e511c7e3914c638e4732221b7a0e5c019016a009c71c801101a2030405f814d1b7e0d540198e3f322242a2019c247002202fc141852d1ca614a43698e4a803300cc00c80afa1a638fa00cc26d0066009c71c801101a205346df80571af235ec13c8e4300320fdc13a88331072) (ReplayFast.packedGroup 6 0x7ac8a7923b128e167c41549479f7649e47db45599de63bb4769897d1ddd0a16064919d13ee13e485182d9019a1ae425284851a6e19bc2ac890511e2251c4fc80e3050a07ac0f68ed893f33c8478d8f1d12fa3c524a3c05900ba3b6a142c4a5233a13e4513914e8427132ca3084cf048e017c69390a305020bfc16c80cd0192423488d978d0d72129402286b308ba4eb4a2886d713ee084c142878f090a06040ba96ef234220ac7c188539dd21c2c7cf482b80fa01fc7bb470b83ee0164072914f1d0e13f47d7428593ee3f0477c8f791f923f347cc81f700b201f4c6e80e51055084e265945113ee5cdca80846108ba114c35687a1099e428c35c84a5042631ec90292631cf219bc142870b1f2e3e344fc8e848e171e5cc4b8907128e1c2c2ed8d1c850b19bc931878f10a60a14c4b48538cde3b244298ebe9d9306047bf859f1dad39e64fb87a10cda34dc3cb878f1f2e3b7ca928f9500fe60e263dd0a30d7248144fb87a124c634e43cb878f1f2e3e34a9289f99f2a3b8403f842503ee4642109c4cb28a227dcb9b950108c2117422986ad0f42133c85186b9094a0844a52867b1a6e1a3cc1992050c2e1a4440c8c7b042634e24fbc5291cf1084e0718561120e240c4a3870b0bb627e454989f7042624ea73cc52d0a4e3f1a429c0590b3e3cb478d8e792c8512162428f371e6a3cc478f8f331d9214b403f98dd01ca0174c584485a94e14b42428ef71de23bd403f98dd00ba45fa242c52d01c601640f584851f263f147ba936d0e2a4322242c1eb00b2038c4298f891f7a3dbc24293c490a7016442994571eed214e0f5805901c601f4c5b88cb2f8e437448698dd0ac2214c7e554a781c63f0477c8f791f923f340f6805900fa14a441598dca68b4d143cb878f1f3252963cb878f1dc2109c7ca54618996091c0b1946098f72c1463e870518f55266807839313e9521e2cf8d3895972da45658311160551be636963318f151ae37d86ff1aed51860b7908106a60a044fa82ff3075515e03f917f31b95146215845d2e6e13daa27c52d0f261582a26c1f7307d510e1c5818ca87303c42038332a8671a441018688a8631a6ca16d35d2055509628a916ea81b13d4acc4a3f8c6628fa9fac23b01e5429e3fd8c4c9a6f33e46a78d370bae346a77fc4c925a53b0e3a786a9054e1caa75cd0a7028d3ace75981f103d607dc77f4eb39d6607a40f98ec29d673ae4759489f8552227a9aad5bb1a95335e9aa8a850c6a335a9f9c53f2e4d4f860d88894a2d3039425c98aca26701ec8994cdd8b3a461a055c52701c602ac8b44cc5840e0ebc8a24c81990233142218cdca5c30374148940d24d1297652e8a66a1f3426420c823904f52e362f385e5171909c61388076911b06b433592e08e3b011c23b424f832a0804076888d030205d438e8241049e101c17c83011ca6498c44f90f8a54f15c42e650f9ae6e36fa38ec1950c7a4a9c3df871d21f2189a953c195111a093c17c83012e6e05d4395874f254d2a1e543953aa54f06046df4a878c7218dc5434dbf808a492a127c16902ea0604076820100be36fc12092a7019e13cc1fa93e10c5618b440585450e5a1ca43e087b90d4e04541278382a7c313cc02f87bf0af215dc8b1824f27e6202c397424f849e4f82953c05f2a7e033c95387c30af215dca3982af27c3011480f52a789e618ac316880b0a8a1ca43e087b90d4e045491e4dbf81da080402f80cf09e64f8238ec7bf0e3a18aa446c0ed00be06543218dbf1ca64fcc13d92a70c4e1efc44652a7832a36fc02f80ed0c864fcc9fa94250f821ee438e8181254d50a629698cca54f190c205820100be03b406782fd21f208040b4866d07064a9c1f65425832a017c0768dbf0c864fcc13d8e53111b223439553f987da566496e53f58c864fcc31587bf04f61cc29f9c4f30c5218ac90587bf0e6136fe32180ed00be36fc27986290c56482c3df89530e5222363a7888d02ea538a9f0c63d0cc218a2918c0c9017a082c0ff923121594f7e3509880a7bb4514061864126625a1a9e7d023230d04263e2835302124c5a9e2c07d05b6239a9dccad915c6179456a4e7980fa01e473c5179a64645e4ba1535b8eb24d6c12d93aca553536431a92a89403147c500851897472e8c671874717852e8e3a2874317452f3e5e78bc30e7635728ccc347233112fe30484be86b70d6c1fe521d87964874be248bb879622ec9a653b788ba486a9d9c0ed10a14e362ff818aa70f55bc555535ba6b61ada9bbc2a30e594d960ad8114a6c30a4c77e535d8efa499a9adc263253129ae12d95c0946b28d43828a6a8e331c6417e916294bb297453753598c6a54e29aac6330c762a8a9a8cd7716da0c5463e534d87960e9a54bca970c6a342252ec3cb14b94d163cb878f1e41172e2b885caa1b334743188d508b97172c31250ab9ae61cdc6b14c7798da1cdc63b42e585d20b9479c45cb8ae24b8492f85ca84af1ef43e18256874b0e9c1d29187215643629a1c10d21153006c0f862a826b1f4c6004125824a04d4018519383d2464a4aac7e112a9355601c8d548f4b0a343d2442781c6109a99ec1eb02954cde071986aa66313acc10532f80fa5f5a8c5c52d231548160159204a50718d494153238a5e50a2461c4fb31c10e4e1c988c29b7f017c6df531b8a52629a98ac2cd2b3d224e3f08892a0eb)))) (q (q (ReplayFast.packedGroup 6 0x62272bc5e50c62018402f94130aca259c4888583022e50742b286310bca504c4b389110b06266401f81170b3219bc06180bb00c2017c77b8ef32ff220d48508189048206d4913811901ee03e472b81d11d6d3bde73090409deb07bc10d4ef380ca018402f8dd70b46385a777d7351dd13bb619e961a905b504c41692e49dcf04f49cc97d09dcb18e49724ee1a832279c2fe80c30176018402f86112d6244d276dc9530f7e4ab276bc5db13313b4e09b93a89d971914c234ec983523b1c958940d2bd93b1e3e1882b1d8b0abc1dd4eb385524ac41dc87c10686083c88f92909cff497cac393049cf31f141d997ae9cc31f443e989b49aaf3fec3954ba78472106218fc31f20ba0d043e18ba7026e0e5431f859500a600c4927924a98cf319c7308d570e0232ba730c6f50dd232a2633cb1516ae1b9c5af46c7a00642dc0c4431f826e41741a08ba704be00c418f863f237d0c7e82e8261194a18243de939f063e5394365431f826e0e54840905d0f7a35744fa831f0d8e02f406082392c4a3a7a363c31f026e0e54840905d194a18242fb905f10a21b1c9a18189044e0fd2363cd5d13ea1ef43638e9f0a8a14fc8b9431fa0ba1f0c09b8341174e097c018930b072a02fc18f830105f6319c208876705ae341c117916e9abb1f043de87c30dba5784c1d4ca780be5102652c137258d31ce029924a98cf202406682f521f1095e17c8256976703341fa4ba7867e4172580c45d304d165e326859693ef2e9c5d985db1751270e27e895a9127010c03b48478f1e1e5c7cc4791a4c6431c32391a28e3332946ae95191ae11b3625c850714e11b2e36596372916329c3848b548d971b2c65c97bf16d11b2ea44948b0df62c52142c571203109c60228247029201dc13880bf26d60a143f1805f067648e484f451da4365fb2142c149008a01dc14280bf26d61b2c123851d04e10dce1b989da8a3b1f8c02f89f6850b017c0228247029201dc05f936b050a09c2009d857002614720bdc07900fe39820a4ce7f02f63b14a4c86cd025e39e40a490c704c25f02055c6750155052673f817b0d9a27d44498141048e0a0c38c814927125b9409180c9160204bc0d9834f2d2a3b14268978b019a05d4c19866d2cf64dec3988e791d6604dca319499108e1e4478c878f26a9211e7c38f2b01c23e8c7458f6d108e3c223c8c7610822319c3c889c318e6176c7934e899e523a240dc8f069d8b05f473f42158a5a085275fc5db1a613af63f285cf286a1f0c63d4e87861a0c545e94e858f921f2c68641358fa204d2741c52709fa156c88780889cab01f403c807f1cf534e63aa94c89a0f3f642ca4c679a72319c18a8b4298f7341cb784893848e011402f8c7b02c605bc72a8353021a0cec140976b01920bfc449815e98f7091c73c86cd28c627d49c4967b072639fc0ba817b1dd6104463d89c31dad31ee63d8ec09cff1b349de89f498e73444a838d1a93871e4463989c318f11b360a48e7f0d9a1342740c07d00ba14dc86f46cd848e017c02286d50d9a122cb4389da9cff091c266817d030e3a0273cc2471cf213340be81871cfe3a061a993bd2b5a60ea73fc24728c659ec3d04e798292091c022805f09a25b6c3d093732236122c4484e77824a164a72dc33b226d39564fa8163277931ee77183f91dad27e62cd8ee493ef0cec4edc7c5105715e4415497d92aa15cca844853846219240ef482b8aee00c2385c6150c42077a2accfb30f263e0a21bc5e516650a6621b89da8427122c14c80308293133c26584a5008a091c02f94610426518c4fa937b05064e24b3d87a106aa0e4c06682d92f825144359845308ba11849d6966b2cfa03d42ac818102ea0e04b7789f7234205243c787972a4a3d9c7708f8d01b251320a4c9f701ea05244158ee910a607dc385882701b23a0a429c9f710a63e220a4c9f701ea1e8469b866f12fa27e40548561120e241486e88f102923b9c772842526464c3427e8e5a829305240fb859f1f3927e60a289f89603091c9c4937b251127e64fb8ee71dca017403f8fff084a01fc7708e550d7646424bec9f710c621ac478890d312e158406c8e811cee3a144be8e7e8ab3091c02f821313ea0e4cb3d94630f425f049d69461024615624e1c6f3160115662679442890b176c2f28b388427017c2658213050a1b2c3f18247277a0d3c1c58108850b1f8c12386d70d46427a109c4cb008a091c02f828105fe084cba994791f0a1212109d78d211a011410991972512091c14082ff2236518414244858996091c14082ff3076084c2ac978d211a01148cb928928c2446c022894705761e8426584cf00be349c85182d9019a032435c82850062106c2288484928f0e542084559830242fa242c9f7094a4d142428d370cde60cc0d981b50ab2251c75f94871e35251e0718561120e242486e8889090247840f58eda8ab327dc0729897120e2414485890921ba23c4459888909020c644a38f2d0ab207ac8f04947a8d6620a142c045099660ec3d082d900be349c267802d02465dac08a906b03020e549a2946f258e46743ad82d70a1e048c963919d09f2065407a82d9094a27dc1788fdf050a03942ae890511e2251c4fc89c303ee3cb49918f2e93f33b2c7638ec512fa3af24e1c55d120e433c02c8145229e22ec4e1494793ee03942ae890511e2240c1fc855900b2) (q (ReplayFast.packedGroup 6 0x26d2504c9f3041e0d143fc8cb71b9626d432084ef0e9a281c1d8862b233e1eec2a28e0e940f1d3427783610e5a1a848f949f3868a372c3fc8cb7136a27b695697dd0f7e27b24dacca1136a32ea1a2c34513e632ea4feccab1926322423784451b7527ce31e87f9196e4b243a58cab0df62c5a4d9cc931b9620443fc8cb7136629f431e92c9131e1d2c3a78c89195611bc5cb84450106362c717868c8f531ffc3fe880120d2235c3d44345868a32ec4fe89f2940b0074ab0856b035204f4764977b212d27f61078dcb194232f43fc8cb70dee32ac2a9869b19121904277895306c227ee2a283b1233d27ce6e587f9196e25dc1a28ca1197a32ec37b8cab0d3627b44dac553191125de3218138868b00746e58345041e18f465e8cbb0ff232dc37b8cab0e9649f44bb97372cea0abc156909f07e525de00e833d298a47cc4bb8cd4868b18f465d83451b961fe465b8cbd0dee32acb9b83b113e2189a1a2c01d1b9618f4a9987f9196e0c044da8c930ad651fc8b99561035e0ec4279871b0e4226ec067803324fa0d14b1e49b59b961fe465b8139197a32ec2bd89b5100e1bdc655869b13da27c49d8862493e300744bb49b58ff232dc406874b0dee32aa09cc01d035226d495581391d8d27b632084ef06c25eb431449e78c42528a4eac7f9084a5e842979368938b3244b148ca8937f0abc4ddc01d10565d6c01849b5867a06a4bee8b0b2562538a4d9d4ab28061c7ca5e4365803a11ccbbd81b106c926963e28997803a46ba4c8c5a30cea3252362c25f0d89263e3a6905a926f1d243d148c78072036ca1046c5803a52f495582a51055141600e81392d11015640a879c803b015400e83971dc20072207c56521b5031e1ca88192729030e3ab91aa803b00744d24065902e4b42031cfa91e9a1b147d940619012106202fc81921cd00764f38055072a0074b8a9658803b265c2ff85d500aa0e544da898f142228ac00e96c5022e281c4dd8fe112ce24dc4fe401d938a01541ca89b3132e17fc5158e610baa26d400e862f140e19044c889fd13da262c28288c6803b26fc4da801c804b205c9c8401d80aa0e54012806300be597c00e8179132d009602a8395004a27c4061898f018e19b414780631e1a036c032806100be5c72012c02513e2263c5088055018e030c02f866d072a03166f486751c3900964f8898f13e6275406380c3004a05e40c296c506a606cc3e1866d0c4d02ee6e78de11b8a38545118e1c803b015406280bb003a48d420782d306624e4492549f3931e27c44f9805f00aa0e5470d49f3941a5fda4f8c06500c252bc4c78651142201542ff839514123be43e68211145641044fe49d580aa0e544d949d3a5ae57724e0c74f0e5526fe1ca805493670154030805f045e3ada4d1c0830591262631e895e905b18fc961454b8a5211fa280c74f10190156416838b13ce20b41a8972500aa27f20c5c73d100a1ec43584055931226ec02a8a2b105a0194030805f0fa6062c10881850462284431885e520821fac3288967295e2444269843d1332281a0c5c12f00c2017c0c5860d0bfe281c3e985d50fd6259c4888a110c62266421e806500be13521e8c57112a901564dd805507a214044c8805f00ca152c2ea84d88a9727541e287d3018a02ec03180611fc2448c4b7821711ae28441fd860d066a3cfc1ac8edc8a0301544d289d5062a28921e8c989145501564c48a2b137614044cb87d30f1627544c883c513aa152c02a85d50c1a3f84508896712de085c820887b11ae0ff41ff928507a20f3c29594f68a03275428083c5132114064c790070f9626ec416806100be14044d183510315268e2ea8611145626447f08967304601940318a1f28aa286a4c7c60d132d140631b87cb137620b41cc89970baa18342ff817f030a140437989a48a03284400e80bb09f20284032806300c228144e9898f134609bc75d8d991e1e399475085a3264a06fc78985011df61884788499780ca017c26c498b8bb65dbc31c8ed693130e644164987877a4d32416c82d13aa27044c38a1113f63b044f889f30fa2393c4b68939194e265c4c48217131619f24cbc06100be3adc50889f11c9e25bc46b821102f2530cb6289b3132e26fa653c987018602ec030805f194e395c0c84ec1930e279c06180bb0bfe3be46538e57825e09024fdc9e7018602ec030805f0c12329c0c881310481261e41689fd13ce18344c349c1905a279c77089fb136b18244c3c137194d20b6770882d145524de48892ec905b20b450889d513ce018c030805f0c1a329c0c88117025e08444da89c10bb6504c49b8ee91e9a259c1ac89111dca261a4e0c9e700c201944e094af140d270632f8a06936b017c03089e7105a284430681910422329c08b89d500c60df4a0083c92e5624de2ed941312ce25bc48888d720f64b92416c9d513ce018402f86310bca24dc10882171df206247798117105924de4da85e50cde279c49b94c328021f34820898b80ca401c79280611d82168c4c549b58bca19bc4ea89e71cae3c1c49b8e61136a3bdc3f5896f11ae262c09796c51382265e1de83cb07f9262e4ea806500c6018402f900713163b047928f0d1bd20f144cb9122926f1794318806500c217fca578ca70ca2045c49b4f079cae27544f38211042e3bcc77cc06100be17fc0c84ef380c2017c4c58eb7825e) (ReplayFast.packedGroup 6 0x1c7cacc87c5204e4a74a3f8eb3172e32243c587fb055e1c942859221006229f4aa380f5010635fc6c88d891b1a14dc176876b03e61b0c4a845b9803a1a6c277921f055e16e4415846b243516e600e84ef0d36487c1578289208a11ac22b981889cb029c4f884e50c8629f464487f9196e029c34d83451b961ff430b861b23e250f41b582af055a0ecc1d88b972a8e39e40418d890b72556c3ee828717d24c143ff45b98c7a1fe465b80a70d36372c64c8d8f0c26620495f85b917d23f4c3ffcd7d06b2360a3fec7f9196e029c34d83450e924ec4272864314fa18f464487f9196e029c34d83450e92372c8f892af06d618b43b98b970106551ca5194fd317e1f742d88c991b1d139605389f11b96029c3fc8cb7191213940d88a071b9606a453e8195068a029c3fc8cb70e924a746298c930d361ffc312836b0ca22e5c23c895f1942326410b9223126a49ba272c345014e1fe465b87490d364ec4315436588d20d92053cdcb0ffa2004944801d014e13943fc8cb709ea372c3fe81b1055e558401844e58ff232dc053834524ba32c431f84e49003372c1a280a70c7e1fe465b8749100232aa3fecdcb29461fe465b80a70c7e51fc6e583450e924a7428583bb0f820d0ca62872a8a1751fc107863f0ad618ac2798749253a0ab41d687270a164f0c1f9450b92be490a053c7f9196e0d1405384ef24ba32c432084e599561d242854289803a5dec0d892ad09de1d241d88e470e5a482c09cc08f0b19029e6498cab0ff232dc1a2874908de029c27281390512188c92e8cb10a171b9423c8cbc89cb322422287f9196e372c3218a7d0512186c5048369855255c41b54289a946372a09ccc93191211143fc8cb71b9604e44df8a0c8273372c1a287f9196e1d2494e8c532556189c53e81af0272328410b8d9b048203a40788d8b113e020c5cb41398ff232dc4af8344814f00746498cab1912111423783450ff232dc6e580a70f8615c464d836925622e5c09c863d0c863b1c6508a7d0bae020c4fe8d8b0c26012483641399b961fe465b834506d215c43df87490272187492e87290ee639049214139992632242228139051229f21b4c7bf0c460ec48f442899b7a15c464d87c319121fe465b8dcb0ffe1ecc3fe8629256213741428b971b6e020c2cd8cc70a1504e66e587f9027232da053c3450ff232dc05382890c7a162445242898ff232dc1a2874912be11e445240a786d211bc6498cab191211143fc8cb71b96228431e8ca109ca13d430d88a5014e008414487c10e4e0eea144c3450ff232dc6e5955b05123bf43ed952c85132fa465882892d82368a053c01d14fa32243fc8cb71b9656649588b97014e020c6c548a599560d143fc8cb71b9632f464c89fd0dca184c65886a11dfa1f84a9644e5803a36f43fc8cb7068a1d244f489e51b9649743168db9036206bc1d885311c8e1cb46d2802322ba4fa40688db7084a139447988f721ba5d0c2cc85a30caa365c42a908b06ea0b8c6d148a18ff232dc1a287491b96189c400c3b108f23bf465e865d8dca32c21b4ccab0ff232dc1a287491b96190cbb1962d25564a7465e8c99041e27f4372865d1962530cb034345803a372c3fc8cb7068a20042b5863f06d21c7c45288a109ea1884acd48a1803a15ac31f869b0e3e5f348f892af0c560abc15697eb0a8a06c401887870d9e116421d471f88da557a1b4c8010ad60d143fc8cb71b9632ac38f92ad2ef606c4be68369136627544cb804911410da600e836908d24d9a38fccbb19121c7c2a98ca09437029c9d380490b2926fe7768dca8e3f007464488010c7e15ac1a287f9196e372c45286630cbe326c38f97cd14fa2e5c04189b50c0a4b64869956d0b1e18ac8eb93a700a206c46c78d7d0062167c2148d8c936b32ac4d9ce4519751c7e2b581a919be287c38f83b8914b200431f83450ff232dc6e59533251255844df4801803a0d143fc8cb71b96229434d880109de487c4d982af062e11ac22b882b006206c4bbd4801900226d24f3c34b02a64f82452c801068a372c4da88a513ce187ca5149e79b961fe465b8801136a32ec65588a51c860d14be689d50f725dec3a692892fd6383a4ead77b09de487c4a982ad1cf215143ed878693675cb4af648a58ff232dc3a684ef0c82372ca9992ad0f7e487c15789bb208a01342c64801803a32ec3fc8cb71b9618f44d986630cc2197c50d874b0d3649f4629880109de487c4a9836b205652e45cb86b920264114188809328be115c6d8849b13aa36ba400c7f9196e286c3a5863d10024b2465e4801943627c44d9865f1936324c2ed8c890ff232dc50d874b0c7a372c93e8c530cc20d1450f97cd14fa2e5c04189e719760c443fc8cb70d361d2c6e587fd100247c4815862b05260ecc66a82c517d24a544524a1f803a18f40d495ed280613d43428b512b35286e31e8cbb0ff232dc6558a1b0e9a4b247214a1b995626cc649834519761fe465b8dcb191211bc2228e451022286c0d494032c360ee438f87c32bd9286e64487f9196e372c506d7cd14fa28265cb80832a8e362a4d9ccbb136618f44f887f9196e372ca998625140f13d44f9c01d1fe926ce65589b31c890d163fc8cb71b9627cc1a2856b141a27ee50383b12ef50d164f9820f068a1fe465b8dcb14121a6c506864109de281c4fd8952942315148cf4a0d868a))) (q (ReplayFast.packedGroup 6 0x410604f90eb2dc5161e2c387c4803b00741af4dcfaa7a0b5a34fd6eb0d6e1efc34f8dcea0171f048055029863e184a80bcd891b32506a805c7b907dd401e09189f2a00b400c0324ff984ba36da1f7c38307de0e022d4c69f02490d7eb6996a6803b1fa41e887512ad23fe480280530d321f8c00e96eb2b0a09f42d4401d80a61a643f1931108e24adc309842927fa09c466a900b003a0d7c0c7500587a255a402984570fc61a647fc8fffab0a09f451589da9ff3213c1e84ff58ff24e4a534c45114d13f7e415862c9eff1d544d987a696eb17945974a4d949a3dfc1e083c716e93f6e316990f1fb300bc01182669fa71e7440586249f9b08f4b184c4797960efc6234fcba8fe14f460043d187a23f165868fc49f9318dc67f4fc596b21bcc6ac4ca3882a5e240b0837c961b1b9437f8b608cbb475432e91d519462c325d3c81711ee2e9c0674c018ad618fc60081050c5512663bb84990dad3ebe19587a69ecf205c47b97f1019d3cd640b868b301a3d9c11587771e693e5e318863716393e5605e95de9f271d243b8879c87a33af41e845a98ffe36321e8cf791e260f442d48faf041e3e4c3bb8f969f273ebc1078f95091e3e4c7994f9592ca09fc7ca4faf87160cec3f18e5b06fe083413f8fc912ca1ddc7c94f978ef2259633680cf102a183411d8f208b533c4c7bc83d11f8a3ebc7e087eb12ce24442d48fc91a5e3ef41cf8631133210f40a4c14909a916a67898f7907a23ebc7e287eb12ca246c1c5833b0fc60e0c0a08f971a5e3ef423d85a89f2b1f8c7ca86d89f2709f43f18f930dad3f2613e848b1b6d3f1e65480cf136644127e0c8150c1a3f027e2c5d507e220547e0c7830eee60321c3c38706fd26864d08ce49f7b2cdc37f8d0e87e30fc473586ff19eb33d467f4e6b9652177c59543f19a42176c2f283f08f0720543068783301a39ac79a43d182b20f421f4c25f1b490f9e1f383e9019d3eeeb048bc49f6f2c1437f8c709f5f1f44697d60d1a5d3e5eb4f8f958d4a3e4e3518db69f1b10a4ac14a6194661bfc530408f8c821634312808f10553e1636d86d90a825c127bfc3c514993de64bc87090dfa2d627bac50503c93d9e40a949d30921a226d8c8150ea6450c6d88ee09e7f202c404879e9e6f372c2ca4f358ef2033a799c777091e1b6a798c20f019d3cbe2a282f5019d3c4e7898f2d8dfe1bdc5b54f2982b6383a793c7471fd13c9608b93bc9e4318f43484f1f84fa5a7a78ec1a71129330e319863119853c6e41589e09e331fe46af4f1587ca033a789cd630e0a2d6254fd81d0c722a7a788c8a127792906554870514812cb6685870516593c3e1e28f5e9e1315cc6d14f0789ea0daa77dcb7f19e53be619e825f256206943d44ef783520cf477686c5041e4b72779c97919793ba612f80309dcb18f493e4ee1902a191c3484dbf845e04bc1ca940f1b7e064a76ec22f025e0e54a078dbf03113b5e40d8ff29d935e34b6b4d7990324e5a610c77b0efa033a5edcec717b63b1c6bc8c209d8f30ac1e58be89d835e5c68349d3a26219344e94ebd87163af2651c6f319453af609b908094e729cc31d863518fd29ce539863314e13aee2ca856f0ada3ade12f8ea184b200c273bc0bf2009399e30382409ccb0b6c79c4e61827a5b1272bc29523d9391e1a68c729c8b081cad04e43847e033a1b9c0eb0149007600e83729a0f00746834e41803a52e270dc01d29cd383e00e8ebc93b700744ed4213803a084a415c01d105531ee00e8c7a9b9f007473b497d803a25f218fc01d063d372e00e9076821300740844125803a04926dec01d26b536ee00e93f894d700745354db9803a45ea6dbc01d213d36c600e90289b5f00747234401803a1002427c01d109d224600e88908edb00743b64875803a21d2540c01d1501369600e94789b470074b104d9b803a5a3a4f0c01d13c1105e00e8416915b007445640af803a02ba6ccc01d262d365e00e975284f7007413d4d91803a606a6c6c01d2d69362e00e98189b13007494c4d83803a5d72679c01d19e535fe00e97069afb0074bbb4d27803a5daa66fc01d2df1331e00e922099530074a874ca7803a5b0a64ac01d2d19278e00e89e296ff00749074a69803a59a2528c01d2d0d28ae00e967c944b0074b124a1f803a5662506c01d2b35282600e93ac940f00749dd49fd803a45da4f2c01d269d275600e9320937f00749a949b3803a44224a8c01d24ed089600e8224926b007490548f7803a413a452c01d202d228600e8fda900300747fc40cf803a033a018c01d00611ffe00e8fd88ffb007469347ad842e267a3d4c99725211dae3e885db24fd1c7e5288a69078e2dfa361d2cb0f5a56922dcc12f25e9142e3a9905a86b709bc1ad44e58c1e08c4bc743a5a0fe578cae2435d852a255a1a2c3bd06720f2c3e9971b245e0e941ae40a7803a1fe46e58cb7068a029c2dc84e50ad618fc38f850b03621b0c27a959900620abc1da801d0ff232dc1a280a71b96142c0d885b909ca18fc34d87490ad61c7c36184f500620abcb9b87752b3206a453e81af253a314c1e483f31cce11e49e18ca11c961ea465e46c3803a06c431f87490ad61c7c8f882af2dd600c2285c01d1b960d1405387f9196e16e4272863f0ad61c7c31584f52b320eec00e87f9196e372c1a280a70b72139431f856b0c5613cc27a869b0e92) (q (ReplayFast.packedGroup 6 0x67c3e3894f12ce2f9472494c90f42202c3bb87792c46205c95c94331c8539263e3894f12ce205c00e839522363ccc47b822b082a083cb118f3497cb2f941ca8c1899ff56e43fe4c19833e205c00e8413083242341008f330f421de45d34be597be1f4c38f819f003a0e5488d8f3311ee48c45f24c0d844e06425f2d5a517c717541f887e1092250d436e4be187c24a225ebc01d159e1bfc5eb4bdf803a1d7a57dc7f918312be657d863915f121a63f08868953f607454f8cfe95732e0437f8ab896df00745b786ff15692e26a948d5d2c0a451c23b4b3d8fa61bfc78c95a494f317947de475f95ca1bfc608471f8ff2544478c435f803a303437f8ade833f067c1af44998256126238bc75f0e2d09fe3e387eb04fe259a236c6312b49067e948819f167a1fa45c489b508da193409e8c85249e278c1a689f302e63c72236cb3d033e1fa45c489b522ba29e459e819f17124324236801d0fd226d453980a717261c7c5f095a50baa04dc32294a1249e15ba539c6450b4111b6864819f0e3e2e243f48b3d003a26d48ae8b93014e29cc5ef87d32b4a11b4724456984ba1ffa236c5d5033e00743f48b89136a1a6459e87e10ad240fc23691d50f892f7e5f28bdf0aa62f8a642c64d027a493c2c8856f8ade27ca53cca790e0a401253ccc850c7629e25c4c19f167a00743f48f790ea200a4ab4915d2dd611b45c4825d0ffe432438f8d991e6e2f843f48029014e29cc72595a4a4ef30049634b89a4ee2e2439c8b90a4ef1cec3a38c82a00b28dc31d8b06833f067c802515d8d3245720cfd291033d2a2626294468357041496e419f967a067c7bc88150c8a4e420cfcf790e1200740cf85e10bd2366459c419fa1923de459e956908da1d44b758699003a2a240cf956724ee126c955929d0ef24a1a0a7c1ab029d4aae24d949495133de43f490c9167a1a648ae8029003a29346258d99026a2e8454495a4a4ef1ddcb6487a0a1930c7c59ecb3d219232ec612c705162d2e0e5c183bd07862de25c1cb83077e3092864cb3d2009416e3ab905aa00b1c0c3848b6a98931fec3fc8c4897274014659873b1725401639a874117212a1631c863715092cf67bc8261167a2cdc3848c92967b3de400e8d99167a179c2ed8c9a967b3de480287e900522cf438f870921912cf600e8f791b3255a421e87e900522cf43849276967b04d43f5896712222cf431c8a4a9b330974ab480530d321f848ea87c50aea366259ecb3d25431ecc2c04b3d8d862664560873b16794a769449039040e581a94cc3c7078a2ae294ad6491599488631c8631154d4016802922119254a461308f78a4ff0e5469352219ef24014ab4843d0fd200a491092779936262c53e523b81920f84b225005a4423de43f4956900a61d4440b9005253a416c31e84710c2648ea937c82b035a49d291dc429205d48867bc87e12ad2014c34c801d04ba47544ed520f87820efc517505598e2357c5e28c43052a4152905d05518e147ce6d286d8944b0e541f08b7f047228928dfc817237e104a8eacd5d092e29428dfc415044e23da8d7c17902fe10522c3c6b30b0d115e22b9826995b025428f4bc997921bcc6884b5d96ba1bcc3758caca33b09f41bf517f8096013c0f2517b995207925e3c3c3077a2adc3828b7896bb2f1c5ae51778ea211740a6515d88ce609a89bc3dd082144d64158624a2631354bc595e530e6146c060809e978f1cd43a08bc69ad31fe46b450f9a1f234143198cc8a1f318c4ade4ff58ff235ca5e4cb2f0dd62cca59dcb750dd62cbc2ed8b3a96eb2ccc2ed8b3e95f72c6431d8a3a95f318dc51c4af795fe2bdc57c8ff515f52d1e3798bc894d729ac21b86eb16ea2d1a21bc437169529ae38286f31a8a179468847598eb229aa1e8c0c9017a0cc200ec3d1003a43e4884c705220b1bcc6b650f987a200745b590e78dd62d8283bc7f916cd41a683487050de634443188d44a0d33f5c3758b470c622cba7ebcb4b0c622cca656cfd715912d766b3873b17911bc637887e929262c4c3798cac8de31c2438186f116b93ffe1df8ab89cd733e43828485890a39aa4d4c9a915990f461e88dbd8d321f8c19d825d04ca276a0aed1471ff100761e8815d003a36f40168f10803b0f443a8815d20ee007402a94c9102a44a47ff832d27ce41a490d50df94961bcc557507787a21d4483b815ca1b717e4ad54fff87a21d440ae97872eaa097409190be9e6f0494b7d4ced8cc61a3243ac01f08da1266b7586b70f7e1ee479b427f8ff2253cc118cec82bb0f440ae835f2ad2014c13f802d085a278213fd56900a61a643f18ffe82bb05641e8801d06be1f9440a87512ad21a6424c827f0f4e436c95084970ae654bc43a815d0ba60cec95e88f72d5d436eab480530d323252094c1292fa141ee34d966a999f17942ed8ccea0175b24896401da0f60f44805801c8dbf4dec36f50d385660bbca6e50c994960f14582500b8716099412e900b2836114c69350bf941242de6c486b6a1471184ac4509f9a921bcc5a7469f88c2182434f50978ff630ca7f4c7c70bca176c82e8fe9199d41fe68986f3166d402e80581511b1141ee1e8801d0ea241de9da906988a63fe213fc7e30ef209fc36c4c63899609c49fe4c5b9a12177c67e406f80de318c2ed8c5a977359940c74bab977217945d5505daa4e2a32827c5af0ccd) (ReplayFast.packedGroup 6 0x259cad29385117a24443b5934d0b0a26648e44a4d80de22bc11d819f149a02fc05e8fc6949b007412f833d04b2293455c960725ba122c0d2803095730cf40d0985304020b3c9bf4a4da9464a240d0974d019d26862ed8bfa92e7316c2f2961e8a4703fc4b9423b80de1d540cf801d047602fc05e80c106523dfc45787a110120fcc4d091d1012a0b5c2918249229a113c6c849a1833e08ec03783291a72030405e80bf0f421e244578261003a0fcc526825f25120b3c03a89a101e606140bc96c487e3175400e83f10fc212445c449a189b2136c2458476847701bc130801d033e08ec7e287838eee3ccc88d87a08ed71abc4d04733835e1ccc31487c32db91cce0d7862a873f1d546e7423b80de09840378755033e08ec69c87331366198c3c1423b9f8a08ec03788af149a2ae43bc80cf270e3ef46978fb7073e1dac1e2821711a20ff41e4985895731e8419e88af13665014c294a4da70e3edc1e28a4c90eb5b7496e423b80de09840cf806f003a08ec7e243e991425b1211dc5ff0922219411d8955019e054c3bc83e92a61219612c87fc8e672054896459584720cacc61427f8826105411188f6846f348467a406f80de09fc3998751046e067c13f873310ea16545d08ccd2bba312c037801d10ca4e2c62386f3159a0efc57a48758ea21934b8f846110ea1efc0948d88846f205402a94c9225a151411b921694b71f0419f83410b532824a0d45958e6609fc3a8806f033e11748198d29030f1f043dc8d89024243fc0c384db02de3c720c3c5ff030e44c225accc31f92334a13fc19f00de09fc40a873325a21d4402a9217102a3f3411e880b0d1e42f402a427f94b6067c39984b50baa09fa25ac7512e3e5bac2d484b4893312642ca4a839a2617946a44a5b84fe01bc432427f80de067c7e290df213e18d452d827e94f306c4afa427fa1be09fc1e3987884ff2e8400e87cf271609fcb388d6894b745dc51fc04b2081219684f85e520fd1cce0378fc48e3f33141038417a5be0d4a037c06f1832067a037c06f033e55a4229813f2a0a48144f9406f833e04fcc26806e874731ac3188c6080df01bc1cf86311f790d7e9188415041e174a037c13f00de61340cf41358a0a29441a9406f882e0e8c09f95dd003a312c09a8bab0e663664037848513ee0f0c186984b10ca1c7a09ac01d027e577420b83a306be366409a87af98525b2c5c34135803a04d43f5896718961f1c5d0894e86bf312c5ce8be506be1f4c51f95a48417083c10585d0882f0e8c09f95dd033e007420b87af0ea2389cab48f6708a64384111825d13e61414b364a538d4a1b7251fcfbb077e28c23d7c01d027e1ebc0cf4417817e02f4060823307ea105a3d7c8172b9608bc1ca8edd1b7e10542ff93428e6729e41cf43a3947e067ca82813f2bba0e8c3998a5b077e2ae2399c3c3077a2dda1d1c13f2bba28fc0cf950517ca0d7c7db83a3073d0d7e3e3835f16de2f5c9b883bf0f5e1cca1d1cfbd0bca0e8a51fc753027e205c7f9423b8fc212448ca413f847618bc0cf8a532e2604fc59e8a3e827f1d4c22d8523218e1354245856b105a04fc528809f247e552a529c23b0c5e067c529950514fe20549c84a5384764e1c31c8fbc949b294c9c34a3f95061bfc51cca3f163a18d451c422b845633b211fc8170a1508ee0cf823b0ea255a4232845304ba42fc5288b81047e2e9c5264a59878a296211fc23b033e55a4232845314a21d4412e90bf047e2e9e0d89038847f067c11d9505174200745c08d99026a5c4c3a88c4b047e2054a64912920a62e9cad2423f826a1fa411f95a530fa316c242830d1fd12e9e2ea8f20970308ec0cf956908ca114c1ca8a6184ba349a52cc3c314b125963f084910ae24dbc0d79607076a412cb0c486587963e942f28c3e87471f4c62595a51fc2259c82a83a30e6e2f4238fcfa50bca302229cc53922bd08fe3f48bdd0fa661fcad2423ba70e067c432823f102a532430687a110161ddc3bc9631286608ec067423f833e306411f8b810e3e00747db839f1f763ef42f2821714c21f1c4a7933b119e44545724865847e2e040cf96c9215a2e9c19e8c1918463f04432896505e656da5c0c3c7078a4a6437f8b8098470c0c38f801d1f6e0e7c7dd8fbd042e17941ff9123119e1f4c1d18c10974f0c0c38f823f033e1f1c5268be5174e18346d88fb7173a3fda60cc1372e492f9600e98830dfe3edc51883cb15c92f8e0278030974f08fc526871f003a1f1c7db839f1f7628c45308217229255e41e5830d15c92cf63018ca494c31d1439d8d5e94b72b9c37f8c2294a700747db839f1f7a085c2f28a312a2e1d7a518caf50dfe310a432c4912e1203bc432916b0ef21b6a399c71f003a1fa41af8b6f0e763044ad286ff277108fe1ca831f102e296c399841308321e8411f877704f51cce00e819f174e390c5298a5b033e2e9c518871f0e66392252dcc19003a067c5d38e4322363ccc47b923117c6296c529ca61241e0efc37f8a5294b72e9c5188733167a292a518c01d14621bfc52d4ba7863e067c00e8be5078e0f045bb8e43072a205c209908d07c20f7c7998ba69c870c8c88d92871e662f8447b4b77956e1bfc5bb4be597be2f941ca8733973a205cc218777298e0cac3999129019e4a1c5f08e43079246fa721c7c7252a1bfc6218d5f1d3a2f125f2c71f17be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1184c22938f025615b44f9428183021c14375819f003a0c4c5b08649046204bc0ef926522fe1834a82828104c2028c982975e8627060438286eb02de2d820c0c23b06262e7400e823b03020c4c0cf8ab9068a428c5488c052a0a2fb43198716868b060424c867c86271e0c18981810476067c32987f9215619543e9846d0262419425f82c5299a0d12236c655086e11b43d647ab825e0e54ae5822f1aba0ffc248804500965b9a3c1c3130fa6060411d819f003a1e0c85187ab2a0a43e438b828119f11eae0c0823b12721fe42f9d06914d6569219fc12f072a572c1178261067e0d0413290bf100e202c20a841903ca0bccace43138302067c2f987ab18320c4a3d5cb770be7060424c867d0f8e1e0c49c87f90476290c0c085f30c6a253c4b387d314d61faa0c3c7e1092243ccb264181830e29cc0c3823b033e1fa44b482310c921eacbe087e1092206048bf8267232e294a3d5c23b030e00740cf82810f5525a60b7823b0f5744145b54187830e08ec5c48b6a830f007411d8c1d033e18343c187ab025e08c43248c8503be49948bf93052b2e061ca8282610145061e118819f04762a8c5e489390ff24e4c4b2845d304e1d5c97a81868f5708ec3e38783093205bc59d8a43179224e43f586390ff2440a2b4c13d2fa209942b4471784761e0c13095dd1892569411d8c49033e00743e387ab0fa62cf460b8b7117b21c5cad7433785a20cda089c11313e61ff601784330ff9259659186f319cd20be5a38ac88be72d2c3798d44893308ec0cf846104ba09943ff938f093200742c985f3167a17543c1882f2b4a1fe449c44998c5e335c3ab84988b2711842c992a50d3a049249cc23b16c61bcc6b3482f833e1184132825d0ffe4e3c3c1823b0d3254149528cd70baa24e23c1c23b033e1e0c1308b5c8f0754141308b9e868b2c8c37f8ce0858b2cfc37f8d2c82df1ae411d819f003a1f1c33e816f04c254145cf807305021e0c382907715f2201445588c115ee0d1451d8ad516622c6455f80832bae4ce4a0f82c50792574c57543458f8e2014460882f115648bc56b8a3d15822c6c1a283112672020c57683c92ba60b123c1c01d033e08ec33e816f050201cc1309505183a3fd43c18b9f0f8e2014ad288d7115623045cf8b7512ca176c5498d1517ea31746648bad01063234186941f058a0f24ae98c2e92cb2e7c54d8bfd1a6a31946688bb501063234186941f058a0f24ae98c3482df05bc432c7050dee2d620c0c96f030105be00e819f047619f4039816f150a18e43d6cd0b0dfe2cca039c60d072a08f4063807321b61992039c0c7072a35e4179823d00e60ffc1a982710f5a01d424588a106611eb636d91130d1d19960c88a31211505be11d867d033e3fd45ce86b9003a1fa43e3946f0f5a2194402882f118205bc0c08d630dfe1994599834515e119962488d5d12c9060600e819f09223574306896906a601cc12c816312f905be0cf84910fc208ec3068a15030205bca1a86652a62560436e4a1589b2067a4b7c19f0c1a25a4039816f04b225f24b4d5ab033d21962488d5d177e436c432895502c605bc1a947ad803a08ec60e87ad16de56923d6c23b215519f60cf801d0cfa0a0400e819f0cfa09941ff896f0e0a541411d8261173e29fc3e387ad072a0d4c08b90771042244c4b492e5166d25a658d8553167123463e3882112d2504cad287d315ad1eb611d819f0cfa39ac4b787052a0a09845cf8a7f0f8e285446888210ff22d245228aff0f5a2b1a50ac01d12d2504c7f08ad692df067c33e801d12de0a06ad7886905fe0974140496f803a08ec59e8cf9033e19f4a828261173e29fc49ccff52b4919f653f823b003a0c4c38286f7168a2d4c5968adb0bca2c82189ca7f04762e743e986530ff210dcad2865304760c4ca6944378caa10dc2f286ff1a1519565268d3c8ca708ec6ad86ff16c50c4e11d8b9d033e00745df8aad165a34f418985e51fc212442ff896d10ca357449c950d12aa194433e8c772e120e54878431384762e745568b551a7a2cb473484f9177e067c252801d19f234b47f0896712da25bc488893911ae4bb408b831318ee0e541a9825f07ff35742458a508627285450b8d3d042e19f41fe83ff0caa194c1e78313229d2ab611d86ff0e6e2d8a521caad0dd61c145214aa39a621bcc59f4aa18ae2197caa449a1954226845f94aa18bca177c5f84a9f832a0722548cc050bca2fd2542d7b3155129fe11d819f14fe2a1455195050dee2a7a542caa30dd62a14318863915412a16680863515211e0e542878296431f4cc094ae18e6a2c82556ca470de62ab255cc01d15722b825cec01d181e1bfc5704b6f96ea1bfc5b74b898dfe358a5c0c44513152dde11d97c295472a8c54986351a092a8e318863915452cee59d86f31d7e34425b7cd0b0bb634b259ec7d10fa62ff255cc6f31825293637f8b4a9463064c08181908f07332431d8a92847701bc0cf823b0f0628c43aa879b284d28c611d806f033e097c12c87ff0eaa1e9c40483f08f071d543ce880904be09643ff83f08ed7081c88f43f18c12164430490d1024908ee1f8819f047601bca15845f05e2027412c9641194d1616944985307e50fc603782611f8a067c00e87830476067cc26806f115e067c1308a4d17ca312c1f88bdf1f7a33347db8a310fa63f841de83392a2e) (q (ReplayFast.packedGroup 6 0x2ae606d821e956b1efc3dd8cfe8ebb1d74aba851a950f131425c8e148df3168c7d642458e0e1bb45af40c3848a2ac465e8ab101862b0c68f40c3872a08f46bc80c715622ae437c830301862a1c68f8ab31a762ad408b8261157d2b0e2ec8d3a957f15942c18915114e1cd46788bd5078e268a37cc6f91ac92ae66bb8ab1872a35e47f1860f20062ae2122c245197a354c2aa8d76954f153c6774245872a40444099089048a2a9c1228ab10aaa29f2122c24515530e549d146e7886618b2122c77f048a56ec409839527421ef41a9817902fa059c20c8f2b1c3e3bac875911b01b607ac7458f51043e00d414797a6848b1dfc4098395157e41b419e817902fa059c8d7841907be523c875911b21fa1b9c2aa94971dd63d447b68f2b1c3e3a2c0f5828f048a0b8c8528035246e14942508fac8dcf204c20c8cbb1552358c3738d6c957f204c1ca8acf15862afc3bf8813072a1c7c56284a127421ef41a9817902fa10648758e89285e525cb394acf90260e5456787bd06a605f48d78ac5094250bc65d4acf90260e543f84ac7a84649c4a1f4ac5819a43b255fc813072a2afc561d1af06a61ef43f84abf841e2ecc9214ab7956e325c64785d719392ae61ca823d0cca031a55bcab729da17646924ab799ee340a55ad6c50e3e43ac72f4aad8c1632924a5d05910260e549d1901127421ef41a9817902fa46bc20c82f31ae632dc4a58aa984c20cc406084a1285d252e1ca93a30e0e252a551c4191fca1052550c22516a1025e0988096947b15ac51e842b0c552a6e9898da51b1909de29582769523184c7a6456f826e15ba545c1b107752a169e58dee94ff1f8434c8fed0f8a15cc4f94417a4ae105a539c2310b71298e1188649025e499453181de94df02743278a3384be5b6412c8a3294c75bb4b234a598796233252ac1b10061294e12f87fe8bbf33042ef8cbe949b1d5c306950508ba4544804978b218e134a522c63717351e0e06f806a8adf119c3c1856f28b1165e22b89f2812f08c432481e5012e4bd483186072782165a521c6210d1d290613095dc947b15ac9ff947e945f18f4a324a0b947228ba4c6ca0b250a263251ccee708b2278a51ad08d2f1a4a22519d42b194e0bc2517c13d18e63b9a0a7c34b029d08ae31e822a942f1fa44da465d8cba319a50ac0e5289d25be069918084a714ac129440381c6100a1ffc0e307fd25a606d8e3e92b31a949e944e58c92139249cc643258121961799438905f190499847fd805a481222bc69d08ad05ee03d817a8fd71f1c7424257875a095a3e9c37126851e0e2b6930a8e2f0ec4bf5469f80ae430a33ec52730c9195603c91908bf3015c98c45338c7614ca2f9c545317d09de06f82768bc70b84a14419783e6065a08fc03f023d10de07098ba84db07bc136425383de094a201c52924110ffe0f797d886bb0d742f143e98c6a488a1aecb8b171a17a45d4433fa0ba17942ef8a8a8627296453783c7170d08ee55583c518e1067e60084f701964b7c7e541818302326c2ed8c92830f15c46d141818bc2179c67e41139a1e18c46a0407380e60984089416f851a3e0a089c18700e605bc11d819f02260a041e3833f1485044e0c3807302de08ec0cf801d0d3209941ff8313067e0e540898180862700740cf807304ca0ffc34c818702de08ec382833f072a0b14089c35304ba40e491d8123217e28240188113100e122c21d84f11afa01d426a42c5a41e28cc1e38ab6830f01cc1308186850320bc37587051589061e0b7823b0502061caee8705178e3ffc573428192b21c1494c8a2f078628d2039c7e904765f0414082c5003a01cc0cf42c5850208ec162816f0fd251bc1e283bd150a04bc118940915e21bfc62042c586261c1437b8281033e08ec00e87e92f820d7457782c500e6097c19e87e92f82007412c812f10a608c42019265034200c4167848b2c0e0ed2162c6f70e0a00743f4823b2f820a040b7819f15860f0c162435d8e0a007437b87e904765f04140816f033e0ef416243138e0a1bdc140816f0476067c00e87e92f8229041e282c580e62bf2140c23b05022e742fc828184761fa4be0886505021bfc11d8b6a8503219411d816f033e00741408c41067a0b14554812f03520eec83a864303c50b1619e8803003a0f1c1e28bc118da097c18f8395086e1eb4b6283e91fc2045c09187fd12ce368c48892e505890a061de83c118da1eac5544187abba2e0a0c0c18114c60efc52a418187820f1c5bc416f803a0604375870505022b7400e828106ba2bec0cf86550476060437587050be60c4ca82816f030e2b54569939315ad0d7632a819f0476060437587050be60c4c140801d0f8e2b5456c8add15be18c4130816f0ff22584aee8ab5067e229c567835d15a119562f9846d033d17e638286f7003a2b6a140c2810be721940c043458bf22a82140c1810e0a41dc2f9819f068a5c4440594b108c254140c086eb0e0a0c4c14082650ad209743ff85930baa28e4382801d11a117ce2f981810e0a41da2f9c19f068a54140c08705050217cc329cf97165618cc58c45f3803a067c1a281810dd61c1418982810fa61f1c4a7896704ba1fac242849990d256b4ad74345833e0d14236c69f0c1204dc40592ba868b0604382823b033e1bac189828116b61fe43e985f286271cd45ad950515c10a060cf82810257) (ReplayFast.packedGroup 6 0xe466fc84bb1eb90ad615a86bd0d7e3eb215acf490d763d42084c4c3096e37ca061c10905c6030a122c39515a1030e08480c30daa0e54568804510a2202440c8f950d960974693802d13750596779921b2d8e1434b48410982120ad4091813301861d240b28239044e22bc456824482cb042415a812302660e5440b80c30e92503c20c841502ca09143b98771094210241c88ad524361a32204ca2526910e468f491f10d52099a122c7992902265c2cb96ce82cb042440b8395082a1064875832b056a0d3c091813301864b5c2c4839127422be40b287b908121dcc12288ad144a081c9a491e915aa2a2458b8e53095638546f48de11b8a06e436644098e921e721cbc4b11e9104262048397067a030c1ca8239044e5b14027812302c205e44cb839b0a46097490d810915aa1e1495782ad019e1dec9b587e707ba0df2291c409072e0e54b62817907361b2a204c39701860e54b62804f0246265c20485232436195621489f28a47406419e98110e620916122934a88130e5c32a89470606030c1ca96c5009e048c4cb833d073a102412e82610e96486c2cb810915aa47c495782ad11ea0cc445286b9108e1b4405e8ad72406184c063927d076219fc4a584ab1bc2386470e8dd70a46385a4a5c0a7146e2c2455d894b160d25665ca8a7b1922252e3e58f26928f0e5489b8946914b0e54a1744098caa0e5c06183952d8a013c09189970fd6604494492f70cca251c30983610606102431e846f101a1d3c54480a7142e29ec6438f27172919561cb80c3072a5b140278123132e4e8c527865507be23d4c0880330e9e099c017849f072a4e8c1cb8a4f07be195406196c5009e048c4cb88f5302200cc3a783310182472c5588f951026263c23790eb072252b48088167114a2c5c2558dc51c2a385c70f85070d763202019c0330e5523d6130874b24360cc456a80c1205522964c7846f1511211e19e8af6872f0e541cb4785a4361d2c34d91f109de23d21cbc397114a601c06182270f0a013c091884704c2097490d8ad523e24abc48ac2fb056122961ca8915072e064c5188191069e229420c89470822201c1bc86cb04c2165c95b869c914b2454518839701864d24365869b0e96165c4524915872e030c30991671af24d24423869b0e9622969d891f0908f0e5c3654799932e1caa346ca891de50e5e061839720224e849d183910f7a1ee41a9817910260e5c527865515462b149a4874f1aad19561cb8813083112562628e2887b3014423a40c5859e0eea061c0c3018a0b8e1ca881715a1031606180c5056b0e5440b83530f7a51b409f8227047a184c3c2413f872a2b3c20a40c5872a030c40b804f024603141138239047a05e40b092550bba22bc09f841306464dd4c449645082e23dc15a865d0ea227cc2cb92b7114a13c431642b5902e0e5420988f707ee1ae43bb86db092a1e7469389f307b21d4c9888fa71de504fe0618395018a08e40bc822724aa013c40b8407027e4b4432e413f915e101c40b92d1232e597c09f8b6c818b0d3c091804f072a030c40b940f2f7a1054062819115ae0ad41bc83850cba097480b42b586f20dd4191832b056a1ddc91442b58db6256456c40c58186205cbde80c505c6030c40b97bd018a0e5420a82b50d1a083c33088f685c71e647724245ab061b3c91c40c582ce030c40b8395082a5ef4875832b281e40dc02783f70c264e8c9b98847162e09149a589352d6e14fc6ee85251caa12ac32a8de91bae37f46e280c503d60b8c17546559bce37d46ea89911bf112ae1478f491e1a3b3c7a785a312d10916aa18b2d04ce00bc24f84ab0caa091470b8de91c3e375c6fe8e1501c61afc20e81eb1d0119566f38df51be637ec6e08dd51bda107429686bb05ce07ac32a44ab851e3d247868f511e8e036c29686bb0955211e0618817072a4e8c9d087bb285e40649a593011fa51c6638c8df68f0b420453b469d809e406c3e28dcb0d3a099a0b2d08b02c91c6625d8f5a85d70354858424585c60bac703406981ba0a2c18e913900d1030e12283950186400c6bc40c3848a1b540618ab70c261b54801885100e602fc0608d710f0a211a36ac39515a5091648a8af11296268c1ca89150186091456b822714ee0d3c02781230e320974588902f0daa455cb1d8b20962332cc588870519691b5634c902f15b21b543678b210852407cad34b21b04e01cc675854f1a991c664a580c30e310916061894b164201cc6b8824519692c86061894b06765e1c3f1871904ba1a644ed4a77adfa063a4d1c9150736030c1308718922b0e542ea80c3164210f40298b2b165a09745988a771966325c6478b1117222e4c31c8d2713320c3c1e38457122a320c45389a296632c841ca8b2b1296184c6bc80c705e60cc40609273285d2cb6b08847496572c84130846f12964694309494b8186252a590c0c3196e2bfe1ca8a8695fb0e54baa833b2f12059c1c14afba23642342094af9a236423484c43d99c0a37dc6ef83d91c45251e1ca8d79128e184c3324ad78cca2b5c2084af78fc6276a061c07301852bc631e910a81870fdc0614ae7a92632e2570c2cb2b252b7e05f80bd01de0fd44a34ad9a472407c71c4ad7832248c48e04ad59b2e10ac12e847495a7204c568d3b327052b3e1a987d303112b0e25d8e70802300dc01a8010957f381471b87151c65))) (q (ReplayFast.packedGroup 6 0x2945629380814b205c47b827304fd01a603095cb00be01a482c8ef280d30d3c723911b0f7a1f0403480a502ca017a034c39527421a32030c061072a35e4030805f00d2101c40c85fb1e4101a6063806180be4164030806904b2017cbc389df067657f4448406980be01844ef806100be5e1c4279197111d0186034823f05160c7c034839503760b7496980612d8a0d4c084851b009620bc5284061872a27d4b2f804f25a601842148a6122a9018602783950a36018413082f70a4501860618495017605e403042dd80d20a2c1ca805f092e0b74b628353068204244f98ef3092a16dc2d781892e964d7a16ec05f051606ec18f8395009e0d3c4c79155069e013c24b88a1232e099cb2f824d0186620424a41bb851601a41ca805f03760d4c88d90eb0f820d04084851b08624b4c4f98ef302cb592c0b28494837701a418f828b03764b4c875804f0a3610a48aa849d04c256520ddc31f00d2017c3f090eb009e0d3c16e826123f206ea16ec34f009e1f8416e88c9030d0a2e034823f05150b761a7880102461a72145c28b00a60994346428b872a0a2c03483530682165c1ca850c851701a414581230b2d0a2e18f828b00d20b7423a8a8913690b764fa839505ba597ca1780c285bb3f64875875b0246477c56a858c8517017c3f083951aba0d4c027828b049a56e2145c34f1502048c6d140bb8a32146c403875b0e9a1d7487d406980d2017c4ef805f00d20cecbc397552bfa223c0918247006101a602f905900d101be237868c80d301a41ca80bb00de0d4c1458109150e5972145d42f2cb901be03780bb00d20c7c1ca805f009e0d3c14592d302460b74aca80a51b1262047fd8a4f255e1aa216ec39500be09649f59239092635fc2da85c718190a2e027812305160984aca8ffb05ba2b54957942f0d510b76145921b0d750a2e2378554817701bc1ca805f0fc202ec1a9911b0f821b646ae82f50a8605940c798e3032505962a182f5072a017c2db818901e2089c06740bb80be02ec34c804f069e097447a40bb863e3bcc2378afe814b56540b2406f80d20e5403789f52cbe04fc4d1406f80be0e540378353063e029413291d4814b11bc204406f80d20c7c0378395026627d4b2f80a5069e048c02f8d89162e293cc40942e814b04fc061406f863e01a41ca805f024604cc1a787e11b4a368c47a8801048e597c36e80c30b5a293a034c05f20b2205c1ca805f00d20c9c03787e5103e101c3f2977513be213c57e406f902e0e5402f831f014a01bc20a80bb09260a2c1a98341021227cc204428b82f204cc09196ff203e097424a8ef28177029440b839500de105402f866901760d4c3e187bd220102ee0b081790ba101be052805f00de14ec2a186d524c101be02f80a50cd20e54034832b064e029406592f32d8a0c7c05d908d080e0dcc1818547115a1ddc1458167205e029c0378959190d0a2ea17894b095601bc6438a7b17ce2e54657808304de370205dc39500d2017c05280cb25e65b14191804f067a423418f88170a7e048c56a80bb051651cc30d93910cb90a2e193851d206d02ee3f08da50dc10296034832706560c8c1ca80cf246202948df96c50d8d02961ca91bf014a01a4191832b064e033c02f8b7f041e081c05d982a82cb3f6424e40bb8ae210c405d90272f51029603483230656033c18f839500be46fc107820730560e5402f8817064e0c8c19580cf0ae2029402787b916fe083c103812315aa0594a0d8fda82cb4b5c54481648213014c71d40bbaa563bf496940a5a4620d7c4f285d280d3205c1ca805f083201a4baa9787067605640bc8ad080d3205c1ca8419063e104c10088f907ea0c043d1875108de0e5447c88170832104c11c805f158a08041fa83010f461d4477982f9073e029417e82d90e3e0c7c3c5859907ee0a2c034816d01762b1c2d782dd01be0e44561852b02124d8c78141099d323b445118eb48177202c084919f017504263a4952b158d01a633b8ab7031e170c084835d002201a21aec35d1b9a38d47148de51446374a084c1090e310a2e40b87a30ea23bcc11c839f014a1d24405878b07ee05e40b086772a56467c77986772a562adc92c8a3101be53d41458aba94630d74b5e8abf16cd0d76518835c91f3205c20c841300be2894b62817902c223e42a187a091f319a42e842dd802223e416e806895a31f941c182471c1e2a0491c98ff28f50a2e55b8109051612dc70a4acf89fa45e255dc10905ba0c7445984c3096e376c715852b27b52ade55b84c3096e383255bcf8f1c212ac638386f51ad52a8e1e380832d5129de0298b2c949f40bc8ec849589821252518c4b71c02383415f8dc893472c5458786eb1625264635088f4931f097434c88f4928f1d243d348f59fda3c2401848a5a5a64fa495745559512285c3c2413f827e153c2aa8b22827f2d2c2a88b1c8187285c58a405f827e0e545698395027e030c452900300bd22960619029025e0e5409f80c32eaa0d4c8018341045e1044845818c827f030c4528813027d229645280c32052206409f48a58186211e1ca822f1f55125625c84948f0b32e46438553193d1cc6014846e827f08bc097813e81870c7c06146d59016205c3ce46d18ee249747648efc8d9b40649a592ae872f0e5c6f746bb95121aa60398ae68a4743ac87d450da85e3bca204ca871de5) (q (ReplayFast.packedGroup 6 0x184402f43ef86760fba09dc13b08c65f42553cd530c62347a522ccf1088a347a4d1c9a3148a2ea2139c2731a9e2a9c65c4b49a55a254c1b0977b1f2a08247204b479aa618cc67845df999e177a4bec15912aa25f413e9162968b5b445a74b41977a18c45d84b3d98424c7a35dc7490d7529a62ba936485330a6492e47898192032c3c4499794d2360a276cb07167a02744cb864f00e60bc427484ed168a0c845a04b4585e213b4274809d0c9e4ebc1518b4184b214148bd4b3f8cba1b4635086d0967b01cc3a68b070d5a2ceca4088fd04cd2cee327809929dd2cce327809929d5265e583807316662cec118868b28b6265a59dcb330c1a58da049c74d20261ca490f80931c81265e3a684ef0cc2198c8098093019e50b43df8997034e5dea346c68d0e512cce3d580730e9a2c1c3f48ed694232c843df8a108f572c1c03987ab1663205c96b864f08311eae02f8b070fd21ab43d597c09377190c33389ba86470b8c1914b2d825e0e541178419249620248bf4b2b825e0e54117945b25ea492a090c1a50242077a591d0af08290b8e24582e2934b1ffc4d24b2189de57b2508c64f09de254cbee81a90e662842153c2a7198d2c1e3568f13153a01cc1eb8b0c8a3f13bc320874d0ae24f3489592ad0412147c04a80cf115a4dda22fc2a90b090d961b29044854f0abc67940198d421d34320828908be13bc417801906c20a9c0188b07195a308222fc09b08be4d9a144c4ef06d60da43df8288953b1ab454e4a55877613d452a4b1d902e3e4a54ec6f70dfa1bfc54e4b118ee25392587c39530212a7654e80729033017c40c823d0c1a3c82397c4dd05261cba584c08327552bc63508d8c953b2dac7e28b170ba6306454e42c991560b220abc15715e128f631f8a3c960f007c9374afd8e962bf257fc33d27b908ae40c822a82131a9c08448c780ae231a0c5c945031527ee1e292a88f57530c3d549ed869e391a29cc2ed0a71232e07188ca8cfb107c33e4289851227ec4f64afd819a50c2477c1e911dd2be6b6e866c95ef0b84b1f4af18cd652ba573c07527e9251e3d0894727cd2b7e653913495af03647414abf92222afa45cc0cd1171067e93b92c725b610ac0cf4ad588ca114c66343df87be51ca569c7fb15e92b4610b8c4e9597054c3f34ac98326063c0ff815e958713bc4a998a314012afe950894e957b18ec7804abb901a0794118881a956f0aac77d4ab1902a60f2552cccb01062eba54ecb3716b2292c5938b81168501563a4877100a92a5e0fc91bc95131fec616434d869a42ea4bbc97715952a061c18167277929b66c489da8873202421c4a6782ea13622c0c6390b0129968a3986694c338bc3484a57a5a64fa43964a4f878a4d624bbce8718f23a1c4bb4a3182462f8a355d01b0d55288e61e8c310bae30da4efc643034e049a4e2c13d1d76118c2288ea0936b351c3778d4e934718cc3188b988b0f2cd468686fb1a3515a602580a2883304bc117839508324fdc19bc04b066d0d3651c8c850ad20d342c348bb877a22ea4c7d5372e9d25de1878b8492b30c34a9a47a38eaa0c843d1494b975e2edc2eb8bba91f323e45fb48ff8f7e1ca247cc8f917fd16a612e85a8909f213c5648747164523e62eb8c06890b12145a68b410bae2cd22d4cd890b5123d6230976491232a9454a85d7153921d690d8072909f1d0439f8abc908f317c1e28a948d8f1b1c53683c1184d207ea67873729bd2006b2d8cbc8f0b008404f475d86021aa213ac27513891c663e4901c8dab0c8c01846c7878a0ef453246bb915a1caa191c82b06450e464cb839100611aa6a8a96af0c4d1a7601884f51b5d1a362a2902a8cef488454b4341930e0d047ea4669987618c461745d38ee21a84ad4434185260654729416582ca2e140b283408b8f06a443a89768b6b4a1c2c245558c76020ca5a451da47e499a030c06117a61cf45e1427f887e09fa286d34b0f39125eb4191c0892b1a849ae93470e5d124e4158626890f113c3a6958e887f0efc1e18c26887706a432184098aee13d431543c7819a546a13fcb7b077a2e1209fc13f04fe35821cfc6a7072323fc0844373987e31ac1e58c0886bf09c4a1742b78e4a0ada1aecd1d29e234621a0c3c514ad0cae26084b9095e3f0a191c4f508750b8e2188487205509fe39e874319dd09d613a827f1a190b765338c2d01062df2145c74d243e2454394427f887e110c67142758882110c66542739f9e1e12122c8090fe506ee313862d10165554c874165878e0f0c536413f8e7e1cf46714033856200ca084c4ed243d031e29e872c8187122426b406987c2528a030c7410e8a358202fc06100be2064122405f872a018402f806900df09c4447406980d20b8c030406980c2017c0348ad3008a4ecc428825d15be349c19e802d1e12165cb2e86f1156204fa034c06115a61b2a030c06929860182034c06904c2017c82c806900c20e5402f822f063e04bc423818925ea16dc03740bb84b2097c09a406980c25734030822f00c20e5403489e3004602ec2088419100e202409793f71c8a0fd405f96e1014502ee030839500d2278c011802d0b2e04bc19b93f680d30184ae5806900c20e5402f833d045e04bc42381890822106413a81570b66012c1fa8a51017e5a04052c4eb014501a603095cb00d23f640308395102e0cf41a78a510096) (ReplayFast.packedGroup 6 0x14843c5867705e20aec04c95dd06aa009403983ed034e0c441e591ed052a2d6c197839187323dea0d3c0250745026666682f1057619dc5088098822757ac81a4099999a1d3417882bb0cee18bc31884ef034e044c04c83908c633334277880324ba18c43748b449007141486c8521199a0094178880307460c441a0c3cb10620d02553c80f273514865cd85208c6335243188d128a0b30fc3188c32804b0094666441989de2bf2012cb45004a2cac33b40258c5e009486c8705154e141433b88130831141633b862f25ce1d5c59544b59a2a18c46a5446b89d614121c8c391049223f2178c46b05e22d020d2c1a905520692178c4b504c20bc468686311a7d0bc625a867719b202743ad82612c822d543808ef328560bc45998259194d2e7661886311879194e415966f006112d65ce865304c212d2329cb9d0dfe194a5cec26109da044a235c46b16812e6ea618676834f069c2bc977a94232844aee446b88d609840898b9b173a18c45a74b9d966e2e6e37d8b9b0c6234725cdc6fb1aa1268e27782f08a432fe43188c0888d7203c235862f304911ae33b920d1345026604c846b0a412e6632297d496f31d0499c95d51fd52dce1e48cf2834b3acca5e40c5867a069406296d896df1f2c4024acb9b565f9a16bc2a105ad1a760d8869c94bf06c42cb4a5b88be4a341808ef8947b077477e46f99f6a1be477549eb9f423e742cd8f9e8b0b0cf42c24891867a2de2446c83725d5208e2cd84a924f623a449285ee8a6f06fc07c807b00ba14dc17088228f7f01f490a479ba02a336a3acc78f0ab91b7e442886f2f61186611980ce8b974bdc1c4981125ee0abc3a5953f00be5d540828a0916dd10e63008b8885ff059cb5e42dd8732398213bc6990fb65614a5b80cd05fe126ca8041bb89620042032c7512a1606ec3d0853f278e13dc3b886df0ea206ec3d093c72836014ca85853f09ee1dc4968880f00ca09dc16e856b28fe09746cd89f3024a1f9c2e296ee85bb09dc03287512a1606ec3d093c70a7e13dc3ba87712836014c23892d1101e20244f88d9b13e6189c3f3888d0b621704067807509b109de3a8950b1ff101963a8950b1ff206ec9688809101e019401487a10ea2542c29f84f70ee24f1ca0d862317261f9c9d893f300a633cc31085f70b9501960dd87a10ea2542c29f84f70ee24b4440793c72836188c5c987e70b3218840ca93f300a633cc388880900ca1e2c25289f301ea199cbe981ad021622b406882612a8e01d42ff80f304220b7456a827685bb5a845b98a5d1b86020c5f782dd1176315a13bc4390eb209dc7128f591d22454c7b8427784ee18623acced91c163b7c75c46199b8e39640fc8eb884ef186474d8dd9007609da30cc05903f2051c75c90cf1bfe14ac06b44399d1e3e247788f6f1f7e01e416d81f930e90cb607b89ea8023004403541bb8376186c31087512a160cb4a9989f2865b1d44a8593490376186c52f973709ee203440b82612d9106ee0dd832c867f0cfc44841bb8ea2542c3df869b2b6610e40dd436d9c260a3c7a2432d865a1e6c3a8950b0a7e13dc7c994272762297c30c941b00a627cc0158d9b14b60db4395ca312ddd0db6081835306da0e64565432d8ea2542ca0d8053141a4d243ce872b2e6e202440b80cd018214f451e8627276215e43ac832c8e5713dc34d921b0e56014c5069348972b1d44558479fa6921e7a5c9c7c5203604446cb4b3b81b601c256acad505220a3c79e4ad59c160a346f849978ea2203c854450381c6086c2b0855b043e0f1439f850306163fda398c05d00fe14bc47342ef8206451c6e542b798c64ed209dc3c32ab904a62b5813b132e00c4264812883bb092417781dd0ea62ceca4090330d36434a0eec2b703ba5204027804b12710ade12482b1269253720eec2ef0e62486c12481dd15aa4d2415b87a083bb1cc417787510492486c504845325fa2e4c3b98b9510121e9c19b89bf0a0a07725cad21b024e28225c9c79d1012049a0d0c1a113a72c2ca404731abba456a177c2ef17261d4c12490d3167640d4a4042ef8492434c398877505de1e82398c24921a61cc44048b93005252048bf881720a61e843b98ca88e632e4c49b95dd13a61cc490d8b9524ba19725cac7490e4a1e7249bc24905624d2449b4b939726017c4078249280a41cc1588937a2b61dd449b4b93817e41cc9a34093812628425c8d2b10f820daa590c45d0051024e32184ef16425f7439987bf01252bf68f88afd268d0b263508b3c83171f2418882c903152e362e085bb20352e2e8f58b8697131f743fa418183025ba206bc0d7278915f6281857d08992e1e29384fb1fa12e162538eb08a6b218447185a30a6a61549094b83819202f419a42d385a60cba5c0c0cd22b12df626284af1c412dee4088fe696f30ed4179858496ef03c419a4b75817a495a4a3c815128d2dc602b805d1c2d1b5694f911905ad0b8e17186d496df099409190b696cb321c5b1ca7b172a0c347934a69a6f64e241da426384b6098c0184347868e29a2561c7570d362b0a391c74b2c9d0ade7f78723056e5a2a18bca11062d254e34d8952962b455cb1d86b68dbf091c36f4443ab6a2d8c5b28b35162a1cdc34a84430e311a9e3538f0696c72c0c1e28a4896bf1d24456879c96bb2db43748d6e96b7345c3188d4c96ab2d343188b3496a7)))) (q (q (ReplayFast.packedGroup 6 0x3d124e5c5990b66270e4b48ece89bf03ac26f49bb87920fe421b841113950a7e073843d01d612e426a965f162d037604584b9277e16bc7a380dd1cda039c0758def2cbe3cec934879710760a7c4a48f4b2f161ae4386870f00e613b454e8b6b012228f206ec0c101164efc7a385af0972034428380dd1e7603bc6f78b9f0eb23d444dd978b1e9663ccbb647598a5a1d624ddcf470a0e022c25c80d1247e18747a585270ab61b3e3378f9481bb022c9df8f470a0e03042d784b906061e5c06e84cd1bde597c44e829f0a5a3d2c7a8978b0c3a48fa06ed3011c7232ec36787a08117030405e80bf1e9e14ac04586751e1a03b44a880f11bde39b479d80dd113b12e40688b450f2e4ca206ec08b01ae3d2405e80bf01823d3c33a8f0d12a239b43388f4d09f213f42838f4b1e8e54ac93993df1dfd035e05e80bf01823d3c33a8f0d12a239b40768def006a03c479d84b901ba3d2c44e84f90aa6141c06b8f471ea210ac17084f713760a44bb949bb8a0e3d1c79d82bf01063ce402982491376597c3d08a46913b03747a580bd017e030433a8f0d12a239b40768def01e23cec295889d05760afc79c916d250e3d4438882e10f263ff48e3890a913b02f405f80c10cea3c344a88e6d01da37bc0788f3b0972256c57e884281bb19d478680f11e7602f405f80c112a239b40768def0a56109427e80dd13860bc6a2e883e81bb13f425c80d1017e0aec15f8f39250e1c4427088f311b220dc48192b3061e1572045cf4f0a5612e406e8f4913ba39b40458f0d01da03c46f78f3b006a069c7a584fd10062b5c18293f0834f03b46f780f11e76069c29584b901a2035c2ad890510820bc44ad40d781e23cec0768def0a5612e406084f90a0e2e847a38f39085613dc38880d7111b223444e40d7857e0b6c02e829b0486365c57e80d703ea07e4781810b1d9d2bf641b8b4490e70584767408b80f2017429584b901a207bc04588cb11ce2e746f780ef09bf1e5c79d408b834e14ac57e8def01de3cec16f82db1e8a3ce442a890511e221040458f4b084a13f426f408b81a202fc3928ba104924a1c43982bb07622d040454ba189f2141c9f9842b1e8d2bf60f78afc834f069c7a84b9f973a241a0d3c1a71e7603c478681ef01de2bf46f74b9d897222325cdc83325d5069e03c805d09720b843c98a151196241c786883701da069a4eec0dd1e9201747a784b901d603a479d8f0d13ba3d2c03f8b9b1ea20b843c988ca97373d2c0758f3b01ce37bc7a7852b097203445ce8f47173613e42ad890511e25bca5cec52b007213ecb2993f097373d2c03f80e91e1a07bc0758f3b01ce37bc02e84b9173a3ce416d8fdd1736232a5cec04d01d63cec07384b9059e09249d3948103ba597c3cb8b1308a604d25cdc6b90f16628a4eec0eb1e7614ac25c89dd312d2d6e004948293bb03a478680e71bde12e4068890721ba27640758f3b01ce37bc06082e105b63d4479c872513ba13dc017841b10e6257435c8a0e93bb03ac79d82db1e720b845cd8f5081bb3d3c4ee80dd1e9610c45ad8e6d01d63cec17082db1ea23ce49f98b9b812a45b25adcf4f0a5612e45ad8843109220dc48688551e7603bc0d34b5b9e9e277406e8f4b08622d6c6f780ef01da3cec78682e105b63d4479c93f309f242d43208ea72fa609245f14b5b81662bf62958afd16ab20cc32dc9290cb52d060dc8f0295fb12e497540dd8a5612e457e8907120a20dc478884101ba3cec07580ef034e39b206ec4b905c20b6c7a88f39168239b427e824928ea3d1c0298b451bde03b45aa80dd1e192d560608429099600c424e90270d9259925a2c29125652d0625c80e7104a37ba57ec4b901a2156c27e8e6d01d6625c79d49dd9e9e14ac0068e6d01ce03ac0748f3b10aa37bc78684b901a2276602b8907120620dc136800300d5215625c9896801b3d3c29584b901a2030403c800d1d9e01640fc893b10aa240c499855b0a0e3d1c32c85990b3a01b69398f4c801b3d3c29584b901a2030405f800d1e1a03b4c718def1e7600d44ec914100d927666f782911e75200e6f7803500ae3cec03c852b0972034405f84fd15ae156c15d82bf12063ce489982bd268e3c0c1d88f44801b01e47a7852b097202fc401859913b223641368057000200346f780ef1e7627747a584fd15ae138415d82bf0e224a1c79c49dd80ae37bc03a901893b312e406888331206156c28384fd1e8e3d2c80c84cb2f3e37ba401cf4f03de01e429580d11ba2084425c80571bde01d44ec89dd0b6e1a2a25cc4b909823d322d6c5051e9512e625280c11006131425c8def1e8e03bc07380ed008e10a493993bf1e7639b4786849d0b3216dc2d68f4f0cea07bc767805916820b7c17082db1e8a3d4479c86c9247e0eb46c68afc968314ac03c80d11ba12bf616f908f1e8920c60e090b32e190fd605e80bf143e28ac1fa4803895e3d2233bc84d03d619a60b88ece8c6342d4290c17d1d4d14160dc84b58c423c0a1d1d11d05e30aec15f916d1e71069e9758dee81bb42d475340999206220c06e867b043e0c54a424025834e0e8c17884b5052a009429091ed061a02642828fd6813302640398b548a0b33343a997630ced12d6012809900e6333433b84b52bd62d6a1d1c0250cee0bc415d80992bba01cc66686692bd62e72012c67705e20aec04c95dd0a0a) (q (ReplayFast.packedGroup 6 0x2f405f8def02963c344a889e51cda3cecb2f80350f2e3ae4bb980ff05760afc781822d9cf23ce20a5c013106621848c384b4802737bc25c92eb167639b4075965e800b000c2948f490b863b3c9df8f4d0a5a3d442cc84b901a208e46f7814b000a3c3443590cf0cf6249c44385ef2366007442540038b32022c00182331e9a16bc2d98f491d9e004c6f7829127f63c3481091871e0608b466240139e92022c3de84b901a2030405e80bf01de03b479d8f0d03d6004c17082db1ea23ce412a83ad05624a7c4578e9e8467000c11982398baa022c3de87c3008e08e42e7842907e908e60768f0d01ce39b40238599011612e41b885c31e92058c75381c10076280c7a5842b143e423a119c0030b32022c6f7814b1e1a08cc76783710b863d249fd8889047207a478183af211d08e633d80d13192087a119c14b1e1a19ec1e48599097203446cf8da103d6001443590cf204224344938887107252142ad85eb043e478459d873f0c6e432a002c14b1e1a07ac2cc808b0972034499e8963230e0d540028f03263a0fdc06e414b8b32022c25c80c1017a02fc4a88e6d25d620cc430814b1d9e461c7818cc5075e08cca8a414b81160dc411c963c8007166404587c10f7a1f0c25c80c1017e3d140018e6d02963c3407689e51bde3cec16f82eb03e607dc7818ecf0b863d24975883311c65d0c5c98f4a85d737bc02b80790972034449d8b9a853b0d3c753414b9e8a166425c80d1042207b40a58def01de3cec20882df053a3d342d785b31e92004c767429d829637bc0778f3b07f20b7c0f680031cda12e433d807905d6273c57389c8829707b40018e6d00f2166404584b901a2015c01a82911e9a19ec06e9483106620e4430893b11120b941e791932996052c78181b51d9e0ecc92f40038972034407380eb01d237bc79d8f0d07f207b41488f4d21ca03740018098852316bc4e58f4881bb19ec8b294828117022c14e8e6d0b563d1c14880dd0a5a14a42938f511e923d2c2dd85c10a1e4f2206ec29d1cda03747a685371bde03a4786867b01d63cec177879730bd0bbe14885990b563d1c14e8e6d01d23c3429b8def0116001401b8ea70b5a3d244b48ecf0b8a16f417745ad8522166414e8e6d01d23c3407585371bde022c25c80d10b863b3cb2f81eb1d710a4614e8e6d0a6e37bc0748f0d01d63cec25c85ad05222cea04cc05703da10dc04c45ad8b5a3d24294829d1cda03747a680e91e1a19ec0758f3b097245022d6c5ab1e8e14dc6f7829d1cda03a478680eb1e76022c25c8429245a1ae4b2f8797104a20ec459894913021c343878f45003a1eacb1e45ab81ba3d3429b8def053a39b40748f0d0cf603ac79d808b087a0a7cbfc8839107a22244868b871e96215405a8ab907ee0fe47a2963d291a136c80c429d853a030404580bf0b563c344f28f3b0a6e37bc06e8f4d09724bac88e883d05760afc4868f39224e4a1c7a88725113a0c962938f4a853b030404580bf0b563c344f28f3b0a6e37bc25c84f909fa141c7a58f472efe1c4414e8f510a5a0b843c992eb064a20ca14ec4f9011613f47a585071e8e1884781977f0e22187430a80c1017e16ac78689e51e7614dc6f784b917421c6c79c82db057e16b4446829c8b5b0e741d08f4508161d722d5c5371bde00d406e8f4d011612e433d9483106a20e441e8841111224348c98f030b5613f410c45ab89720344043855b0a4e16b229bc0dd1e9a022c25c80d101ce03b47368f0d0cf614dc7a385070b5614142d8cf4b0a4e494a2d5c0e71cda14dc7a3850701ba3d340768f0d0cf612e406891e3108a2124444890d0ab602d48f045378a6e3d240778f3b011612e4060842909965acc24d85bb247e1e5c3d08cba8a6f039c736807901da3c340778f3b01ba3d3404580d10a6e13f47a586211e0606e40f485ab24da066475380ff09bd16ae294805d0cf621dc433886d121a02e444193370616087229bc52901da3c340738e6d01ba3d3404584b90806241c48290dd11e2210485a8ea70606002423f85218b3e137e0b18ece8607039c73680ed13ba3c3206ec08b01ba3d2426f8e6d060614dc7a385070972148478186211e9645e42cc85b08a43141c0768f0d11de03e42904537860603b478680ef1e76137c736807901ba3d24294805d0116034402384cf0b5613e427e8f4b085618842388f030b1607a4753926d0a6e219c7a880b9174239922d5c30309be39b406e8f49011612e42d585b181da3c3429484b901a23e54337855b120a210431845ab899e011c2d885ab228e1f1435991f908e63fc432585f51de50c0e26f8e6d01ba3d24294808b018202fc6f7819b1e1a279479d889d0182022c05f80dd1e92137c0cd8f0d13ca3cec6f78e6d09722bf427c808b09be39b427e8f4b0a0e3d1c3108f032efe187406080bf01ba3d240cd8f0d13ca3cec294805d1f1616c42d987c51d9e1c840f893e31ea1066e7368def006a14a425c80d104222e74079884310e2221c479890706064bac419819b0ab6464c284c4fd079b3c0c10cc6211e95066e03c852900ba03446cf867913ba13f42848f4b0c423c0c0dc81e90432066c49d83cd2fcd27760688087264616b226fc4b901ce03ac6f78f3b104a022c06e8f4901ce37bc0748f0d139603ac79d852909720344060883b107a22cc48684df0ac219bcb2f89812486) (ReplayFast.packedGroup 6 0x69e9fd80e7204224947a585eb0cf619c47868f4f0c42052e7818161230e3b3a086c51b2346431a077cf49083e03b680c8f4a81d712ec0be8dee81d35fe427d841f282220d2073c4b323064baa06bd3631d9d02e60ba8f0c816737bc03d80b3081648d47a28f3b05be597cc7440b3800244f2057c2f50a7e466a045c2bb15ad021606c985b010d01b6283884311e6241c4ad918b05760afc7a88f39049245b417d82b31e961c44c70401382da3b3a006c52d0a563d4466f8f4e800f141c74b400589fa156a001c05703de19d4295807d05b64cbc9e288cb111220dc10f831516750006045800100063c0c0028e6d037e0a72002c08b00063c0c00080e91e1a06dc14e4003811600040da8b74800300047a7852b097203440018e6d000e3c3407680f11bde3cec00686711e9a004c0b68ecf00da5ec40028f0280db00d402b807910e2219c41b884501724acc1828084800b03c479d80ed1bde12e4002896a8027000406b8f491e9e19c47a6808b03ea07e40fd8f031d9e3d141b89306801b001c78680f101da000c73680011e9e004c059800d10063d240d38f4a8027034425c80011e9e14ac0018e6d000e3c340768def01e23cec05780131e8e022c32c859900da3b3c3e98f4505be0baa057c035125a24ac4978837108224249598085061e1582036c0011e9e03042cc85a30b3a01b47a440138a0e57e48f1400780023d3c0f7867501a2086c0008f4f03de19d4295865b1105000e0008f4f0a56022c25c80d101ce03ac0748def1e763c3402b86750006001c7a2841107f20b7c1ff888313760af434789d0800f07bc3e985990cb224cc445821a800700047a780e91e1a19d407380d11d9e38f444388370025000604584b9000608b4786819b00023d1c0038def2ff200e4419883510da21040778f03015e478cb90810d1cd902be0578e6d045a3c340778f03036e3a9c024808b00023d1c003829f1bde5fe441988d928ea3d2c2188a5081df00047a380071bde5fe441988d9046502be0008f47045a001c6f797f91066236478685050295001e057822d1e1a022c05e80e71cda001c0008f4701ce39b4057808b000608b4786819b23c620fc43680ef0fa6331476797b11e0503be07780af045a12e403a81ca815f00047a3808b000608b4786819b097203440da80af1e0608e407780e71e7639b494b803d0a0e478c842884510922224486918b1ea21e6c7a2841107f20b7c4e6821d189e435c33d85291e9a13347a44239815e3c0c0da80011e8e022c001822d1e1a066c25c8def2ff200e491388332e4239b4436810d81d63cec1fc8f450fa6066407f8ece815f06d40008f470116000c1168f0d03361f043de87c301a202fc0578def00ae5fe491388371cda03ac0488f3b1cf2188479c8f4b0a4e4f12057c1b500023d1c0458003045a3c340cd84b901a203bc0738f3b1cda141c8f1884510922224486918b1ea21e6c8c48f44800308b40578def01ce336c1168f0d015e37bc0738e6d00023d3408684cf277e022c3e087bd09721b7451b90b914ea1bcc65d82b514f616249f341cb9e763c347a2841122c1043604580bd036a001e0dc92571e0500060578def01ce39b40778f3b0116000c1168f0d033612e406880bd0cf604340da81b90a0a3c0c7a58005228a149c56b839d0766000400394531e7104360578def01ce39b40458003045a3c340cd91e1111624340e5810d085210ac7a48f4b09fa100a0e5c22d1e1a022c001819b23c22214420867b015e37bc0738e6d01de3cec06891fb010e092c27e842b1e95066e0f681eb1e8a1f4c767410d81ce39b404587bd0f8600ec7538107247902be1168067021a02bc0c8411192e23c0a057c22d1e1a043476781eb00ce015c04580d1277e3d24294819b01d63cec1588837278a3ce412a81cb00fe01ec7a58f03022202ba0e5c08b00ce08b478693bf1e92066c0758f3b00ae043476781eb0a5203441588837278a3ce412a80030f8602f411c8f4503fa3d4412b83ad0be604449e881ca8563022c25c80d100d600dc14e423980ce08b478693bf1e92066c0758f3b0a52043476781eb00ae000c1fc843711061b3c55c410d8116000c05e810d0676057a116c22d1e8e030405f89e51e7602f44a88e6d01da37bc04587bd0f8612e411c84fd1e9610ac3108f03049625ac0df8ea7020e372a125c08b017e0aec15f8f390496014c50f82b0847312e404580bf223a0aec15f8f3904960cf4158422d818202fc05e89511cda03b46f7808b0f7a1f0c25c80d10a0e08b47819227223a06fc15d8ea7020e013c6e591d308361ab4224422d817a02fc06089511cda141c4f28f3b01da37bc25c911d000b022c3e087bd0f8602fc15d82bf0459000e2cc80031e8e00146f797f91066238c43088d926363d242e18ecf230e3c0c119c621029751d47a5400580063d1c2cc808b0972034405e80ef01ce03b40028f3b1cda3c347a480790a0e16bc2e18f4d1d9e19ec02c81eb1062178c7538f510296210c42290cf1112461c71e8f03036a495a0a5c08b0f7a478c92381b503720aec15f8f031e721c5ca3e400580063d1c0738e6d007a141c2cc931b11ca23c442083028007166400180b7016a14a42938f491e96170c767800506fa052c7a28429011612e407780ed008e132c2088a1f17b5052e04587c10f7a1f0c25c80d10182))) (q (ReplayFast.packedGroup 6 0x5fe46aa883d036a24340808fd083b714ac338859d04a6038c49789331212222c2ad81db1c7909560368f4f0a56006c7a6867102c23b3c2ce81f90cb205d44968def106e5fe20a5c1751bdd01b60368f0d02ea052a0bcd26b230d052e00d806d1e1a05847678def2ff220cc43088d904663c0c8c38599048101b621e801b01ce01b4767820d02c6134c2a085c30cd901b600d8f4d0cf6038c07384a5029604040368f030c4216c2036c14b0202039c00d8f4d0cf6038c252813700da16648c380ef10d63d2448689270922158c2f7878b14d501b60bc801b1e9a19ec8c98e6d01c646cc0a5810101ce01b46f784a504f2241c2ad852d1ea2405412a4279829605e400d8f4d0cf6464c73680e323664374ba28f490a82490c12acf4507f208568758f3a82f3052c08080e700da37bc00d8f4d0cf6038c252888511162104486855b0ac614b4293878b1ea23d2c3cb8f3b0ede0f4415d924721d639b20a5c1eb00363d340da91e1110a21048f18e6d03a61b7c781406d8282006c108804980ce064200dc0e7094a00042ea85ff02f205f40b38f0d1bde3b3c02b814b1e9213247a397f9106620ec41b88d9116609547a782331e0601ec00d8f3b2cbe1e5c03689811cda3d140248215126a3d4212ad7f9107a243441c888901c619d42958e3d1fa2076e0da810080375fe441a883310c200e47a481eb00ae038c0008d9f1b4201ec07f918721821f640ed826d12763d3c29685271ea23d2c49a924108623d141ab82550036090c5f142558842108c48e41dbaff220cc43090c1107a243441c8889007207ac0008d9f1b420b6405b81db1e8a140c33a8f4f0a823cc20edc001079e0b94bd581b5037239b41669090829705e478681671d9e07ac0be8def00ae038c07384a50a5225a42d18f4f029601440ed8f0300f608b443888e703fa3cec12a8e6d03725ec20fec00103fa0b7c7a889351e89095609790ea847344f413c422d88f637bc00090dd106e4bac03580711cda0024b2f895d227a0ad417a827883b737bc02b80e7094a18841048f4b03b620dc97580711cda597c0e990ea83b714a400089070e620b6406785451ea21d643df82e109f213f479c8f3b26ae39b20a5c17d08f6135407340efa79e4c6a075c0e30cea14d44418e3c81cf08b40a580eb01ce08e407740e781ce3d1c080c00109f2266c2838e6c81df08b4075805f02ce3b3c0808601193603bc63f8ad114e103be0738f470b32076c20e80ee83b704dc1168599026605f46f780e71e8e00e406d806b106a237441988d901d617540128117088e15942c1890f1236076c7a490191e9609547818aff18b23d242cc85d51e9e1694981861f0f9a48fc7c2425591b221848608c590fb216920edc22d02fa37bc0738f470072036c035883311b214d47a793231e9618842758f03146201ec07f8243118d03ae116817d1bde04040738f47036a03ac9138e6c81d703ac0da82110002074c0ed8f0304aa01ec0f48cbb02fa038c0008def00ae00e4bfc9721106620e41fb88890436153449d827385b20c2c19a8f3a84ab23ac23c4101845a039c7a381370c2605e40be8f0d1bde04043c582390072036c035883d121a0a444c18f4e8203039c7a3822d026e05f46f7803902f23c3406d81671d9e184c2cc85d5004a045c11c806b106620d443088dd267a258c00b81010d961ab4224844b09f2160c48b896d1fc209ca11cc22d01ce03ac7a3422d826e08b464c8f4c845b039c7a38001047208b444982419bde5fe441988d928ea3d2c29e96632d0619b2116c2390fd23d340738f47000216649be8813096e08b46f797f9106620e44718861124a4c6c2f78f490cf6170c7868ecf0406461c12081cf1e0508e63f480011e9e08e43ee8255112637ba12acf4d1e9e16640738f47007212f412a8f0d02c24a9a12ac673266a520a11cc7e91e9a039c7a3825504723c3212ac17502c237bc76784bd0b3a326a11cc0e71e8e19cc4118f4920323d2c11c91851bdd08e60738f4702c63b3c2ce84b71935039e11c80e71e9a09547a484ad1936167c76781611e1a19ec6504239853a13e409b80e702f23c340b38ecf02fa37bc06d861304aa3d241cb852912d2168c7a7823907b210b4217842b1e9649d45a493230412236433689030a8a15747a89521292d08e611c8612853b05f46f7813701ce05e478681671d9e184c12a8f4908de0e5c4b485a31e9e08e611c8cbb0f2e1e3c79d8f5105ea151492d92f084731d44aa18589101e15149cd912c81cf09547a4859901ce05f46f7817902ce270c786414b82f23c32073c59904aa3d247a6829d1bde039c27c93fb20420a7c78680010472052a14fc5290966100c48390dd106e2d6c23f40e784aa3d24259813700025bfc2158f4b01ce5d0c73688e9133a45bc0e988891e1a06d478181e923c10a76028800100ed0956028813722aa10a423884f904aa3c0c12b802b01ea041c0818ecf053a1a647f696650fb61774548429d83e210a4969849f093a46ec4528f4b0b320334292918710c621bc478819d09c60e7415c93a484af014432a915484ab04dc0289155020a1952125cdeb032108e60e7805f29a903b6bfc883d121a20e449285eb170e1664076422d8002224a10ec1631bdd072e0b08f0c834f4bac41c883d111224340d3859b0b3e3d3c76781611e1a19ec8c985090805) (q (ReplayFast.packedGroup 6 0x167c2908f4f1d9e37bc0b092eb1e1a002473640518af63d240018f4d095a01440388def01be073c0018f4d095a041c0d38e6c80e315ec7a480031e9a12b429480050cde148464d85eb123e248c4718907312e5d0c2418f3b1e960ad43b781752ca1014600180050cbe548c3454035806a01446f7403580e239b401a842900063d34002866f09864bac41e890d039613e427e8f4b0a7654ac0e9985f0f1607dc3c78f5083ef19bc00098971e760bd406781d784562e0a0e9c0010a5614b47a78f510cbe198c61084a28397000c7a684c325d620f448688391112034c002866f0ab614ac29685271e9e3d447a5862107463c0c79d9193001a3c32038c0031e9a019c0288def01be130c0838907106e01c4875965e80a3014400084cb00ed06466f58dee820f019c000899b00063d34002866f01be130c05a40dd8a1e3d2c2938001094a132c6f780df016a241c4818837127601c416c82392cbd000e0028191000603740e58f4700a2162c214825722aa5bfc08386470eae46dcc1486991fd9072e06e819102fa37bc056852b0a4e3d3cbf28f4a8007001400080671336191c848817d1bde43ac16781cb05aa3cec79c8f4f0d0e039478684c500050646002817d1bde19bc7a480dd072e14a406f80ad1e8e162c0c884f90ab6073e1168906839719fc34082d4832302b47a380df00ce0014337800122de5bfc736842b25d63d2c41e84fd237103763068004815b019c002866f02025fe489f8fd080cf019c7a380ad1cda075c78681d31e0607a4002866f036a038c10d8887106e5fe46f7888510de5ec426f4067815a39b40eb8f0d03a63c0c0f4807b036a001433780e30436221c4458837121a019c7a4805d0a52473c06e8def072e2cec05a856106120cdc79d40dd80ce3d2429480ad1cda075c78680050cde06d4071817d1e9a12b406e40678002019c05bd7e31bdd019e0568e6d03ae3c340e98f0303d2001433781b501c6086c445890d110e20dc03384c51676094c05ac4f90a1e0c942ad40ad800a06d433780ad1e8e02d46f780b71e1a03ac2528397098610a47a689e31fe103ae06992eb01d620e47a788891de903fe79c896f1e7502de05a81b5039e3c0c05b887281cf37bc26183970b6e3d3205bc0b71bdd02e60f8886110da24ec860932d05b20f4c1aa839d07d63d1205bc1f1098a4bac419886d2f6102d605c8005015a3d1c05a800102fa3d340da866f04221a2c05b8f49095a14a406ec4df03d638f42cf8099110502de2659249049502d606a82311e1902b605680d301aa02e46f740ad815a3d340be81b5244e37ba056c0ad1d9e02d410e8f03000a19bc25e92eb107222248c981ca816b02b476781b5016a3d242548507007a01b410e40b5839e3c3401e81b5000a19bc0008507010e20fc42288d91112086c05a81ef03da3d3c7a285410c4236e449a8f4b274a637a056c03d036a001433780ad0b3a3d3c05b81cf1e1a38f44428841010e13fc10c40b79e0603fc0f8803d036a141c47640ad836a02b442291e2815b06d4002866f204222248c38e3d1e06073c786406da5d6034c912401b85b2033a002c01b1e9a001433d8f0d02c23b3c00d8f4d00da039c002867b14ce3c32036c0e700da3d1c002801b1e9a19ec78680ad01ba3d3c2a082550b32598a056c4a5016e02b429685290a4e15242a6800d1ea23d247a58f3b0996597c6f78825107622cc1d18319218a39b2002c0dd1e9e01b47a3801b01ce000400281611d9e064429685290a4e3d447a48f4b09961db40068f3b2cbe1e5c5a583850eea01cc5a6419181ba3d3c002801b1e9a06442cc859f1e921504b314191800a03747a7806d1e8e039c252800104aa3d240c881f703e23d1478181cf29aa185c310840b1e9644f48bc827389fa39b212ac0dd1e9e080c0368f4700a2039c0008429099615046f780df019e0b649b18f03020a073c92694d5156e00c20c8c01b1e9a039c2529025013220cc0c887831bdd06460ba800580da3d1c00d8f4d01ce129478680e3000a132c0b18f491d9e167c294842703d60b6404c8883120646cc99b989707ee1e2c0a3d4911e750266471886108fe005c0a340059e1a038c06e8f4f00da3d1c00d8f4d01ce12946f7812f001239b497580eb107a24342828f4b0a4e0012004c0e3000242444cd84f90a1e3d2c03f85270ab6241c482883711e2520c038800909c243ac16793a51e7624d404c8f4481d7038c975883510722104444933323260f3206ec01b1e9a039c25286710a5603740da80eb1d9e058c6f780df03223c340f7973f23ce221c4458837121a4bac2ad8e6d09f2094e19b965e832321cc075c52b00363d3433880e701d637bc129819081d703740da806d1e8e039c25284cb1e9203ac05c40dd8a56006c7a6867101ce037478681611d9e094c0a581918b3a12940c842538b3a07e4c7b419181be14ac33888331206247c03885610e0a17ba06ec01b00da3d1c07380dd1e9a3b3c2ce82110ce21944252819109963d242e885351672247c2f789030e0a260a06ec1ef01c614ac00d8f4d0ce201b47a380e7094a00040b18def00ae076c4c1855b0f1613e48b78e6d00f200d497580dd10660fdc139826c83b707bc07189071212276441b888925d601c455c8e6d060e0852036c01b1e9a039c252806d1e9e19c429582551e1a076c76781631bde) (ReplayFast.packedGroup 6 0x474bf285b71e9e3b3c0fc91db10c64084420883925d637bc02381831e1a17dca2490b48133051c6f785f70131051e06c81471e9214a40018ea700761664035883311c611fc00b81931d9e16cc7a781bd03723c320dec0031d4e070433a80ea837316647a4814701b2000c753803b00d614a441988e308fe005c0c98012834f09ec16c82bd1e89064e9fd9021230e484c0c8cf0302f318847a74099a59e39b406c814708563d24294859900063a9c023847109f202647a6817902d23c3485a910f080505e62cc800300023b3c2e8818d0eda0b649b184b48133000c753818302e23c3476790b503d6026441f4147885616647a480031d4e129425683971e9a011c8c781830bee11c47368f0d02e213e485a8ecf1086433cb86411d894a00040a3811d0321051e25280011e9e05e46f5814682f31294215853b203205e430d859900063a9c000852b03263b3c54b85570cea153c0a58f0d1cda07448b74193894a000c2db80e7256a011c2384179894a40642cc853b000213e42878e6d01b214ac0a58ecf1bd6039a0a5c07900063a9c00080f703f243348ed82d910c6386c42090b51e19051e6f7811d094a40642cc80031d4e00dc781814709f2143c0738e6d01b23b3c0df8179010d051e215947f2401047625297e509863d32086c5c3203103fe0018ea7037e03e4419883510da21040cc80031d4e06fc00081f503e63d3c7a2853d140e26fc07f410785ea0c0479d8f4501c303848c4410181ee168ca1d921281df49ecae391cc81db3b3c07b92128093166c2d186691e99001600080052fc60014214866f00063a9c6f7803701be012424d80cb0a4a1314c2e8070815b13e427e8471009a39b2024cdef01be000c75380370cde000425284c900d640b44198839107a2184444890d009201c4292852d238a033c7a88c210ef201cc17a8f3b2cbe1e5c5b4407180021584c4b878f1e7606f47a840499e9a19bc0018ea700123d3c345974903fe3b3a004c0031d4e083410182091d9e3c3478181b71c79001633780031d4e3d1c002800903ce01246f797f901be20e444480710a563d3c34182091e1a3c0c0db821a80e337bcbfc883d121a19bc06f84bb0ac2625c3c581d71e7501260f38f470cde000c75384cd20323d2c03f852709f6060c786817101c6512c7678e6d00b21e440da8e3d239e221444588f1121a230c2af87110ec61e2cb7a8f50801300147a3866f00121a0c7a7852b009201460c18dee8093000425d97f901be2e2c41e8f4b121a5e2c7e8856109f20124a954009800a3d1c3378f0d00a200246f74051899a40643348f471e9613ec293807f01c619bc0018ea7000201640f5944b1cda1e440da8e3d239e221444582d911e2243406788c30abe150c3b18f5080132e2c7a5860d203100160018ea71e8e00fc7a6857f096e001476780f700a23c3434581eb191606dc0048f0280a308a40018ea7000a3b3c07b8f471e9a0144033cdef2ff220d4850811c80a308f41188211000a3b3c7a38f4d096e000c753857f007e19bc6cf8da1205a014403985f119f62cd462f88471242167446e8f4f0a821a1403385871a361ab43ca94150afa4632033ca951b623dfc9318aa51cd90146000921b00a220545af40518002161c3d697c100931e3c6108f50800b00140b4803d9e8e3d3425b80031d4e15fc3378def09b603b2002cf471e9a12dc0018ea70afe00fc34580050c92077c004c62127de3d2a002c68b1e1a3d1c7a680031d4e15fc0c98005205a28ec54a86ff00e6486c547400580063a9c00081c1036e39b47818041014218f4310810c80070004033800300123d1c0288f49000a3b3c08081631bde072c0568e6d0a56149c8488f4f1e9605842e184311e22125a002c14100e23c0c0f880ef009237bc78680511e9200247a38067000a19bc000810101c6041c736803d037247f2083d0911336191c086843111410126001804881df00247a38067000a00040838f4f0d0a04040ba8def039603bc736410780e23c0c0018f4d19ba408441c814b00125fe47a340efa1223f9c4cd407180123d1c0388f4f01de05d46f7852b015903be03880030d160012038c05900a23d240048f47000215041048621019e3d2c16c807f00e23c340f5852701c657c2038c0091e8e00143378175171637ba01cc0392905014623d80090006019c002800100e20144736909101de3b3c0b181611dc209845bd84d30d9503be038800100ce014473690910eb6001432380031e9a00247a384a908f6167c0838c9b0a32134c0778f0302ea290a083c003028211ec002865f0ba101c60008067133639b4028c0031e9a00247a384a900ce0014337852902020364056855b1bde241c0b190dd2e8a3b3a004c0050c7a002201ac4ad1e99002601a8f4900063d3403380010a5212b40288907120620dc0048f4b00e239b49758def02c605d47678f0d0b3e07ac04c40718a1e266a028c0351e92014403880031e9a12b429480050cde041c6f780df0ab613e426c96fe820f00d47a480031e9a12b429480050cde058c0ba8ecf22163c34348859f084e07ac0719337102a0b6404c888323660c2c0a3407180063d34256852900ce00042158f4b0012241c0388def1bd605d42278f0d22de09cc2014071800a19bc06f810704e6156a004c0031e9a12b403380050cde437441b97430b36))))) (q (q (q (ReplayFast.packedGroup 6 0x19440018ea724c6143c2888f471ec615fc54686891022450c54a8a930e0a28ea06bc06d1cda011c7a686710a56000c75381b524c613e42878f47007e15fc25b80d70ab6241c46f8923089a2c1c2f840d780da39b40da80e50429011e6f780df008d034e38882d900825bb401882bb0546090c7618f390536226408340af8ce6000c753841b085610c47a38f490afe12a42cd8d7a80db000c753806d01023c32036c0031d4e01b478181bf000d01b6057806d02f102be05780b71e8e14ec7a680031d4e001c28381bf1e0605a4767817901b214ac2ce814a816f0004bf140af9e923d340018ea7000e06fc78181691d9e18847a786710a5207e4080408b80063a9c040c1c1000d01b66f780d3008d0166494852b0ce23d2c29d8058808f37bc7a684c300063a9c01b806b10662184ba48ecf008e20f448689290ce214ac03880599e92166c32b404780063a9c0ff820502223c3200bd18300d5001e00180b7000e014c02c8def002e3cecb2f84c50f2e4c9c5238b130576492c22989e2802f01640018ea7002e03dc7678007016e011c15d806d094a0e5c07384292b2a126a036c059008e0aec6f7800700a6000c753801701f23c0c07b8ecf001603d405b80d90076000403692eb09fa20dc7a58ca70c4209247a78f390a5606f478680af10ca3d447a281fb0f7d0166003805300063a9c00b80f71d9e03e47818205016e00ec000807702d212942678f0d1e9a19ec02c878f0f2e3d4479d876f05ea3d2c045833080b3001c0008053002e000c75380f71d9e01dc2658f49099e035c7a640479bde000c753801701ee3b3c07c8f03000e02dc040896b094a0e5c26180e708523d3424f849b260a05b43f18b8127ee39fa00bc00700063a9c01d80171e9a016407580471bde44949754047800e0004bf18046810b10ac7014047800e005c7a6805901d6000c753803b1e92021427c80470236215c42f886d124e03fc7a7859b0ce217aa07fc42b00063a9c31095b31e0649b49f28f0d03e6093c7a24047810a13e47a48007002e3d3402c842b000215ec38e80470b36167c7a78ecf0a7a56cc106874b0d36033cb6a8f3b0f2e035e0c8808782d23c32023c0d9016e005c02c800708563d24294808509f2011c2bd8471010e000c04080d70f1e1e5c7a88f3b0ede0bd4a4881570456089c9fb8a9881af3d242948007002e3d3402c80eb01b2000c753803b2d75021e7a680010cf619c42eb8f0d1e9e1db431082d91e0605a406b40859e9214a400380171e9a016407580d900063a9c01d8001010e0214421884921ba216c486811b0ab6100c33885d71e1a3d3c241876d0f2e0ad417a8f3a81d712b408e8f4880b3005c7a6800701b2000c753803b00023d2c27e80871086216c08d80591bde03ac2528dea81d7001c0018ea700763d347a584fd00b237bc06c80871092243429380010ab6175c50197e31e910166261806c802f03640018ea70076005c6f780591e96426c9994059802e37bc00380d900063a9c01d80810132069c7a491250375005e00380d900063a9c02384cf03063c340b88ecf002e3d2429480eb1e9610ac02c81eb0076512cac884f91329016605b80d90cea3d3c29e86211e0601642a785531975016602c80031d4e00ec000808721ae065c16c8f311e8903ae06c803b09fa426c0434017800e060c78681711d9e07ac0018ea7277e074c7a781a70cea3d2c27e944a800f000c753803b1e8e489c8f18def1086216c00384b7002d001e7a391e31086216c9138def00063a9c01d8007002f3d3408c80031d4e03dc3344007a3c6210c42d80d90afe473400b8006816f03640018ea70076064c7a680b71e8e12dc2bf91e3000e210c00b8404816f064c7a6878b00063a9c01d80b71e9613f429384c1010902de0dc842903263d343c580031d4e00ec08e80b71e9e19c4295808530be13e46f780470996380a05bc1b9023a064c7a68003016e3c3433d80eb1bde132c086818c816f06e408e8001016e4bac31080ff1e0506e60c98f4d0f1603640018ea7007602047a484ad0a52021427c84fd1e9610ac0c88f0d03721854310861d2b663c0c2c881cb1bde03fc0dd41cb8856093c032871c83733d242948f4d095a1e2c7a7867130be15846f789030a6a05a476741918a52000c753803b095a021427e8f4b01b219ec99b89091112086c8c981ef0321064e3c580d900063a9c01d8193037216640e98f4903963d1c0c180991e1a05c47a58ecf09fa5c349358086839714a40e541d381b2000c753803b099a16bc2db8f4f1d9e051c07b8863108242848f1808702363d1c27c857b008e47620dcc1930f1603640018ea7007606e47a484cd20323d2c27e8527010e20fc42488d9121a157c0e98183277e3c3433a8f4e83a7133480c8f4b28ea3d1a0e7c1831e1906e63c580031d4e00ec29481b91e8e072e28384a7010906e60c98001099e37aa0c9c78b00063a9c01d8def244e3d1c0c992eb00da20cc41e84fd10da24347a58099034e3d240dc8f4f0c423c0c93680ff1e1906e64c1853500263c320d3c4c92031064e2628dee828f000c75385990b6e601476740bb8002143c8b7842b0176438204cc599000201e404c84a50992133c7a48def16e2037c97585291066238c23f8483002e0ad40c9853f1d9e16cc7a781bd1e1a069c8cd4099885616640018ea70132) (q (ReplayFast.packedGroup 6 0x10940018ea700a237bc01b80db00d620cc47184810faa20f4486883700ba175403f80011b3e3684106806703d2066c0f68f031e8a042c982893506f23d448a386c10062090c40e80fb01fa1edc2b34067801a3d2c297842511c6120402e807f000224ec16c81fd019e3cec2a28f510f7e1d9479c806d0ab901460238007000237aa023c00d1e9600147a4852f084a3d1c0238905106a0144240805d00fe5fe4071976d1bde19dc3c586b905b21d9496a8f5080a32394023c00d2bde3d2a01ec0051e9200347a58003008e3a9a003c03d000d011e2cc85b32e860264767403d894a00347a580051e921094297805d00fe000c7538001099e37bc071803700d608b4419887111c6218424082b5126a3d140f68437316e3ce47208209041a3c0c76780f9036e46c4bd591ed0289001e0028006802737bc008d7f910662364a3a40079e8e00347a584fb01c612947a480071e06082400791eb1709003e00087970f1e3cec7978f50800f038c0018ea7036e001c736800f036e03e401f96b8801f00347a584fb00022e148b487590f163cec7a882f505a20cc2002c211001a3d2c03f80031d4e4efc7a3803f083e038c29384fb000a12942668def2ff21124419883d10da236448684e104665db48b487111e061bec79d8ae101f207a48d8869f0bf20a5c79c4005800616bc9df8541093610cc00798f10009003e2d785410936008c001800100ee39340c4400d80063a9c0068f0d001e0204736400f801a3c340428f4f03de019c0068f0d010a3d3c33a852b00a2038c289851109f2003c02381b5043e0fdc008803d1206157c3c585fb0c0246b2008c067001a3c340428f4f0cea14ac0088f4901c613e400780132032156c26681db1bdd02160088f49001a3c3400780031d4e5f9431084a5010d011e0068f0d01c63d3c0288675043500460068f0d00063a9c0088f4701423c0c03d80f903d206dc05480af008e021400082d9019e083c7a282ed05ca0b7c7a88f3b0e4a0b343c282b2815f000c00680a100ce14440ef40a98a520174071803f10b90286310804780ce00447a384a70a52003478680e309f23d3c02881ef0cea086c2ad81b5120e076c86e80471bdd02162738067801a3c340088f47001e000c7538067010a16642d785b31e923b3c29484a7240e0266811970c810f133478189711bdd02160428def24c6019c00680030e1502160098067001a3c340018ea70c420442033c00d1e1a038c0088f471e9e14ac0f7867500a2086c0da92631bde2d54bfc405180223d1c0078887110620dc01e97f91bde01447a484cd203101460088f47110e20dcbfc8def21ba3d3c023c0492635004e0088f47094a129c80c8f48801b00447a3800f000201446f7805701be5fe4419886d00b2004c7a4853b02da3b3c00680cf0eda386c0f382011e9e3c0c9bc8f450a5644cc1e9819c801b003c023805100263d2429d978b203205b476786b900223d1c6f797f91076252445988370976037c02b85d51b420b64304860d004a003479d965f0f2e0c74970870f0e1a0f0c00e86af11a100360648001001a0bcc4fe8f452fea3ce2009c00f00ce004a036c4f926ad019e294800f00b200447a380511bde5fe44198861106e037c02b800124263d3c310876d1e060b6403d81f111cd01660018ea701ee004a028c183001d011e0088f47001e00f441997f900a100f62cc80111e8e003c471886126363d242d781471e9d004600780031d4e02ec7368099034e3d2400380d9038206fc7868f03030637bc1cb8011106605b4767853502f1003e001806d1cda011c0208059001e3d1c28784cb0109003e03381b5008e003c781803d1e9e07d40018ea701f23d348e6885710c25d247678c8b010d019e02c806d1cda011c020803d1e9e003c7818f4d00063a9c00080a10a1e3d8c7a384b70ce215fc03385eb0be216642ce87e9000a3b3c19f8169036e3c32033c0031d4e03e4490891f214221848e69749036e02a202cc06d1cda011c020803d1e9e3d340018ea700023d242cd8059014213e42878f472636236cb9d4059807a3d3c7a68f4900063a9c0078f0301f201b473681b501de02ec7a34047807a011c7a7403d80063a9c0368e6d1e9a016427c850f1e8e019c6f797f9106a2374b9d8f49031e170c01e82408153021c767406780b201b47368067013a000c7538f4d0a1e3d1c2bf84b71ec614440078f03000243ac16a8f3b0f2e02a40db8f0d0eda080c342925502d239dc4578d371976346c2b8895514d502a679d806d1cda01643cb8067013a000c7538f4d0a1e3d1c2bf8f63000202bc5498f0d1a7222bc73b876c80cf000c7538f4d00da39b402c850f1e8e15fc01f84b709f2003c78180f90002019c04f81b5239a217c470844d0d5a492a033c0031d4e3d34020806680b301b4736804b00b23d1c0018ea7001e3c0c07c806d1cda3d3400080a1036a473442b886d015e3c340cc80a903e2216476781691bdd02be0018ea71e9a003c78180f903d2322a02cc06d017639b200dc01f06964ac404f400f82f201b47368f4d09ba000c7538671008e035c07381d11e1a07bc05780e30436221c44190cf2e923b3c102810b001e3d1c28780590002033c06984f6801f038c33881ef0436221c42d888309ba000c7538001239a002c0078059003609b2073c0d700da39b40238f4d0ce2) (ReplayFast.packedGroup 6 0x7fc00a815f005600b409a401580064202005c0051e1a05a4003cf49000a3c34767800b000e167c0c18f4c800f002c0038ecf001a3d2c7a480152e8600147868183006900560018ea701ee00347a584250a5e000447288e911e2408427098012426461cbfd83551e9e3c0c7a2893521fa4e92005cdef000e0e5c0018ea7006e00347a58f4901be01ac41988d92645002600680111e95001e76784f9001a3d2c0028f0d000213f427d8e6d1e8e01348da90e1234206d40ec8f03000e0394020400783e2000c75380f7225e07c40018ea701ee00347a58f490a5e01740028f0d00fe476c909859f1e9e3d3410181831bde0e5c01b806b016602e4419400580063a9c000800503de022c07186751cda00547a3800b09f245bc0da821b110e433c0038f49001203b2003c0050cea038c0458e6d002a3d1c000800b09f245bc0da804d0146001c108800d1e96000c7538429015a11cc2bd864d03be00e47679591006e2a1201cc10b04c5002e0458e6d000e002c02b8a848017001433a80e3001a3d2c29881ef00fe000c753803d015609b4473884d239e20a444190cf21d206d40db81c50386087c78180391e9200241cb8ecf0016501a01cc08b1cda00547a38001284a0134071800d1e96001429881ef0ca201fc0018ea71b3e368421480471d9e03dc8669749007216647a68f5124e61e4c3c680cb1e763fdc922945f16e5011e000808b1cda00547a3804d013e0aec085925f006236441ce83b10486445c79c403d811639b400a8f47009a001c002867501c600347a5853103de00f47678049001201447a882e105ce3cec79c804728be1e2c0da855f2c1e086a004cf4900ce0e5c256800880cf00347a58425106e437407180031d4e152c00596ab1bdd014621491bb2b061f8436485bf1b3501260458e6d002a3d1c02680050cea038c0f7800d1e96000444389070436087c80681b50616027c020c2d11e7500f616c80050cea038c0f78001007a3cec020878b008e3d4401c90cf110e435410f403980063a9c07b80151e8e001c01c8004808f0b640458e6d002a3d1c026800105da0b9c7a28f3926ae0b3428b851522ea0cca020c0031d4e03dc00a8f47000a19d4071800d1e9614c40f7855f120e242486788892e1a0514ba49213043e16641aa8f4d1e920fdc1e79273078e3d1201ec0031d4e03dc00a8f47000e001433a80e3001a3d2c29881ef00fe2bdc7a887970abe241c8678039ae1a484c2cc8f8d1e910056003808b1cda001433a800d1e962e2c5424007800a19d4071800d1e9614c40018ea7094a00547a480071e8e00fc20f84fb1716156c6f78907099a237cb9c8f4c800f00547a484a5011639b4002867503de00347a5807f00063a9c00084cb1bde015c00380dd22e10056252808b1cda001433a80e303de00347a58001084a00f47a380391e9a166c2a588e921ba2224483801523c100f60068f4b084a001433a80e30a6213ec5c5855b1bde241c00590dd0a9500e6252808b1cda001433a80e303de0004267822d110e241c00a821a80170124002400982e23d32003c037290643d4a654005801a3d2c29380051e9e084401e800b1ea2011c7a281ed000a3d347a7800d1e9601fc0018ea70002001c6f7803701b6520c01c883905ca2224720867b0011001e0058f51008e3d140028f4f0422000c00080e3000e010417280511c81001e0028f4d1e9e08440068f4b00063a9c02e8f49000e3d1c2bf806680a308340c640419e9e002c7a88545008e3d140f680051e9a00347a5807f00063a9c000893b110601040db8f030412033c17a8f3b07f219ec10f404183da00347a5807f1276220c8f0400b8016022c736403980ae00e2005c0051e9e084401e80471e8a0bb40f6800d1e9601fc0018ea7001637bc02b803701b600e684994828017002c7a380471e8a0bb40028f4d1e9e084400180071e9201740f6800d1e9601fc00080e30cf65f1c8e7890d002b06d405a916e800f132c003400b808e3d1417681ed000a3d340068f4b00fe000c753857f007237bc00a800b00a239b4020806789f600347a5841f00063a9c01f93ec80a313fc8f74015801a3d2c03f80051e9a011c7a281ed05da00e46f780031d4e00540208e6d01aa13fcbff884c808312949e54015800a3d340238f4501c600347a5807f03da0bb401c8def083e000c753857f007e239c426927910b6237c8748883088e13e427f8e6d0082498cb7681b5057603848e68f3b002a4d5ca388f388073015c25e80db212600e2023c0051e9a3d3c0068f4b00063a9c000808b01c619ec73689351ea2011c6f780371716130ca41985f1e8e20f43c9890d1e7602d419b4047800a3d340008f4f011639b449a8f51042200f4071867b008e3d240068f4b084a1e3c98690dd120e4cda023c001126a3d44107800d1e96150402880cf13aa0b641798f391e7628543c9890b0cfa24c47a387690852132c8ff403d9e9a000c25284b7095a3d1c7a48007a4920632002cf4f000a001c01e808b008e0e5a028c00d0002405410789d52749011e9e58e6c807b000c7538f4f00a237bc01b80db00d620f4486883310da218441b8047001a3d2c0028f490a5e017403f808b1cda013401e8ecf01ee07ac0a2893b00ce08241078f031e8a0f4c8d8403d9e9e011c0458e6d009a001c01e8c9b000a3d240068f4b0a5e))) (q (ReplayFast.packedGroup 6 0xcf4b01809f017e16d2026c03d0c82012cb014045808a00840118db6808b0cf401e80390a160bdc27780450072142c40b8641007a0bdc277804709d600c402696032242139c19e89e1141e1e82028c137105900f601c850b102e00f42b5846708aa11a422d8a1f06ca011c0288da513c222d4a4085b52512033418095a680a3142c01e846708b6203c32e404d85565592023c02b14f101163119038807b014c19e8039007a00bc22b8266807b1d4c01c850b102e205402280470ae2013493a81b100620144157803c80a3190428588150ea600e440b8045008e15c402692750362061c9e68a11141e28043a9954b0b1901362b8866b09de13ac3108a1f26de1f9496e404794223e54029809f0b1a139c275862124862832022c0450c821d4c277803d1db61ccc157808f11590116285880f008a1fac40a80250072284440b807302ca2f3cada8961128256d45e787eb004a10f40298fd9290233cc1e4804716ae2f0c09d8c6e808f4cfc6ba40458c8254cc2cb404196fe0ed201ec75309de394c47e872d0d3a06bc09c88ac807301140208641007a02543998039008e26cc94489350f41011e020803d05a2011a024cc7d1aa6085c5594047acee00e2022c041059e00f2020c04109d600e4310903b1dd1010627780390c3a13ac27386210c8200ac00f834b1b165b741dd89d513660254b019417102e20546dd8041248632543f2815b068e03cc35986ab06a209c4aa7404186965b7400f802b1b16205c6dd881523320d2cb6e801f0056362c40b8dbb2cc6547464a87e502ee1acc355897d1c6100e601c86410c4a15dc01e809b2a663a8201ec7530b1900e6320953309d63ada01bc25d0006282406189f2806b10f443a401784de000200ac7df2b7d004ea028890802327d4000400fa76a443402991d8801b1324886400b86220f0c1fb82bb065e369c5bc4005ae2e393a001c00508a6000c4f94005800617fc268848913e5000ec20827110d2000c22e86b30d6a002c0078013099e132c022800d02a601d4a5797570f7a0044346877f1d4a1dfc039827104c20cbc87080048023054c016802b0c420042009c4cb099e00b40158d6f00e6054ca5797570d1a1884395401194622252006c02b1e5100163b08005001a3d0c27e866f1d2a1e9473a400f808a00261ca8008801b0034002855309fa306caa28b68801700b4015804524fe000c26784cb08ba15d4016802b04e221a4c2084a502a601d483c94af2eae002c39582090c4222b4957400b84e21664bbf807300160d4413090e113ce0fb4b17800f1cde3d545678f52801f01cc6b78b6d04de307a006c9b51699000e001800b808a0026016802b1a4d001e5188352800b2c943778cee800717fc1c581530aea00142e68003091a486c13888693082001c3a8941b225a1f044048817102a52c41a88073004a098408a8d6f2b6a18848a589df13ce562c0b2962f16da347c3e58821116e31343eb8c1e800f0984138886924361dfc2ba802b30820d442c980731ade1d841ca832f12ee3e647c88eab0afe346c3778b34800b000c90d85750f72170435b9827101654ac3124003a43609c4434984102a650d4a0d82610efe0e5419780731ade25dc3b08f42800300040018ea7001a3d2c0028f0d000e00246f78037001612940098f470852037c03588352142003c27c84fd1cda43848da81b503b201348d08f0301f2046c2bd847704b6194a007c0091bde002c25280031d4e00dc06f806b107a24340068f4b0a4e00447a680051e1a156c2ae86711e9e080c007401380223d3400584a500063a9c0048def006e00347a5857f01d1004600580091bde001c0068f4b099200447a3400b801a3d2c0058f470012004a005c0031d4e00246f78037000e001478684290016166424d9583019a14942a08f511e9e00547a684c30ce200d4c2f878b0f2608bc5bb8f3a802b001c214800b0b32126cac1963b000a3c3402c816d000e15047a780091bde037c7a885250d72000c02b800d1e9601fc76781f9002e005479d879305c214e44138f4506aa5b145624017801237bc06f8f51001a3d2c03f8f39274a0b9c9ed89312ef9005600385411e9e3b3c0fc80091bde037c7a880cb019a015c0028f0d001a3d2c03f80031d4e0054419883710c221b4bd2832d1e8a0d5420390fd07d61c4c7814015800e15047a78ecf03f200246f780df0d72000c753803700ae0014786800d1e9601fc00096ab002a3d1417685390f161544aca93150576438c736401581960334203923328d20b3436a954f078d002e0018ea7001237bc01b8007000a3c340068f4b0a4e037c262806b193620f4486800b1d9e07fc92485b700e23d3c3388f4c801700246f784c500063a9c01b80df00d620cc43080070282476c0fc8f4f277e063a004c007016e00247a6800d1e96000c7538f47007e12dc2bf93ee801300140e740078012001c7a480051e1a00347a580031d4e05a46f78397006e037c00b40099e9200547a68007000a3c3400581691bde12cc0068f4b00063a9c01b80df00d620cc46c80091e8e00e473691b509f24c8a01ccf49001a3d2c27e9322806b0014786800d1e96000c753803701be2e2c0358f47107a24342ad84f909fa46d47364015800a3c340b6800680170014786800702da002c2cc8003006a007c00a8ac8806b16640028f0d000e) (q (ReplayFast.packedGroup 6 0x2c405489b0816301a403c807d135e5a745b5407f80f601ac12c833d028e4ac40d8807f2d8a051c154833d30a6097c945874f0f5226941808367284d01fe0a386a7024901ee03589c7117a01a403d898702b501ae096806b028227bc0a3874f00d20fdc04a87e909de0a2412c825f282e20acbbd92ad0412055c417925f15fe01fc40d851f1f2a2d2433688ad026a41d4396407f828e4ab427780b100fe01f492893090d021a1406c901320ea3ddc76a8f73084e3c5a0abc9a3028d0506130806b828e050434d8157135619044a9836105f64d1c01c809300d62b0a0abc8a300d201e403e8139878604e416041419432228c034807913624eac4d3412d825a050445189b100d201e403e83c3058d04b647d812d13fd051e0398094813f1cd4ad8406993ae027c0a38a19047e205c130806922224e4413280a3126e395430d9258828f02544d38705144d027e04f89d6825b01fc03c87432589047621d89f280d3098402f91110142205c0d8804700d22d7a05cc3dd25ee2b841c78412813f1eac04ac11d13ae02544d889a7061a027c1e2807900fa0b0405c88a711a6445205cc09f061a0f1403c807d058222a443f9285017228b40968399028e289c55380171439051e97789b8825b0c345168399012a04743c5832f013e04b403d807f00f201f46d38da91cfa3e047828f65028e551c83a862f038a3aa431084572fa627ca05cc09f078a0254516812d023a01ec03c807d0fbe055c3c5831101520cbc45388d307f60f241c6833b1e0a0e041bf80b924bd055e04f83c5145a04b403c807d02ae2dac18682c1115221fc7f1898c82af57cc516409f825a264a04aca2d025a047404f8993138e275c1e2815714264a1410b809510fe26f446a87df071a0ff41e480b92965055e0968993023a275c1e28a2d00fe01f4408863d16f626dc28089ef1432288431d94d0812b269c08e89d706aa04b44c983c5013e271c5168635250a085c440887f11aa5054513880f0eaa025401c9427144227bc4ff87f90e722dba04fc12d13260e74516812d02d2027c31f8a13102218145bd8501033d027e0b48157077a28b403d8079142627fc31e863902da22fc43f81c90422027a0b6ca2d02ae01ec4c38fe3137905a60ab83bd145a01ec03c807d0c6a4a1410b928110fa21e443f891321de23541d587b502b627fc4de83a5134e203ca0a8a2682b73af44de4157823a275a0a9c7c929c1052e321833b0352470c12f80c5054a20ac07595ed27b20f520a3c3c300f201f40a3412d945a0474272812c828f1d04af3412da0e604b20a2c33d0b8d04b609694c3138e26c44eb87af00f626f41e583a7117a233c64689a682730c344d3413580f201fc03e8e7b019a15142a09047143a3a4c1418e72825b04e403d807900fa190c09a81a9127206940bd81e11cba0a9415081450ffa32a409684f1203d05162358938826b051409a8261027201fc03e8025028e275c4e38a1914420ef4a6841478eb613bc75141359426190cc128134828b15aca1b413982721d54bb1414184c2286209cc09d142604d64f78553144d04760338a2c82370fbc0b39080820700746b781030fbe0cec12c95c5071a29a408d4103820600746b795c5009e1f7c1c6833b232e046e1c181670fe9040e00e8d6f2b8a013c3ef838d067609745348383020629b208ac757206a3b5a088c2a90e9e0da45c8876b0e59043608686ad0dfa25e2086c111022a043427687ab18ae1eac08e8c60821b1eac086960b0223044408ad0f7160d044608684ed0dfe04442ef8b1b160e13b407d8ba500e61eac080941312ce244427686ff004a1f1c5448115077a253c35789991631045627686ff15d1044637b86ff0dca00943e387430222045408e8d091c9e259c08d9097129d046e1de8aea822b2ca40888743004a01cc3f487c7088a045457683bd100a1b0c46089a10bca34dc7ea93611a4504563fd8c38822304542228111023504763e883db0bb64a8a08dc02501f627dcbb88ac0822b03ec5d88111960e01cc3d58100821b01cc58685d31e59041e19e88b482030cf452d40ff943e0eea07ec33b07125e2484340fb857603e658380731e5a28f458640f5960e2f145ac8d4118e22aac10b830d222a03ceb008aa281df0f8c78a40ed8d7e3ea206cc51d0945022606c84fd05e20222075c031143e5f82074d65f150e2c5a073cb031492085c5a640e3903e098467440e196fe0eda06fc6a1050a1c9437040dd84c2293206dc92710bd035e6d38ff681ab2c5c65d830f2ba1034e9a4981115c1030e55497de817756ec6a1403d807a4abc40b83ed00c9003e3ed87ed162a50ba006d569001a003a05cc33b076a528cb62824926f606c405bc04f1e35024e0498a40816b19344e240a9878602a2059c747157902be3528f1e804f1dec01340ad8f962afa055d4c314c502a63a09292814309942d4409f8c1e5e3a04cc3991471021659f86ca801f1d44042956904ee11640074095867a203c22f87750f45022e1f68390810f0f9cb8c408588ae09da040c4c70e5e14ca03ac453276901c619082d680db187cc0a406b89de1d3424a864113e2297c315401793ea005a033c81316a6563202ec3990709016634a871880af1a6cb8f404d88c221d2022c461243500f63a4879f2e6d00e601e80390a1620545088641008a013417b84ef102e) (ReplayFast.packedGroup 6 0x419c6a040b7960e339403980f513123c4a054cb071ab1029e13780a881335e34bf7406f841e36e46dd402f819603045af4011802200bc03788110732183c3f987db1961022e33294a280df001c02f806e80f30e6421c406f98a6039c01787db28da022c04c8cab0f9201e458b8be91942039c01787db19760c5439e806f2fd230ac19e82dd04be47e42a9942b191101be58b8099195632ec18a87c900f20fdc01780a7172e0cbc1e1806f05ba00945bc409980f20fdc01780a7001a02641308cbb004a324c5cb80d50f960f0c99c8b791d8d01e665083f701ce00bc0538a7d016e32ac0068261018632ec5cb80d500f20e646d340b7842e02dc31a8b17005e1f6c05380ed282a235c0a9408b81160092076d46d1975039e0088cb081af1f243a2813a816f0f1405b40118d72001c58b8be904de001c008802e816f017c629406f805e001c037408b955a00ba037cbdb011500be65e8073197a01bc50b806f197a1d24003802e80df32f46128cbb001f0984003805f0da2003a017ccab005e043202ec3491d89007e6c081851b0d003e0078007001a02dc014806f172a0f0c00f400f801e20245ca8b1700ba17a42f085e716721684684405d962e02dc0038b95001a00a45a78a4b15ca085c2a78235164e00e457a400f801e017405bcb050de631d2037c6f30e122e3a02ec007001e1f3c5ca800d00521d44189805d162e2d3c52585e9042e5504891405d801a00a4189800f000e2e5400f8b970dea2f2a00fc7cf061a1bcc6588d49155e17a4a9a400fa9f20036407905b2be60034007880f172a0174aa18545003e46a4336405dabe60034007880f0ea208241078065016e0172006c00f001a41f42d7910c80bb1e243ce401f932e003e03395f3101e469c037875104c20034805805d0c16203c8d3800d2ed2035c3a8806f20065de413090ad26561e2c34d87ef2436414c0738065256e40f48f880b71cf2057c1cc80ed001e377458b800109560ba470e801f1bd103b65be836d162d039e407869b234e2e54a3687bb169102de13094a32d2102be1f680652d2101be3a8880f0f4d0036006907c80a752a436d854515f1012ea998ade808b06c47ef402fac5a2c1a011cd4101f62ef2010c8c514ca58d200fc0451195005634c801f2f22486c010915b0d6e201c9cd880b28360074a8287e3004609f40a4848f091654ac369804b005e014c1b7801513e5012e245804b2a8e00c4109812680a7201c3b3841507a203c48b5402f92ee0b4c7be8f651f023e1c73e84ff0e2a33aa011c6990fc648ac9fe848b13e5008634c801f2436506cbc887e32ae600841ba93fd0db2123cbdc40218d32007c3f1979124360d0c81c838304fa0d4c02782130291007e00f845308ca28ac3f18699015e1ad400a90be803f1f8c631845308ca28ac66a8699099227cc0878bb8802b59941a94007803e0e2c19d835302463af400380152986008458b80a700be007432e8c51192209842cb87cb16c9007e003801529860e2c0108b17014e0cec02f87e306a63af40278123003a36946288c910f96007c5b18c870b2e465c7ec888f2b09007e12c838b06760d4c09180b6800f008c003838b06762a02003c38b005e091c011833b06a6001c00f402f80460e2c08d402380460e2c19d83530fc61f7c3f2838b00422c5c02f817d026e597c309802f065e09840a1402f8fc61f7c017402380421f943f187df29860e2c02f827106f64dac05f80c90046184cb2e802f972a1972011c1371cce0622010c38b0042008c5638021004642040be832a8043008419d8053277a04dc8fc87df0fc61972010c02102b20e2c011833b00de3fe422c91470fbe0dec000835302ce00740178d6f0bba03b2037c33b0fc60572010c02300be0e2c010806f23ba2144a17406f87160df4011835e805f00740a08d6e804301bc3f1838b067600840178a6906f900be03787df0fc60e2c08196c52986008c02f8377056a00bc4288e2d276605f4c518947003a1bd40739030805f0e2c011942e804300bc010406f87160cec1c19147048e36da011c33b00be008c214949b028e055c037815b0716396c1c182fd146259820adc06f004610a4a4d833b02b205440298ad880df008c03781470852526c19d805f0716056418d963b117246720abc1470852526c19d805f10a209c48ee838680df10a403781470852526c02f88b91cb5051e2148db70852008601580210716417c4f9847480df127424d827d111d008e03784350866008c016802f06760e2c63d8a9b094203044288a8680df0e2c03741418dda1bd432e8b9516d501be5438851018201bc24d40078f821a8c00341398c86420a09ac573091253fa096c3c72485049611f84f681ff034c20940d987da58f400940d789424d2c28680cd01825562069c0d3251102c640487f6803f091c02789da8013007c00440118732004203cc741042e603c03c40a9872a004204ac40d065d01fe6d480d680fb3d5c1468f8880f7263c5ca96f680f3233c4cf406b8ea206a4aee843b0d365b340ee80fe80d31f2c8fb4045812a00744d3806912ce051c04a86f3143a01ac4de8fe10dfe1c245138a1913d2174c5ca804512e501ae382809480d302a403f807b00d6228c43d806900f201f4058813900d226b49428984816328140a340a980fe01ac451814700d201e403e864512be)))) (q (q (ReplayFast.packedGroup 6 0x2060028d3a80eb00146a94073800a307a032c0051a3d01560028af280a70014559404d800a2c9201ac00515c500ce0028b348047001468d401d800a35d200cc00517a9003e1a187c4800b0014130800e800b0014007c0191f890016029802300e6003c5988419004601cc0078b310e46014c00c80050de61c14378828112ca01345358c451a2235143a386330ff60efc01a400f80ea008c02a8649003201cc00e800f0d361d2c02987e90286099412e8065006602fc05180810646278a040c351157501d6039801d0046003c029841880ab1fa400e8023001e206c039874b2805014e029802304c2024c08e405380aa014c025802280ab00740a2802280a7007401180731e26043c080404582c60bfa01ec25d1b6e00b601680a11fb1009ebaa88171945008e00e8023003200140138b952211009e0118261004e006412e82650f9e050c00280d50de60c4c00c800518ea2abc5e58d4915062562013c02304ba0994039869b0e96050c00480310142282417140238032001407c8c111ab2029c0544019807a00740428023068a00f400e80850046006401380450c1a02aa022c03d003a008c40c815a8047009c00c801d007a01cc02980450045014e07c8b1d147a02a407a8bea804f01cc013874d003213bc24a402780e6015403a802700a6033c3a691ab067a01f457c84ef06c6023a03ec6a1067a1f8484a4075807a01cc02a83e102a501560398053007a007400c858500aa056c32781a080ab007401e807301f2021402983f3024e1d345998487054d014e35080bf01920ab459e401980e6006415486a106d60cf412f825914a9006601e8073003a021402989a30031014e039874f00a63b9401e80f91622358c67285531a81014e01e807300a61dc47894053807a03e400e80730e9e02143508ec313821ca4149978d09ea014c3f086db00ea01543af80a9025208dc9058c4280eb007401e80530f7603e409380730d421d3c39484f309ea27041518ec30fd2190ca01881b044a068c06780911ee9014e03986a1003a2704bc686d8808b03e467285531ac500f613280730e96050c03a825d0062294413089911b7a02644f88081247e011454591f10efa1deca8289df2a8e1a844ed9711007a014c04a8973001200c4002832f1a4e0fb41a896ef02d605cc7318a5d00f902563a58075006218f4772811b065e2b9c0674053828604140d6861b06a6033c406809515ce1fa4004881a808b245439281b13066014c022408184c2050ca82807304ca1d2c03a825d0062277c5288dbd013226449da843d2e2200f4b9b86db099600244f8826514a209741308005065e597c1a8811320922b547d28de31316297201ec0730e961a84ab48efd0ee24974b668249085600c40a195051b7a00f2023c0470141015e82784da80972cac596400580e6050c086869b0096001402b8b6b102e444401787ef16fe61640674057821a012c095808100ae19bc18b4081821a04ac22e80578aa62c9a002c01d021a04ac337805716d61bac076887516c2009459b843d0132179443480051685015e582814f159a043434d874b009604ac3e3806b2836015c8199547149610f459b8b27042e020404185e501fd053e130810c823b57744ef811c822727cc70481b1029e4b72025c10d009611b40a140d58ffe23d2025c0f916b22bd40258a4b04c203541df8acc81ab0984569812b0cde009459b8acd0bca00d439d87410e8e2d9c5b58113164d012e07c81b500960b141e0826115dd012e07c8b5902562b4c0258b6b166e17940da866f004a00d40a1826101aa26a2025cb3701f22d6409585e521ce1e2c3378025006a1cfc0259505028500d601a86c2809703e458f8261109d003e039869b001e40cc025412b81f22d6400e80730286098412e869b169e04ac5ca8b6b166e1bac43a8b0116c210f403284991496262c5a1410d96b203e607c801d021a2c1ca338f2c82bb192c68340c7893e406492e40878eb622c41548087018e042452b84e90ee6151a0a2c14500e502be301976080cb114c4ef89f2809701ac057403d8e964abcb9b803d09e60194156804b0f39056e583812682af1764008401786aa005c6b74153961e4a2207fc01f1b1d00e619e80ff0072263c5d182a92562096412f869c8297190c0d491c31dda3bdc36282a102961984112965507cd05360158ec081ff018440f8289027d03ee1ca80fe813b03ec04e864f18fa04bca6181e3183e065445d8a331899052663e8b6d15660f14a0b828909de313441781490092206c28f925d1a7635bca4f8f11183e58bc19c835a82930a246268c7d078a1d6c558935106823c4460f414785323c420a1c007001d050619d97870712465caa640c78e9e5c641548087126a031a007c073010a00443848703001e2daa042c0730fd20212093c0a91821046e33181ad0925012e34d874b2d9a20ac404921b102e2e54354804b0362287cb6e92dd20f619b204cc74b220e0262087c3272ea2172c154889f25122f840ea833d07bd040e21e844125c6004207dc2110b7103c62a8801081db1c0c026801081cf04dc25f40d58ea240cca82845d0d3628fc0a640b7a5160aa4b1e80d91b9d02a65838c7101521ae47e240a980e602a405b83d71e2502de5838aab047601cc05480b71e260d5477e877111620a4c165988318863cfc7ea895f117a) (q (ReplayFast.packedGroup 6 0x1943e58093061a049c79340298146023c00c80650c6e00a40bc809300d6049c0d180d6800701bc0018747003100a601489df0141000e001808e80f71d0c047406f8006023c02bc743005709840bc4003810e00ac457800302f21cdc00e809d029100ae00181790e8a0062001c00300de098401080890d3600aa00bc047002d000e13080032bf60662001c07b00fa01bc08a80e3030e2c84001859700ae53a2037c06f0113007439d81a0810f01ec048407d972a0242037c07b01222e549db86130bba01f49db800700be041c368806f02da1b340438f6104de01ca043d3b702b501f65ca93b70c261774130839f018e001c02f86d1021e026403783ed02da3d5c7dc826f0322035203dc73d02f2098403d402b8ae200aa03dc78b03310186aa381a6807718acad9862680631d6c2c6401b808e28bc130817900c2007434a873701f2006c3e480a901360aec0298093008201d440288812512528c12f8293054a06540d88031129a27ec941841b00760222030c087008f0984017c02f02f1010602983c5012500bea3580a28043005c0d295dc802f005c010816d01221bbc0514021867a29fc00b809b20c205e43f5806100fa03e4017814f00421bec051402f867a57fc3f085710f8a1a945188e0880432dac04a82c30155005e19e801700421f8492e85d30d423bf43e280072f1a037a010c017005e010200bd061002e2e54462807b008e0084020c04102d9011e0bc809b00be05140a78058802f007419e804714fe05e434a814320c257fc3f08017119206b421e8571247a02e424885ff09ad02e60cb8164808f005c19e906102da0104023800320720284016825d021604146db833d0b6a39dc9c64047803a028c023873b0031011e0a780f900e20194029801901263d7cae74041835205e200bc05f008e05e40b5805f102e011c05c80172a8e03ea00bc817067a1d4ca63801703162b8402040218fc20cf4830802080b3007407c80588373205c59141ad8d62251446b80a30032024c024911483531ba405141a781060cbc08e8d851e4d0696052874b001d068ea61810e8343098400c4121877a024a075c0a50152003c3a595dc80d702a403580a4817f0c4446b88ab017d033e16180a2814b003c054880b014902fe97d8956814b06a419e89d30775017618883bb076e0a4c1e4957e801f06a4321880d001e03ac052805d081202fc3e18579076e0eec01882f9154102fe321840900ba189c34280ce814b190c05480a5179a18aa052c00f01d6593c321880d0152048431390510d0a07845a881a30776068450f80bf0149068ea5d904d09d62754506412181522f32075c6430152198431394ab0f8613cc81c400f8c8602a4aee80eb001e13cca55862b0a8a23fa075d74d07760ee43e09808801f190c05495dd0812017400780cf96a20484018400f8c86003ca558203233d003e05495dd01d6190c204805d019e02f45858cc7143e00c4b1e92110cce15e4393800f15f1033e067876d0402169c31340eb84461862054c1a9015103160b48178815302a4324833d2946097c06283bb01d60a842bb862b0c4e13c410782252caa033a054c1a3035202a400d94a2834729bc04741a187760ee410792f881530244053c55300e9013605380a9062a01320abc157081d066600c8741012103860cb80a281b3036456e8c130df6302a06cc0d90dde1ba460740d996d61b8c56d402b89de1904145862b0c4a00acbcd406f801a028a017c69b0ae2003c3a896cd0d6e066422e8453143e02840d88a0d077600bcb1e83c701b201bc316862727e63cfa017c817031600bc070400f8fca003a0a5c0750296023a0ccc00d02da066405140ed894a03b2008c4af0021067e2588010833b12ec008419b898a00420ccc6f50021065e38080108327130c008419188fa00420c7c7070021060e3a281828113149c044418d877a48720c5c8171f5d06261de8a5882bb18d40ae4099813227d2061c00d0185061e006802882cb026c0b241838786062a0aec3c5039904463fd897482130214094829507520406003810e81f7205c02f859501f628d47998b7e816f04dc5cc409b816e3b4c04d40b780a618e4032409b80ea18d4029408780364a2a038c05f009100e6268832b0021006e0c18039030e22bc3aa80b701ce04240808087022229bc00d80710b09006e1b1809b0a1e00c40ae8105003504063aa8329261d02de01c8ebd115e1d5408080b68297153c0084039915e052c0c38a2f079209843f5825904be0cf41dd88af0d3a00e407c817a830f0aa40c1c01d0ff228bc1e488af04c205e43e48737029605ee03a8093149e014a00bc7770f390016002801682f300146b24039800a00e204ec00501390526002814882e700144a54171800a23e203dc00500f5038e00280e280930014024416d800a35ba0b5c00516b905a60028a4482cf00145a34165800a110a0afc0051445056e002880082a70014363414f800a05920a2c00504e904fe002813e80c300140304143800a2f3a095c00504fd04a6002843e824f0014853411d800a25da08dc00526a1044e0028ba2821f0014b17410d800a5a5a07cc0052b6903d60028a2881db00142f640d5800a2ffa055c00518f102a60028c54814f001467740a3800a2db204ac00517a5024e0028c7c812300146bb408f800a33c2042c0051899) (ReplayFast.packedGroup 6 0x418c42980970c3e1a3a002c0050032000c00b864d04b2294c1f88010803b005c001825914a6418a002c00320c200740b68005010100760018017027a0aec505847b0056001c01688c9156a05e415d8003014a1934005929b227647d4b1394811b4a10f48be928f243e065400e933f127a43bc084402d8006282c8309679027a1934bb0818503ca15a47ca808d0ad6053489d91d7194e45ca015d0f7000500160018017027a05e43a2800b014a04a415d81270d26064407380af119200143dd97d1087a059c38c4017801e023c00b802d145e002c00181790f92005c00d812700ae00ac0bd402d802e003c014c0230016006c0058153027e026c001802900573af408740298016049c0bc87c902363fda011c00b0125005e00780170032002c0bc87c900a6018404740218f9225844a084c71e4e1c6499f80e50d2e226a00bc017001e044c005814f013605e40018093011e014c00c8083004e0164010816d0d26486435895e909ba250c1fc863f0ad6008a013c0530032023c041800b012605e43e48003087a040c02480251e4e0c340514025800618fc2b58a1b003e163a00bc00f0226002c0a7809b02f2000c00b8093011e014c00c8083004a10f4081807500924d04467882d10f6045c0ae402582f20164010816a804721fc54f862a8043020c92e8efd09ba0a4c48080b2802f003c005814f0126023c029809100320c4407983fa802b002c080400f82f2000c07380e080170c7c0014005800602d41a640038006206405180050dde05b4001805f0df605e4a8280a7011d00260649070800b0244005800300be22bc016800504ba0994693400581460244005800f002e00240398003102e005c57d805f000a3ccc8df4009802e00240028072801300540018817002e2bec02f8f332486000400488af005a012c512871f126e3bf4092810d1ed60a3c3168dfd099a2ad2004c00300be22bc00b802d102e2bec00a802502e205cc2428009000a27cc79987eb237e0f24512893702be3bf419c93710039005e00a800300be205c4579755005a005c24294c3200e148c0bc9789004e16540778f3300dd005e001975500be22bc051801702f25e2401383e50dd205b40a08f3311ee011200bc00300be22bc01e40158006017c00485ff006e000c457805f0bfe00247ec80150f861ef44f6923d09b50056001805f02f217fc00a80cb237e082c248816a802b000c02f88af0096205c1a985230b2a415c1268133290203f47ec80210bfe06e420b86bb02ea0054248848d171a46fc09296b711ee51dc4058628802b000c26c805e801f0244001805f0c7a3f32005c3950007003c04880650046014c04987cb0046026c0078003078a00a40198047002e0cbc08e800b0146432c03f83511b25002e1e480a3294600ac94482af001e011c08e832f067a0f14011809b0006020400c80350d3600540b68a6900160e2c98280730fce09bc0368d9d1d9a3d042ce840e801736a40054015801e011c94482af294604741978023013600540268107260a01cc9ce8081000606040ab8db302fe364a026c1b1080100560038db7071600547ec4033878a000c0938f0f119e00cc051838b009a1bbc0b6404d800e005401ac6fb02f100ce08788cd014500a6011809b000600a43e583c5024e3c3c4678f25021e23341fe8055006a06dc0884029822e0f143e5802b0046026c0078047002e0cf4b62832f023a0e2c083804d0f6600a46ce803301460064039805d017e09bc98281af123205b46ca859d06b216046d6963d25fe3084b9b82c9018901365bc8018806736746da80a3003201cc02e826f260a18840b68d950d420d646d694c5213900ae049802300a600ac0328033003a1f2c011809b02a6027c46787f90006023c05190cb282a1bec1e4810f009205e40c7889701b900ce03287cb000600743fc80230136003c023814f019e0062015c065001e008c00187cb003a1fe404d80930082014c01580850066011c00c40338ff20c4414a85548057024c3e5804700320c442aa82930f96576c99c4023a986008c07580848047024c039802b00d200941de839d021e003c0978853032a261c45e88cf07f6013431b8023031200ca034c39d07da043c0078643000601a4097800300d609843f5406b877a1fec088957d229100ae1ce83ed021e003c001802b013a01a608e832f159500ae0128a73001e047400c80a3031a395c8f6816d003a0a4c35083608053049c0108080801f003c00d8085001e09840bc8065005600a404784ef24ba05aa015c0290f96003c001802b087a01a404787550c8214642758f1080d3006c093810f145e023ca15817a8057003c51780250006048402c4029801e00ac014801d001e006c093800301260ef403488c1035205b477e8293028e3f5403940298126003c1308179077a24fa007c029118a006403880f9012600a40358753004a000c03280a30f96253c09d88cf222a012400781a280e300a41eb80a3012600a4035816d00e21ba40bc407180ca0064012875300064edc0388c99119e02b421e904280e340d49db80a300e24452037c6e902d901ae0a7806b025500a6014814f0146000c047809300320194029808300de0084aa3808100fa2e5403a80490bae445446780ff1ebd01f6047808301260c34032800302f205a458495e911561ec4034406f811e))) (q (ReplayFast.packedGroup 6 0x60018019001e006c0088009050e000402d8005002a300c134826b2b8600546a2800718d20c547bd978117062e0419a8b77065e0b2c7d1866d01a23c8c15d8f690a5a56ec8008fa0803700142fe8002802f001c5bb8220802300640078b60800b00440038005002d003e00386b9001e00140088e13003a006cb1d819d1f350076007801100121ae41438001000e008c00186b90036150c72887868037001c002801f1c25003e00185fd00061ae400480070036003c1cd8385003a1e1c1e385450a8627aa00ec003001e0e6c00486b9050e00040038015003a04b4011c6bd1f45007600186b90036003c00e978b00464c1431686290f760912011c01b001e007435c800700463e7c771859d1f41008e00180092f160e6c1e383f30946081c37340219dd63ed42ce8fb2803b000c1cd80090d720a1c0008007002a5ca43c0812d0045006e00186b9003618440018009000e00541cd83850f0e34ac1e385450039006e001801b0c22000c00486b9050e00040038015073604b469597290a82598c110401b802a003c695801b0cea19ec7d8401b80060e6c004800700423e8c00d8f2a8043002435c82870d7a000200ecfa10ce23e7a00dc20107e5003e30880028013000c00a80cd0036423418080010022570c308957b07da0074004800f00420094031940b004619c469540258006128c219978b01621892011c00100c6502c2ce89f88043000c00d80112b8600541f6861101920be419e92dd003a003c00496c5026606c4556957b2aa20c0417980cd0fee34cc00a880710121e6401187bb0c4a5e2c01040239a660054af280218df202ec1ae85d70ab235b200ec0033082004602f801107d9006e00180cd000e006c0028e13003a3e7c300819d033e3e6c9398f9c803f067c7ce401b8006001c0058015003639dc79186112af63e7c00f80c9000e00540048fa10ce634ac2ce859b1dc63e74982979d2f1618b200fc4390005006e0018007002a006c7d084390011007600380050326384a00dc00325d21f043de87c30c86001c32886250c4e2e4c7cd801b2af600140ce8e128037001c0978ead007e19440da801b260a5e2c77180f7023242847ce88632425006e00192e90f7a1f0c003812f1d5a06d42cc86011f3e17242bf811f25a6036c07640198006002c003957b002200141f680178336384a005c0670005001e00180670006002c003957b0006002c19d83c90fbe0e0400a837f26f64a240ac94c302aa05440d990891012091c9b595c5001228c49eb8628801b0e4c003400b8006005cb50800b003200343ed939b01861a64403825d04ca597c35b91071a4e10a436b400d8006002c00697df002e5a8400c89f52cbd00660018017155a3e94005800d2d4200541b9800504c217f400c8611065e378c4fa85d702de000200cc0030fb64e6c40382b68017005cb509883032e000c00b800b2af6305200bc0030022184400196c5009e0f24944824929460414008801714123624ad187f6802f000c1e494a317124c14807928901a60e14bc6801501b23bbc00b8b6b16b21b8c0018d331a92175c5568b2e802f0004146939c802709445b04005800a4f2c009813910a1004e00192ef0872004c00b87c30f7a1fc44048851017a3e5492b8626802f41ac0014013800610e497780110086048c0be8077306e1fd405e8f9510121eec0d986268023000c009801707325b1400893cb10a22ab4091817d0b2e00e4c2893d5006229da00bc00300f2000c00983992d8a013c00a8aad002221440be8f95306e1fd401c88090f764b3431240118336004400183990026385a00ad2ef0005004e0018399000610e4001833d2d8a013c02f8007020e00543ed84a12c760304428801301d1005691c897f1c72560c06581ab23e5003eb62816302c24c14045400bb1061ba4b5040058732000e002800308da002c5ca814b000a15bc001400b800600142b78003000a11b404780f10121001600180050c7e15ac00586090b1d002e001800b003a006400d801500a6005c04d81790f920104007808f0e86049c4bd887f0092001400f81c7022e5c9200fc023001e023c0bc8743002a005c04d800b00821f2400e80190036049c001863f0ad60014228846300924524087819500762bc40b5401d802a002c00b804900a6003c04780030576020c00e8025274e007c6c0802b1b0d007615d80150016005c024807500a6010404d8179001e023c3a180f500461f244bd914910fe009c1f485490041005e00a80530016010404d8179001e023c3a1800500461f24001802f1d964b8c1088017024e02144bd914910fe007400c8083098e0e840e44017802a014c007808f0006002c00d801901061914020809b02f21d0c011843d00b2060c4af8090802b000c87b80058052005c0938005002a003c0bc87c9001601ec0bd4017800600140078007027a00540428167000618fc011800f02f21f2404780730e8601aa002c005002e205400186450c0e1a22002c00f002e205400186450052002c00383ed288a00b48308015000a00cc2b6861f23ca3c2c303813714c23abc74681bf00a500ceb8080028053000c007800b0036584c02840178006002c00b801b001e584c05b40178066003c0018017005100ce00a8127001e04fc005802302f21f24016812b023a026c7fb402b82ee4b1a00bc1310462) (q (ReplayFast.packedGroup 2 0x1844abd87812c7a0f1c1f983ed20de0cd43c382072d8a0cf4c29903b024628c409a8d3300420044003801280236044504921a800f005405d835d0bae3e0c63a83151ad9000600180052aa2000c00c800f003634cc00880050012001c000801d155a18447cf80170bae3dec63083151a21007600195c30009) (ReplayFast.packedGroup 0 0x30732000c0068003000a55440018001000a003c0048aad0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42067 : (runProg 6 (evenMask 217) (s42067,get4 s42067 0) p42067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h40 h52 h63 h64 h69 h76 h82 h84 h90 h94 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s42067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 Z3183 62),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z739 71),Z4594,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,(R (R Z5480 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u76 Z2278 76),Z6821,(R u76 Z2278 76),(R u76 Z2278 76)⟩⟩,⟨⟨Z247,Z3458,Z247,Z247⟩,⟨(R Z964 u84 84),Z5005,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1788,Z5658,Z1788,Z1788⟩,⟨Z2486,Z6986,Z2486,Z2486⟩⟩,⟨⟨(R u1 Z402 1),Z3679,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1175 71),(R Z5124 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1934,Z5769,Z1934,Z1934⟩,⟨(R u52 Z2682 52),Z7303,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u76 Z589 76),Z3879,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨Z2157,Z6043,Z2157,Z2157⟩,⟨(R Z2873 u127 127),(R Z7691 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),(R (R Z4719 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1668 1),Z5509,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u109 Z2336 109),Z6849,(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨(R Z295 u69 69),Z3524,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1051,Z5037,Z1051,Z1051⟩,⟨Z1816,(R (R Z5692 u63 63) u127 127),Z1816,Z1816⟩,⟨(R u121 Z2544 121),Z7069,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u76 Z467 76),Z3726,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1212,(R Z5144 u84 84),Z1212,Z1212⟩,⟨Z1975,Z5796,Z1975,Z1975⟩,⟨Z2757,Z7443,Z2757,Z2757⟩⟩,⟨⟨Z628,(R Z4179 u84 84),Z628,Z628⟩,⟨Z1461,Z5265,Z1461,Z1461⟩,⟨Z2200,(R Z6411 u28 28),Z2200,Z2200⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7738 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z808,(R Z4915 u84 84),Z808,Z808⟩,⟨Z1724,Z5574,Z1724,Z1724⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6889,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3596,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1097 u18 18),(R Z5064 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u52 (R u40 Z1835 40) 52),Z5710,(R u52 (R u40 Z1835 40) 52),(R u52 (R u40 Z1835 40) 52)⟩,⟨Z2625,(R Z7192 u28 28),Z2625,Z2625⟩⟩,⟨⟨Z493,Z3780,Z493,Z493⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5163 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2021 71),(R (R Z5842 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2787 62),Z7585,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z663,Z4386,Z663,Z663⟩,⟨(R u62 Z1510 62),Z5300,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2232,Z6718,Z2232,Z2232⟩,⟨(R u121 Z2962 121),Z7793,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4973,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1752,(R (R Z5616 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u109 Z2429 109),Z6926,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u7 Z342 7),Z3641,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5099 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1894,Z5740,Z1894,Z1894⟩,⟨Z2665,Z7247,Z2665,Z2665⟩⟩,⟨⟨(R u76 Z573 76),Z3840,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1370,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1370,Z1370⟩,⟨(R u40 Z2055 40),Z5860,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2826,Z7614,Z2826,Z2826⟩⟩,⟨⟨(R Z702 u94 94),Z4487,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1582,Z5445,Z1582,Z1582⟩,⟨Z2250,(R Z6769 u28 28),Z2250,Z2250⟩,(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3202 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z4654,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,(R (R Z5493 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u76 Z2283 76),(R Z6829 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩⟩,⟨⟨Z270,Z3472,Z270,Z270⟩,⟨Z969,(R (R Z5011 u63 63) u127 127),Z969,Z969⟩,⟨Z1793,(R (R Z5662 u63 63) u127 127),Z1793,Z1793⟩,⟨(R Z2501 u104 104),(R Z6998 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u65 Z422 65),Z3692,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1189,(R Z5128 u84 84),Z1189,Z1189⟩,⟨(R u40 Z1940 40),(R (R Z5773 u63 63) u127 127),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u52 Z2686 52),(R Z7361 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u76 Z593 76),Z4082,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 Z1421 90),Z5247,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2173,Z6067,Z2173,Z2173⟩,⟨(R Z2877 u127 127),Z7701,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3326,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z791 76),(R (R Z4729 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1689 65),(R (R Z5520 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6859,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3533,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,Z5044,Z1058,Z1058⟩,⟨Z1820,Z5696,Z1820,Z1820⟩,⟨(R u121 Z2551 121),(R Z7118 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z473,Z3750,Z473,Z473⟩,⟨Z1224,(R Z5148 u84 84),Z1224,Z1224⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5800,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2766 u125 125),(R Z7450 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u109 Z635 109),Z4206,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1471,Z5270,Z1471,Z1471⟩,⟨Z2213,(R Z6495 u28 28),Z2213,Z2213⟩,⟨(R u57 Z2938 57),(R Z7750 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z4919 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1735,Z5581,Z1735,Z1735⟩,⟨(R u126 Z2390 126),Z6893,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z330 71),Z3611,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1102 u18 18),(R Z5070 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1846,Z5714,Z1846,Z1846⟩,⟨Z2651,Z7198,Z2651,Z2651⟩⟩,⟨⟨(R Z517 u12 12),Z3799,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5174 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u40 Z2032 40),(R (R Z5846 u63 63) u127 127),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u126 Z2800 126),(R Z7590 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z676,Z4421,Z676,Z676⟩,⟨Z1553,Z5304,Z1553,Z1553⟩,⟨Z2236,Z6723,Z2236,Z2236⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7829,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3428,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z919,Z4979,Z919,Z919⟩,⟨Z1756,Z5633,Z1756,Z1756⟩,⟨(R u109 Z2438 109),Z6942,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u71 Z362 71),Z3647,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5104 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1900,Z5747,Z1900,Z1900⟩,⟨(R u52 Z2670 52),(R Z7253 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u76 Z577 76),Z3860,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1375,(R Z5190 u84 84),Z1375,Z1375⟩,⟨(R u121 Z2112 121),(R (R Z5865 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2848,(R Z7643 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4511 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,(R (R Z5453 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2259,(R Z6783 u28 28),Z2259,Z2259⟩,Z3071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u126 Z3302 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,(R (R Z4670 u63 63) u127 127),Z758,Z758⟩,⟨(R Z1653 u94 94),(R (R Z5498 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u76 Z2288 76),Z6835,(R u76 Z2288 76),(R u76 Z2288 76)⟩⟩,⟨⟨Z287,Z3501,Z287,Z287⟩,⟨(R u52 Z989 52),Z5016,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1799,Z5670,Z1799,Z1799⟩,⟨(R Z2506 u104 104),Z7006,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u65 Z430 65),Z3708,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R Z5134 u84 84),Z1197,Z1197⟩,⟨Z1959,Z5780,Z1959,Z1959⟩,⟨Z2719,Z7417,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4118 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1427,Z5254,Z1427,Z1427⟩,⟨(R Z2185 u122 122),Z6099,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u52 Z2885 52),Z7711,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3341,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z797 76),(R Z4906 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1698 65),Z5549,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2360 62),Z6866,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u7 Z309 7),Z3547,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1070 u69 69),(R (R Z5055 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u40 Z1825 40),(R (R Z5701 u63 63) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2585 u18 18),Z7154,(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨(R u76 Z479 76),Z3756,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1231 u84 84),(R Z5153 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u7 Z1992 7),Z5808,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2771 u125 125),Z7457,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4251 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1487,(R (R Z5276 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2221,Z6511,Z2221,Z2221⟩,⟨(R u57 Z2942 57),(R Z7763 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3386,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),Z4925,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1740,Z5596,Z1740,Z1740⟩,⟨Z2401,Z6898,Z2401,Z2401⟩⟩,⟨⟨Z334,Z3616,Z334,Z334⟩,⟨(R u82 Z1114 82),(R Z5089 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5722,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2657,Z7219,Z2657,Z2657⟩⟩,⟨⟨(R u76 Z522 76),Z3820,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5178 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u40 Z2042 40),(R (R Z5851 u63 63) u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 Z2809 126),(R Z7596 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z680,Z4443,Z680,Z680⟩,⟨Z1559,(R (R Z5309 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2240,Z6741,Z2240,Z2240⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3445,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z935,Z4991,Z935,Z935⟩,⟨Z1760,(R (R Z5642 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u40 Z2459 40),Z6963,(R u40 Z2459 40),(R u40 Z2459 40)⟩⟩,⟨⟨(R u71 Z368 71),Z3663,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5112 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u109 Z1908 109),(R (R Z5752 u63 63) u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u52 Z2674 52),Z7261,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u76 Z581 76),Z3866,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1379,Z5219,Z1379,Z1379⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5869,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2852,Z7657,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z716 7),Z4554,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1603 u127 127),Z5464,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2268 u12 12),Z6809,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u126 Z3306 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z779 u12 12),(R (R Z4691 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1658 u94 94),(R (R Z5505 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6842 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z291,Z3517,Z291,Z291⟩,⟨Z1044,Z5022,Z1044,Z1044⟩,⟨Z1808,Z5678,Z1808,Z1808⟩,⟨(R u121 Z2535 121),Z7040,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3715,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1205,(R Z5138 u84 84),Z1205,Z1205⟩,⟨(R Z1971 u104 104),(R (R Z5785 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2744,(R Z7434 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R Z621 u45 45),(R Z4162 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5258,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2189,Z6299,Z2189,Z2189⟩,⟨Z2908,Z7729,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z801 76),(R Z4910 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1704 65),(R (R Z5558 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2367 62),Z6884,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3579,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1075 u69 69),(R Z5060 u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u52 (R u40 Z1830 40) 52),Z5705,(R u52 (R u40 Z1830 40) 52),(R u52 (R u40 Z1830 40) 52)⟩,⟨Z2613,Z7179,Z2613,Z2613⟩⟩,⟨⟨(R u90 Z483 90),Z3762,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u57 Z1248 57),(R Z5158 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1997 7),(R (R Z5815 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2780 62),(R Z7568 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z654,Z4343,Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),Z5294,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2225,Z6607,Z2225,Z2225⟩,⟨(R u121 Z2955 121),Z7778,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R Z4936 u63 63) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1746,Z5608,Z1746,Z1746⟩,⟨(R Z2423 u45 45),Z6908,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3620,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1129,(R Z5095 u84 84),Z1129,Z1129⟩,⟨(R (R Z1869 u104 104) u116 116),Z5736,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2661 u116 116),Z7239,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u76 Z529 76),Z3824,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1358,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1358,Z1358⟩,⟨(R u40 Z2051 40),(R (R Z5856 u63 63) u127 127),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u126 Z2816 126),Z7602,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z693,Z4477,Z693,Z693⟩,⟨(R Z1578 u63 63),Z5428,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2244,Z6755,Z2244,Z2244⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3451,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z942,Z4999,Z942,Z942⟩,⟨Z1764,Z5650,Z1764,Z1764⟩,⟨(R u40 Z2469 40),Z6975,(R u40 Z2469 40),(R u40 Z2469 40)⟩⟩,⟨⟨(R u1 Z392 1),Z3671,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R Z5117 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1924,Z5758,Z1924,Z1924⟩,⟨(R u52 Z2678 52),Z7289,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u76 Z585 76),Z3875,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1386,Z5232,Z1386,Z1386⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6029,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2858,Z7684,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z723 7),Z4579,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R (R Z5472 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2273,Z6815,Z2273,Z2273⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 Z3193 62),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),Z4602,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,Z5489,Z1638,Z1638⟩,⟨Z2279,Z6822,Z2279,Z2279⟩⟩,⟨⟨Z267,Z3469,Z267,Z267⟩,⟨(R Z966 u84 84),Z5006,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1790,Z5659,Z1790,Z1790⟩,⟨Z2487,Z6988,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z415 65),Z3689,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5125 u84 84),Z1182,Z1182⟩,⟨(R u40 Z1935 40),Z5770,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u52 Z2683 52),(R Z7322 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u76 Z590 76),Z3881,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1391,Z5244,Z1391,Z1391⟩,⟨Z2159,Z6051,Z2159,Z2159⟩,⟨Z2874,(R Z7693 u28 28),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3320,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,Z4722,Z787,Z787⟩,⟨(R u1 Z1669 1),Z5515,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u109 Z2339 109),Z6852,(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨(R Z296 u69 69),Z3528,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1053,Z5039,Z1053,Z1053⟩,⟨Z1817,Z5693,Z1817,Z1817⟩,⟨(R u121 Z2547 121),(R Z7072 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z3727,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1217,(R Z5145 u84 84),Z1217,Z1217⟩,⟨(R Z1976 u104 104),Z5797,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2758,(R Z7444 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u109 Z629 109),(R Z4182 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1464,Z5266,Z1464,Z1464⟩,⟨Z2207,Z6419,Z2207,Z2207⟩,⟨(R Z2928 u104 104),(R Z7740 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,(R Z4916 u84 84),Z811,Z811⟩,⟨Z1726,(R (R Z5576 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6890,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z3606,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1098 u18 18),(R Z5067 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u40 Z1836 40),Z5711,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2629,Z7193,Z2629,Z2629⟩⟩,⟨⟨Z512,Z3782,Z512,Z512⟩,⟨(R u121 Z1274 121),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),Z5843,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2789 62),Z7587,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z664,Z4411,Z664,Z664⟩,⟨(R u62 Z1515 62),Z5301,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2233,Z6720,Z2233,Z2233⟩,⟨(R u121 Z2963 121),Z7799,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3424,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z909 82),Z4976,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1753,Z5618,Z1753,Z1753⟩,⟨(R u109 Z2431 109),Z6928,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3642,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1141 7),(R Z5100 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1895 u45 45),Z5741,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u52 Z2667 52),(R Z7248 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u76 Z574 76),Z3854,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1372,(R Z5187 u84 84),Z1372,Z1372⟩,⟨(R u40 Z2056 40),(R (R Z5861 u63 63) u127 127),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2829,Z7622,Z2829,Z2829⟩⟩,⟨⟨(R Z703 u94 94),Z4506,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1584,Z5447,Z1584,Z1584⟩,⟨Z2253,Z6772,Z2253,Z2253⟩,(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3207 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z748 71),Z4663,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1642,Z5494,Z1642,Z1642⟩,⟨(R u76 Z2284 76),Z6830,(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨Z271,Z3475,Z271,Z271⟩,⟨Z976,Z5012,Z976,Z976⟩,⟨Z1794,Z5663,Z1794,Z1794⟩,⟨(R Z2502 u104 104),(R Z7000 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u65 Z424 65),Z3694,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,(R Z5131 u84 84),Z1191,Z1191⟩,⟨Z1949,Z5776,Z1949,Z1949⟩,⟨(R u52 Z2687 52),Z7363,(R u52 Z2687 52),(R u52 Z2687 52)⟩⟩,⟨⟨(R u76 Z594 76),Z4086,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5248,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2177,Z6071,Z2177,Z2177⟩,⟨Z2878,Z7702,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z794,(R (R Z4730 u63 63) u127 127),Z794,Z794⟩,⟨(R u65 Z1692 65),(R (R Z5531 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6860,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3534,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R (R Z5046 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1822,(R (R Z5697 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2556,Z7127,Z2556,Z2556⟩⟩,⟨⟨(R u90 Z476 90),Z3752,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1228,(R Z5150 u84 84),Z1228,Z1228⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5801 u63 63) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2767 u125 125),(R Z7452 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z637,Z4211,Z637,Z637⟩,⟨Z1472,Z5273,Z1472,Z1472⟩,⟨Z2216,Z6497,Z2216,Z2216⟩,⟨(R u57 Z2939 57),(R Z7751 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3382,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1736,(R (R Z5583 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u126 Z2391 126),Z6894,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z331 71),Z3613,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u82 Z1103 82),(R Z5071 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1848,Z5715,Z1848,Z1848⟩,⟨Z2652,Z7201,Z2652,Z2652⟩⟩,⟨⟨(R Z518 u12 12),Z3801,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5175 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u40 Z2035 40),Z5847,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z2803 126),(R Z7591 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z677,Z4423,Z677,Z677⟩,⟨Z1554,(R (R Z5306 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2237,Z6724,Z2237,Z2237⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7837,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3430,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z922,Z4988,Z922,Z922⟩,⟨Z1757,(R (R Z5637 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u109 Z2440 109),Z6960,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u71 Z363 71),Z3649,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5105 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u109 Z1902 109),Z5748,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u52 Z2671 52),(R Z7256 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u76 Z578 76),Z3861,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1376,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1376,Z1376⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5866,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z2849 u63 63),(R Z7648 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z710 7),Z4546,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1600,Z5458,Z1600,Z1600⟩,⟨(R Z2264 u12 12),Z6786,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u126 Z3303 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z761,(R (R Z4671 u63 63) u127 127),Z761,Z761⟩,⟨(R Z1654 u94 94),Z5500,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2289,(R Z6839 u28 28),Z2289,Z2289⟩⟩,⟨⟨Z288,Z3503,Z288,Z288⟩,⟨Z1023,Z5018,Z1023,Z1023⟩,⟨Z1802,(R (R Z5671 u63 63) u127 127),Z1802,Z1802⟩,⟨(R u57 Z2509 57),Z7016,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3710,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1199,(R Z5135 u84 84),Z1199,Z1199⟩,⟨Z1960,(R (R Z5782 u63 63) u127 127),Z1960,Z1960⟩,⟨Z2729,Z7420,Z2729,Z2729⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4119 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1430 76),Z5255,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2186 u122 122),Z6127,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u40 Z2888 40),Z7714,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨Z798,(R Z4907 u84 84),Z798,Z798⟩,⟨(R u65 Z1700 65),(R (R Z5550 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2362 62),Z6870,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3550,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1072 u69 69),(R (R Z5056 u63 63) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1827,Z5702,Z1827,Z1827⟩,⟨(R u82 Z2596 82),Z7173,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z3757,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1232,(R Z5154 u84 84),Z1232,Z1232⟩,⟨(R u7 Z1993 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2772,Z7470,Z2772,Z2772⟩⟩,⟨⟨(R Z646 u69 69),Z4330,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1490,Z5278,Z1490,Z1490⟩,⟨Z2222,Z6519,Z2222,Z2222⟩,⟨(R u57 Z2943 57),(R Z7765 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3388,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u65 Z853 65),Z4931,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,(R (R Z5597 u63 63) u127 127),Z1741,Z1741⟩,⟨Z2406,Z6900,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z335 7),Z3617,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u82 Z1115 82),(R Z5091 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1866 u104 104),Z5732,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2658,Z7229,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z523 76),Z3821,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5179 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u40 Z2044 40),(R (R Z5852 u63 63) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z2812 126),Z7598,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z683,Z4462,Z683,Z683⟩,⟨Z1564,Z5310,Z1564,Z1564⟩,⟨Z2241,Z6744,Z2241,Z2241⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3446,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z938,Z4995,Z938,Z938⟩,⟨Z1761,Z5644,Z1761,Z1761⟩,⟨Z2461,Z6965,Z2461,Z2461⟩⟩,⟨⟨(R Z386 u104 104),Z3665,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1163 71),(R Z5113 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u109 Z1911 109),Z5754,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u52 Z2675 52),Z7264,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u76 Z582 76),Z3868,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1381,(R (R Z5221 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u121 Z2123 121),(R (R Z5870 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2854,Z7667,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z719 7),Z4562,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1604 u127 127),Z5466,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2270,Z6810,Z2270,Z2270⟩,(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3315 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z780 u12 12),(R (R Z4706 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1659,Z5506,Z1659,Z1659⟩,⟨(R u109 Z2330 109),(R Z6844 u28 28),(R u109 Z2330 109),(R u109 Z2330 109)⟩⟩,⟨⟨Z292,Z3519,Z292,Z292⟩,⟨Z1046,Z5026,Z1046,Z1046⟩,⟨Z1813,(R (R Z5679 u63 63) u127 127),Z1813,Z1813⟩,⟨(R u121 Z2538 121),Z7044,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z462 u12 12),Z3716,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1206,(R Z5139 u84 84),Z1206,Z1206⟩,⟨(R Z1972 u104 104),Z5786,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2748,Z7437,Z2748,Z2748⟩⟩,⟨⟨(R Z623 u45 45),(R Z4170 u84 84),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u76 Z1439 76),Z5261,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2194,Z6319,Z2194,Z2194⟩,⟨Z2913,(R Z7733 u28 28),Z2913,Z2913⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z802 76),(R Z4911 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1706,Z5569,Z1706,Z1706⟩,⟨(R u62 Z2368 62),Z6885,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 Z319 71),Z3589,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,(R Z5061 u84 84),Z1076,Z1076⟩,⟨(R u40 Z1831 40),(R (R Z5706 u63 63) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u52 Z2619 52),Z7189,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5160 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2016 71),(R (R Z5816 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2781 62),(R Z7578 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z655,(R (R Z4366 u63 63) u127 127),Z655,Z655⟩,⟨(R (R Z1498 u94 94) u125 125),Z5296,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2226,Z6615,Z2226,Z2226⟩,⟨(R u121 Z2956 121),Z7781,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z897 82),Z4960,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1749,Z5610,Z1749,Z1749⟩,⟨(R (R Z2425 u45 45) u63 63),Z6916,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z3632,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5096 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5737 u63 63) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2662 u116 116),Z7241,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z535,Z3825,Z535,Z535⟩,⟨(R Z1363 u28 28),(R Z5183 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u40 Z2052 40),Z5857,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z2818 126),Z7608,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z696,Z4478,Z696,Z696⟩,⟨(R Z1579 u63 63),Z5431,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2245,Z6756,Z2245,Z2245⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3452,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z5000,Z943,Z943⟩,⟨Z1765,(R (R Z5651 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u40 Z2472 40),Z6976,(R u40 Z2472 40),(R u40 Z2472 40)⟩⟩,⟨⟨(R u1 Z395 1),Z3672,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1171 71),(R Z5118 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z1925 40),Z5759,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u52 Z2679 52),Z7294,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u76 Z586 76),Z3876,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1387,Z5233,Z1387,Z1387⟩,⟨Z2136,Z6031,Z2136,Z2136⟩,⟨Z2863,(R Z7688 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z725 7),Z4582,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5474,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u76 Z2275 76),Z6817,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u62 Z3194 62) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4614,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,Z5491,Z1639,Z1639⟩,⟨Z2280,Z6825,Z2280,Z2280⟩⟩,⟨⟨Z268,Z3470,Z268,Z268⟩,⟨(R Z967 u84 84),Z5009,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,Z5660,Z1791,Z1791⟩,⟨Z2490,Z6991,Z2490,Z2490⟩⟩,⟨⟨(R u65 Z418 65),Z3690,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1183,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1183,Z1183⟩,⟨(R u40 Z1936 40),Z5771,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u52 Z2684 52),(R Z7343 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u76 Z591 76),Z4055,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1392,Z5245,Z1392,Z1392⟩,⟨Z2162,Z6059,Z2162,Z2162⟩,⟨(R Z2875 u127 127),(R Z7694 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,(R (R Z4726 u63 63) u127 127),Z788,Z788⟩,⟨(R u1 Z1672 1),Z5518,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6853,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩⟩,⟨⟨(R Z297 u69 69),Z3530,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1054,Z5040,Z1054,Z1054⟩,⟨Z1818,Z5694,Z1818,Z1818⟩,⟨(R u121 Z2548 121),Z7078,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u76 Z470 76),Z3729,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1222,(R Z5146 u84 84),Z1222,Z1222⟩,⟨Z1977,Z5798,Z1977,Z1977⟩,⟨Z2761,(R Z7446 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z631,(R (R (R Z4186 u63 63) u84 84) u127 127),Z631,Z631⟩,⟨Z1469,(R (R Z5267 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2210,Z6463,Z2210,Z2210⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7741 u28 28),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3376,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u1 Z823 1),(R Z4917 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z5578,Z1729,Z1729⟩,⟨(R u126 Z2386 126),(R Z6891 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z328 71),Z3609,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1100,(R Z5068 u84 84),Z1100,Z1100⟩,⟨(R u52 (R u40 Z1837 40) 52),Z5712,(R u52 (R u40 Z1837 40) 52),(R u52 (R u40 Z1837 40) 52)⟩,⟨Z2632,Z7195,Z2632,Z2632⟩⟩,⟨⟨(R Z514 u12 12),Z3783,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5172 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),Z5844,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2790 62),(R Z7588 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z665,(R (R Z4418 u63 63) u127 127),Z665,Z665⟩,⟨(R u62 Z1516 62),(R (R Z5302 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2234,(R Z6721 u28 28),Z2234,Z2234⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7819,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3425,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4977,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1754,Z5622,Z1754,Z1754⟩,⟨Z2432,Z6933,Z2432,Z2432⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3644,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1143 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1897 u45 45),(R (R Z5742 u63 63) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u52 Z2668 52),(R Z7250 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u76 Z575 76),Z3858,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1373,(R Z5188 u84 84),Z1373,Z1373⟩,⟨(R u57 Z2086 57),(R (R Z5862 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2832,(R Z7633 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4509 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1585,Z5451,Z1585,Z1585⟩,⟨Z2254,Z6775,Z2254,Z2254⟩,(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z749 71),Z4666,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,Z5495,Z1650,Z1650⟩,⟨(R u76 Z2286 76),Z6831,(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩,⟨⟨Z284,Z3498,Z284,Z284⟩,⟨(R u52 Z977 52),Z5014,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1796,Z5665,Z1796,Z1796⟩,⟨(R Z2504 u104 104),Z7002,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u65 Z427 65),Z3696,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1193,(R Z5132 u84 84),Z1193,Z1193⟩,⟨Z1955,Z5777,Z1955,Z1955⟩,⟨(R u52 Z2689 52),(R Z7413 u28 28),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u76 Z595 76),Z4111,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u90 Z1424 90),Z5251,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2180,Z6075,Z2180,Z2180⟩,⟨(R u40 Z2881 40),Z7704,(R u40 Z2881 40),(R u40 Z2881 40)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z795 76),(R (R Z4731 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1694 65),(R (R Z5541 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6863,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z3545,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,Z5048,Z1064,Z1064⟩,⟨(R u40 Z1823 40),Z5699,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2560,(R Z7128 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u76 Z477 76),Z3753,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1229 u84 84),(R Z5151 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5804,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2769 u125 125),Z7454,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u109 Z638 109),Z4227,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1484,Z5274,Z1484,Z1484⟩,⟨Z2217,Z6499,Z2217,Z2217⟩,⟨(R u57 Z2940 57),(R Z7753 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4923,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1738,(R (R Z5586 u63 63) u127 127),Z1738,Z1738⟩,⟨(R u126 Z2393 126),Z6895,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z332 71),Z3614,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨Z1853,(R (R Z5716 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2655,Z7216,Z2655,Z2655⟩⟩,⟨⟨Z519,Z3806,Z519,Z519⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5176 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u40 Z2038 40),Z5848,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u126 Z2806 126),(R Z7593 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z678,Z4425,Z678,Z678⟩,⟨Z1555,Z5307,Z1555,Z1555⟩,⟨Z2238,Z6727,Z2238,Z2238⟩,⟨Z3018,Z7839,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z164,Z3441,Z164,Z164⟩,⟨Z924,Z4989,Z924,Z924⟩,⟨Z1758,Z5640,Z1758,Z1758⟩,⟨(R Z2452 u127 127),(R Z6961 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z3651,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z5106 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1903,(R (R Z5749 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u52 Z2672 52),Z7258,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u76 Z579 76),Z3863,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1377,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1377,Z1377⟩,⟨(R u121 Z2117 121),(R (R Z5867 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2850 u63 63),(R Z7651 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4550 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1601 u127 127),Z5461,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2266 u12 12),Z6806,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3304 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z768,Z4681,Z768,Z768⟩,⟨(R Z1655 u94 94),(R (R Z5502 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6840 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z289,Z3505,Z289,Z289⟩,⟨Z1032,Z5019,Z1032,Z1032⟩,⟨Z1803,Z5673,Z1803,Z1803⟩,⟨(R u57 Z2512 57),Z7021,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z436,Z3712,Z436,Z436⟩,⟨Z1200,(R Z5136 u84 84),Z1200,Z1200⟩,⟨Z1968,Z5783,Z1968,Z1968⟩,⟨Z2735,Z7423,Z2735,Z2735⟩⟩,⟨⟨Z599,(R Z4142 u84 84),Z599,Z599⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5256,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2187 u122 122),Z6191,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u52 (R u40 Z2890 40) 52),Z7717,(R u52 (R u40 Z2890 40) 52),(R u52 (R u40 Z2890 40) 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z799,(R Z4908 u84 84),Z799,Z799⟩,⟨(R u65 Z1701 65),Z5556,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2364 62),Z6878,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u7 Z315 7),Z3572,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1073 u69 69),(R Z5058 u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u52 Z1828 52),Z5703,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u82 Z2605 82),Z7175,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u76 Z481 76),Z3759,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1233 u84 84),(R Z5155 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u7 Z1995 7),Z5811,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2774 62),Z7475,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z652,Z4334,Z652,Z652⟩,⟨(R (R Z1495 u94 94) u125 125),Z5282,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2223,Z6523,Z2223,Z2223⟩,⟨(R u57 Z2947 57),(R Z7767 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨(R u65 Z854 65),Z4934,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,Z5606,Z1743,Z1743⟩,⟨Z2408,Z6906,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z336 7),Z3618,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u82 Z1121 82),(R Z5092 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5734,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2659,Z7232,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z525 76),Z3822,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,(R Z5180 u84 84),Z1341,Z1341⟩,⟨(R u40 Z2047 40),Z5854,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z2813 126),Z7599,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z687,(R (R Z4466 u63 63) u127 127),Z687,Z687⟩,⟨Z1574,(R (R Z5312 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2242,Z6751,Z2242,Z2242⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3447,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z940,Z4997,Z940,Z940⟩,⟨Z1762,(R (R Z5646 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u40 Z2463 40),Z6970,(R u40 Z2463 40),(R u40 Z2463 40)⟩⟩,⟨⟨Z387,Z3666,Z387,Z387⟩,⟨(R u71 Z1165 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u109 Z1914 109),Z5755,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u52 Z2676 52),Z7274,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u76 Z583 76),Z3873,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1384,Z5222,Z1384,Z1384⟩,⟨(R u121 Z2125 121),(R (R Z5871 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2855,Z7669,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z720 7),Z4570,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u127 127),Z5470,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2271,Z6811,Z2271,Z2271⟩,(R (R Z3121 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z782,(R (R Z4707 u63 63) u127 127),Z782,Z782⟩,⟨(R u1 Z1663 1),(R (R Z5507 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2332 109),(R Z6845 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩⟩,⟨⟨Z293,Z3521,Z293,Z293⟩,⟨Z1047,Z5027,Z1047,Z1047⟩,⟨Z1814,Z5689,Z1814,Z1814⟩,⟨(R u121 Z2541 121),(R Z7058 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3722,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1207,(R Z5141 u84 84),Z1207,Z1207⟩,⟨(R Z1973 u104 104),(R (R Z5787 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2751,Z7438,Z2751,Z2751⟩⟩,⟨⟨(R Z625 u45 45),(R Z4177 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1447,Z5262,Z1447,Z1447⟩,⟨Z2196,Z6407,Z2196,Z2196⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7734 u28 28),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z803 76),(R Z4912 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6886,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3591,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1078,(R Z5062 u84 84),Z1078,Z1078⟩,⟨Z1833,(R (R Z5707 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u52 Z2620 52),Z7190,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u90 Z485 90),Z3775,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5161 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u71 Z2018 71),Z5840,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2783 62),Z7579,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z656,(R (R Z4367 u63 63) u127 127),Z656,Z656⟩,⟨(R u62 Z1504 62),(R (R Z5297 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2228,Z6619,Z2228,Z2228⟩,⟨(R u121 Z2957 121),Z7783,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3417,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z4965 u63 63) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1750,Z5614,Z1750,Z1750⟩,⟨(R Z2426 u63 63),Z6920,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z3633,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5097 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R Z2663 u116 116),Z7244,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z538,Z3830,Z538,Z538⟩,⟨(R Z1364 u28 28),(R Z5184 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u40 Z2053 40),Z5858,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2821,Z7609,Z2821,Z2821⟩⟩,⟨⟨(R Z699 u94 94),Z4485,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1580,(R (R Z5442 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2247,Z6757,Z2247,Z2247⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3454,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R (R Z5001 u63 63) u127 127),Z958,Z958⟩,⟨Z1773,(R (R Z5652 u63 63) u127 127),Z1773,Z1773⟩,⟨(R Z2477 u64 64),(R Z6982 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z3675,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),(R Z5121 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 Z1928 40),(R (R Z5760 u63 63) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u52 Z2680 52),(R Z7297 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u76 Z587 76),Z3877,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1388,(R (R Z5234 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2147,Z6035,Z2147,Z2147⟩,⟨Z2864,(R Z7689 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4586 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5478,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2276,(R Z6819 u28 28),Z2276,Z2276⟩,(R u62 Z3181 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z3201 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R (R Z4618 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,Z5492,Z1640,Z1640⟩,⟨(R u76 Z2281 76),Z6828,(R u76 Z2281 76),(R u76 Z2281 76)⟩⟩,⟨⟨Z269,Z3471,Z269,Z269⟩,⟨(R Z968 u84 84),Z5010,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1792,Z5661,Z1792,Z1792⟩,⟨Z2499,(R Z6997 u28 28),Z2499,Z2499⟩⟩,⟨⟨(R u65 Z421 65),Z3691,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1187,(R Z5127 u84 84),Z1187,Z1187⟩,⟨(R u40 Z1937 40),Z5772,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u52 Z2685 52),(R Z7359 u28 28),(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u76 Z592 76),Z4062,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1393,(R (R Z5246 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2164,(R Z6063 u28 28),Z2164,Z2164⟩,⟨(R Z2876 u127 127),(R Z7696 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3324,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z790 76),(R (R Z4727 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1675 1),Z5519,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6856,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩⟩,⟨⟨(R Z298 u69 69),Z3531,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1056,(R (R Z5041 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u40 Z1819 40),Z5695,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2550 121),(R Z7097 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u90 Z472 90),Z3732,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1223,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1223,Z1223⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5799,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2764,(R Z7449 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1470,Z5268,Z1470,Z1470⟩,⟨Z2212,(R Z6493 u28 28),Z2212,Z2212⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7744 u28 28),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z4918 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1734,(R (R Z5580 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u126 Z2388 126),Z6892,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z329 71),Z3610,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1101 u18 18),(R Z5069 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u52 Z1838 52),Z5713,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2633,Z7196,Z2633,Z2633⟩⟩,⟨⟨(R Z515 u12 12),Z3795,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5173 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2024 u104 104),Z5845,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 Z2792 62),(R Z7589 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z675,(R (R Z4419 u63 63) u127 127),Z675,Z675⟩,⟨(R u62 Z1520 62),Z5303,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2235,Z6722,Z2235,Z2235⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7822,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨Z141,Z3427,Z141,Z141⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z4978 u63 63) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1755,(R (R Z5624 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2434,(R Z6936 u28 28),Z2434,Z2434⟩⟩,⟨⟨(R u71 Z361 71),Z3645,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5102 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u109 Z1899 109),Z5744,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u52 Z2669 52),(R Z7251 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u76 Z576 76),Z3859,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1374,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1374,Z1374⟩,⟨(R u57 Z2099 57),Z5863,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2847 u63 63),Z7642,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z705,(R (R Z4510 u63 63) u127 127),Z705,Z705⟩,⟨Z1590,Z5452,Z1590,Z1590⟩,⟨Z2256,Z6780,Z2256,Z2256⟩,(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3301 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),Z4667,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,Z5496,Z1652,Z1652⟩,⟨(R u76 Z2287 76),Z6832,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨Z286,Z3500,Z286,Z286⟩,⟨(R u52 Z980 52),Z5015,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1797,Z5668,Z1797,Z1797⟩,⟨(R Z2505 u104 104),Z7005,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),Z3707,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,(R Z5133 u84 84),Z1195,Z1195⟩,⟨Z1957,(R (R Z5778 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u52 Z2691 52),Z7416,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u76 Z596 76),Z4114,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1426 76),Z5253,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2183 u122 122),Z6087,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u52 (R u40 Z2884 40) 52),Z7708,(R u52 (R u40 Z2884 40) 52),(R u52 (R u40 Z2884 40) 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z796 76),(R Z4904 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1695 65),Z5548,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2348,Z6865,Z2348,Z2348⟩⟩,⟨⟨(R u7 Z308 7),Z3546,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,(R (R Z5050 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u52 (R u40 Z1824 40) 52),Z5700,(R u52 (R u40 Z1824 40) 52),(R u52 (R u40 Z1824 40) 52)⟩,⟨(R u52 Z2572 52),Z7138,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z3754,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1230 u84 84),(R Z5152 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5806 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2770 u125 125),Z7455,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u109 Z641 109),Z4243,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1485,Z5275,Z1485,Z1485⟩,⟨Z2220,Z6507,Z2220,Z2220⟩,⟨(R u57 Z2941 57),(R Z7755 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3385,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u65 Z849 65),Z4924,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,Z5587,Z1739,Z1739⟩,⟨(R u126 Z2394 126),Z6897,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3615,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u82 Z1108 82),(R Z5088 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1859,Z5718,Z1859,Z1859⟩,⟨Z2656,(R Z7217 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u76 Z520 76),Z3818,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u40 Z2041 40),Z5850,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z2807 126),(R Z7594 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z679,Z4441,Z679,Z679⟩,⟨Z1558,Z5308,Z1558,Z1558⟩,⟨Z2239,(R Z6738 u28 28),Z2239,Z2239⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3443,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z926,(R (R Z4990 u63 63) u127 127),Z926,Z926⟩,⟨Z1759,Z5641,Z1759,Z1759⟩,⟨Z2454,Z6962,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z366 71),Z3661,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5109 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u109 Z1905 109),Z5750,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u52 Z2673 52),Z7259,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u76 Z580 76),Z3864,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1378,Z5216,Z1378,Z1378⟩,⟨(R u121 Z2119 121),(R (R Z5868 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2851 u63 63),Z7656,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4551 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1602 u127 127),(R (R Z5463 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2267 u12 12),(R Z6808 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R (R Z3118 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3305 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,Z4683,Z774,Z774⟩,⟨(R Z1656 u94 94),Z5503,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u109 Z2325 109),(R Z6841 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z290,Z3506,Z290,Z290⟩,⟨Z1034,(R (R Z5020 u63 63) u127 127),Z1034,Z1034⟩,⟨Z1805,Z5676,Z1805,Z1805⟩,⟨(R u57 Z2516 57),Z7026,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z440,Z3713,Z440,Z440⟩,⟨Z1203,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1203,Z1203⟩,⟨Z1969,Z5784,Z1969,Z1969⟩,⟨Z2741,Z7428,Z2741,Z2741⟩⟩,⟨⟨Z620,(R Z4154 u84 84),Z620,Z620⟩,⟨(R u90 Z1433 90),(R (R Z5257 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2188 u122 122),Z6203,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u52 (R u40 Z2897 40) 52),Z7722,(R u52 (R u40 Z2897 40) 52),(R u52 (R u40 Z2897 40) 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z800,(R Z4909 u84 84),Z800,Z800⟩,⟨(R u65 Z1703 65),Z5557,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),Z6880,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 Z316 7),Z3575,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1074 u69 69),(R Z5059 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u40 Z1829 40),(R (R Z5704 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7178 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z3760,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1234 u84 84),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u7 Z1996 7),Z5814,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2777 62),Z7485,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z653,Z4342,Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),Z5283,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2224,Z6603,Z2224,Z2224⟩,⟨(R u57 Z2948 57),Z7776,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),Z4935,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,(R (R Z5607 u63 63) u127 127),Z1744,Z1744⟩,⟨(R (R Z2422 u45 45) u63 63),(R Z6907 u28 28),(R (R Z2422 u45 45) u63 63),(R (R Z2422 u45 45) u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z3619,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),(R Z5093 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1868 u116 116),Z5735,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2660 u116 116),(R Z7238 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z526 76),Z3823,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1353,(R Z5181 u84 84),Z1353,Z1353⟩,⟨(R u40 Z2048 40),Z5855,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u126 Z2815 126),Z7601,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z689,(R (R Z4467 u63 63) u127 127),Z689,Z689⟩,⟨(R Z1577 u63 63),Z5425,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2243,(R Z6754 u28 28),Z2243,Z2243⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3449,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z941,Z4998,Z941,Z941⟩,⟨Z1763,Z5647,Z1763,Z1763⟩,⟨(R u40 Z2465 40),Z6971,(R u40 Z2465 40),(R u40 Z2465 40)⟩⟩,⟨⟨(R u1 Z389 1),Z3670,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5116 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1920 u69 69),Z5757,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u52 Z2677 52),Z7279,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u76 Z584 76),Z3874,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1385,Z5229,Z1385,Z1385⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5872 u63 63) u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2857,Z7674,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z722 7),Z4577,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨(R u76 Z2272 76),Z6814,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R Z3123 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z783 u12 12),(R (R Z4718 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z5508 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2334 109),(R Z6847 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩⟩,⟨⟨(R Z294 u69 69),Z3522,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1049,Z5036,Z1049,Z1049⟩,⟨Z1815,Z5691,Z1815,Z1815⟩,⟨(R u121 Z2542 121),Z7064,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3725,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1210,(R Z5142 u84 84),Z1210,Z1210⟩,⟨(R Z1974 u104 104),(R (R Z5788 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2755,Z7440,Z2755,Z2755⟩⟩,⟨⟨Z626,(R Z4178 u84 84),Z626,Z626⟩,⟨Z1455,Z5264,Z1455,Z1455⟩,⟨Z2198,(R Z6409 u28 28),Z2198,Z2198⟩,⟨(R Z2926 u116 116),(R Z7737 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z804,(R Z4914 u84 84),Z804,Z804⟩,⟨Z1723,(R (R Z5571 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6888,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3595,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,(R Z5063 u84 84),Z1079,Z1079⟩,⟨(R u52 Z1834 52),Z5708,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2623 52),Z7191,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u90 Z486 90),Z3778,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5162 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u71 Z2019 71),Z5841,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2786 62),Z7584,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z657,Z4382,Z657,Z657⟩,⟨(R u62 Z1509 62),Z5299,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2230,Z6713,Z2230,Z2230⟩,⟨(R u121 Z2961 121),Z7791,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3420,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4966,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1751,Z5615,Z1751,Z1751⟩,⟨(R u109 Z2428 109),(R Z6922 u28 28),(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3635,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1137 7),(R Z5098 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1893 u45 45),Z5739,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2664 u116 116),Z7245,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z545,Z3833,Z545,Z545⟩,⟨Z1369,(R Z5185 u84 84),Z1369,Z1369⟩,⟨(R u40 Z2054 40),(R (R Z5859 u63 63) u127 127),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2825,Z7612,Z2825,Z2825⟩⟩,⟨⟨(R Z701 u94 94),Z4486,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1581,Z5443,Z1581,Z1581⟩,⟨Z2248,Z6760,Z2248,Z2248⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3456,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z5002,Z961,Z961⟩,⟨Z1787,Z5656,Z1787,Z1787⟩,⟨Z2481,Z6985,Z2481,Z2481⟩⟩,⟨⟨(R u1 Z398 1),Z3677,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5123 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1931,Z5768,Z1931,Z1931⟩,⟨(R u52 Z2681 52),Z7298,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u76 Z588 76),Z3878,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1389,Z5235,Z1389,Z1389⟩,⟨Z2151,Z6039,Z2151,Z2151⟩,⟨(R Z2872 u127 127),(R Z7690 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4587 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5479,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u76 Z2277 76),Z6820,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u62 Z3182 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42067 ok42067)
