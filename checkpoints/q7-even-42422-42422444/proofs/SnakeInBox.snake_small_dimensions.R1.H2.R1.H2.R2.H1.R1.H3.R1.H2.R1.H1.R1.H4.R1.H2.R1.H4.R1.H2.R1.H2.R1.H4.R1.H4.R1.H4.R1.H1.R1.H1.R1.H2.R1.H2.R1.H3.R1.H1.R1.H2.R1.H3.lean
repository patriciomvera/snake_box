import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s26131 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567060602924) (lf 90117) (lf 90117)) (node (lf 87045020344130017658339344) (lf 100063075106870) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979623499) (lf 6272559594774731063308) (lf 58829979623499) (lf 58829979623499)) (lf 131407411962027)) (node (node (lf 81000834017446539126980612) (lf 702645112806801432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 8053850176) (lf 129205167022243) (lf 129205167022243)) (node (lf 101553901350691461164236816) (lf 765693306419363860) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1007723)) (node (node (lf 10182981046451145187332) (lf 85768349941788) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638307581975) (lf 8634040113371674230868) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 936831191771381782) (lf 66526426882073) (lf 66526426882073)) (lf 3260711)) (node (node (lf 828750302635262088) (lf 918828889500385324) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111747289283) (lf 720652914447876108) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 7453376411968333201450) (lf 15369789635) (lf 15369789635)) (lf 3490139))) (node (node (node (lf 1335431) (lf 9060614208) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 900822186498523194) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 7305586270103599759372) (lf 44535388921925) (lf 44535388921925)) (lf 7315497005)) (node (node (lf 1187975) (lf 7896107267041817853976) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8634031099575349706824) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 909808494495481876) (lf 14295916739) (lf 14295916739)) (lf 3482023)) (node (node (lf 7822122132367603810436) (lf 918820093944234012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638576050203) (lf 1035944470044786772) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357895706) (lf 738678305724858400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522871)) (node (node (lf 837756402579759250) (lf 94566053838892) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8412670172895966150788) (lf 5460866824533992112136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369535652) (lf 891809489148756016) (lf 15369535652) (lf 15369535652)) (lf 3228009))) (node (node (node (lf 11074084997) (lf 116557293158484) (lf 11074084997) (lf 11074084997)) (node (lf 6912598055) (lf 1026922977138868282) (lf 6912598055) (lf 6912598055)) (node (lf 114362968260748) (lf 792710504392294412) (lf 114362968260748) (lf 114362968260748)) (lf 7584194609)) (node (node (lf 3288473609) (lf 981868289704280088) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 1035937872975020104) (lf 4228243495) (lf 4228243495)) (node (lf 14295908548) (lf 7674566193072293806102) (lf 14295908548) (lf 14295908548)) (lf 3260687)) (node (node (lf 118209782210711) (lf 8486529180390187106332) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356211743) (lf 1035945570093285462) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321693) (lf 87966836310048) (lf 6510321693) (lf 6510321693)) (lf 3227973)) (node (node (lf 85837127663781805736230924) (lf 963870381587300406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489772093574) (lf 6493974564656153624584) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108012517094375590) (lf 1071965570347876414) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408249))) (node (node (node (lf 1122313) (lf 125351842578439) (lf 1122313) (lf 1122313)) (node (lf 3288637449) (lf 963886874261880896) (lf 3288637449) (lf 3288637449)) (node (lf 14966989007) (lf 7305586274501646270484) (lf 14966989007) (lf 14966989007)) (lf 16510632146)) (node (node (lf 1543675923) (lf 774704905331245084) (lf 1543675923) (lf 1543675923)) (node (lf 4362477585) (lf 1026932871938179148) (lf 4362477585) (lf 4362477585)) (node (lf 122609976533143) (lf 101165136592918) (lf 122609976533143) (lf 122609976533143)) (lf 3195163)) (node (node (lf 10330573015638421454856) (lf 837764096207568940) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14161584323) (lf 125351842578528) (lf 14161584323) (lf 14161584323)) (node (lf 14967038159) (lf 765702102512386084) (lf 14967038159) (lf 14967038159)) (lf 3244369)) (node (node (lf 6375596059) (lf 954863183003811894) (lf 6375596059) (lf 6375596059)) (node (lf 5973286981) (lf 891813890416492552) (lf 5973286981) (lf 5973286981)) (node (lf 8121000009) (lf 8781587038866296668234) (lf 8121000009) (lf 8121000009)) (lf 702645113813434392)))) (node (node (node (node (lf 155659) (lf 981884783385329718) (lf 155659) (lf 155659)) (node (lf 88521223381137) (lf 1026920778652483638) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291233317385788735498) (lf 7231790286609372577804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 130857656139946)) (node (node (lf 112710479093893) (lf 774702706844860440) (lf 112710479093893) (lf 112710479093893)) (node (lf 1053944578930204834) (lf 125352379449408) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 941365585509941392) (lf 7674638249566820237332) (lf 941365585509941392) (lf 941365585509941392)) (lf 893021)) (node (node (lf 10537312403) (lf 85769423683612) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 8634058127770183745620) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 720660606935629850) (lf 66526426865737) (lf 66526426865737)) (lf 3309867)) (node (node (lf 85232590831888008332066826) (lf 8634031084182186917932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840344261) (lf 87969185333280) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 8781587021274110623786) (lf 15504007331) (lf 15504007331)) (lf 3318163))) (node (node (node (lf 1597603) (lf 963880280480464968) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 954865382027067450) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 6272586616372495335436) (lf 44535388872717) (lf 44535388872717)) (lf 13503521126143398363182)) (node (node (lf 1302663) (lf 7896161310237346398232) (lf 1302663) (lf 1302663)) (node (lf 96768634470564) (lf 8634040106774604464200) (lf 96768634470564) (lf 96768634470564)) (node (lf 14430134419) (lf 6493947550754970746902) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 84023517438318590189256710) (lf 8486457122796149047324) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532074) (lf 116556286525524) (lf 1532074) (lf 1532074)) (node (lf 122610245001371) (lf 7674611234566125731872) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 981886983952621714) (lf 1026915281094344748) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 98531217821732469624815622) (lf 630578720528236552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 8781560002974881234992) (lf 6912794663) (lf 6912794663)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 117656804655190) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 1053944574903140410) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 8781442889593360089100) (lf 5436465227) (lf 5436465227)) (lf 958547)) (node (node (lf 5436219409) (lf 83570937561112) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 109959216758856) (lf 16040468655) (lf 16040468655)) (node (lf 14295793812) (lf 765694404186161174) (lf 14295793812) (lf 14295793812)) (lf 3195157)) (node (node (lf 7896026205551489900678) (lf 1035913684256079900) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35738356162593) (lf 119854284406874) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 7453376406470775062560) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 720662262378037388) (lf 100063611715638) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166964805) (lf 6125057697579801018376) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121016421) (lf 999913472794427454) (lf 8121016421) (lf 8121016421)) (lf 3539321))) (node (node (node (lf 684626317392527492) (lf 1053968763756265483) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 1053958868151468096) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 8781325800401094754324) (lf 16040714443) (lf 16040714443)) (lf 8121147495)) (node (node (lf 10403094675) (lf 819740901605031964) (lf 10403094675) (lf 10403094675)) (node (lf 11879694508) (lf 8634103159368411021388) (lf 11879694508) (lf 11879694508)) (node (lf 1108003719927611542) (lf 891795194289569814) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326235)) (node (node (lf 88520954929289) (lf 94566053576748) (lf 88520954929289) (lf 88520954929289)) (node (lf 15235342531) (lf 128650377511008) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 891802892078989348) (lf 53332690018337) (lf 53332690018337)) (lf 3391829)) (node (node (lf 10805829787) (lf 8043744286519220420662) (lf 10805829787) (lf 10805829787)) (node (lf 5436416009) (lf 7305793433487435923464) (lf 5436416009) (lf 5436416009)) (lf 991345) (lf 963853892201398296)))) (node (node (node (node (lf 548883) (lf 100064618807350) (lf 548883) (lf 548883)) (node (lf 88521290481808) (lf 1053942376416755766) (lf 88521290481808) (lf 88521290481808)) (node (lf 129207314784459) (lf 666609716570521612) (lf 129207314784459) (lf 129207314784459)) (lf 7315742821)) (node (node (lf 918820095555379332) (lf 900803493190172696) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055131661) (lf 128650914381888) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 936830091722735636) (lf 1728595) (lf 1728595)) (lf 2023663)) (node (node (lf 117108525703317) (lf 900805693824106524) (lf 117108525703317) (lf 117108525703317)) (node (lf 101167352037526) (lf 1035944469373648980) (lf 101167352037526) (lf 101167352037526)) (node (lf 53332287234073) (lf 765696604954247194) (lf 53332287234073) (lf 53332287234073)) (lf 3457325)) (node (node (lf 120407194837147) (lf 8412679162496524402732) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571875973) (lf 936845487368699952) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 936845484885524528) (lf 1876069) (lf 1876069)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 1035937872303685643) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 963872582892437562) (lf 11611185315) (lf 11611185315)) (node (lf 100344827939109294114897932) (lf 7305631306099873546252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943823)) (node (node (lf 1695903) (lf 954846691403137048) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 1053952271081799752) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 6051252714582900473878) (lf 1744981) (lf 1744981)) (lf 3178765)) (node (node (lf 87421443301523) (lf 981870487116922908) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575931) (lf 1026938369496318038) (lf 4362575931) (lf 4362575931)) (node (lf 122060489179290) (lf 7453277327278972731424) (lf 122060489179290) (lf 122060489179290)) (lf 3350935)) (node (node (lf 33537319477275) (lf 1053936878321745964) (lf 33537319477275) (lf 33537319477275)) (node (lf 127007083520195) (lf 666607517547266056) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 1071953475720118320) (lf 127008828350631) (lf 127008828350631)) (lf 3342703))) (node (node (node (lf 73735) (lf 1035947767908483083) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 963880277192015936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 8781541968785162420236) (lf 5302214727) (lf 5302214727)) (lf 974899)) (node (node (lf 14026940557) (lf 1035911484695953432) (lf 14026940557) (lf 14026940557)) (node (lf 1071953480082866342) (lf 954875278705459276) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232775720983) (lf 792716001950433302) (lf 52232775720983) (lf 52232775720983)) (lf 3227927)) (node (node (lf 13745439023113) (lf 7379517379178834346028) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047604256) (lf 1026940569324912730) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909938767) (lf 7674755349754201849888) (lf 52232909938767) (lf 52232909938767)) (lf 3293515)) (node (node (lf 87971467526284) (lf 900819987475267638) (lf 87971467526284) (lf 87971467526284)) (node (lf 5436416071) (lf 6494001586253917896712) (lf 5436416071) (lf 5436416071)) (node (lf 7584145481) (lf 891820484265033796) (lf 7584145481) (lf 7584145481)) (lf 3391869))) (node (node (node (lf 106507) (lf 9060679792) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 1026938369496236096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 720657308400746516) (lf 1712209) (lf 1712209)) (lf 7986667575)) (node (node (lf 14161240211) (lf 7822257242551085383708) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1035940071998275660) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 999881586957074454) (lf 48934106603593) (lf 48934106603593)) (lf 3490077)) (node (node (lf 101715631349909) (lf 900814490990870572) (lf 101715631349909) (lf 101715631349909)) (node (lf 1613893) (lf 1035953266674679908) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 101166210547750) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359063)) (node (node (lf 14966579355) (lf 963870383332311094) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614601) (lf 891787498916200456) (lf 114912455614601) (lf 114912455614601)) (lf 1925227) (lf 1035911484024225803)))) (node (node (node (node (lf 1204357) (lf 125353386082368) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1026922976333267002) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398221003) (lf 6272568601973985820684) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7584194637)) (node (node (lf 647185) (lf 1053925882802470936) (lf 647185) (lf 647185)) (node (lf 90673421238059478307651620) (lf 8412634141893413404744) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107586627) (lf 7674737328758622568468) (lf 6107586627) (lf 6107586627)) (lf 16510730462)) (node (node (lf 10537312389) (lf 8043699236229295472668) (lf 10537312389) (lf 10537312389)) (node (lf 135252212498582) (lf 8486529211176512684116) (lf 135252212498582) (lf 135252212498582)) (node (lf 1794139) (lf 936833390257618970) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 102815008776339) (lf 8634058105779951190060) (lf 102815008776339) (lf 102815008776339)) (node (lf 8412670172896167502018) (lf 1071965570817966150) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369781444) (lf 7674728336952530599984) (lf 15369781444) (lf 15369781444)) (lf 3391845))) (node (node (node (lf 4630683653) (lf 1035940071326973963) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 981886981401952314) (lf 15369347237) (lf 15369347237)) (node (lf 114912724033677) (lf 6494001588452941152268) (lf 114912724033677) (lf 114912724033677)) (lf 1076488969238724782)) (node (node (lf 2214731789) (lf 963853891194765336) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 8634103157169387765832) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 720658407912374294) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293453)) (node (node (lf 118208171548823) (lf 1026906483659112476) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575901) (lf 8634103164865969160278) (lf 4362575901) (lf 4362575901)) (node (lf 6241869901) (lf 101165807894560) (lf 6241869901) (lf 6241869901)) (lf 3506497)) (node (node (lf 33537319477269) (lf 837769593765707830) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023044291) (lf 675614716802023432) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 108863999901766) (lf 135805189808295) (lf 135805189808295)) (lf 3359091))) (node (node (node (lf 1122439) (lf 126450683084811) (lf 1122439) (lf 1122439)) (node (lf 319525) (lf 954875276826345536) (lf 319525) (lf 319525)) (node (lf 7449731143) (lf 5903633724897170210836) (lf 7449731143) (lf 7449731143)) (lf 111830139851395718072385586)) (node (node (lf 11879587985) (lf 83570937692184) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 981896875395989580) (lf 4362477613) (lf 4362477613)) (node (lf 122609976631495) (lf 7674638250666331865110) (lf 122609976631495) (lf 122609976631495)) (lf 3424537)) (node (node (lf 48929945346057) (lf 819749698234925100) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 1053962167089184858) (lf 5033730115) (lf 5033730115)) (node (lf 12913148743045081579550) (lf 8781587015776552484896) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490125)) (node (node (lf 4228128799) (lf 918834387058524214) (lf 4228128799) (lf 4228128799)) (node (lf 4899528713) (lf 765686709349597192) (lf 4899528713) (lf 4899528713)) (node (lf 843849) (lf 936857580050448454) (lf 843849) (lf 843849)) (lf 3506557))) (node (node (node (lf 1155085) (lf 8412417942723020161048) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 119854284357696) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192777) (lf 720657310145576980) (lf 62128917192777) (lf 62128917192777)) (lf 16577781975)) (node (node (lf 46731190542357) (lf 900805692213428252) (lf 46731190542357) (lf 46731190542357)) (node (lf 1343636) (lf 112158240014412) (lf 1343636) (lf 1343636)) (node (lf 66526963769431) (lf 8781532967083465801750) (lf 66526963769431) (lf 66526963769431)) (lf 3244321)) (node (node (lf 720660063086346376) (lf 8043699245025388494892) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926681079912863791333380) (lf 1053968764158951526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 7453277332776530870314) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 53328528777241) (lf 8634058111277509328950) (lf 53328528777241) (lf 53328528777241)) (node (lf 110514207752328) (lf 5682263784414951669772) (lf 110514207752328) (lf 110514207752328)) (lf 109412288176133265261609002) (lf 963856091224653852))))) (node (node (node (node (node (lf 155653) (lf 94567060668460) (lf 155653) (lf 155653)) (node (lf 87046200935750735069642768) (lf 100063611977782) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979639883) (lf 6493920523659648335884) (lf 58829979639883) (lf 58829979639883)) (lf 131407411765419)) (node (node (lf 95118293082253) (lf 7822194189957278826520) (lf 95118293082253) (lf 95118293082253)) (node (lf 837765199746654370) (lf 1035953265466703936) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912858317001) (lf 792714902438805524) (lf 114912858317001) (lf 114912858317001)) (lf 1007707)) (node (node (lf 86321931657363) (lf 1026906483658850332) (lf 86321931657363) (lf 86321931657363)) (node (lf 65425170161687) (lf 963886876006727764) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287332425) (lf 8781587010278994346006) (lf 53332287332425) (lf 53332287332425)) (lf 3309863)) (node (node (lf 1269787) (lf 918828890037256236) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 82471224541206) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 891806190613872682) (lf 15369789603) (lf 15369789603)) (lf 3539291))) (node (node (node (lf 1597575) (lf 7516717067) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 900822187572265018) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162635) (lf 7674521151578461880332) (lf 59928820162635) (lf 59928820162635)) (lf 1957999)) (node (node (lf 1302673) (lf 900803494800850968) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 954873079682203720) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 936830092259754004) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 1237015) (lf 8043735265026314502172) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 1035944470581657684) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 6494001599448057430048) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3359035)) (node (node (lf 981871590655615122) (lf 8486529189186280128556) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8412670172896167501956) (lf 6124949611188743929864) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 8781541988576371720240) (lf 1892455) (lf 1892455)) (lf 3359083))) (node (node (node (lf 13221568645) (lf 116556286296071) (lf 13221568645) (lf 13221568645)) (node (lf 6912663591) (lf 1026922977675739194) (lf 6912663591) (lf 6912663591)) (node (lf 112713499443340) (lf 7305703363693911605260) (lf 112713499443340) (lf 112713499443340)) (lf 7583965233)) (node (node (lf 5435957257) (lf 1026904284635856920) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 1035937873511891016) (lf 7449600047) (lf 7449600047)) (node (lf 14295908500) (lf 720658409657204758) (lf 14295908500) (lf 14295908500)) (lf 3293455)) (node (node (lf 6715326495144419672198) (lf 1026906484464451612) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 96111964126363120197550110) (lf 1053959968602800214) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241820749) (lf 999887084515213344) (lf 6241820749) (lf 6241820749)) (lf 3162439)) (node (node (lf 88521223397525) (lf 981884780365217846) (lf 88521223397525) (lf 88521223397525)) (node (lf 8486466157489704943750) (lf 828750301493461000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 111056580591678) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424633))) (node (node (node (lf 4899151881) (lf 125353386180708) (lf 4899151881) (lf 4899151881)) (node (lf 401445) (lf 981901273039798336) (lf 401445) (lf 401445)) (node (lf 16040730831) (lf 7674521155976508391444) (lf 16040730831) (lf 16040730831)) (lf 991349)) (node (node (lf 1812111379) (lf 774704905868115996) (lf 1812111379) (lf 1812111379)) (node (lf 7583834161) (lf 112157703012428) (lf 7583834161) (lf 7583834161)) (node (lf 1108007568553951430) (lf 936849887629803542) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244315)) (node (node (lf 10330573015638421438472) (lf 837764096744439852) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15235326147) (lf 125352379449440) (lf 15235326147) (lf 15235326147)) (node (lf 14967038111) (lf 792723700276658212) (lf 14967038111) (lf 14967038111)) (lf 3293521)) (node (node (lf 4228112407) (lf 8634031089679745056822) (lf 4228112407) (lf 4228112407)) (node (lf 4899512329) (lf 101164197281800) (lf 4899512329) (lf 4899512329)) (node (lf 991333) (lf 1071967769371279434) (lf 991333) (lf 991333)) (lf 819738704125280280)))) (node (node (node (node (lf 286731) (lf 100064618610742) (lf 286731) (lf 286731)) (node (lf 725166411895472272) (lf 1035927977370370102) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410416455883) (lf 7305577262904345001996) (lf 120410416455883) (lf 120410416455883)) (lf 130857655943338)) (node (node (lf 112711552835717) (lf 819738702581776408) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053944579064422562) (lf 126451354222656) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912791199888) (lf 792714904183635988) (lf 114912791199888) (lf 114912791199888)) (lf 892989)) (node (node (lf 117108525670547) (lf 85769960554524) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 981901274516242516) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 7674566195271317061658) (lf 48933972287513) (lf 48933972287513)) (lf 3375405)) (node (node (lf 85232590957989897410068490) (lf 954857686519414828) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112713432342661) (lf 792724802137096230) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772442819) (lf 1071950177185234986) (lf 15772442819) (lf 15772442819)) (lf 3375457))) (node (node (node (lf 873787397950718084) (lf 981894678989979720) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357404707) (lf 8412670162993851039802) (lf 55528357404707) (lf 55528357404707)) (node (lf 100344827939109294114947140) (lf 7453178237092054122508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13503516619794991923246)) (node (node (lf 1433735) (lf 8043735262827291246616) (lf 1433735) (lf 1433735)) (node (lf 96768634470540) (lf 963880279473832008) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569923) (lf 693636810148102166) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 84023517546404981246148614) (lf 954848890426392604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1532058) (lf 981902372954128470) (lf 1532058) (lf 1532058)) (node (lf 120410684874907) (lf 765699903489130528) (lf 120410684874907) (lf 120410684874907)) (lf 3522875)) (node (node (lf 1286173) (lf 8634112148975479734316) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848774) (lf 6124985639985762959368) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 936845485422542896) (lf 61029808136231) (lf 61029808136231)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 1035945568885194763) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 1053944575440011322) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 936825693676224524) (lf 5436465223) (lf 5436465223)) (lf 1007735)) (node (node (lf 9731940489) (lf 8634103130781108699160) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8043735291414593568844) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 7305676347593705472022) (lf 1761367) (lf 1761367)) (lf 3227925)) (node (node (lf 7896026205551422750854) (lf 1053928082228723740) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 119854821277786) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690034775) (lf 7674737335355692335136) (lf 53332690034775) (lf 53332690034775)) (lf 3293511)) (node (node (lf 87971467575444) (lf 7527172402059630149686) (lf 87971467575444) (lf 87971467575444)) (node (lf 4899528773) (lf 6493992579054663139336) (lf 4899528773) (lf 4899528773)) (node (lf 6913040457) (lf 1071971067906097214) (lf 6913040457) (lf 6913040457)) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 126451354222603) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 116555749425216) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 7674539170375017906196) (lf 14966972615) (lf 14966972615)) (lf 8121147479)) (node (node (lf 14161191059) (lf 819740902141902876) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 1026932872743518284) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553853078) (lf 909809593067487254) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375389)) (node (node (lf 101715631349911) (lf 7822320301741961707564) (lf 101715631349911) (lf 101715631349911)) (node (lf 14161633475) (lf 128650914381920) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 828759099599880230) (lf 53332689952801) (lf 53332689952801)) (lf 3424597)) (node (node (lf 10805829783) (lf 963870382258569270) (lf 10805829783) (lf 10805829783)) (node (lf 5973286921) (lf 882780299661443080) (lf 5973286921) (lf 5973286921)) (lf 925769) (lf 981868290710913048)))) (node (node (node (node (lf 548899) (lf 1035930175722176523) (lf 548899) (lf 548899)) (node (lf 88521156264080) (lf 100063612108854) (lf 88521156264080) (lf 88521156264080)) (node (lf 129207314768067) (lf 8191020978444014092300) (lf 129207314768067) (lf 129207314768067)) (lf 7315742797)) (node (node (lf 918828891648401540) (lf 954846689523925016) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741897609229) (lf 8053981248) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 81369766543380) (lf 5839167571) (lf 5839167571)) (lf 2023647)) (node (node (lf 10268876933) (lf 900805695434719260) (lf 10268876933) (lf 10268876933)) (node (lf 135252279746726) (lf 1053958868151566420) (lf 135252279746726) (lf 135252279746726)) (node (lf 66526963769369) (lf 7305703371390492999706) (lf 66526963769369) (lf 66526963769369)) (lf 3522861)) (node (node (lf 102814874558611) (lf 963864885774172204) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377247941) (lf 8255111230) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 96762929332272) (lf 6778560549) (lf 6778560549)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 1053952273028038728) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 8486484160886587736122) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 7674566187574735667212) (lf 114912724082885) (lf 114912724082885)) (lf 16040943791)) (node (node (lf 1695919) (lf 954846691940007960) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 109958679756872) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 6272613643467817746454) (lf 46734814781461) (lf 46734814781461)) (lf 3195149)) (node (node (lf 100615582834835) (lf 8412697168098940895260) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124077) (lf 117655261151318) (lf 4094124077) (lf 4094124077)) (node (lf 120410617757850) (lf 7674638256163890004000) (lf 120410617757850) (lf 120410617757850)) (lf 3375425)) (node (node (lf 15944730714125) (lf 1053936878858616876) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 6493929528659879837704) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805726941383) (lf 108863999754302) (lf 135805726941383) (lf 135805726941383)) (lf 3408241))) (node (node (node (lf 188423) (lf 119855828107354) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 109957605818432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 909804096448970764) (lf 6375989323) (lf 6375989323)) (lf 1007699)) (node (node (lf 10805715081) (lf 1035911485232824344) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 954875279242330188) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 7231916392896497319958) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 48929945346069) (lf 7822239236948668891180) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187618913386528) (lf 1026940569861783642) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12913153249393756520526) (lf 909815091565248544) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3342667)) (node (node (lf 1302559) (lf 8633977046484216512566) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 828753600028393480) (lf 44535120453641) (lf 44535120453641)) (node (lf 925799) (lf 8781541999571487998020) (lf 925799) (lf 925799)) (lf 3416479))) (node (node (node (lf 221195) (lf 7379400274593406222360) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 117655261069376) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750395977) (lf 7305631310497920057364) (lf 53331750395977) (lf 53331750395977)) (lf 2023655)) (node (node (lf 945840594210685075) (lf 8412553052910864777244) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12416491669) (lf 1035940072535146572) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882133) (lf 1071939182068744214) (lf 66526426882133) (lf 66526426882133)) (lf 3522845)) (node (node (lf 101715094446217) (lf 900814491527741484) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412161093) (lf 1053967664647323748) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600452128) (lf 7674737338654227218470) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424599)) (node (node (lf 14966579351) (lf 963870383869182006) (lf 14966579351) (lf 14966579351)) (node (lf 114912455598217) (lf 8191246156226359771144) (lf 114912455598217) (lf 114912455598217)) (lf 61030076801099) (lf 83571944325144)))) (node (node (node (node (lf 1335429) (lf 126452897726528) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 102262098100282) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173263995074) (lf 6493929530858903093260) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 7584194605)) (node (node (lf 385035) (lf 83570400428056) (lf 385035) (lf 385035)) (node (lf 90673421238059478307651596) (lf 918844283200045128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107586579) (lf 891794095985967124) (lf 6107586579) (lf 6107586579)) (lf 3195139)) (node (node (lf 117108525670533) (lf 918820092333621276) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639129) (lf 8634103163766457532500) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 84668301426714) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 120407194820755) (lf 981879284283686956) (lf 120407194820755) (lf 120407194820755)) (node (lf 7822338331541218279556) (lf 1071965571220619334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369781412) (lf 882802289893998640) (lf 15369781412) (lf 15369781412)) (lf 3424613))) (node (node (node (lf 4630814725) (lf 963886877550231636) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 102262098362426) (lf 15369281669) (lf 15369281669)) (node (lf 114362968260804) (lf 6494019602851450667020) (lf 114362968260804) (lf 114362968260804)) (lf 7584211025)) (node (node (lf 3288473613) (lf 981868288093667352) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 1026930673720262728) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 7231844335302459260950) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162383)) (node (node (lf 118209782161559) (lf 1035913683048071196) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 1026938370301657174) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 891800691847708704) (lf 6241869853) (lf 6241869853)) (lf 3522881)) (node (node (lf 85837127663781805736280084) (lf 837769594302578742) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7896134315035445444742) (lf 7305604282303086018568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720846534) (lf 936856480001851454) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391859))) (node (node (node (lf 1237127) (lf 9060614240) (lf 1237127) (lf 1237127)) (node (lf 3288653833) (lf 981896874993221696) (lf 3288653833) (lf 3288653833)) (node (lf 7449862223) (lf 6493929535256949604372) (lf 7449862223) (lf 7449862223)) (lf 2023651)) (node (node (lf 14027071633) (lf 6862963500321660567580) (lf 14027071633) (lf 14027071633)) (node (lf 7583703085) (lf 8634058123372137234508) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631447) (lf 792716003695263766) (lf 122609976631447) (lf 122609976631447)) (lf 3490073)) (node (node (lf 18143619751945) (lf 837764092986343468) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 1053962167626055770) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099727) (lf 1071944679627096096) (lf 122610245099727) (lf 122610245099727)) (lf 3539277)) (node (node (lf 6375612447) (lf 918834387595395126) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 828759097586614280) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121098341) (lf 8781587036667273412678) (lf 8121098341) (lf 8121098341)) (lf 3539325))) (node (node (node (lf 42334217805837) (lf 8486204919017992585240) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167038635) (lf 119854821228608) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553310987325458780586000) (lf 6494001592850987663380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577781943)) (node (node (lf 10182728842672787832836) (lf 918820090991345692) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12349374612) (lf 963886874932985940) (lf 12349374612) (lf 12349374612)) (node (lf 53332287348761) (lf 891795195497594902) (lf 53332287348761) (lf 53332287348761)) (lf 3277089)) (node (node (lf 828750302635278484) (lf 8412634126500250615852) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 112713432342723) (lf 126451891175526) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 792726998811541546) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 53330676293661) (lf 981884781841825846) (lf 53330676293661) (lf 53330676293661)) (node (lf 114362699792520) (lf 5903624713299868942348) (lf 114362699792520) (lf 114362699792520)) (lf 109412288176133265261412394) (lf 1035913683047514123))))) (node (node (node (node (node (lf 286725) (lf 954863185621057590) (lf 286725) (lf 286725)) (node (lf 87046201075363972919787536) (lf 8634103147273783115830) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 828743704692031500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 129207851638955)) (node (node (lf 112710479126669) (lf 7895981166252251250712) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053937981860438178) (lf 1053967664244621376) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912724066449) (lf 7305703368091958116372) (lf 114912724066449) (lf 114912724066449)) (lf 1007675)) (node (node (lf 10268876947) (lf 1035913683047809052) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503578662) (lf 963886876543598676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 999881586957287446) (lf 66526963769429) (lf 66526963769429)) (lf 3195179)) (node (node (lf 50031738724379) (lf 7896161321232462676012) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182403) (lf 82471627194390) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772475619) (lf 909820589123387434) (lf 15772475619) (lf 15772475619)) (lf 3162463))) (node (node (node (lf 1335443) (lf 9060679744) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 900822188109135930) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 675616915825278988) (lf 44535388921869) (lf 44535388921869)) (lf 62129856929895)) (node (node (lf 1433745) (lf 900803496411463704) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 954873080219074632) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 8781587009179482718228) (lf 14698602707) (lf 14698602707)) (lf 3547567)) (node (node (lf 47832447000599) (lf 954848889352650780) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 1053958868554301524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 828753601639006240) (lf 122610245066955) (lf 122610245066955)) (lf 3391803)) (node (node (lf 981886983952629915) (lf 8634103141776224976940) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 98530627489893313900199942) (lf 6493884492663606050824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 7674755358550294872112) (lf 7449927751) (lf 7449927751)) (lf 3391851))) (node (node (node (lf 10000375941) (lf 116557293224020) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1035930176393625658) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362968211596) (lf 7674638245168773726220) (lf 114362968211596) (lf 114362968211596)) (lf 13577312605488510795824)) (node (node (lf 3288604689) (lf 1035911484024815640) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 1053952271484534856) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 8191075027137100775446) (lf 117112082825364) (lf 117112082825364)) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 1026906485001322524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11732417495893667069982) (lf 117655798153302) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820701) (lf 7674728328156437577760) (lf 6241820701) (lf 6241820701)) (lf 3211591)) (node (node (lf 88521223397517) (lf 100062001102902) (lf 88521223397517) (lf 88521223397517)) (node (lf 1646665) (lf 7305631303900850290696) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1071967769371164734) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 125351842578443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 303113) (lf 116554675683392) (lf 303113) (lf 303113)) (node (lf 13893198023) (lf 675621313871790100) (lf 13893198023) (lf 13893198023)) (lf 958565)) (node (node (lf 1812127763) (lf 7379517370382741323804) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 112158239883340) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 999917328870719638) (lf 101165136805910) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277083)) (node (node (lf 84122774184073) (lf 900814488306450476) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624729795) (lf 126451354222688) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 101166076330020) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342673)) (node (node (lf 6375596055) (lf 954863184077553718) (lf 6375596055) (lf 6375596055)) (node (lf 5973352521) (lf 891787497708175368) (lf 5973352521) (lf 5973352521)) (node (lf 827465) (lf 1071971067906162768) (lf 827465) (lf 827465)) (lf 900803497418096664)))) (node (node (node (node (lf 548875) (lf 1035927978913873974) (lf 548875) (lf 548875)) (node (lf 88521290514584) (lf 1035927977907241014) (lf 88521290514584) (lf 88521290514584)) (node (lf 120410282221763) (lf 7453151215494289850380) (lf 120410282221763) (lf 120410282221763)) (lf 129207784521898)) (node (node (lf 112711552966797) (lf 819738703118647320) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 126451891093568) (lf 1417261) (lf 1417261)) (node (lf 114912791167120) (lf 8781442893991406600212) (lf 114912791167120) (lf 114912791167120)) (lf 761917)) (node (node (lf 14295408787) (lf 7527172387765978988572) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669463) (lf 981901275053113428) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 720660608680460314) (lf 66526426865689) (lf 66526426865689)) (lf 3391789)) (node (node (lf 87421711769747) (lf 954857687056285740) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377215173) (lf 101166881873968) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 101166881636400) (lf 15772442787) (lf 15772442787)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 109960223260744) (lf 1409359877) (lf 1409359877)) (node (lf 6778363941) (lf 954865383100809274) (lf 6778363941) (lf 6778363941)) (node (lf 100344827939109294114947084) (lf 7674539165976971395084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943847)) (node (node (lf 1695879) (lf 954846690329395224) (lf 1695879) (lf 1695879)) (node (lf 95119165653132) (lf 981894677446475848) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698569875) (lf 7674539171474529533974) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 84023517546408279848181766) (lf 954848890963263516) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550750362) (lf 8412697199984778100822) (lf 12550750362) (lf 12550750362)) (node (lf 122060489244874) (lf 828759099197227040) (lf 122060489244874) (lf 122060489244874)) (lf 3277119)) (node (node (lf 18143888236565) (lf 1035922479812231212) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 6493920521460625080328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 8191291214212866113584) (lf 131407143526599) (lf 131407143526599)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 117656804786262) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 102262635364410) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 76971720032268) (lf 6376005711) (lf 6376005711)) (lf 974947)) (node (node (lf 10805715085) (lf 1026904285441196056) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 954875277631717452) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587159) (lf 765694405930991638) (lf 48934106587159) (lf 48934106587159)) (lf 3162391)) (node (node (lf 1253401) (lf 1053928082765594652) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702560) (lf 8486529214475047567450) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690001999) (lf 891800693055733792) (lf 53332690001999) (lf 53332690001999)) (lf 3342663)) (node (node (lf 87971467575436) (lf 7822320307239519846454) (lf 87971467575436) (lf 87971467575436)) (node (lf 40136939708425) (lf 7305649318299359805448) (lf 40136939708425) (lf 40136939708425)) (node (lf 843877) (lf 122052099637310) (lf 843877) (lf 843877)) (lf 3219847))) (node (node (node (lf 900799099506311300) (lf 126452897874022) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 116556286296128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 693635712381304852) (lf 16040714439) (lf 16040714439)) (lf 8121147447)) (node (node (lf 10403111059) (lf 837755296893321244) (lf 10403111059) (lf 10403111059)) (node (lf 11879694480) (lf 1026932873280389196) (lf 11879694480) (lf 11879694480)) (node (lf 9076798001593970114710) (lf 936831191234363414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773)) (node (node (lf 101715094462601) (lf 900814489917128748) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235375299) (lf 8053981280) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 792724799788285990) (lf 53332287299617) (lf 53332287299617)) (lf 3473749)) (node (node (lf 14966595743) (lf 8412679167994082541622) (lf 14966595743) (lf 14966595743)) (node (lf 114912455614661) (lf 7453376393276635529224) (lf 114912455614661) (lf 114912455614661)) (lf 991305) (lf 83571944194072)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102262098051083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 900822184887844922) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300482) (lf 8781316788803793485836) (lf 981897982156300482) (lf 981897982156300482)) (lf 7315742765)) (node (node (lf 918828892453707908) (lf 963853888912883736) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055082509) (lf 7822338331533634011208) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7674728321559367811092) (lf 6107603027) (lf 6107603027)) (lf 1958111)) (node (node (lf 117108257235077) (lf 7822338307344378200092) (lf 117108257235077) (lf 117108257235077)) (node (lf 135252279746710) (lf 116555749523540) (lf 135252279746710) (lf 135252279746710)) (node (lf 66526426767385) (lf 8191147086930162090010) (lf 66526426767385) (lf 66526426767385)) (lf 3178801)) (node (node (lf 120407060603027) (lf 963864886311043116) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311429) (lf 107760394633284) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 7305793455477668479024) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 109960223391816) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 8634058113476532584506) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082829) (lf 720652912099065868) (lf 114912724082829) (lf 114912724082829)) (lf 16040911055)) (node (node (lf 927837191354318982) (lf 963853889584152600) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 109959216627784) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 6493974572352735019030) (lf 48933972254741) (lf 48933972254741)) (lf 3244301)) (node (node (lf 118207768879251) (lf 981870488190664732) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124061) (lf 117655798022230) (lf 4094124061) (lf 4094124061)) (node (lf 6510321755) (lf 792721501253402656) (lf 6510321755) (lf 6510321755)) (lf 3408193)) (node (node (lf 33537051025429) (lf 94566053969964) (lf 33537051025429) (lf 33537051025429)) (node (lf 127007486189767) (lf 828744803935240200) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941351) (lf 12348751934) (lf 135805726941351) (lf 135805726941351)) (lf 3457393))) (node (node (node (lf 319495) (lf 125353386082400) (lf 319495) (lf 319495)) (node (lf 3288653861) (lf 109958679560256) (lf 3288653861) (lf 3288653861)) (node (lf 7449731147) (lf 936825694213242892) (lf 7449731147) (lf 7449731147)) (lf 811091)) (node (node (lf 11879456905) (lf 1053925883205468184) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 963882477960216652) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641372183) (lf 7305703369191469744150) (lf 52232641372183) (lf 52232641372183)) (lf 3293463)) (node (node (lf 18143619768329) (lf 8043600165833586163756) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 1035947768579670106) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 8781559994178788212768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440973)) (node (node (lf 2214846491) (lf 900819988549009462) (lf 2214846491) (lf 2214846491)) (node (lf 5973286983) (lf 7305658325498614562824) (lf 5973286983) (lf 5973286983)) (node (lf 8121016393) (lf 909835982286176326) (lf 8121016393) (lf 8121016393)) (lf 3441021))) (node (node (node (lf 352267) (lf 7822122132363240767512) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 117655797940288) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843418185) (lf 7453205263087864905748) (lf 62127843418185) (lf 62127843418185)) (lf 2023639)) (node (node (lf 1220629) (lf 837755300114546716) (lf 1220629) (lf 1220629)) (node (lf 1507492) (lf 1053954470507790412) (lf 1507492) (lf 1507492)) (node (lf 48934106603545) (lf 7305793441184017317910) (lf 48934106603545) (lf 48934106603545)) (lf 3178785)) (node (node (lf 101715631349897) (lf 7822338316140471222316) (lf 101715631349897) (lf 101715631349897)) (node (lf 55531042086981) (lf 1053967665184194660) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944727638820388896) (lf 891803991590617126) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490135)) (node (node (lf 1318945) (lf 981884780768084022) (lf 1318945) (lf 1318945)) (node (lf 114362699792580) (lf 936823495189987336) (lf 114362699792580) (lf 114362699792580)) (lf 61030076604459) (lf 83571944390680)))) (node (node (node (node (lf 1597573) (lf 126450682822667) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 102262634971194) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173398212802) (lf 675616914080448524) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7315693645)) (node (node (lf 647199) (lf 83570937298968) (lf 647199) (lf 647199)) (node (lf 90673421238059478307602444) (lf 7896161336625625464904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430150867) (lf 8781541973183208931348) (lf 14430150867) (lf 14430150867)) (lf 3318163)) (node (node (lf 14295474325) (lf 8412634117704157593628) (lf 14295474325) (lf 14295474325)) (node (lf 12416630936) (lf 1026937270790029396) (lf 12416630936) (lf 12416630936)) (node (lf 104576584825608357357961290) (lf 7453376403172240179226) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408183)) (node (node (lf 120409073901723) (lf 981879284820557868) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412634141899923931268) (lf 114357464399952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909249589412) (lf 7453376415266868084784) (lf 125909249589412) (lf 125909249589412)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 116557293027412) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 102262635233338) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 936861435992506508) (lf 765688908372852748) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584210993)) (node (node (lf 5435957261) (lf 8412697165899917639704) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 1026930674257133640) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 7305631311597431685142) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3211535)) (node (node (lf 100615985488019) (lf 85769423945756) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244535) (lf 1026938370838528086) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 909815090625626144) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 900819985864589366) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 693629115311538184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846502) (lf 909835981346619454) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3252619))) (node (node (node (lf 1368199) (lf 9060679776) (lf 1368199) (lf 1368199)) (node (lf 401447) (lf 112157702848576) (lf 401447) (lf 401447)) (node (lf 14027448523) (lf 675621312126959636) (lf 14027448523) (lf 14027448523)) (lf 2023635)) (node (node (lf 14027202705) (lf 774704902110019612) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605713) (lf 981896876469731404) (lf 35737416605713) (lf 35737416605713)) (node (lf 118211661586583) (lf 8191147084731138834454) (lf 118211661586583) (lf 118211661586583)) (lf 3522841)) (node (node (lf 48930482233365) (lf 7379535393577343860780) (lf 48930482233365) (lf 48930482233365)) (node (lf 13356277955) (lf 119854821408858) (lf 13356277955) (lf 13356277955)) (node (lf 14967070935) (lf 6494001601647080685604) (lf 14967070935) (lf 14967070935)) (lf 3178833)) (node (node (lf 2080595991) (lf 7896161326730020814902) (lf 2080595991) (lf 2080595991)) (node (lf 5436416069) (lf 7305703361494888349704) (lf 5436416069) (lf 5436416069)) (node (lf 7584129097) (lf 999907975236354118) (lf 7584129097) (lf 7584129097)) (lf 3383707))) (node (node (node (lf 80999653353768227677749252) (lf 8633778871607937433624) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361715875) (lf 125351037239360) (lf 129204361715875) (lf 129204361715875)) (node (lf 101553901283135817486237712) (lf 6494019607249497178132) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16577650871)) (node (node (lf 83418980732527781374738436) (lf 954848888547180572) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 8412679184486756958292) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 8191246163922941165590) (lf 66526426882121) (lf 66526426882121)) (lf 3326241)) (node (node (lf 828746454143238280) (lf 8486421102795223040044) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111478853827) (lf 128650914431082) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 936842186350641194) (lf 15504023779) (lf 15504023779)) (lf 3440987)) (node (node (lf 53330676293657) (lf 981884782378696758) (lf 53330676293657) (lf 53330676293657)) (node (lf 114362699776136) (lf 6051198665889813790732) (lf 114362699776136) (lf 114362699776136)) (lf 109412288167125515646877738) (lf 954857688062918700))))) (node (node (node (node (node (lf 548869) (lf 963870384875814966) (lf 548869) (lf 548869)) (node (lf 88521357631641) (lf 1026920778115612726) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291179273090748661770) (lf 666609714825691148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130857656139978)) (node (node (lf 112711552868493) (lf 774702706307989528) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053944579064430763) (lf 125351842578496) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912791199944) (lf 7453277320681902964756) (lf 114912791199944) (lf 114912791199944)) (lf 1007709)) (node (node (lf 117108257235091) (lf 1053928081825726492) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 981901273442500692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332377) (lf 1071939182068957206) (lf 53332287332377) (lf 53332287332377)) (lf 3260715)) (node (node (lf 85231410240267290920763402) (lf 8043735273822407524396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747322053) (lf 909811795379175450) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 936842186887659562) (lf 15504007363) (lf 15504007363)) (lf 3277151))) (node (node (node (lf 1597587) (lf 918844284206678088) (lf 1597587) (lf 1597587)) (node (lf 1017906985415508131) (lf 918836586618650682) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 42336231399437) (lf 8781325796003048243212) (lf 42336231399437) (lf 42336231399437)) (lf 110620845065368920025317422)) (node (node (lf 1695889) (lf 918817894920978456) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 963880277863219272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 5903651740395191353366) (lf 14430134467) (lf 14430134467)) (lf 3383707)) (node (node (lf 84022336846697872777953286) (lf 8412670146501176623132) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178115550791936065562) (lf 1053958869091172436) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 6494019613846566944800) (lf 122610245066907) (lf 122610245066907)) (lf 3473723)) (node (node (lf 981886983818403986) (lf 1026915280557473836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 98531217785703672605851654) (lf 7305541231908302716936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 909823887658270768) (lf 7449927719) (lf 7449927719)) (lf 3457387))) (node (node (node (lf 11074117765) (lf 116556286296075) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 1035930176930496570) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 792710506137124876) (lf 1695823) (lf 1695823)) (lf 958563)) (node (node (lf 5436088337) (lf 83570400690200) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 1053952272021405768) (lf 11879702695) (lf 11879702695)) (node (lf 117112082825364) (lf 8781370837496880168982) (lf 117112082825364) (lf 117112082825364)) (lf 3178773)) (node (node (lf 7896026202252887867526) (lf 1035913683719208988) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11732412989545260630046) (lf 1053962166686449754) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241755165) (lf 882793493800976416) (lf 6241755165) (lf 6241755165)) (lf 3227975)) (node (node (lf 86322065875085) (lf 100063074844726) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 720650713075810312) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584145509) (lf 114355115524158) (lf 7584145509) (lf 7584145509)) (lf 3506553))) (node (node (node (lf 110511187435657) (lf 125353386246244) (lf 110511187435657) (lf 110511187435657)) (node (lf 401417) (lf 1026937269984591936) (lf 401417) (lf 401417)) (node (lf 14966972619) (lf 8191029990041315360788) (lf 14966972619) (lf 14966972619)) (lf 958549)) (node (node (lf 10134659219) (lf 7527091322972686172188) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 8486529206778466173004) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553951382) (lf 882787994900611094) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293467)) (node (node (lf 101715094462613) (lf 94565516705836) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161600707) (lf 126451891093600) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 7674737337554715590692) (lf 53332690018385) (lf 53332690018385)) (lf 3375445)) (node (node (lf 6375858207) (lf 954863184614424630) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 74772696776712) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121098313) (lf 8781650092559614853200) (lf 8121098313) (lf 8121098313)) (lf 954846692946640920)))) (node (node (node (node (lf 286739) (lf 1035927976698888203) (lf 286739) (lf 286739)) (node (lf 88521290514576) (lf 1053942375879884854) (lf 88521290514576) (lf 88521290514576)) (node (lf 129206375243971) (lf 7674512144379207122956) (lf 129206375243971) (lf 129206375243971)) (lf 7584194667)) (node (node (lf 774704907479523460) (lf 837753101628162072) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131685) (lf 128650377510976) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912656949392) (lf 936849887495585812) (lf 114912656949392) (lf 114912656949392)) (lf 14020074998952721350716)) (node (node (lf 10537345173) (lf 7822320292945868685340) (lf 10537345173) (lf 10537345173)) (node (lf 135801968320663) (lf 1026937269984690260) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 6494019610548032061466) (lf 66526963769417) (lf 66526963769417)) (lf 3440941)) (node (node (lf 102815008792731) (lf 8043744281021662281772) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111478853765) (lf 101166881923120) (lf 117111478853765) (lf 117111478853765)) (node (lf 8634112179769926238370) (lf 891809487940730928) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 109957605818379) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404677) (lf 954865383637680186) (lf 55528357404677) (lf 55528357404677)) (node (lf 100344827939107644646129676) (lf 693631314334793740) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 131407411994831)) (node (node (lf 1433759) (lf 8412670144302153367576) (lf 1433759) (lf 1433759)) (node (lf 96768634421388) (lf 981894677983346760) (lf 96768634421388) (lf 96768634421388)) (node (lf 8043744303020015894674) (lf 693636811892932630) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326217)) (node (node (lf 84023517546408279781031942) (lf 963856090218020892) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550750362) (lf 981902374564741206) (lf 12550750362) (lf 12550750362)) (node (lf 122060489244826) (lf 7305703374689027883040) (lf 122060489244826) (lf 122060489244826)) (lf 3309887)) (node (node (lf 18143888236557) (lf 1035922480349102124) (lf 18143888236557) (lf 18143888236557)) (node (lf 118210990497987) (lf 7305577260705321746440) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143526567) (lf 8781587024572645507120) (lf 131407143526567) (lf 131407143526567)) (lf 3309935))) (node (node (node (lf 13221798021) (lf 117656804851798) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 954873077803057216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 7453376395475658784780) (lf 7449747535) (lf 7449747535)) (lf 974931)) (node (node (lf 11879456909) (lf 1026904285978066968) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 8634031101774372962380) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 8781415873493153955862) (lf 52232775721031) (lf 52232775721031)) (lf 3211543)) (node (node (lf 18143619768341) (lf 85769960947740) (lf 18143619768341) (lf 18143619768341)) (node (lf 11806208975238779502624) (lf 8634103167064992415834) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690001951) (lf 8781541979780278698016) (lf 53332690001951) (lf 53332690001951)) (lf 3195211)) (node (node (lf 86321998758028) (lf 8043681236124437119030) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933703852103) (lf 738665111585325064) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121098343) (lf 130849266401342) (lf 8121098343) (lf 8121098343)) (lf 3375485))) (node (node (node (lf 900803497552822404) (lf 126451891093515) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 981902372551442496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 6493974571253223391252) (lf 16040845519) (lf 16040845519)) (lf 7986798647)) (node (node (lf 14161207443) (lf 7527109337371195686940) (lf 14161207443) (lf 14161207443)) (node (lf 11879678096) (lf 8634112166567665778764) (lf 11879678096) (lf 11879678096)) (node (lf 53332287348821) (lf 82469278171158) (lf 53332287348821) (lf 53332287348821)) (lf 3440925)) (node (node (lf 88520954912905) (lf 8633977040986658373676) (lf 88520954912905) (lf 88520954912905)) (node (lf 8338874188302428700867) (lf 1035953266137808996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517712) (lf 891813892429758502) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490133)) (node (node (lf 10671579287) (lf 8486466144289054965814) (lf 10671579287) (lf 10671579287)) (node (lf 110514274869385) (lf 7674737322161552801800) (lf 110514274869385) (lf 110514274869385)) (lf 13282196226605658701896) (lf 1026904286984699928)))) (node (node (node (node (lf 1106053) (lf 116557292929088) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 954865381221597242) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576194228418) (lf 5903633720499123699724) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7584194661)) (node (node (lf 253969) (lf 1026904284635594776) (lf 253969) (lf 253969)) (node (lf 59926672416781) (lf 918844281589432392) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 7453376399873705295892) (lf 6107619411) (lf 6107619411)) (lf 16577847519)) (node (node (lf 14295441557) (lf 7896125283639350624284) (lf 14295441557) (lf 14295441557)) (node (lf 1107986675685179542) (lf 116556286394452) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 103972048137830297584074776) (lf 909828290133966874) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3260721)) (node (node (lf 120409073885339) (lf 8412697176895033917484) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182341) (lf 108859906261062) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 7453367408067613327408) (lf 125909316706469) (lf 125909316706469)) (lf 3375461))) (node (node (node (lf 2483200005) (lf 109960223457352) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 981886980865081402) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 738667310608580620) (lf 112713566560397) (lf 112713566560397)) (lf 16040911023)) (node (node (lf 1187857) (lf 963853890657894424) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 8486529204579442917448) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632900) (lf 828750302432985110) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260685)) (node (node (lf 100615985504407) (lf 981870488727535644) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575917) (lf 8486529212276024311894) (lf 4362575917) (lf 4362575917)) (node (lf 6241869909) (lf 8781442900588476366880) (lf 6241869909) (lf 6241869909)) (lf 3440961)) (node (node (lf 18143888187405) (lf 8043618185729653817398) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023060679) (lf 7305586267904576503816) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 107764488273988) (lf 131407143297191) (lf 131407143297191)) (lf 3482023))) (node (node (node (lf 581639) (lf 126452897726560) (lf 581639) (lf 581639)) (node (lf 2617548809) (lf 109959216431168) (lf 2617548809) (lf 2617548809)) (node (lf 6375989319) (lf 8781587004781436207116) (lf 6375989319) (lf 6375989319)) (lf 811059)) (node (node (lf 14026940553) (lf 1053925883742339096) (lf 14026940553) (lf 14026940553)) (node (lf 4362477615) (lf 963882478497087564) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215151126) (lf 7453277321781414592534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231)) (node (node (lf 48930482233367) (lf 819749697698054188) (lf 48930482233367) (lf 48930482233367)) (node (lf 4765294659) (lf 1035947769116541018) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393488019486) (lf 936836689329520672) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3457357)) (node (node (lf 2214846487) (lf 900819989085880374) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964745) (lf 747672310840082440) (lf 48933166964745) (lf 48933166964745)) (node (lf 991335) (lf 8781560015069509140550) (lf 991335) (lf 991335)) (lf 3473789))) (node (node (node (lf 614411) (lf 7895909108658213191704) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 1026940568519524416) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 7674566191972782178324) (lf 62128917192781) (lf 62128917192781)) (lf 2023607)) (node (node (lf 15944596496403) (lf 837755300651417628) (lf 15944596496403) (lf 15944596496403)) (node (lf 1507476) (lf 1053954471044661324) (lf 1507476) (lf 1507476)) (node (lf 53332287348809) (lf 882787996242837526) (lf 53332287348809) (lf 53332287348809)) (lf 3211553)) (node (node (lf 6789122479188201341064) (lf 7896125292435443646508) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926090784102505085681668) (lf 125352379547748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 7305703380186586021930) (lf 1859683) (lf 1859683)) (lf 3342681)) (node (node (lf 35736342732825) (lf 8412697182392592056374) (lf 35736342732825) (lf 35736342732825)) (node (lf 936859236700815496) (lf 5534689831825006821388) (lf 936859236700815496) (lf 936859236700815496)) (lf 109412288176133265261609034) (lf 819740903148535836)))) (node (node (node (node (lf 1204359) (lf 7516717063) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 7822320309438543102010) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 7231799293808627335180) (lf 1679437) (lf 1679437)) (lf 7315693613)) (node (node (lf 81605370723245044590002182) (lf 7822320290746845429784) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 954873078608461896) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 7674755343157132083220) (lf 14698586323) (lf 14698586323)) (lf 3350935)) (node (node (lf 14295408773) (lf 918820093407363100) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 1026937271326900308) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 936833390794637338) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424567)) (node (node (lf 120409073868947) (lf 94565516967980) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670170696942895236) (lf 130850138996824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909249589412) (lf 7674737344151785357360) (lf 125909249589412) (lf 125909249589412)) (lf 3506533))) (node (node (node (lf 10000343173) (lf 1035944469373550603) (lf 10000343173) (lf 10000343173)) (node (lf 3691372583) (lf 8486529196882861523002) (lf 3691372583) (lf 3691372583)) (node (lf 936861435992506508) (lf 828759097855049740) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129856716849)) (node (node (lf 2214731785) (lf 981868289167409176) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 8634112164368642523208) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 7453205264187376533526) (lf 117112149942421) (lf 117112149942421)) (lf 3244303)) (node (node (lf 118209782145171) (lf 85769960816668) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356211759) (lf 1035945569556414550) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 936836688792502304) (lf 6510321741) (lf 6510321741)) (lf 3195205)) (node (node (lf 85837127663780156267462668) (lf 954863182198341686) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 6125039683181291503624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071983720075411622) (lf 936857579513495614) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375481))) (node (node (node (lf 1630343) (lf 1035953265466703883) (lf 1630343) (lf 1630343)) (node (lf 319497) (lf 112158239719488) (lf 319497) (lf 319497)) (node (lf 14027448519) (lf 7231799298206673846292) (lf 14027448519) (lf 14027448519)) (lf 1859795)) (node (node (lf 1204243) (lf 7379472334386467536924) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 981896877006602316) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653068487) (lf 8781442895090918227990) (lf 135804653068487) (lf 135804653068487)) (lf 3162395)) (node (node (lf 48930482233353) (lf 8043618180232095678508) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 1035953265466703968) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 747687704002871332) (lf 122610245099679) (lf 122610245099679)) (lf 3211601)) (node (node (lf 4228112411) (lf 8043735279319965663286) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 792708307113869320) (lf 44535120437257) (lf 44535120437257)) (node (lf 925797) (lf 1071965570348023878) (lf 925797) (lf 925797)) (lf 126452897726475))) (node (node (node (lf 81000833945388945089052676) (lf 702645112269930520) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167055019) (lf 7516979264) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901350691461298454544) (lf 7674611227969055965204) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1693419988264583256)) (node (node (lf 10182981044251920580612) (lf 981870486714056732) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307680279) (lf 8486466160781729382484) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106505241) (lf 909809594007109654) (lf 48934106505241) (lf 48934106505241)) (lf 3227943)) (node (node (lf 828750302635278472) (lf 8633995055385167888428) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125907571876035) (lf 720652914045222924) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772459235) (lf 93464394448938) (lf 15772459235) (lf 15772459235)) (lf 3473755)) (node (node (lf 53330676293649) (lf 1035927976699232310) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663051) (lf 6124985642184786214924) (lf 1663051) (lf 1663051)) (lf 131407411962059) (lf 1035922479140667403))))))
set_option maxRecDepth 524288 in
private def p26131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bb23d0c7bd0f411b2e3de86ca8f2b1f2c75d473d8f961ea239dc73d0e751cae39e872a8e271cf438946f38e7a1bca36ec73d0db91e4e3ca87928f031e543c047758f2a1dd23b7c7950edd1d663ca87588de31e5437847a78f6e1e9a3abc7b70ead1e763db879c8f471f743d147318e621ec23bbc7310eed1d9639887648f131e243d747878f5a1e1a37dc7ad0df51cfe3e6873e8d1f1f6c34747d98fb21a3a3e8c7d10d1d1f3e3e7868e8faf1f5c34747d58faa1a3a771c32103be0af41a14e8b81ca014c7454ee1819600f47444ea780ba3a9a75ac6831d69092e02e824a84a70174129424f80ba093a126c05d0499094602e8250877b017c1de414380b6050a0a4c05b0291052e02d814a80d70164035414780b6051a0a2c05b028901b602c806c877f017c1df43c180be0f021ddc05f077538ee1b28e3a9c5b01047164edf80b607ac0b581429c2b162c01547118f6e1c42380c5351c2915462a8812f0daa1cbc1a345518aa21c041a343c380be0f0a397c7890e5d1d4e39887529c9b010472646df8f961b7a76ec0e1029e049a76dc02707413b6610d823c9daf0edc27446c180b20104036409f8d82027a0bac04102e93b5606e845f01693b4e24987b89da3037474cc4610169020674c80809d9f01d474d4ecd8e861aa2765ceaf04093afe1ad8ebe9d1b1d143a7c7cd0e9d1d1e16280b48d7f027c74681288d77027c35d86bf0f961ef4354874700ca001c1d24ec980ba0b1c05a4ec783be01cc07283011d353b1602883d3074d3b0e3ae847c8d8b1b1404f4ec185e60c5275fc5f508113af619e8200860715ac71542ff86060bfc3dc4ebb8d76027a380c701013d1eee08e84c68cb31f4c3dd86589d730c6c18a4eb780a200c41f180648f6b02bc05487b48e5b15ac23f47018d821eb4396469b8da21b8a00ac015013e1c0434d47098f121c223a0c7bd0e811d36398874c9d333a6404f46bd8d7a027a715c09f08fe38ac35d4eab9d560d4a136c32104d93ad629a84970a96147a3bdc05d0ef53ace03a826c9d630cdc16c83528e4b1f4c3924eaf8da21be235cc7090f121ae2756c0cf054a0b9a755c7c30e6d3aa611482f89d4f0b1c1254ea58d1e1f043e987d080d3028c05480688d471a8c3b7477b858e1ed2247c48f0ae11cce3e9877a8e471c8c3ee87328f871f143e146c38d86027a3b4c7d30ed13a8e08782f69d430d2c353c6a70e453a7e23180b48dff1ef437f46ab8f7a1aaa74ec15504013a6e029809f1d1a04ba709c7dd0e451ace3e686b28f7319643478e130f711c163e687049d331aec3e586b08d3f1d3404f869f0d893a5e35f809e9d2b027c1d386bf1d271ef43a34e9186b613541d64069807e01a2747ce8d013d1c6638c809e8da31ef43684e8d8da21ef435f47198d823904093469d8d3a1c62366c7cb0d991b963d686e49d1707740934e8980b201a2370c7cd0dc11d0e3e587428e031f3435e46d38da61eb43804e878d9a1f2c3544e85840203ec37b86c98f9a1b22381c69d0e051e963e987a49d0703b40d44e81808a023a3dac21b049501be02c806e8d431a843da4e2580863892390c38709811a9635287209cff088c33046a38d461f1a73ec54103f215c2399c733069939ee04284449cf306140dd4e6d8412074272fce5f0e4515ce34785731cda1f4273bce3d00551a9e35387329ceb15c433384930f1e1dac25c4e73843a011c11e4e71893a04742614e6f8e661c6e3ee871a9cdb1f4c3c64e6b893a39a608884c28cff198c33f4307824a0c1a733c6ef0ed71f143b547798ef21f7437546db8d461b6a732c7810f2a1ca2731c7671cc31f743bc4e5f8fba1efa3b8c7dd0ee1397601280270b1d396e11282cd0509396633884fb024a135a72bc2cb050939561c9843a9ca7104421d4e518ade123e3e187c50f1d121e24380a7091d393e00c80270735136627084d901e5393602c80d500d1389e1b28e269c9711941b2841c95cf2b9c72585c70bb62bca725caf90b922bc2573caed15d6173c5734e498bae29125f7cbef17ea0f445f84bef87ca0f545f74e478146029c2b2867509d1391602f83bd0cf20eea721c7491c831eb43694e3f815a00aa71ec21f0cc1139633c84e500be11941de4e3b80be11941dd4e3988ce107271bc0eb095d38d632d865f09cd05d6069805902ea01a23c2c7cb0f0938ce073812084270284054820e841b084c051820c9c6311842464e2f815e083a716c05901aa01b2715c7cb0eb938a608282310055389e232841489d713ac32e84e49c430d7c7104e2580b2035c1f9806c9c47016422f83f107793886219845d0829387e25384a91c360bd270ec68f06961f443e987349c3708ec11a802a9c3319b4289867e9c2f14e434184010c26147470ac68f0ef2384e3ee87ce9c230b341434e0f84420a0a3ccc7d30f31383634185390c42382e14c8e098d1e1c443db87d69c0f1a0c29c84010a45381629a851e9c0703ac07881ca9c03198c33585010cfd37fe07881a29bfb197c32e85c10b760b3c1254dfb9bf62c542798b329bf713e42828b029bf3198c336867e9bef37dc198833911e937de4848335143537d65358337131537ce19c833b12cd2386484833711c137c625084a3005537be34282f1067a0cc41914ded8a6a1a0c2a584970a3937ae30c853f085537a616f861b053111d623a847915c9) (q (ReplayFast.packedGroup 6 0x43c41f87f10a0a07f42ba421f90d6216403b8071043e1c9c3ab85210bf620e4216c4770c3210b22fdc70d10be148440e8859043e1ca437886510ff6384c437866310d61f7c039807700e217ec3e7861b0c1e1ffc434808d0eaa21442088ee9088630ac13c8383072a065401547558e1a217c40e8859043e1ca437886510ff61e0403980770eaa3c9441f83930f7517ee03980770d061a143408851102617ec434470d8a42207442c821f0e521bc432887fb0e4e1e9c3ab8e1310de198c435807300ee185c79d87cf1e6e21a434186851072214440985fb8822065c5c3452190d621bc42c853f0a7a20e441f852107263ce2290c8590a6a214429e883f093e207410f87290de219443dd87fa843f148410f885e8a4321bc2ed886a843f207442c85fb0f821bb432887fb0a42214410f86930fbe1c3429f853d107220fc24f8393098e198408d810b0f07160c2c0802a8e1b207442c85fb0f821bb432887fb0f8e1e4c386886f043e1484428855d109613e42a4886b00e201d42f3856f106211c423b883907121114729808d10d21ffc3078f488ca3150479945fb90de087c29088510aba212c335885909f219fa290c21f0d261524437866310d6216403980770d0614d43aa85210f021f6430b860f10be1944434421f90de21640398077043e21443c1883f1e4a14143be87c30bf51e0e10f88510eaa21bc42c807300ee1e0c3e085fb09f2144c28784c10986212c3f88831020e19d427384e31cd60e1c09c81671c4e068c68b47838eaa216429a868310de198c43580730e661ea475a86170c1e212c42f88690cea19462bf86608bf7087c428875510b214d4341886f0cc621ac6fc880f0cee198432888130d320ca4311860110d2183c2fd875b8f461f3a328c07300ea0c9c328867e8eab216429a868310de198c435881d00e601dc24885230efa1e0c3c087330ed61bcc3ec878d1e66186430d86170ff620e43ff885f011a195c41f849d0726212c222854b09f211c42b746578a0a12e425b80f506e2074422281f508e215d210fc86f10b220743ef807700e2087c43486570eb6124432f84a5093e212c41f84ef0cd61d5441c84110a62183430382cd0c623cac3778f330ff6064405a808518a53cae794886e8eab21ac42c807700e211dc30c8f2b0eaa10b23adc65710de198c4358859103a01dc038852d0a5e104441c84770c3210b43ad87570de61f5c79986851e99195e42c853f0a7a20e441f84110b1f127c296421f90b2207403a85f10cae14fc2a0853d10721fec41f849f0a5a14bc2068197102637bc40786770cc2047426382f90b2e087c2c7465790d6183c340886f0cc6216440e807300ee01d43ec87cf0f521bc43d187c11e6617f43fd864d0cae0c9c40981970a5e129424f867f109613bc41f45fb80ee01d430785fa9e4b14dc7924f4d9026065c3fd4f4b823a0be27a4c2df05353d1e70986ea9e8b09ec3044f438dde1bcc3e18f418d1e192c33f4f3f8eae1dfa79ec21d05093cde03b80711e6d3cee03b80751e4d3ce62ed885e9e6f11dc2164f35832e0caa799c07300e23cc619c8f2f83f606f2796ceb51e521df2795c76b096e0dc41ba859910bd3ca63e1867e9e4f15e42fe4f25892a148a791c6750d313c8603b84550f293bae1008eeb00f93c7e02480909e3b0c841a34f1b8d661d1274cc1ed01b63a623e6c05309aa1f34721812e9e2f00cc02980b91e2e1f2c78cc6cd0d613c5e0db807c86870adc1a483429e2b16143034f13856e0d24361872f06853c4601883cd074e3b3676680649e1f00f4048455b8ab63c36252852c9e1707bc07681a09e13149c6ff4f078c7616943134f0583de059c0a14e1583c60c04093458d8b1a38522d9c5ad0b661982781c58f0cc13c061b483670cc13bfe1b1839a9dfb117c1de4efb88d60f0a77cc1f302853bde06a8ebe9deb15fc2cc4ebf807e3afa779c16d1c9937ae19081df030d1b8e0c38deb0dc53bc624e87209ddf15b423d4eed81ce052a775c6b30ded3ba62bf860c9d8f3b1c07d4ee788be0eea101c56d04053b96066848c9dbb38f411e4ed582523b1e36686c69d8b13540974ec38f2a3b0a75fc1731d113aee26585a307853a460208e889c530d5c1d34e0588be0f0a6f9c07d0d6a37ae36580fa9bd31a3c39d834c86c70d8c1b0866082df034c0b7803f1d1123863ec87930add1f760aa8e8a8aa3079c2a8408180e20202272c4e509cd1f6e0898e2884db01d4136472d889a1cb23e9c0771d7d156622d85588fa30b0476347cd88a63a423e5c1d71db91f1602f8ed48f7b112c762406580a201922fdc6810bf517f634085fc8bf31a042fc45f78d0217da290c6830a411476341851c8b2b19942ca418780e6061a137c07504dd06260398188831701cc0c543a980ae0ea21d3c057074d01f6038807c880f01dc20343a580ae0e921d6c05707590eae02b83aa848b0154122412f80a604ba094c053025104ae029812a825b014c096412780a6049a202c077080901fe038807e8f6f11dc6f544bd8cce12f225dc667097512e633384b884e301d4138440980ee1022191c6850645148e34185228a3f1a0c28f47b18d063812193c685064d0c963428324896f199c25b47af9be623823d6c3371bd11dce3e287728e3f1f1438f46d98f8a1b623cdc7c50f351ea63e987d08e1b1f4c38646ed8fa6) (ReplayFast.packedGroup 6 0xf145ef84ff02e20f5402f805b00b20faa5efc05d00b22f7c12e8bd687c30f541f08be8975f017c02c8baf07aa2ec21f5cbb7178a13442b4884887c70f8c1f58dd0902f205c16f88408fdb1fb45f84d67815602841764c9b8cee3faa5f5c5371f291226244880b87b20f1405680a100be01642468bee8fdb0f2c5f54489a006217402f805909121fb441e850917e20f8c6e847ed891202b4054805f0fda3774260849d1ff912268018c9b00be01642448471101635a43f68d66901711c442e805f00b220f42848d671ad11226801885d091220f428483c5200d12268018c9b10ba12241c985e110a91fb6801885d1936145408b87ec89130f1405680a10046005c244839b1ad235cc27e88491fde19f433c880a9ae70f1405680a1091235a402f80591acf2fc46dc82f304ae359a6b4c05f00ba35d47f88d729acf35a41f38d66a0230fa41f58dd89937404402c805f175e0fac64d501187b20f5402c8bb0a01307d40bc500380b240148019009176140363a48e931c823a5c0048128a013400c802805f00b22fc48049011201a401402c82f3179d404602c900517c5403680283d504b24032807c57d0b35403602e805917ad402e32f865b09d1402628785030a22211408b87f4a00f02b4050805f091a3762802c3d90b870fac02f805d04be35d22dfc5c30cb616fa801c50f0a0613dc4228ff9109d31960aa8c64a00310443034d1786020b0468b4fff811a11127fec49f0ac93fee1ad84049ff319d47f74ff78a7a15c278dcf1b00fd3fd630b8fa49fe7124c25b4f1186ae3c427f8c05f00ba01641e783e717a9095612a825717bd13fe7f884ff1092144441444ff89f613fc4164ff18fda1f9427b87e89fdf017c02d849d09d1202e405824310ad2ed65f181571769348e12286d3025d2efe6918bbf04ba2f02691c25f04ce348a7f6cbad04be31ea7f5c05d00b60c627f4c23905e93f9e02f805d1fcb15f42e0431180ba016c1884fe38c0618142dd434383b20d0a7f0ce6f06993f7e32f82269fbb0cac14543c986ae0f241d24fdb807a032c0354fd98c5e16142dd4fd7886e3f561af84148a4f149c0d447519cfe092a313c4070c4e1e243a84eb386420a447ea81870006003c7594fd58dce1b9438486b704da001403e4fd38a36062a759c2b31d653f460ee80e5025d3f3e2538fcd86da19827e5c2bb04893f2607784dd02953f1e0f1812e8817102c2ad4fc5819601b27e1c4690bfe0db420b4fc18f4e1dfa3bcc145063106f628f877903793efe24e8fbd8cfa1982702c3f91c0a0ff27ddc03f00dd3ee618d82f68967195425985949f670cec7d94fb78822110a7dac57d0b31217e2cd8599009e217a7d9c62100f610c63eb875708613ec6312857b0bed3ebe04682aa9f5b0dfc1c8802a9db7006476d4fab8c3e0cdc11682d905393ea602480949f4f0e341fc4f918c263e427d2cf490ae13e8e2008dec9f431a2c2b84ed78cf23b5a7cfc4551f3b18a43c486c29f3718847cccf290fa9194629e86630a0a1f643ea876f0ca13e5e200851c9f2b125425c43078ce20c1a7c9c68510b13e462bc826b080217f23adc26b0eb617e2191c68506660c8a7c7c7d70d4219127c6c68506453e2e392871c9f1312942994c2d836e06b461645218a421f527c3c859096d3e160d98c349f070b2c110824c9f033a1c0934f7f858e3dd27bec04901250c8e30a826b0f9e384c1914f7b844a19827bccded09f2152c399878d0ae13dde03a82b30d853dd610d824c9ee711541ad85ab07593dc62d583aa9edf01dc22987948aaf159c2ab4f6d81b207b405a4f6b88da0f027b4c2c5053e3d9e10e82829ecb009c7998df102413a460698e909ec717842ed8ac09ec3173c2ea85c915753d7e19b834c9eab016c7aa4727894a1c9a7aec5790b293d6e212842118113a966fc83371d493d6619b82df1c393b3676683a49eaf30440ac8bf69eab017c2754f5381b603346074f51884a01fa7a7c3d307553ace148807d0d723aca7a6c5b704a53d263c987d89e77030c22486be9e7303840728bf88d7f014c35f469b81c206cc0ee81870d3604a279bc04f00553cce2c38f2b8cf61982747c4590b4a0e9a73ac0b3014e093400d806c9ca707bc076814a874711941d14d1783ae3a3c0964c53858e0baa177c26906510ba617780a505d1285e04681d091e323c419c8a168d1b1a342778e749857124c27784b8970f1294297486f81d20682435c65f0b311c8624f872090d3034424543a386ca0ef21ccc399003a0e8a42fc35f073521663b787d890a314d42b8484b893e130a41fc49f098d20e611c82f8906319f4276481d8cfa0c52409c38d101f127426247ff871a13223fdc7d70f4e17f23f8c65f0b361664027836107351f7e24e84c28f770e4c2cf47918cfa04ec18a478f8afe181a3aac4110a591ca637887d88adf1e342b74727832e14ba386c38d0b3117ee2c1802a8a431dac25c421f8fbe207442c886f10d6087c346833906620cdc3fd88130ffe148441c808d0bf60be415680f5023a0424087811904ee20fc01587f10a0a07f4345857508e211e4222837b10611a2e3c6878f0ed219463e184b90c9e19fa2fdc81d043e0cdc3ff886b0bf621ba290c81d043e0cdc3ff886b10de148417c85fb84723ce2290c859043e1a2c346886b1e6e1d5c3c88477103a0ce43fd886f023a))) (q (ReplayFast.packedGroup 6 0x2b124d2d08d0c36185c4d2508d96e6187c4d8508b828613b27fec5411ff9422684485390a6a2b92844cb4b0a7e2b7a843c67b210b16243305083a1062d2c29d893ea10714d42a08936a1030de4194506d866e41b283fc48f0cfd41f624f84c110960d7c026839ca0f719e43304ae195c2248429f893e95c3151c2a08ae4923b2b8429f854112392b865708547127141e624f804f0096131a83bc2d91c3940468088284924b277c29a89e09247248c29a853b1249248e5838541124541d624a907389262cba498c545126140462c19010926314dc29e8930873f013c1cf5071892a3e1a837c3370fb1416e29b85430a7a2b62793c2691e4d1e7e82d879e8bf716842cd83950bf541b60fe8816a0d71cec758420b815e082a7c3c6671f0d41a602380949f9b0dac7e64b3189e61414598497b8c2225ea833c79b1ba1419672d85c095d32ba430f861d12fd2ba64d2862115d125ee30a861312f5246e48d9065122a14fc49250658a82151c566491b8a8614f42a2891aa0c7011c048506183f637a282fc2d3055141760688090a0b71dbc25e505983f63aaa82bc4ad033e14ba3ccc67f0f821e643b484b3096d216642c84bca0ab2d8c2778b3ca0a719e42dd505186ca119420b504f87ea010c1fd4c5786d603c471f841c9893315c3218c48a09b19d43305035814a029c81a48c383f607dc461504b883a11742224897912e240a43ec1fb10f941262ed85dd158d411e73283269f6719ac7d95045804a009c14580b3083915be399856ea087035c0365041890a02d281fc4a700553aae755867e9e4f1844793503d827613aa81dc207016940e61b6841c8caf1f043e387690f26195a32ac67909c5192633b86988c8f1dbc3cf45fd8caa191c32485fd1f82148a32ac7cf0ff6398432a50378ce6171281ac28b00521072819c4a9005540c62828509156140be2828509156540b61c48fb4a0570dc42cc5029862a409e0f780ed034540962798f98a04719cc2dd41c18e520702810c0dd05d92a7627c850f1539407e0fd894ca03b38dc330501b8056406625486609cc712547928e63096d405e254813f106140560648ec28f1739843c55013876e395a808c21d0b3d1fee34087faa00f07ec40b50058c1e2dda801c2c505d9225e0fc88969f9719947e54ffd83f606ea7f8c66b1e513fbe11082cb05153fae0fd8a929fcf140c28284ef15553f5e27c88a89fa7183c30889429f971a0430885790ff53f165be861716e93ece27c8f98837b14ec0de462788aa189a759c2b71d653ec62a38fb29e87198c7a140ff807203fa2abc44d0aad1f360f287cc9e3b0af478e4f0788b23c1a6e8c6111ba12f9619a8be487c70f641f14f7183c23f4a7b1c4591ee11f4e2e48f6284db0af4136472d818e1cb22acc4510fa5079e0f3855881fb00cc07e4f5d8c223d727cac60f1f613e1606a8c529e9b0b3c7a64c2b8a7a30aa782c0ed1e091f2e02987ca9c33198c70c452783e2149a7b0c10f1f713d5601e8fc49e1307c47844e5b8c02396a707c2cb1c1d106620c8417093e0d7c26346558caa148a700c6a31c013d260cb8bec9e1f086c1254ecd858e094207fc4b501fd1aee35d8001001a3b32775c21b049d3b562bf859a87530d5c1d44ead88d20b3430186389cf308647e54e578cea12942ae84e29c5715745c348f191e20cc419a88fc9bbb1da425c49198a6e246251fc5db0b9e28fa6e8c3751eb936e66dc8dd10c32185c5744dd19b722dcc30e8af49b73183c309861115d534364c4861b164924662a2854312311cf639e8f851a1917462ee85d10bce2dc26bac67b0afa16ea6b9c5e90ba62b0a5f7cbef1ad30f648084abd8bd617a455e4c2f8b8e17742ed8ac2956f2af47b08ab68a4f03c42934bf381963c3a5f8c21d04792fb624f852e97d307c44374be58a7639e25efc66106c62f762c4802a86f3088472b403b80760f742c9837897ab162c2078606979b0364108430f8b7e16ec187867902952f165e28a6509e62a025e2c4ef09f229b24e2c9c1138a13bc4df4bbb858e0932424c2b70192190c715483d89ea13ec2808b169077212441e84f91075212628284f310912ede29b8495096d2e9e3398fe6902f3d242ba480b83ae031435f47fd81723baa3f0c4af0cc11cf60db81ad185d1b1e39e86288b870d4c2ba83d58f261ce200bc80b0b86005a1a2c2df066e0d4a00bc05f00b20f545ef801717e103f60db80b900fd02b63978344806f19f418c4017802e1424281885c802f016402f805b176e054c07a80a9003e35cc3638ba7002e2eec0d181c50ff9005e07a8d73078a005c109805900be016c5db815301ea2f140bc81ad0fc1005e02c805f00b62edc0a980e103ba04a436786c90dc21b1c5d380f5015a06ac07e8189007200dc5f48bcd1fae2fb428d801717e51ff60bc87e70fbe1fa200bc05900be02b405580a90046005c756856517ba1f7c40b839b011a1ff2363c05900be016c5db80e10d8e2eec0ee8ed51ad11b1e019805900be016c5db80e100ba2f54054801f034606ac07e86c70d9a38545f24d73909620f428788449ad300cc0d980fc9acf16645f1c65f098d2f7e02c805f17be2fc25f0c62d0b892f7e27b84fd10b92ebe02f805d0cf2170227fc26b1bdd1226335867e87d707ec2ba43d5a00a017c02c83eb17c20f545f143eb975e359c24485491eaa) (q (ReplayFast.packedGroup 6 0x25fc4138acb09b629e4585899b0a0a3a944fd8f61117d136e34086a10cc643b44bf88271596136c56888411bea100485287cf1cc237b4581904d0922431470344db8d021a84331897f104e2b2c28284db1302297419b8ea521aa276226dc6a10a0a209c565840109b6200c3d2888690073d8440189568f4b43b440090a512ce07f47bc8993209a12a4253841b1c360cac17c81c31aa5136e20084db0d4214143d2889b1ec2271c401c32b0cda060c794877d160d1e964138acb12fe1a84340866321ed136e35085050d0243b44bf8827159605343d28821214a200c1959081217a060c82684db10660dc48544803829a0c7456a8e1f20991e96331897f104e2b2c83546a18d42209c566897f1596268458b8a810cce0cdc3e78e61218a2d1a350c6a116b61a0435090ed12fe209c5658adf133a2c344298b5d14f611dc33390a50f4a3e3c46086230c4a043c5ab82f90ce616ec11a866106ce4302350c82715961a84341897f104e2df459389b315ee2a443338477215e0cdc3d288d7021e0be411482ef1c191e96333850720d91a8641386a1131a1a84341897f104e2b2c5368ad3066e1004195818305de17f2350d0e921da25fc4138acb0f4a2b0c4b489831006222420090cf08ee4294087897305f20cac11a82e303064304583877f0f4e1a847ca864521f226ba561c7a50cce43a4341897f104e2b2c5618da514be229c19b810f0d1e0be4389822921253696876897f080211dc6d28825113a429408782f9065608d416d818321822c1c3bf87a70d423e543228a8d21f3188c850c673076216ea6d2c6670d0625fc87b4ac3a1d2209c5658487158617ac54d4ac38cce1a0c876897f219e11dc52b88371f1e0b7c85286230c4a0ba46d28ac31c4e408a3d2d0e921da209c565850721f225a44c1880303fa100423b90a50aea42843c689950ed21e9487d8f95135d43e628386670d0643b44bf82db20d60ba452f8825080211dc85290a114ea4134253841b1b4d369620084771b4943a64138acb21d22ca2877c4a7209943a6341897f15f226d487c8a9295ab199c874868314ba43bc56a50e9892a1a0c20090f9138e29cc2a590e8a1f719e433084910952129c25c8e1b01ea0be27c7c2df066e3e3a45fc99b117e41ac53c50f98cce43de19b87cf1cc24314583456f8a6a15bc28e506b866e07f4835868ea1eb129c33050f38656064c87690a50b32166c1c18e1aa1e3398428f50ef866e152c0fe8fa4a1db0464875c23b05f1263e5378337131d43a63b98deca1cf01240e74e59892e152c72c50e587221672871c54315c5438610d85c0a1bf119c20b47b18f161ec2868c57d21a143762e09053a0a6436e167824aa1b304ec84050d78afa167286ac683104e2b2c195818312fe1f64838878106e243242a490a8a1a70edc81e50d1876e414a812c66b2049416e33d83b70b812b2e82d8acaa19f1254200850306e611cc25b842b219b1d5c3b64e5185be0d4a567ce510cfd25d64ba86210c2626224bacacf0c2a25d2864c4950f612d1e5728a9d1696381c5b540cd8396073c0668092806f04ec01b4b07892a381a1cdc01b00520e6a566c6830d022d1a565cacd0a7e14d45654acd959a14e458350c78afa3caa54aca950a7e2a7a852c5830b024302393c55d0e4d142e28587e49a1b1414284850d1145262e686860f0c2a262a584c6830d022c22851c01d01120e54825450b8a0e142c55a4fe79406140c4eb4e7b8a7a14dc5a54a4f949e2992731c2d906952a765a58495162d293e2878a4e93c3278428489d08fcb23244528503116513de00b87e489e313c47f38a9d09ed20ae5528b29161a2c1423c882a9b932c2c75a8b02906714dc73144fd804a12bc85144f189fa20cc2784aa78a6a2c32454d0c7218113f657d8b1709fa2a7a419c4f30a122a9a416c0db1cf520ae29a90cc89e32ad42788b3489ef2c1427b8aa4905322a475a88aa904f43248528397071a0e141c9811d05f208d46e490c103ea005c4138833105a20dc415853f0fbe10047bc8828a14b127c7a481970a66119c85250cd9d6a152c2b750cb8cc63e62864c11d0991431e0558284a18b060c19548a18a2613e428788a0a187127482650c18056064c19550bd8656064c85e50bfa17e140428a8aa6a17f228c27e88b4a17b0cac840818f028942ee0538564a173152c5a24f7d933a3ad44ca4dc983a2072c7be8193014200aa6a1d0b91b9215b46a150b98ad2159c69f50b796b6152c5a14dcd9a82371c2b58dcc9e7701dc79d50b5841207440658178a167072c0e780cd042142c67038eb515ad42be5be82df136542b6341868116b527e6341868113f13d063e48f40a097412c22149eb8cd619b44f550818cee420418c50ab8652396c33050a98c920ca416690110651429e32e8314a14b0e4c1af8416a147160c33050a18a9615bc6f6497f92fe184c84fc6150c1e26024ccc99916b218544cd49998c1e186c4cc508da11a185430789b4a13b42743098615130542764d9862115ed426e08884c8a133091c84bc5c10b7a11b41dd470f8e1e1cdc1a981f506520744134807905354256387909385de1eb2838c68320e142463d4908f8e6a0d4a846cb7d0c3626ca57ac67317bd25fe4bf8af50c4226c23b9c77d0ee639624bfc6190c3625fa55cc7730ef9179e84685db0bce2ae2846cb730bc2) (ReplayFast.packedGroup 6 0xd062f48b1c845700540108b1f004226a45ba86150d022d8c29e866715120cdc3d287a90f021cd479a8b53092a08ac59e867506560ca40c182691e4a43240e185f31f1e2dda115d0c51d6900562f184d70e4e00545668675162e2d2c54e8e7b16d615e430889a10cca2a041958329030609a40e1c3370f4a1f3c3c087a30a3e070c2fc401589ae08ac00a422f9cc24322115c5e3065208ac4da867506f2171c2ee89af12e60edc83285be84570ca4134832b03061c9c85685df16fa187c29e87270cca2a4c19b87a50f9e1e043d18f2d0c463c8c2a490c916b907fe3e1870e802b178c00a41c38a92188c34c401589ae1c9c5868535131a2c24380866514da005486c906b116500564f38535164e15e44238843131a1c043328a6d066e1ea43eb87350e22070c24d8499087a0cfc1a0832904d21fec2018b290f5a3944117822b03fe005221eca6d066e41da0e1c6650e0214d44c68a6d066e1ea439a89e7164e15e421e82f505f21dcc08788b3065607f417f8f05038e070c1a98c17052a32c221ec665131a2c9c3d287810e0208a419581831c0e148c569843d16511dce17c810f1ebe07f4459476d8cca1a0456147018c3e18444c444d78eda3cd426b8acd004226943b987990e023d844f588290a6e176c5a448299052209e2f48dfa8e033cd426b876d004226943b98799217a209c41588ab0a6e2cac4fa8701117522ae41589eb159a20a633288291f3120ae28684f3116920a619b85db133d1e662ed8a7e8ee700844d2876d1e6a135c566866513422a045b68e7b066e1ea43eb87350e2239440fa8773021e074403c8faa8ee742f44648827140641bc1748e528edb135c58a84d70bb62c5a380c125063a339226bcf35004226943b98acb09ae3d8419581830e021db43cc90ad1382270c24a90b1216e43223b6c953137d1c0626b810f05f20cac0c7818304523d8479a8773159600844d286650eda22ac194821d050a08f405280b3059a007402780410916159434c867307860fdc2788bef1056278c4b544d79e6a1dcc5658021134a199485e84d70e02249419581830f33255428286650cda20a407a82f904521e641ba89790d06008c752897692f325e456d86811d49249686289528e032b2c584876d0656060c38088ab1c32144c3e38ea50f26261a3b6ca6114c629ac52c8a69178a125c2a58477080215ba26bcacb0cca42b4492876d0656060c26b89dc8edb29ec548876d14bd2496582898d14da2ca44598ad3107a11dc83647738042269479a8773124a3d8408782f904520cac0c189df12a6264c4aac9f912a9264e28282f90656060c114853d0cca278c4cd80230bb6264a4f1cdf90f863a9484a8b58933717a44cd49df8a7a42b44df89c113863df48648f251d6a42dc21e8b44938719943c087d9066e177c4da49c18bbe2d724dfc5df152524963b98021134a3cd485e832b0306249428289bf13f227044aac5050a7a19944aa80230bb627c24aac9e912aa0cdc8124925830614f433289dd124a135e856853d13be135c46b88b91bea222226bc4950a7a141c0fe84d7168a270c4ca44d78ce2049426b49df918226745ae81fd13870cdc7ca49c19386008c4e049dd939228444ac89f31bea27f24dfc66d105203d44c7c31d05ed254e28289530046176c53949538bb629e2492c53d14f6227453a854b092a141c3388f3e905314f4282867f0f821da461584b90ca612544c786508ee7008479a8773021e0be4194821d047a0074044804f20951dce79a80210cca42f419581830ee620a4455c92513be27744f18df512a520a633289a51612060c3808ab9137d1c0644188ab10520cdc3804ab9830638643e087330bb637224dfcb05161a22cc41e8ab889af152c26b4987937e261a837c50d09ea2cd2729c9a1166a2a045b681251ca5419e087831c9e7f049426bc4d70a3d191e3238f5c88573cfc2155041813e1e1c2aa4fc181120742729c2df19b5209e729832a8edb209c3b6481788ee205a7c7c2df1f1e15ac1a9443d87fe0b7c19b86650d1e1c4c14e80790f5a1f5c3ce8f5d0bea0dc421e8f8e9f2b1ea439a8e50934b269430786150c22269a7bcc4fb1f49249629e89249e5b15e42fc4b598d061a045ac4f278d061a045a7443d88e210f23b9c77314c537d675a87810f4937b60b3816b039536961c3909a9573049433884970a963ad426bcab909ad0ece2b083b309d532862338564968f29dc19b8996960711a47e6841c95d3120c82045f79f8217da56ac029095d2b0e83387d490671e6c387476d88020dd45db88330eda060c3d38f27065927ee1b1839c938f125c33887b892f725ec57449bf910626140fe854b0ae11dce4df889314c2125c3b94981a0d6232a45ec53d0cce22f23b9c54b0ee63ad245fcf01078522a64548ca0917b22f44cb906b14ed22a667f814f1aa513f601484fc910f0b3c3a840219e6a0082413c50709de22523d2c6810c2a41ba26dc5111549008e3358f2c8043136c85190f30042008c45483288d430bbc14c44db89b61a843d285e916d11e9626d86a1104e1e942f48b148f4b136c35087a510a717a45a447a5904e2b2c35084db159a17a43d24803894e386a3d2c66312fe2b8c4cf90f714fd136e35084db0bd2198c4bf882715962d6459289b1151e1a0c28283371d4a435450744db8d4217a434086a10cc6)))) (q (q (ReplayFast.packedGroup 6 0x1e4618d879090d310d44344e538aba3c32728ce650a3d1ede2a184ef0f6e43347f9427f84fe09cc00a403b884200ea727c3c3117e00a4185824e9c0f112c26983c89beb11441ad83a49a2b079476240fd81fa3c643e54d139a2632a426a8d1482b7056c0aa8c5a9ba315fc3044dc98d5a01926b5c5851e8932c629e8ff3196215d26b0c05f00b613ac4034d17830a3ad2182c2f106092e9e29e850520fd216e33a805f00b612942ae84ec90af0bc419e830490ab216c42b85df10a9215e5d3885b0ba6215a658c37110bb11c41fb483b899620ec42284ef10b9326e2db87e498cb0ce47fe4c3d83be3c725d9c14f176524c60468442924724c44914c3780523d922a8c0530aa12f763328ff497b7015468b4bd380ee3e7a38cc0530e312f160ec8f129773014c8064bb383ae2732018c3df006201925d8c0411ced2d3e0268e4f02412d260fb8b38968f0b8c70e4b398a76125407c84b91cce2f92596c2c91ed92cae0fd85410ae12c4e8188aa10a1e2c4a584cb0916fa186457b4b098c1e184c57c4adb808601ba3f6c3e30fd92b0e09f900a957319740794a298056040c0c984a914512a760658092952b16041c28598950b02ec7594a798a6e41c253bc15b029e2eca538c65b062929be2da866094d32a5429e8543152d260633d85c09177260445d4a598a7e07fa528c5830466166a527c1e9035128a609a80f2943f19f487a4a05861a198214cc26b053127e61c284a1098d277610e89dc93ef19e480c49f593ea2c5c29f8ad293eb14f42a18ae493db043c7364295832604240e7428f851e35ec62382931ac50a3e4f6828f052a30f24f6cc37052235824f5c109032a073a441c195110527a62528fbc85cf02cc17349e383de0512173c0a705cd278610e828893bf198c7cd414383de03b40a1497986be00aa284c9791442142451449798a0a25e24eec0b30505270e4e18c7918ca2ec24ebc12900121e524e6c0e10251270e4e18bb902b6330a4e1c14f02a22f1a137c5f504dd27061b58414937b199c706498193c2143c4c0499b9f7a200e4aa8802932f0cdc731499388d60ef2191c53d06452646209878e931312b40ca898921be14ca4c4c52d0a5e105c0ca8e3e930f046c8398b0c930b06442974981939a274428289d68f47386c08482f68c4f17d431345f98f4617e2450c8a1217d25e62878a1e92ef03bc330496b8b3616042c182f9113f0424015484392da14144b547e5859e0932285c50b113e144c54f450b8a1a141445144db8a161f9426d8b16840f064410381ca9053210c41449558cfa40624a9c1d1039e081c0d4492584720aba45ec08d088122ee7f389e6916b22d452b8a6d0a062a0245aca4f0a12141452946bb80ae1aea455c04d1dfd20c60a08830912b03ac3304893814e02c41084891841240ea423c8471ad6097c5ed48859ae62b042eb8ac8910712b4297484784ba099c5e94829905229b2421c84309e6210c286889490872984280889290672ca446c84f5168920a653a84f511391fee3fd84f30a1a22123fdc9850a02220a3e1c4950a6e1a823d2c6790b791e7e4c6899509ea22223cdc4e91df2138a3ccca51137a0494448479787f6413c744477f832e14ca3b9ca111686049446b45958b2a08f22e5c5cb16f51c9e17c906705e91c0624a849314dd191e3238bb68d4343c43e745f38bbe2ca220cc18f0655070e3388ed28237125424b8b0480430a14194401583860054010840316c500560e180210236005420c8b4f16ea0cac0c180231ce22ce220cc49f032e3d242998467023a10620ffc6631f65046e00a81ff02363d8485e41ff9e6a005435086630d02070c010811d05ee0be4114832b03061c9c38081ff0a6a008c53889910c2a1ea43eb87350e220b64758829d03ea01e40e841ff823a0bdc3938a77132e2cb42f9861509f207fc33f4701968e008c38047279cd60c72380ca71066e2642350c1c3004226a430a81c30042005408e82f90656065c5a9818304520bdc4d48a890e020b6419b8e6b167a3ad43bf87110d41106626381cf086e1062387c6790cc21bf62c38bdc8bbb0edc2a4903c89af421c01541c38bc6070a24dc381098d070e24d8015023a0be411482f71342070c5b58a81066e0b64380883309ae3d72112c7650df9046e64d8fbf093a39ac33e83290bba089408d84c106c6430224dc49b00291c062ee831c804713e4011449b8bc6126a0ffc2d903fd17ce335866d13d1165610e832889370cac0cb90ad0386060c332849b16b62a444d98535066e1f3c730906b1d6a235c7358b4289370cac0cb849b0a6a270224dc11d05f20cac0cb818304520bdc24d8595063617763ef90bc8b2b15e485681c30cca0c7473585dd09920dc42ca87970f3a39843eb8eb5066e29d22eece6b1efa1df43cd859509af0dc484d449b8656065c4e04499894e161c83d443d86ea1e7c6e8422b894e3cca0e1c61f0c2226ca00ac0150456070c01084038bd22d820e1c22b002a070c01085e9134d070e1158021002a0d04282853d0cc600840e18a85134a3cd47938ea5140a3d844c041c38a0a14f433180210d0218542018337087a19dc19583291ec2060c0cb82691f3222f4326864f038510f633186810c2a0cdc3eb87110f4a1dbc3ea8ea5087a27dc24a84b901ea0be41149093140d10f63938ff113d9100e01085e9150d) (q (ReplayFast.packedGroup 6 0x7ac7ab511f82be304288ec4d50755446e0068c01075a168c7c1511989a2304288bd0f7180544561338c02a2270a7c17551118586301a887c26517f9443617e824aa2172fdc884c4d31821441e23683c2a20b0adc1618c03182a03742318ec8a207119c6095101818e3af46ae87650dad43fe1ad83a6a1fb30140ba82f89c470fc463c8e22a1f709645fe509584ba300a7bbcbff04b242545fe46298b460b2c60082c718060b3c60a805305623ddc3c4863d0c513e761658c0100ea0b1c60182cf182a014c15880c9089e18fc7ce4d2383c6014c180800b1d2e3a6c37f800f0489002e004800b1a453f4615882c717fe301c10c8301048a1b4c7e850158c7e405287ccc1508b2116c22a8c0b182630347f8855d1c953c1e15e8c0684af03545d080dd181e028c224844b089a113c6068c0b182630542708f1304ae3c1a181c44d060543de1338ba0a1eb0c0460349d78ec21d7436889d6a1e7016406a80b4a1e30c7c0d581a0a1d3076415b8794830301d415e8e9682d305a40c0816b180905a60b4851503032e840c0830921bf097c5ff425784ae30141848bfe9e6f0d8c79b50d9980a0c245fb4ba581920f1c3b08643174943560f98144a19f133c60850cd889e3052862c22104360a9c85fc0d5058e0bb285ed0b117f942de06a90b184c6300a857c0c90c8611fa854c3cf182142961848c04a147097c1328bff1e1e2ff209bc137062942560ba8c049f9314a47254f079f9216ca398cf8318011c561308bfc8d8f0ae431f80c90896015c1e8826704c62e846028bfd02ea2fec60381d90d8e3a3c1aa800d06b61b144248ec3181a1cc42b5841f1e0e304c2f890de8d8f1b1c38a826317fa099c5d08c0502ea2fec12e8bff180e076431f80c905720b94146844b00ae1d2c74987891d2e3c1c03a85f106f2300238ac26704c62e846028bfd02ea2fec1a48c068d8f169415c863f08961b1c38a509382da0f5e5d083d71821421e0ec8c069a1b09645fe8ef3180914560b68c048a1f16ac1ab84590759020e04181d08a17130c734886e884f1a0421344db89b6142c68685150a1e22b2842c2f505ee42060258120a0ff14342898b0e9d3b0d246954c419982159c66241599a722f0c0ac8cb6946b02fc74e4429889a3b0a213c6830d0a28d2210c421193e109c6074421885210846064c3b98760af4620500782aa04b27f6c3571d1d3be62368c9b0b6e00a41e14ebd83ae134c0964d5d889615b41e7847e98f700741de4bd180ea31ea5e5c04f07412f262108ba50bea2eae3af874f080d2e962108ef8826304c40794435886a41422e1c3390a82170a0cec19d06552e8e19c900691bf1afc5dc801107491c2e3858ba504ba2e8a385c25f04ce30e236fcfed0e1609745d546b58dbe357435a86df1aba2f2a36fc26304ca09645e846b584ba2f22358c3370672237a07ec41f01f9061e07286b50d621adc36886df0df63a2c75e81868087010c036507383f62f92838c49d20f53e3619882f1067a3e3240bc53f102d41be24984f3097141b6199826b05be3a8272fc0f9097131b66fc8e5f1bdd1cf639e8c6ca0cf0f0c1fa5065822e1f7a2fbc4010c2617dc28e4c7b857a1c62385c25f04ce31ea2fcc29904d617e43854f598c363d626aec25f04ce09946ae505f8a820cd434281fb2121401e2a090068b272ff42c98c08a09f3a4c1d34eb3835e3aca7cbc6730b0a3e5a5f1c39317c61eea81ec6810c26151c3d4503b8ce642125d6c027095629962998bad0a5923f6532854111f940c6496853d127d40662a0853d124d3c7e78f900d84ee0ca278fc02b033e0caa119c58304661eea21cc0e10255032e1fc83fb019610e478f4f1b817a37d42128f1a939b078c4e64ffd82d6139a7fac5050a1a231a065c0d101960fea7f8c5850c1109ee13d828104793f9e31686089f67161c3304fa586620cf46f7834b04d2417a7cfc33d1f371a141988e1c9f330dac292841c97d314cc5f4852c85330ccc14c4f978c5a16ea7cac04501293e3e46485e9118d3df611c900e9edb0e4c2604f6592aa00aa596c46f16593d7e0f8832a953b19cc31685bc860b090c182403d807a2a727aec4971f2d3d2624e84c09e8b10341b74bb389a62eca79fc2cd0515215e337824310ad3a866f7833d1d413cbe33385450f5131e600e806c98db304463681af18f117362e68b718bae178c2f48b6e8b9b17345bb85d316e117362e685df16f517962f28b769cff00bc0324bb5976a057c0aa8ce484a30944126830b1cfd3cb60728128910f170444385ba9d973dec1414cab83b232aa6e6c35b08a20e9a192c2f106492eb60f881a094ef07cc0a4415b82b629dc5d64c2980ea01cc6144db3914e2b5c09289da9adf075c7658126920b35bc1808db290f724ec43d81fd1209080e06382029a87350c6e64f2784420b2c1254f1d9e1e01040528e889e3342cc0f581ca93c703b44f140d381a608425afcb5f163214145b84f1388ca0d941e14eef879e3bba297c36d0a6614bc2ce835f21bd3c1622d862a9dff1044299414781ce051a428c54b10a11a8e35184889df3112423e4ed38a823e92762c02b020a0bda752c11709890db632f852f0a660db486f4e7188ce10523fdc11d10951e7e3fd879e9cdb104c2964e678b6e0fe2732c3350f511bae1788541066a3cbc19e86eb1c260c92731c04f12f1) (ReplayFast.packedGroup 6 0x9c62f88fdd1801079e7b9912303cd052660a80ed17f2077c2b38bff00aa01cc26f86bd08aa027c74b87871d260524265813504e2302c2878f6318120f1456d83d684e3132c0768bf903be009c00f800f09c2304c60881e70aae146428d8c0f181a3bf45748e26829303b45fc807309be077c2b38bff00aa115436187890e060c3460985a70ace2ffc07684df004a003c78285f11fba300473c82fd04e20522186c455004e3bec6058c050ace2ffc2d5805501da2fe403984df03be3a5c3558e93061a29dc0a6816d2126145c5d0430d8ace2ffc2d5805501da2fe403984df03be1b0c38180ef0032009417e830d1cf209143308c01042a09747ee8bfd180615fc13d8f6888ab03b422d845908aa304c6058c0d09b23c4a35ec6730f0909c60768bf903be159c5ff805500e6137c06f8027004a3f74600821906421af41368271180a0a342fa816d181a2e84383809f0dca096c0c58c030a320b9c20e4785982a03b45fc81df0ace2ffc02a807301de137c06f8027004a19842c28fdd1802086419086bd04e217d46068707013e1b940c585191c721a62383c0ed004e007c007844708b6113c22c84171826303c6058ae909b23b9a35ec07309be037c38387050dca1af40c5845908aa14646058e4b1819159e85285668e8316c42dc86608e63303c06e86cd81ae445a26fd111182a137c3168ef305621abe012824c8c7f009c0128f4d0b6e17fc4aa91068acf009412544df89be444460a4555825e390c6fa455381da0caa26fc2b1004a137c1458f071801137e1588ef3004a11ec12684818b5e29ba23dc0f1065510865d083e70ace43dc601806b084239fc5fe825f1efe2ffa210c44d00d61aa435787850eca11ec20f8e270a32154a1acc44f08e2303421083c10bea0d645d5447f8cf6091c2de440783c6301a1f9c44f08b2303c3e28c0a8007078c029806b02aa000c1f986a90d561d0c3669007024e132c004801107ca305477c8c0b08961ef40c085a30e610fce03583e987d20192001c1e300a601ac0008007000600bc0938bfd0dae1b447bf874d0b461ef460585b7182a0f9622782c31d2d0f263a68c09078a15b4035800f07b6302c02b844b1aba0d5c70383c91dde18fc1d38bf70996133c20f8c150b46304c7e18ead1802301c03a81d9069243a437a8205029a051453b8c0501de28121edc3c50ada0f6c609844d215d0f6e1b283c50ada01ac32190af0902113c20f8c151f86389c29283db0b66441a1edc4df0cc10f060358471181a1084224847a858311b400782c921e50aee1648e9e817f02fc0af806484df0afc13742b584c62ff20f9cbb9074907ae0f5836506ba30240f9843f0842303c1ee90fd17f630442b68a9683e707ac06b8c7883d711ac87e8bfb13260eec26584e118222fdc04d8bff0b6e305409c81d303d6303a0e9c44f03a504e600782b1057204e20f5c00f01ae1b0476490bc83a7075c029806b0ada18ec1f289d708fd04e68798c028137096412e8bfd1c5a300a01dc7031cf1003e8928ba1001e0f141f98c0f0146304402183db1811003e6088f8517fe0fcc607800f089a304c60381f317ee0c040f68bfb03e23ce4035856d02ae07ac6b7400f980e0fcc607806b0076026c09c8bfb1f0a2ffc02a81d30582027c37d800f17ee07cc609856b03d643ec10241eb814602bc1a49120801f3e145ff805507e6303c035809b03a60b0474b86ff0602091400791270e31026e1f98c0f00d63e145ff807301362fe40f781f117ee301c60991191a4504e67c28bff1eee030e12f8ba080d7030c06391308077168c0f58c0b07e6303c7c28bff224a2e8487e8bfb00d60fbc6048c110b4e15b460a87d103d6302c1f98c0f1f0a2ffc02a81d300763c4c2659139013e1e543c3875d08f6107c71385190abe1554609403b87e6303c7c28bff00aa074c0578c0d08420d6423d87610ebe1d743a0874f0f2a00ec20382bb056a2ff42f88c011806087414f828480d743f45fd81eb18163e145ff80b101460ef41e083a3003a132c606806b00ee053409c8bf717b6301a89ccf851de744e45ff47d180ea01dc6008ead1819145e0328007074d07ae1f98c0f0896145c5fb81ef17f201cc0e98f8517fe01540f58bfb018e301c160809f0f0e07cc6098c11099e155a28bc51718211dde2d48bfe8a2f0fcc607844b1f0a2ffc269851717f63ddc0f48ba117f2301c06187d08a2f134c1f98c0f079e112c063856d02ae44ec36b874d0eca1ddc1d58d5d0b9e145a1f9cf8517fe028c8928ba121fa2fec89f8c0304b230145fe86c11de630441f883f317ee302c3a48e412277055c7c28bff21ea3af21f9d12517423e145ff83c507e20fcc6088c0b181216a41d484cf09a644ec609513f9f0a44f612e8bfea27707cc5fb51398582301a750c3311d4144de7bd828aa26b161430185bca26743d45fb40c1818a0304898cbfb21fa2e82897cbf7225743f45fd912782ae304228ac5151d113e167c2912b224d44b636b874d07553e16057824b224e086c5fe8263180602bc1258f2704360ab47c2512b814642fc6018263180a2ff4020831b1d1144a61758c02a24f2e84892c0a3015e099c890c2ed180543ee60880a3015e05348908ba121fa2fec744815700362fdc60290fb17fe0c2412550fba2422e840a680a31d12010487d51238f0e1d22890d11f17f6))) (q (q (ReplayFast.packedGroup 6 0x9320c5cc070316001460580df02922fdc0958d150dae1d34368800b17fe079426a805309be009474d8181001a30041d682cb0b46094c0f3c6770629062e0028c0b01be05245fb812b1a2a1b5c3a686d100162ffc0f284d500a6137c0c58e9b0302446a0c5c01317f203c40608c03058e09442d181d28257002c5ff85f11806030417e814917ee0794012824f0c52092a005c14917ee43d412e8c03000a302c0958c150b56062c0a48bf703ca135426f80df03a6002c74d418b800a302c0a48bf701be0b146008c0706021a5c68a412b84ba300c0a48bf703ca001460584d509be037c16481e70256018e0098bf9004e009403a80771802018c606412ba1ea3a6a04fd1270d7d018e23486030516067c20e401380c6004c60a809f17fe05245fb81dd00e6001460584df01be007c00782c903ce04ac05a90f301b203745d08bfb181e055422590f50e3104ae0098c1502922fdc0ee8073000a302c02984df088e11a423784630d8a30346098c0f0e9a0d6c26a90a90749018e0a48bf7013e2ffc87a8c0300c6030404f8bff02560014605801f001e111c22580b5181e035c22a40638182004c60a809f17fe05245fb81dd000a302c06f802701660b346038c0106020c84186812b0316114428c8c0d0c661072009c09f17fe05245fb806318060304009406380c60014605809f17fe16ac0a48bf7058a30048848fd080c70014605809f17fe16ac0a48bf700c643d40e9406382922fdc04f8bff002743d40028c0b08b205245fb81dd09be01cc02986c50e9a1b0c381809f17fe16ac06f8719048a0974009821518060e9c5fe83c500c638b45d041d3800a302c0a48bf701be007c00780b700d602d4607846108ba304c3e68c0c813f009404f81d301822eec60141d3813e074c01284090255074e0028c0b003e003c223845908ae112c60a8c13181e0b3c76886cd016904ae0028c0b02922fdc03981dd01be137c8848e9a813f301c0c180051816052400f800f02560b3c04f844708961cc405a409f829200140c1812b059e079c2d18bf703ba01cc605805309be037c00f800f0d861b1404f872f0e9a39042b38d15182611bc05a873107a20e9c1ad8c0d187a0d1c600831f0c063fba095cab90b76197c079409d81e21d02002c00502922fdc095809d1742001417e80251d4e445204ec09d0b46001417e814917ee009487e8bfb03ae301c1808bff03a6092c1f88f9d181d074e0e98149004e00640f5806d014e0eec72284a909cd074e0a4912e825305245fb800f07b502760a48bf701be009c1e483c3077a132c0e98c0f07e22e847ab83c1013a02640948e8707d90f060e98c0f079200140a48bf7001e0f0460183db81ba301c764830117fd0f0601383c9077a074c60783f1174205245fb80c1080e0fa20e9c14917ee101c01383c9078605240e98ba11eae01ac2658bf709be037c1f48f3b181a18fc86f41d3804e0f241e18c11077a0f14265814917ee137c06f90fd07de44ac5fd8c0903ae15b40e98129182a1b5c160876518060f6c1e043e9804e0f241de83c50786132c0a48bf709be037c1f481290d7e39040008dc887d305247ab43c9800a0bf40a48bf7004a02cc129812ba1ea2ffa002c14917ee137c06f8005088e11ac232845f1826303460781e500ee01ac88c8e9a800b00641e48005181e04ac8218ba0825744540028c0f004e0f241de83bb003e003c1f480dd05761d1c87c4005804e0f241de85a3077605245fb84df00d6155c6098c110d562e84133812b1eae0f9c60186d51c8217fc38186ad17fe019400282448d5743f40f5815717f5155e035802707920ef42d183bb0952132c0a48bf709be037c0f2844d1d36002c3a08bfe87930f245d0855717fe17fc88a43ed87da3d5c75b8c088c7f0524227844d182a304c31f8fc91f3203ca2ffc025001e0fa416385fe8aaf030c1e4c5570dae1d941e290fd07e20fbc5fd8c0f181230442b683c10792300c1f482c12199155e2ab8c06825705245fb80df09963d5c095455782922fdc06f81e3024e44ac7ab8ba087d305245fb805309be037c01383e905920b1c1628c1517fe301c60081e300ea155c74b806b181e1aac2d38e790e060fc436a8ba11eae3852355c3bb077a132c2d18fc70d2f1b4c73c43e982922fdc26f80df003e003c05a87c521e602dc06c8c0f17422fec0aa81d7024e1c6472080010d5a0fa22ffc3f3182a16dc12645f1858e159e012910c8aaf1b4437f812f1d7639e228ace9b08130bf4127430d8dce1cbc3848219060209b416c8ee2829305241868c03058e2ffc68680c2861b43dc0a480a500321452138c58515390526603856717fe01540768bf900e6137c06f802503be05240f3830d0dca155c223846d08de11a43628c0b182630343a9851b1ee20d6c19082710811155e2b3851797fe143e007825d04be300c8798ba089b318b47ee430d8292079c0768bf903be159c5ff805500e603bc26f801f001e027c22380b5061a304c26c844b0892302c60684e10b663c4a26cc14901da2fe40ef807309be159c5ff805503ce027c00f800f088e02d41868c13181e3b4406b845b9806115612d8ba087af17fc34b8660861b113439841e7803e003c05b806b016a118c607414981da2fe42b38bff003e003c60a8149016e01ac05a8c0f08be118422e8c0b1826303428d90cf03cd) (ReplayFast.packedGroup 6 0xbc018806a8257010c88b412997fe030e02180c281ab0014007814502d2052a060ce93025500ee01d809b808643da01dc03b180502660018bfa807700ec2d1809a807700ec0218ba100ba437a01dc0431742001400780c104be09945ff8bfd180a3b243bd821b06160c24223803b1e6e302406a8c0b1e22053404c8bcd17f5035623586988183003c16480b50c6a026e0218ba104be09945ff8f7f17f901ae6048bfd00ab086c79b404381aa010c0608c02808703540218c1500b2003c0358c0f08c60152035c0d500d6168c04d8c0b0086305402c800f08960f4489e82cf016a11a40948c0d0ec20d6c82740d580d6168c04d8c0b0086305402c800501aa035c6018c0f08960f440c58bff0b6a098c5fe8041043600ac2408f3706aa0dac60483a7181a3a4c5d24139856e301a035c06b17fe04e40c5c0a5014e143a09cc06b17fe4254060c043182a0b24176406b8086305487e8bfb00b2003c1678f830fca3dd48438c0100362ff485b80b500da118c1e28c0f218a01ac321912880d743f45fd8043182a118c607846f182601ac03a809b1816015c18182b305ce300a04dc043182a0b0460182b50182010c60a82c11806026c0528f75227903060218c150582300c2db913c8137010c60a82c1180611b402c800f00ab02d4167913c8087016400280430b46169c2d28bff18163e0c6008055181e01ac227863b01822ff4020821b1eea00ac052835506ba0d9404d8c09181a0f145e440c1a16e010c2d185a51816015460785a717fe3e0c60090fd17f6003c04d83c507de3024608856d06b2119476490b0813701b473a8c7a80ab035c711404380aa303c0218c0b08b2389460483cb06ae0e9c3a5870301362ffc060825d1806343489940c181ae39e412e82591802300c5fe82c52225026e09c821f0086302c22c8055181e389460483cb06ae0e9c3a6805721fa2fec7c18c01057e421c36280c118063dfc04d41398086302c22c8055181e389460483cb06ae0e9c74980570c4643f45fd8059000a003c2df81390082086c01585870b760c3c33d8bf70ef63c9c0eb8c031802301c06081808273188c02185bf17fa42fc85840bf85723a5a04dc055181e38945fe80431816116460483cb06ae0e9c3a2870501ae003c60090bd042e3b24163845d181a0bac146826e80ab304402a821f0086302c1e8863b00d6116402b90fd17f635743b087651d260e9c1d5835b0996133c6068c130316119c09c86c480ab010c60586c7180603541e8863b00d6116431190fd17f6003c2df8ec9182235743b08e93074e0eac1ad84cf22063032021c055014e117c2328c0f181a026c60180bf076a38b40218c09087e3d6c86b859307ba2a6205fc05508be303c31d90fd17f611ac609856b16c9026e02a82d3014e02cc12e826317fe2ff405f83b50d81015602c800500aa300c12e826317fe2ff46028041043600ac1b383690e821984127867d1c9d015609c90fd17f6016400780d50e8e3b246008bff00ea08646868c0700aa026c5fb81d907e20c04607824500d61bfc1f2414987a2112c1028225215d003622581d702ae0f3c2698149001a237a0a4c157079e05220c5cbfb001e076c0ea8c1317f2119c29485648293075c26981f28257112c1e38e28825343f45fd844b08de304c854856b215d02fe601824d04360ad204fc00f08d6445404b8ec88133055486c40979d9a03645fd80dd181e000e60282fd06122fdc0018c06805f00bc05f8bfb04c2036460140638afe167a01dc0c1180601ac607800f00c2018c3e28c0b17ee44240608c0300d6303c007806100c600ec6098ed108c2017428b403b9eae2fdc0608c0300d6303c007806100c61f1460583d90132025c04f803b223a01743bb409f8e92390409682fd2145018e5d080c118060b1c86f403b801e02dc0358c0f0182300c15d8c150f8a02d4605845d00760d6c606403b87b23a3a00fc1db1edd004e06e82ba8017002c02e8bff0156111c287400b801e445c1648ed0800b009c0028c0b00262fe4078800b088e116422b8451182a304c606852907ae1072005c129182a062c5ff800b1826007c01d8bfb21fa2cb422d403b807604a460a80630016304c09581e502922fdc26f80df03ae027a094c03b0016304c0f2814917ee062c5ff812b09be00140e98c0a807707940c58bff000a302c0a48bf709be00ec0f581d3182900ee05981e503162ffc0028c0b02922fdc06f809700d603046078c0302520b24162812f182a300436a85ab007507ae0f2818b17fe05245fb84df01be0b346038c0103c60c0476741d38b56348c603418b8316074c1638c03018205245fb8c0703c618a20e9c14917ee0014605910903160b1c60180c102922fdc60381e30596300403a84df01be009428a418b8016304c0098bf901e205245fb84df01be009409581e503163054240806304a60bf42038e9a831707940c58005181605245fb80df004a074c5d083d30d5e168c1d587491c82092c17e8fc7180d07960028c0b0292442a0e9c005181642fc3638c028317002c609812b000a302c0a48bf7003e003c6078e9908c22fec05a81d701ae2e840aa91090016304c0098bf9000a302c0a48bf709be037c35f86bb00ee0f346068c090a523882095c01f001e02dc03580b508c2303a005c00b17fe0094095818b0182300c16381d30b46)) (q (ReplayFast.packedGroup 6 0x109422480808c171504830460381e61bf2281ca3d0a8223da239c53f0a8e24f2218c33d06490dce797878d0cce0dcc239850305ce15d40db84308bff17fc699863d1ab117fe321863b1a6d17f647e85450a7a240223cc479089917e61a48c4b1e2e33b22f8c4a50aba38ac33a8f0b09cd17865438611151d17562ea88cd0c2223522eac6170c1e232a2e8c8c7113607ec43f45cb96da3fac4a7412b90e623e40fe8910822b152c23b812a820f041c08a802a801b031c00645c382ae3af22d5c40d17590a6630a829883db07b410844dd804a13722d4c5411e61169e0ef8a848b2711447fd456b854639ca2b3c0411db1117622e88688abf01c4614455783de3a0a294c0591761145e33390248a2b1a0c2fe450f8c3a1db2270c6631e81137e0628bc489bb00644c4443d8a8610f2216c53f0859135e2958c5682d314a40b4448f809639da237c1dd1e5911b602981e30d8511ae2948e3887970f2c7f64463871210ea22dc45b03f207f4483445b90fa226222ac5e3163511360fd85c2888f0cf4183442b8cca0b8c848442186e23ec2204ce1306490c163378304880f3c2c18c4405891e12221f9c2cf1e1d0a76388829c87db127c73443e9822a0e3c26243e783fa141c7fb43e5848e089a183c2f1060d0f7e333852086fb0df426043dd8cee40a419543db8a76061435041d38cce074a1ecc339168d0f5e2a280f91c0241ba1e9c49f20f23b721e8c67909d10f3e18d8ec502260bda1e6c4110c1a182c32f86950a590f262af8984878f0cec03d85471c120a721e1c62d1e290f0633b8312877f16142c4828a877710445f484ad024201340228fb6875b13a4073879a874f3c9c19443a5830a0cd40fb833d17ca3d1c192436985c6417a1b3c185064906e63c087330fb21e340dc857086b708ac01543598d0a0bc432c43558aba12943aa434f80ae08fa1a3c4f909110c86230844084070574101430f893e10445f484c6861b0e242d043038606237419888da86070cdc19988ec85d70cec19a896285cf199c42c42c99e020eea00dc01b004a0482105c0a504150b0608c81090df90afe3428e64820312d408042bb8096011c0e742b581d640fa159c5991dea160482542899e66135a137c7830472167a132c3350e522f9212fc0e903450966022905c8123011404842579e020efa129c4ad0956386a122c33d1bde1a9c1a74005800a174412285e10baa2dba122c5d116ee16442e885ca848300a41418289059a2f5211fcfed08b21a7a112c025003208f2037c04100dd088634283352195087e3c1859c843304640ed42158afa43920f9c31b05e907c6025804102f907ae12389551e6d07961db8fe483b708dc17c41d38a8a03e429041c18ac620c20c5c83d031614342898afa831720f459a883d0a0e2c120c4c63d1b59057e0af88c9116613bc45c416983e232820afc15f105622b20afc5051fad05663f2860882ab02bc126413996fe2e040e0412b8a72184c200842b1eb904a602e805481bb2ed40ac40d5821220e2061c387099102fe0c9832d0546072204fc2811f5a3bd204dc0190212033204cc11f20f20be204bc4110c1901fe11b811f05f101ae81885450a822c5a032c02b1be2126a028c0a1105a036c7318440808739ec5538b16807710ec221803181a2023a017c6830cce1f0a00fc61b0c4a15ec2fc400f818a02fa005c44d017a109428d81890dd21b943a986b7080a001c03f4005956e1f4c6178ac88007022486040018076029c0528517000a2fec00080431742003c60382b7220a300c6078003003d0016000803b01b204e460140018016300c0218ba104b62ffc0058c030002010c5d080050e29002e000803b014e029406e8c0f0a2e002c6058043174211342278c13182a16dc04f400b8086112c22c8457181e30540058c12800b086c01d80a500862e8412691150076029400780dd07e6303c60a844b0b6e302a000c0431742437c0028c030002007e0218ba10ef6443a002c00100862e84130825b000a2ff410d8bfe801302941254005807602940218ba104b6092c5ff4001980e00ec0508043174200140618bff006201d403b8c01181a08840008c091cc62ff400f8c0f01ba002200fc00500ea30041108077181a00ec0508e6317fa010c5d0802f0013098460140018062002400082fd003e2fdc0f1803b016e010c5d0809b1806037406c8c0f17f60f7c0aa8f8100c900c617e801f17ee078c01d80b700862e8402887951d2e1bd43688031005e4452018c01f17ee078c01d80b700862e840288005001e303c7a980dd17f6300c3ee8349178a2fe48788a34805f00ec0218ba101b2026200fc03b00862e8409580d917f6447c09490a50256035401d80431742007c5ff80970cf200c200fc03b025603645fd80d500d6302c2708c1303b60374607844d182215b40218ba107ce00bc05b8051003e05a41db89d1105e057a0b4c9ff043e057e11f8794803f00ec09580d917f6037460780d500d6302c60884e1182600bc26580b700862e8402885a308423034120801e80d700bc3a1803b0256037460780d50996010c5d083d3089616a41d54031805e1d0c01d812b01ba303c06a84cb014a010c5d080970ef6168c5fe875109ba302c12b8f4e805f304406a803b00862e8409580c317fe025c33c86a901b22fec06e8c0f016e028400283e702be) (ReplayFast.packedGroup 6 0x349c0a78c7c824f010438340eb80b201041f7800d1c9a3c747708e89014a3dd40f382fd03c6049c36786b3016e1ca433d848100aa03ac07880e50abe1c6415b8c3b1a1e35e43a18c7c83cf35d41558ed8801b08040068eeb08ae05d40f34457843601640068eeb0b9a3eb41008456830f355c0c38ca288af041438443d1922a248448b89190a2d0d7e3918126825b190c654864319ba316c65a8c1b19ae03260d6800a801b01641f7800d019216bc33d821b06361af2064c67b043616ec2c383ce801b0fbc020821b00b237f457a8f270082115c76c832904360fbc12582cf00b237f43bd8201001a0804082812d01e5003602083ef1c4a0ac405780591bfa009c0828ec501e605d400687510ace3b6c1558437015e04142b38edb083e060c06f82b1029a0f1418588bd034a37dc28c835f019211f43af874f07a2169c2d281e31a76164c69e45a7998e32fc65e85591965169623e87610da2014c0938ec30cfa20521e8c30b019211f43af874f0eba0d241e8805303ae3b0c4eb85a509a60eaa2d2cdc11e4236f21e8ccf319d233242ac8cea86bf0f4415885a3078a142c1af45679cd2212c0d2450b815e142c2a9435f86be34d466d8da7018e014c0eb8bd288af0fbc10d824b059e165c81143ab80ea01dc6c2435f8616373c6838d8b1bbe378c6d881e300a601d487f80c90d3d0c2e225844f0892375a102c69f21fd00362ff86430c7636c4321863b19be00346d1420182ca1d2a0eac46f139a34620c3c1f503ba371c6808d1f01c206b40c38c550e9236ac1a480c504021be437b86d10dc21f2c6f582fd1e4e361a0c3c1ad017200cc3a3818700fa0d241468c531b55039609683ef1c4a0f1402080591d22393478e8e891dc20bf433d80b7039203943a581d503ba08143e5814f185a1b4437c820103d621dc1858dc7069236aa185c30b09a60d246cf41eb8cf6402c0f5420583ba03846858d571a9634cc6198d3f0366054c26985a70d3621dc2aa8d29063e0f442528d511fc640d20eaccad1a0233646118cc103aa05743a3834919d903967488ee103923c7417e8e250436010402c8c6b18ee00040d780e518c605b464740e583aa3264651812301ca134c0ab855510ee327c1e884a912f104b61f78e25078a1d2c1028c6319463264269812d0b460d7c7488e4d1e3a31dc17e85c30dae1d346fa83ab193e11642348ca486bf0f1471282050e96318c1f78c991946134c10d814d1f723c9c3bd824b18fe322415882cf192201d465281e308b2237c0628c7702ea323a096c21b00823bac12687e505fa02946488ca51d12078c2d28459029a44b4096430b99da134c6df4205840a0d7c3a583ef1c4a086c02c823906163ee43bd824b1dd637f41678ed705ee05d46608d571a9617fc26984399676178c5a2430b9c4a010402c8e911c9a3c747448ee11982355c6a58c331a660bf417b80a5016e014c0a984d300e20c2c7ba84391a7e015436881e3056e03c474b848108b235621afc56706be389422b831b0d89115e10d80590ace3eb4078859708ad08163a5821b00b207d410285670b2e3eb4078835f0e12115e77586730cc10d7e10d80591f5a03c42cb80411e3a3a240528f2b1ee908163a583ef1c4a010402c828d040a1c5422b8fb91d123b840528f750cf60b942d7835e85cb0bf41468d7505ca18f46248f171a05115e17e8e2519b23c5c6228fb91dc10d7e33080f100a90b9617e828d1f723b842fc8750840b1d2c1f78e25078a086c02c8f270ef6092c78e8eeb1bfa0ca405782b1059e05342d183d11fe21cc4172820519da038435f42e59a0636246f28ddb01c201d4269880b08ae11446f38de106be11aa102c34903b203140a6828d0c7a0b9438b869d0df6080410281ab034a212c40f882314e629ac36184ef08b23762398ccd91b56367c6d78bb309a61cc23a8ca870bc62a4a35fcced1b2236fc6e58d7d1b8e075c062845900ea134c35f474b82da0bda3a4c2a518a51d1e0d680e3017200cc7424743806606cc7a8473386be0e246e8841688d3010402c821b12f20fbc3f282cf0b6a16bc7878f2b095a11a458183891fc61c1e3838ed88e63116489647058e0a0932394c1e317a11c8e269912c8e2b3ee47264709863605ea383cfb91dc20aaa382c0a51f723a22381c16501ce01a40a246ff869229d42f48a728c4b0a443fe416d82da0c2478e45f7897e38da2bdc5390af618942fb45539bf62db45a284ef165107762a981dd03ae078c68445538aa607540ef8cb88aa732ac653447388e6247c2a08ae288d311a43f28fd5095a120220dcf271f0619ec7f18fef0836154c37ac19f0dd312b407946e7814602c42464009801201b2372c44f20291b4e6f2863d1b551b3601980bb0522038c0d98df28d8f03847638e8a8d8b323c360c0f505ed1af633082f701d63cda27dc4cb11422ad427d88a48d77164c7468df48a23228445c8aab0a222cd235bc4cf09a233a2357c08d20951ab630c87ce84f309e411346ab9eda197c3dd46a783f21a9a354c1850cf91a9e2838b388d43061421846979fc2215a290c4311f16215a132c495030a1a1401785210ad2099233ec33d0e4610c2337c3891de91966864878b165518fe171894e8a3709347c182c7054d114e32f813f01e50c962a28185092a3944192407380e6146c22990408c532f1c0b68cc28103))))) (q (q (q (ReplayFast.packedGroup 6 0x132c1db80570afa16bc37e8ed900e2037c0eb812f0dae1d3403a8c950752326203ac28d00823a2406b8f1d05fa3b8472681231e2e0b94622406180823a2406b82f70436002c78e867b1dc239340ba800700b20182038c0531a8a30cc6ac8d3f1a9634cc03882b903c608fa030c3f5193616c40398661039237c40198ca31aae1b4c0a785d080af287c7b240338316057a008cd4f0dfe3702007c00f0d9e1b2400880e101fe36646a286ff1b7500466448c910dfe31da007c1d508de31aa003c05504020154003800d9dd619dc75c4007800e05d40b782f6800f0164020805502ae060400381050dfa408a003c21b00aa002c0a98059030237f43bd8041049603ac09382b11e4e0ca40ab85a3029a0f1403080bb0022001c007800d0066341c67c8cf318d212d41a48a6b0bd229b2006ccd519b6334c62d800d06ae12d401c87450e7e1b241bb8101083e06ac5f94033818a00cc1a4863d104603245398a6b09e60772019cce919ce07ac664400f83b233bc6798cd10c7a142a003c00f000d00460bd8cb90c5232d462c8cc7197618f425a89e514d60cf4516400f83b233bc6798ce719a2317460e863d096a06dc0e8892a800f001c6638ccf184e33cc66f8c69006606dc14883490ff9001e00780b90406001c67a8ce919aa332c6308c21069200e40db8624800f001c0f3835719a5003e03a80711831001e22c805703ce003c003801106ae1b2c60f8c5f036e03ea101ccb3197a32ec0f5c075069d02ee02c818102ae01040569022817302e465a80bb182d02e606280b91835079e02b84591d29077667d834f19ed060602a821b02a60164020824b01d602cc057815702db16e40aec5b101fa01da0abc055059e3c3c2da8eb882a719ec75c4149892e298a096c33504c9049e6f88ea481fb1984072c4ad01c903ae76b84a720650396255802a8193284c549833d1499015602a8f1d02da010474480a51eea086c02c82f701ce0d6c381405580823a240528f7501ae002c10d805900aa01cc1fa409d86d63cca040c5e315d501ce1d8809d005501560208e89014a3dd406b800b00e601640208e89014a3dd478e805505e619ec06b80a70146002c10d8080815b197c301408187ea0ec41db802b0dd201de2b2869880e716dc1fa40559e3a010474480a51eea19ec18a400d99be33541e58cd28017010402c8e2507de00347268f1d1d1202947ba867b00aa01dc00580e7112a16bc80582f3021a338c0398cdf19b618ec2a940738c86154c672400b8082003474480a51eea1d2c07280771e3a19ec02c83ef1c9a015405b80a701463b847488e25078a07ac0408073001602b424084ad0ac902b66ba80ea80e701040068e89014a3dd478e867b00b2086c1f78e4d06c6029c77084690302079a005c00b19e2317465c8ce919de33ac60e86b7006606dc78d400b81be0bf407e848101e207740968073019202b439e8caf184a33fc0058d048193306c66e8cd71952032462d40ad8ada0d240568c6719fa05740a440ad86920adc39680ad0ec501ce65a8cbd198632fc6628ca7056e015c62084cf00e503f633d869881030164020821b1be2130a03bc00d1e3a010474480a51eea19ec02c821b07de393402a80df06c6168c05380a305fa3b847488e25078a048c03b808101ca03f42be85af20163b640f38181077e0c2c8608f1f0aca350c09385ff1a8231c40a988c6824f075c0ab86430ea224f40fb88c681fb0f140068e911c9a3c7477080411d12029402c8f750cf60fbc02a8077010216ec4aa84690cc2128c07880fd01ca048c06f82fd03ba049c7268f1d05fa010474480a51eea168c0918e9103ba055c770821b0c5a3f7411c820310520b643cf42039a82346c6268c931afe053c36641579b26363c1018c8281fb3894075c4411db5020678e80411d1202947ba867b1dc2393402c8055112a03a42be8ed905560cac1df4077824601040068f1d1d1202947ba867b062a0bcc02c804104360fbc0068e89014a029c7ba8f1d0cf60d8c075818100aa037c05b8ee11c9a3a441e280e501fa01dc32f80f109b216ea03bc0530b460bf47958481218e0efc76c831f051a01dc0408071057a3c5c26f8c8d191618ec0ab9100857b078c02982bd09a6080c2aa8c74857b01c46ad8d351aa60b0c21286e48103078c0008081186a080e0a9835e8103078c0a787cb06be1b54623872f068501de02980811862310c627807709bd02060f18053040634bc6398d49056e00cc040420380e2014c26f8f17190906067f183791fba135c89b8f1f083903f6020800d1d1202947ba80e501d63c7433d805906c601540f182fd1dc2393474883ef089e112c09384690836353c62880fd1939049e224844b192e313c6ea8d49036e080c75787ca81d7003478e80411d1202947ba867b00b201540f180b71dc2393474883ef03ce16bc240889501e2039423480eb0896112468e8c4f1b3a36047598d4881d7003478e80411d1202947ba867b00b201541f78e4d1dc2048c0f385af112a049c11c848101e20cbc25684691dd2109c2c8855f01ca128c06f81eb03c6014c2d180b705fa3a441e280eb0302115c15b8e9703163a4c4548dcd1b0506060e481e30246014c05b82bd030211b474d87a10e5e11f432188491d8617bc27c83470a7e198c454873d0f82108c18187a888fb1a5461e8d1288af) (q (ReplayFast.packedGroup 6 0x4ac1cd817b009e166a060c12b02e2030427884a50cea157472b852d06ca11940bf83bc818305c40c4855d025605c434080050b4616143169001173e0e642438b95173a113c5c982c31e2a18ac71d87ab01822e5a0c4c005030319cc0bfc62d0d3105ee00b80e51cda00aa095c12b109605c2095c17102da3cd40b8849f022e05fc0c4816f0d0208345c4812b0302104483e857f0cc219dc0a38b8502f61e620c4c17f022e05c424f816d0d02163c3bf8533041a067c0b78b89013206040c386930cc1061e00b858c8303116c558417f82e205b404c80170aba415c2c78675093e3f3c0158f7b065105f62f48a5482f707ec0fb88a282ef18b46b541718d062ab434185e9155d05be27d851082db1a1451285e91445057e2ae84e682af16147f3414f949e074203ec381098100d601a8293042e01f435c826c825f005c08c889e81ff036480140fb81ce0512062c977028902e63298ddc8153124c1ef40a18a960cd41ed405f866a0c9202ec49503a5016e2a5849700f606f202ccbbf036e1c2a00bc0170172017402d831d0cee0c6200bc0b90636005c02c883700b2005c2f4883480b30284062805901520e3402f812e80b302844228059018b031443385df10e103162f4814e80bf426c109405980be01647d340a98bd22102050c0a10152043c17c40a1818a03fc05080fb05b2200411c814f8bc6218a062c14f014102ae04682ae8143055c05480c501560284176810f096203fc02f805d00b601640bc81f510aa20ec6d08d6d19b613541808ff707aa0d420abc05f00b6055c427900b02be2ebc436415f82ae174c4384157818a02a40ab866d00be016c275854900b6016442a8ba7021e40220abc5e91099053e43880fb85c603fa054c0b90156028402e805905da02a417986b481530284054805b00b2083c0bc40dd89e61a8c2a280fa818b031402d805902f203d406e8805025f016402d811702f1037606e885509de30ac3b787c70912204206ec0c501fe215402d80591ac215240bc80f51022045c402853d0a0a1a2c595810f0fed031642a805f00b607d406288071ac2402c7fc8549100a20445d38669175e2032062c0b902e207d442a881100be01641a384f90f821f1c3b4879310a220244258cb1100902e6097805f00b20fe406e80c50fea04bc05c87e7071a1fbc2ed87f2824f0cc421840c5815202840ab815e817302e406e87f500b60164062810f02f9031605c80dd0fea084c0af40b990aa0c442828127029e05b405c80c51d4603fc02e805904261fe46928bc30672096c75540b98a0a14f402f805b09d602e42a480f51f4105b60a7850501fe037405480a100ba016c02c82110fc632dc6928bc31bf20c043e4873b04b60d420a7c1270a0a03fc06e81f503f6053c0af87e31bf21f043b486c101ba2fac42d87ea829f016c02c87e90ff2043c0bb41278a0a14f406e805b00b2122424987c10ed212e407a814f03ea05dc3f1812719c9053e29e850509121f043b48ff306e21f1c3c9812f00be016442e857481bb037405480a1029a0842097c12f029d037602d805901b9053e02d8059029d057e02d805902fd04be05480a1025e08420aec11d05ed055e107810f0171053e0bf80dd09ed04be02d805902fa043c1094127824e017c02e89050602134c6b8412780b6049c67084d31b69049e02f805d00b62414674410184f60ca207fc821104a173c40d867300be01742ed8fe5103103ee2798ff281d709845eb40e1822e212a06fc387098d031e02690e6818b19ac3368806817b0ccc19a88e28173016405c40bb8c0e18341668eca8173016c0be40b78726359a038c5830436166a036c63b0c8636c202ac5e716ea41245be40118022178c55e85ed1575004600885e5159100462ef8abc801f3bd413d40098bd22a8a003c007008201b40528f7504360024037831b02a6059417b400d8cc2002e29284671381001e02a8007024600340058055000e048c0a9400b80820154005821b020a016412582cf0dfa4284015400b8436002c77580410e09002e10d800b001e11c4003812300820164008800b00e2003c23883f480eb0b6417189b480e719943338b1e80e3010400381230436054c74480a7014619ec02c8c9b076e0572030c0bd018e30d2029cdf1098d004612587b501660b3c075816d07e9003e10d82f70016018418d8059001e0fc4020824b024e001c09180eb059e0ac40598f2706521ed43bd806702ea168c1e2848b083e40b476c8ff11f5e0aac22e86730d3216ec2b285770a32014c038843900e61aec31e801080e718f46aa86ff1b8901c603880731b4636546428d771b3a12d42fa8b0080e71aec6d48d31190e365c1e58e43176501c66d086bb1b4d014e02980711b4236c46cd8da71af60f2c746855880e3134c6d18d95190a35dc6ce84b50bea1154593405380e20eac039863d0ea2014c6a68d471aa634ac1ab862680a7014c0eb80c506922f4c6e1407380a6373c6ad8ddf1bc6078c0628451040901c62a984d3099a18f43208c9d1a9e37046e98b9917360d2425a85fd138a23c417f400f80b2010410d800b00c20bdc18d824b024e001c09180eb059e02cc3da877b00ce05340ba83f50b7216c403980fd030e159400784d10aa606246f3406180c2010474480d7016e3c7417e8ee11c9a0bdc10d800b02ea168c00383c500b2) (ReplayFast.packedGroup 6 0x260207bcb730d023d8446682f901ee193c118823700ae00ac2299017030606542a48b510f620f9a091cb730d02269c4d2906a81ef07f429e8513174e432c2a489a5202e0ef206fc5e900163d844668513167603dc1a38a410f8e1f2436d87930e762a1c7b088cd066207f442883531d622d4413389a702c6058407a812305f2037c0cbc1950dd1042e24e8f490fbe0e3c085829081ef0cac011c183032e008c5a840df846e08c40ff400b8806002c2f4894300222dc4110831b150e23342898201163a0ca4195818301ee06ec07a82f9043a07ac13d821301be36e20f5c07f013226941ab8f5f030106ee0fd833918ca1bbc37886d90e72058c133835281ef0cac0c183290a2607ec19c854110ca0c7c33182fd1e8613840dd873b0dba03d407b8353069a3ac417c82d705c2099c4d3821d046e05840f5821302462dcc14486f50d022d442a88ed28403144c0fd83390a820f5c07c868b167615d473e822b076e11c42a490170402060419489a51b7209dc015838b01161112100c6510d0208045b9422185ea0bdc025867b06560ca418a80e9043a409c1a580fc83ff039414441d79e022602005c403089e00440eb85e903fe36e40058ef10e421012005c1d7002207fc00589a483ff00445b8844f0bd2290419a86850a82198c15f81ff0e6a2cec1db8a8703f63ac44d3800b00fe41c4561834a83bf039c39e41d78022100c0ef829705aa198c22a840915ce08842e78a3f0c322a0c4a081d7134508865208df71286269c5b786850c4219a40ff82211676144c3c888cc85ab07ac0ef4297923a150429a8387061e24ca0efc403078a002c22a9019052e29046fb8b1d16de269c0ef86850a0a19a44ef42978b9e28fc541894116be268c342861b07a9077e80c8865148237dc4308a8712862c745b789a70d0a07ec2828669174e3aac865867f05aa0b7414b87c10f8e1f2437687930e7616a42ba834d03be10a222ac2711c1e055a204cef1070e0c3c22a85cf150625045a68b3703f6102222ac943080b290459d840516a107ae03f8b7104e23e5c12382130e81002e1a0800b08a207ac5b8844f078609c47cb862d1fe202741db874108b22cc41068455082217a45754455895e38dc07882f905461cf2228d0190a8a24e20f5c45508a22dc422785e914821d4422d8b6103d62d4222dc5ab08b217541eb9013167511667dc831b08af08fc17a41eb83f61414353818503d6233432c85dd167511566dc84508017198c20f891d001636e42288b1d124e23c45338a2b161e173c23b81fb0d0a2c6440b857314b241fc2a48afd21a622ba228c403089e17a45208df70d0a194407a80f91f722332227c5e91285002e20f8b71078609c47cb874100160602225c2b520f511262538348887303a40904431842601f2212c40f007507660ec890f03b2150454f414f970e12940a78f0c8747104c303414f828613ac27283b907450126024808d029d108e3178fd908ca3c520f1c1e31e29106e135841a827301ec09c441b8802125c0c290470a45102627c81ea880b061401143f1893a0d221edc673069619821eac54103f6198c19c84e117461cec3218352879f0f3c2a38541152d0f3e488853f12190f2e26382f9094612841dec237046200aa1d5c0a51c5d0e762b080b4829f212c26184a3018f053c0e740499096130c26484a309420e740638049029d019604681cf0326086417c823100c90c1e19e81fd1fc20c1a063c0c7073907563e4873b0f821c945108ab314a607544e843a99c221a621cdc62d1c210e660468952872b09ac750437793c63c62095c12b142a0cdc4ae4365823a263a1afc0c506310d6e00d82f886af068c12f822505f1014e7808e56802f005c02940fd802e03f2072c01701c902b600b80ac80af005c02b4351802e123a083c017020d0d3e00b83ce813f005c04f421f802e087a129c01704a509be00b826e856b005c15a434b802e1bf21a4c0170e1d0b0600b82c08513005c1444003802e000a1a1c0171e6d0cbe00b8e628027005c0094065802e0192188c0171e3d0c2e00b87828603005c80d42ff802e4302172c01714510b4e00b88908587005c4b542bd802e25e215cc01710050ade00b87a28563005c4cd4293802e2ba2148c01715e90a3600b85fa84db005c5ef4265802e3eb2130c017186d08fe00b87da845f005c70d4217802e387a05ac017016900ae00b802a8427005c6f8420f802e37f2102c58b21dd080e19589e306290806316864883d7152c20241e78d6223e419d896483c738ec2e241dda0a2395a0ecc5450a7a24420ebc2df20bd075619e8def069609a416982df1f5e25b20dccf870c9e432a0dac509144906c62a581b517d61a343b381b1045d06d60da81b92191072676c83c0837b0cf4305418b830a10220c4c08d055905fe0128ad482e33e5c0b6ce27078504ae199833112c903061408328812b02547d4804700c5025e09a86f480ab04ac3408097158e2c4c0bf8171012e0154060857d02d905fe04b868102562a8402a80c10afa2b1c5548ab10d0e194c1a387c10ed240ac25b40c1812e1a045628ac70b9e2afa02ac68100a9025e04b869502e203042bf812b0f1e400442f416d894a413204bc0c10afe05c404b900102fd025e00b8171018205b477a857f0d2205fc04b8395050203f20bfc171018205b482b8ef50afe))) (q (q (ReplayFast.packedGroup 6 0x432a004c0091efa0042004c0090022075402a40f384be0caa02ac5ed03ce00240058011036a15f407980550cc60f3c3ec86f10eb206fc33690cb03b205bc08b867305f243ac3308405846a084a0ecc0110afa41c400441bf879e274c4a889d511ca272c0df89d083ab04744fc8f4b0986128c11741bf80f60cec02a8477085a3ec41ff840106e2273c41f849f0a6603d40c181be837306e448f8539126906e62a3853b15b906d62be84fa82fb0be417a8117063904c6068906282570664098400980223df409585ed001104ae008857d0bda076420d822902fa002c00a84d1025606d4817412b802a04ac07980550cc606e453487a90d1e432c3e087130cda10143d689508373005409580f300aa107c2cc81d506e214f40dc441ba01e00420ecc5ed01e6079c02a800b0cc607643d487c10bd210164ea902f1bf1000607c80008807100c198833712c1100e4b3833314350fbe254822e836b22ec58988b51086005416f83950369075600a89d1152e07546fc43978d0a1a0452440f381e62b1430a897081e7183c30d896e805b0bc420d400b801600b4079838d0cee0e5c11a823b042619842c0810b09890e5e1c684b881e703cc016800b08de08d411d846c81e7002c01680f3072e11ba01ec0d3007a07421c1c3830b31089e15682a9019e0242016c677001600b4113857f1daa3bd43308235068605641bfc0ef06310d766e88ee90c621052113c00b0cee03cc016846f044e0d743308491047608d407e82390912123c28588270b32116c1b880f10656109c28b8f87219619ac202435d847616042cb835d1c0a3a2406b80a720cd0d7618d8402844f00b423780f30cee002c1ae837f0cc2089c2c185a1072212dc1f3cf8309610dfe32f859d06fe17dc17c435d805a002c237830d0cee0d7433082270b0620e42d0826501d214ba1aec65f0b350bf633b83291f06037a113c2e901e6002c01681f308de142c41385a107220b0c1f3820d1a42098c69a402d81e619dc00590c7005a0f0c7cb8ed51dea108c04e8e3b04a60e2420a402d805a0bf20a9c895024100b600590c701e6089c11d823508b611ec00590c701e6089c1298427047608d47be802d12fe209c33b8fb508b60dc41bf83ef0bee03c4077815301363ea4115820d08e21cf44e18874844f431c7be867703e6134c113824701bd0bf6005802d0fe2431a016c00b218e3df42be80f3104e19dc816859906ba403c003812906f2225407880ef09ee002c7be82e905fa054c19484d108ba34446408bd9199a0834016815103561b1a26fc5d7164112262eb8488897b011c02581d088e324640dc435d8afa3f941ae909688bb35fc74e8d7a84a33dd418c40f3801603cc128846f071a12f425c4251893a15f47de40f38016094428883c9095204fc11a8239056229c417980f303061174265848f0b2e009c2858791047619dc18c8f83049a1f9419480a5015e3c8c10885490aba38e40d28221012610ec23884df0a02145e19b83310bd2258226fc98b1332125428f877d1e5219a4244c4df0911094628b800b0a320e44128813f08530c2c2cd43e78bae0f9a128c5170a22002c76a81f3091e132c28c839106e20c3426c850b0cee198c40e83191f06166c194865f0b060c2c16182f904a21f9407a80e901660b1c79187331f120aa42a48427045610a486582e70f1a19a458883e70ae114662d0800a8a2f11bc288c00b0afa25541e4900e8a1717a4284c5d7151513662eb84d916f2184c57845018a02192c5678acc8a03198c86587d911c2193c3c0851f10a513ee1c9859889ef17b40be44f384261302273c61b0c3225f2081c103032d139652e862112cd137e307861b13551366307861915dd135e26b8b150a7e2b4226bc53d21c513567fa8b150a2622c2269c57d21ae085417c836301fa38da268c5e90bda2b14511826b12e1133e074832a899b175c4d644cb8bd2175c5b28505164112f6409810d079112e62ce82f9078f16041e344038806166225bca510b3620e422d865b01cf039c18c44b1849a0b1c154448f8bd2175c590853d16c912265bc8615135911f605280b3091511be2f68d730bae2b02236c213218d0e5e2be867b21ae0e5c1c29099052d11a6085883888cb1a043d4903d213d11762bf895482b33e0c0ac41df93c6077a22dc26506161662227c38d213510a63b487a9097a25d2204c13f063110162eb8afe880729c4099830a87df0fbc0038fe487cf21ec0fb81fb11890f5e83182aa87ab0e4c4358f6c879308bc2c082b0851b16841c1828c878f160c08543bd858e09421c7ce5d11290e2e2a190ca8607001c1fc422b860608ac19a833b12b50d1e014801d04790c7e5f6846705b90c3e25283c885bb127c5f442d784261982113c589048e11fc708822685ab127c330429784263caa065c17301950a461d884af0e8109ee11284ae84c30074130426793c60caa085c11f021508ae19c8302844304bc0e842018cbe16c427641eb876a16fa0e9c6812195002e2f1800a83773b64189416381d2069a0b0c1611666140446341618a2613e445b41238c420f1a085c10d005503de24981d28017002c20140df8656278c18c400b8b9a17a4005801101be042c58e8a870a7a00441db8f61119a198c7cb822b0246058417c80f7046208dc1988057005629040c9845282c30464160844b048e) (ReplayFast.packedGroup 6 0x4821c3c56307390b0e87682c2870724240fe893c86b32a54528846884cb0994461889714f9019608e80648403196c100430786620c1a1a4c3310a410d062c4847e867f0d842fb41ed81b607b218fc02709b90b862c0838280e7198c03942d78942126a028c08500a10ae632f82b8848b0cc412242cf8a86143a15bc2b705e90996481887903fa24e2125c36f0cba1702107c2dd082e02c4437831e83b70d8c0dfc04d074102063398080829301fc4fd408186960b5a02ac4a50691008e0a48a608013008c02a8009037e3df411c850b0b420ce41c8808109f1074e2f484cc837f01540df85e903a506fe2f487ae80db01b43694023804617a427b40238b9a178c2f48b61037e0154004800b041e29041258943021e005410c82f90462076c2708023065a15ac0e7424b86722a1a107c331150d076e1db867905ca083c7d941b5836a23cc19c8a18837f17342f484bb037e178c1a08e190f7e1dc42708e5900aa2d440ed8a4104963cd426841db86621d420dfc00900aa17a425d83410a2638643e081db0016092c0df84d084970ce43a841db8bc619e41db800b0cda198c5208333066a269c2688451163a092c0ed8b50849719e43b48beb092a03d41ac82f90aee08c486e41bf802a086418e872705ee08c40df41db8aba10b20e9c015080506fe160844a836b0cc419a890280ab17a402a41118b0e0ec41bd84ab1e89035633980fc8197079486d90d081731284117408194a20354132826e80ab015427b800b00aa002405c84b10102113c2888a01205a276429f81d2810302e4170824a80ab06d406580b900120d042e6833f0d0201543448db9134a178c6d2808d163a107c6fc865709261254270901316a101561a0866d00aa044473580c309c2296404040558682107c02a83ea836b032c3368009001606d40ea81bf205a135c0e987271bf607941f990d0837f06fc340848f0996432a065c66d0172002433181db059e032c08b80e101862d640dc8db90f521f0433f83cf09a50b3e5b881db81720b841258663036a06fc34084f9059e15043d487c10cda0586265867e8173002400580b903b60e2c1c3850108a212dc0b043878cda05861c580b903b6002408e81611b7226941c383ca82c3002405c81db071604743ef816109c20cfc1a086812196296429a8081070e20fc1e2438b8172076c004838d023a3d2c263823b0809076e05c839707d6173427b833f097619b4340850d068214f470c838b219626942f1808d0cae1244249849509c22d4433c89eb0cc20d2416081da87170cfc34084f70cda36e41c58080878b178c5a84397817200241e2902d09aa135c0e9c1b51efa00541cb90cb072e002400586630c9a19b425b8a0f12ae26e40e990d0878b137c2588519037e14343368681036a123c86543ad8bae2bc2167c5d716c902e616780b905c300241c684b9046a08ec109838d098a1c342c0810a837f175c5bc40b9859e06d400583d709aa02e447481bf129502e616781b5001602e450089e5141e222c34080f90ca106d600481b509b2122411c830c836b40b47be897e817319b426a83d7036a137c28c8df901f2432c05c87c0836b19b426a83d7059e00248168f7d05c237e40da90cb0f822c9432987691cbd0b8633681b511a90b3e27b84bb067e1a0433684d10b9a0b3c00483c500160d042a085131c320c743a890cb0f8e1f241d685e30c261e4c39d82e109c3178c59d43ad893a19e41db83ad05ed12ee2f188cc859f002c26a820d063a0d043a884d103f634e2125c5e9001214148168f7d042a25fc1eb800b0cc6138433c83b721a207941bc82cf0496009411a90d706e209b417c82f50922129407a816716b213ac34787d51e121bcc3b5832d097628b458a892b14d641cc585421584760852270c00b096e37ec0048505205a3df41eb897f21961384340894a89c325fc270873b036a2da454781e7136114162f480cb87ae13dc336833f0d02107c865833f01963f4a20fc3410a0a0fae2f18b1c8683178c5b0433f8bc62dca065c4f70012002c4d285e306822d8419f85051bf219e41db87c701961e4c32a85491656178219fc4f70bc636e420f83d700120f146fd8b3b1bf21f1c3e487930e761784170c86110ca2d841f581fb16560d341a9854f0a9a0cfc1708ec289f317a427c451f9e12198228cc5d711a1145e2eb8b3e8a23280428289e489f71a0405444d18bc6250a1ebc009123613ec268902d0bb60f5a280c00b140e172450544fb89a2173c27d853d0a8a24ea27dcb110a8224a227cc5d7128d12c600584b089ef002c2f18a0689a7178c26943eb96c20fac4a144d396c213e459d44d189a224ac2a08b1489a314f42a2893c896f19ac33689f08963175c505437d876e29442be905303c9041e261837d020d063e1958329031e09fc05a43fb87f60ff41d883a088e30c747f4446d846e044c17c445788ae0bda065c65f041e17041188f2705f20bd406582ac88cb050c195445d863a106a0ecc66903b111467358679076e12741d687de885b0c3c25288832115108e09782f688370bd417b822521010086057802087d3438410741e58cf207921ebd01908a22c3a1e7c49d07d23b5c09a83488013002423741e783f63ac20ecc66b0cda27ba000c07b0001074e311875a837f19b40e941b58cc619fc23287c082df0f5c15440558a7a)) (q (ReplayFast.packedGroup 6 0x2a4c4a7883311b207dc280454d8aa225a2223c22b0b8615343e7856d0e36111a1c1c22b0b46170c2b883828bc315740bd45dd947629fc19e8a0086e72b844858a5f150229b41b98a568bb724b453c89368bb3291c4a48b570d4228320c5c50715da2a245218b77128a28245a985d103161ab22e8ca43067a282228ac97b04562bb45ba8a43128a2d4c2a08185080214522e7ca8916ea290c5048f8d135115062a08b748b932d0459184ef16cd14765768a43128a28245b18b53135201ec28e42dd8c1a181c3198f66841f083c7e682dc8a8b239c19e88ee89eb2cf4467854509ea2c7a2e3d051085916a619c85c70cca16a22e3c3390b461ea42aa908e8b870ccc6f4834501910006000889c860f279c5828a2f060e2c5a2ddc9bb141225644fe8f91142115ee46c88a711a622e446088c911ae125c2a5857a8b7315544a6892f127e1a047bc455192b215444d045b58d0a182a071cae5144e276c1838ad6805b0cec4b4890b1392297c53a8a1d01c629ec0168a90888f07dc223400192d2242c52f800114d904e61068ae1067604e2223c8eb125e111c47b41b996fa2be45098b45136a253c0dc8b5d005a29322d7c5250b8e291c5468b671682283418388d28b532a2413285a48b4f1a143408a4a8b4b2d4c4a28a430d5228222d1c8c9110215b430545a189b6270a2cec26b0489164e44788d91112223444e906d11ad14962928a888b2329ec536858f825a2a022c6c65b0d22181a2c5ca3d067a280a19cc339066223da1c2c385169d04e609c89688ae315c42a6cf590a9a37a22c3c5270d31160e52688d91526284c5a2830716d915de14180af016618cc03b45718ae20d122bac2831cb602bc2b9c0b300ed15c62aa856c868b1a3c6f4873b068a258c19e89588273242c52f84f702710e964b489631112256447183a5133914962928b62864b0324192456d911e0cf4446454d8a9a222222fc6210c362be20adc45f091505460ad8c6f1782054465a4385870a042a2b3c3630fc110c608f843102150e8e1fc8010830f061c1d1802a89e7043408f802b06c613ca286c50d0215157e0c3802b1f9a181c306863305050f761ee832b033e42122acc4771745063e028818e8703047c1c0810a8aab07f40fb893e8aa3258c4448307132914964678a0914860c1c59e41f983f213dc0fe893e80fb127403e810b0fbd0cee19d852512d10b560c382d48a4b0cec29244f7913a07e4485405d89ee01744d7454f95220cc452540f796ea2ddc4678b1f167a2514544860f09ea0ce407b44ff964e263451789e709fe29b22a6c1f711c5150e2a18df68a8f0b7c7504545919e2c7c5a98a43128a2d2454445438bb606d2297ca910672253221bc437136a185c4d44333866614ba279c11f09e51506521826b1351144e2898a268a7f031c049853d814606a2199c333066e287229dcb2901522d1229acb290a6e2d72297c963066225a2289ca5f13b6260c27f8af6889f2c9c2278a2e86df161c1b785ba89b32a4c1988a4c8967144c26c8b7685cf1f5c1738f870f3a12ca207cfdb17dd09062c58241081d092e2c3824a8a4b0ce44714521962e2ca423b8ad28a3b061437544d98c2e187457c447588ea136228ccb45165203dc4a7433b86760cdc48541f983f207dc54045138c32185c57644259242289c4ed8adf074a297a1c0c3810849143e83a83de8a1b104c16e405f80be2c7a283c6830d0a28e2282c6830d0a28da280cb2911b2253c5ae8b3914990c965948a13129e2d741928a4c881f103c306430387620d8c18185c089ef234c591850716cd01764a488d316462d5c19d805c89d7080422444e989160fea23fc94f16522d7452688d90d4e2db221bc61b0c3e2dda211cf0109d1107e17a823108450e5e0138679072d0bae2258314817b02f417588f6835f054c225841e80c317ac23f4035977a2f9c5fa8ba917b22f3c5e38061035e00d21f8c11f07e10fbe21b82ab0c0a41121f1d04d21de0fba1f0c7ed07c60f8202cc0590dbd138611d84dd846a15f4224c9f7089200aa060c0c1002913665648a9b08ee2ad226bc32b0042097a26ac10b05f1134e71d8f6b0f1d126e004849a89a3043404044cd8702042a1b7c65d06dd09565f8825484b721fc43c85db110109560c3860881d703ac12a8bcf04b6358a075cd6d01d6357a265c04d02a5131e0258e3d0cc20d442c0823c887310e419544bb804e007409044b9851a121a25bc667102d126e6b98ac8891f02cc2b244899e0238fc16442fb809a013c17d43e98cbe19741f4447f8bb22dea234c10b05ed049659e88cf024a2822228cb05024a279a227c26b1319017e4a28a431412017c5a9444b85ea0bdc0258e32883f16c418b44058a8a1a1419a83de87e73fa484642339dd60bd2068cbe3072627e48258047002e08cc04780a701a2107472a40e381c6296c29d88fa83c3394c715840d032a00aa0b3c243171502de08b80b682bf059c252867502bd038e2a3853911fd00e624a8beb176e2c1c200851d0072038c0f086e287d7045c41c43d784720be41e7c105051903562be80d480cb02b433983b50c6a1712024c1170186019402443c5814a3f72011c70100450ee61c9883e851b0b84117828c8743012c5f8439d8afa41c21c1c1f707050e5e1dc879a871f08d439340ff815603fc0c442bd9ffe0af445e438b871e) (ReplayFast.packedGroup 6 0x2c245488b2715ee2dac0508b7d0b2212da1cac07b025a17321c1ca470ba629321a4d055163d0b7e2088eff0a62197c34a900085bb01ec0d8c24f0b9906b629089f2805f141c039892311ee28e45188a43147a28bc526854b09de185c0d8856d17ba06b401742bf867a0f62141c44714d9093e11c8ed4827304e451e4233846211a20dec1fb0cf904e65408b4b127e06141a4412d87d611c2068c3b901a102865a18b6b09de2c9a04ac2d920bd01ee2e6812d00f615bc0508094824700242d3898d0cce06f2050c0a10272048c25881d980d6163c1a986670899048e2bf8122827303d4050806b0456117c09c8a8114ea287453686671f2630aa09cc0a11f2a08ac09c855300e2143a09cc0a1046601ac174822b057e143c4a7407180e2093a050c0090afe048c0ec822b123604e428582e905061a145c784e701410a0e41390ca827307641ca855309ca0e5433f87bf0f921c6c39d83a51d62265c2008621027104b603d856f025a025209cc1fb0a8904b62e682e9021a045c09680090b4e42342c1854d027216ac11786aa827303d47ca813915c20e0c16f8b8c825b143411a8ed480f717341ea856f012a03d403d810505060b7400483f302590b76120822f05e90a0e1ea809501ea0a0c22f812d825a008c33384468507025403d810502260f542b780090afe0bd411a82dd028f116c42f407b87aa08ac04a80f5028e00cc03d854d0b06141c2f1861b0bc901ee04a856f07aa006c25d842f01ea3e5403d835d050602cc31984150f1d0f562e6809507aa1aac11a843087ab02542b783d5071a045c07a8f951dea01ea1eac10d022e03d47dd888507aa12e45f78f9509a601ea223c5fd1259109625a8968874b259c4b089ad10ae255a03dc2e90012169c84e822b084a00b40dc83a505c630fc5c6807b0a72111a2b7c56f0b99162e5b1894503f62a2203dc93700f62b7a2b7c09505e60c7408b822b01ea3b54004806b0b1e169c84686670fb21dbc2d1844d0a39148e5c6844c8a4313bc501450f88be246c17482e30a420a7428785d3168213bc591452185d20b8c22f891b057e0a72273c2e3171d0e562eb84e6837b08ac4ac896311c625a40de89a086a7238c16c83948693280c5b383491479025604a85cc81430b644b04095931e028404a8009211a148405b858f00d60d4a290c009211a2b84070858f06a7199c28e844d06a5147600484b1951a174c549444d8012169c84685c30b9607ec2c583d8812b02842bf80950247104416e8ed4812b263c050822b012a038448d84b108be048c48583538c7e0a72091c2e91daa08a47758123057e154c2e985c8824729b44b48a1d14be2a4c33382db0d0a048a15fc45f057e2ca40648a4d16da199c2da42bf88be0b8c28781fb089a0d4c29084770e6a199c15f8a268a1f26845018b6704862b92258c0a1131e03842bf82f9046a08ec07e86911ba209a441385e909623924636850a872b23dc4758395129906de28381b7151225a44858a5f0cca08b409182db152506de84184370a0e08ac28e86650d1e170c352872b03f6176447b885711d502862e6898f04560be411480a1016e10bc0db832596ba0c9485c8b6c836f06dc4b4861b004506de49182e3096a186c0db829d925a23dc47586671f3d06de30d8507124608ac2fe8667025a1f5c1a281b7053912d64ac89af12c6238c2fd899c885f046c0044401933e17744cb411b8cde11ba050c2290456180c283908308be028401681b90ba20f442c7811b0cce1a3c2e1872b0b22100428943d1847608d410983d1071a3a921e8c5eb11090286301845f210608ac2bf860705ba0ffc011811b07a2143c4a740238a0e29ec536890b14ea287454080230cce028208dc11b07a30f4449f892d09de24ba1e8c45f2106141c11585fd0cce04b43eb87cf0b8612d40db81ad0eae39840fd842f1e4a2b6208dc45f2106141c115850f126e0f4449f892f023611dc2a5856e8a1f141c2fe866720ea143c3e785c3035a39840fd85231695180e11d8235001215fc16e860710be116c77a80270c05181e2bf82dd1dea2a54301cfd513ba0d722ffc2db0487090c03d8c388bfb2c344f38b23145e17ee0c283488bf324b4471863f0cce382a2c8d01f16d50956112825488bf117c4c186191369151e10984c28a833c047e6824a8a6f2ddc4d485411512290c2a38a08848b25145bb89a90a822d8c5448a43141207ec16f82448673280c75a89f2836b0ce448583351439062e0da818a884b109445345358b1e14d429b89fd1472164453d40e394be038c45345f7893e212c81d810a8beb1a0c1ef45ef83f623d22f6c2f9018204ba2f3cfc50c2240122f2c04300661f64287877513ce22cc5828b171cb22c322f1c6671706114622888b28ba32d5c51c899d16b60b7c00f4591933a41b45ad458f945e279c536898d1652113c2a34323949a26d40648b6d06462df22b6c5070086143a183ca6d060e22ca09bc677026d15462e88a88825b04b419c8551143904b6283806b0faa1a3c09687d880bf2d4c59e805f0a962d8a2a8c06b0b22242a280c5670b3d04b63b587810e5614042d18551025a163c2b645a3925a24bc615893e825b15442b6812d030a049c501456d965e30ac5a54551960a2c3468b8b168a0328bc5188c2b14790d9e4a78a4d0192284c1b38b5c80bf2a242e8805e83ef)))) (q (q (ReplayFast.packedGroup 6 0x4e47be802f0666117c012908903aa141c01c80c9165226d43339076807300bc199845f004a051c09c908903aa141c087814d03560b8c0b8858f0366199c3e787d90fae170c7308e130ede1c442898039067a25645088ea9053100e63338a3d1472292c24a8e170ad200e209cc5cd028e04e40178507016e010c25880b707ae059a09cc5cd005e12c40128147021e20e401781392112141c0b3c16d0ba6291c5068b2302ce26ba0b6ca4d142603245bd89b5132e39bc1824167867a199c7ac413983aa0092017c00901f217342178009005e01c633985850c5a04e40b685c4805f17342858025028e002412782e903722b2c038802f043e07f434186850a0a257c16d8a3302ce26da10fc5e9080507f633185e90f521c7439a83a50bae265c522833d141506e67a583eb0c0d051e0a38427004a002418e81b906ca06f40398043042e07f424c841e83fb179c2c985cf043e26fc0fe85c2843f177c5b642178012085a0dec02506ca06f210bc5830bbe14920fdca2f1f3e279a0dec31d056e06f47be81ac837b085c1cb41b98b9a00940a38009084e0c740ae8fe90a6a163c84685930cce14742e181fd005b00b45b641ad806606f20a3c1fb035a173401281fb06ca19d418e857f042e3fa415b81b9017600a4013801d028d07ee07c818b804a0d9418e80330316160c0de8fe90b5d06f62c1831d05d2153416d8d8c8373093c12082b683171734012831d056e00a4013801d030b116c23741619f2e017e004805e80bb174c02e405f88fe0a6c2ef805f128902560df8bcb05f1017e5b18b53163e1a9c467402d8ba62d9a012c0251bee00b40b08a13149a253c5498b6d037a060c0c28e2b16b900960b0802503b2062c0b08025005a02540d685e70b4e06d402f81b91de200420c5c02502c2062c0ecc5df1511062e0168161004a17c40da818b0cca162c2d2418b95c2177c0c541ad8b0a18b409c87a4804b058404a81d9004a40b4065c5eb14ad00960b081ad03b22a44307890b0b4e06d404a802d14be2a0423b81fb06e629b4065837d042a199c012823512d2108410f41fb812a0e7401641e785b625a20ecc161035a02540168f7d073a07620d9c5a71c3a199c2c741ad81f202520b0c1b3012904e63168f271fe102560d681b502c2025409c81c38b9a06c61eb8470827306b404a85cd047206c41ac8383027106c61278094835b02540d88008812b025400481ad136a284c5268a930b962df416c859c835b025400481b7005a025400482e905c607641a990650be20c7484185228273174c50640958456025409c816181922dec5098a4d1526172c34b4139812a06dc04a802d035a0d5421282db210605840e181390539070e04a802d035a0d5421282db0a0e420c0b0906500f616a20d6c095035a06de2e98a8c835b0254171802d02c22b840d6829d0be204e609c82830a0e07ec33385c2835b025401685f100f606dc09c416188be186c1aa8424812b17a404a85090456058450589570a2223a4500866905b241620b0c66d02c21efc3e4871b0e760e9420089971d620cf42f74095805a0254778807b002102562f48663045611cc01780950e6e1f543428a3b12c2286c0f388f4812b198c38f85d7074a2d945228947012a2a2a017c5e9005d01ee2bf90c2805f074c31083ac805b00b403d81c3005e3df414d8335129e177c4a2402f838600bc035807b057e01cc07c85a70bce017c347873b035a2a4c06485cb069906b62d3807300d60c9c0dc8a6d151227240d68a74837301cc03582e3053a417c0dc42bf805a3df403d41b994062a0458b8667057d00be0e181b5005d03862ef894e805f070c016812d00f603e42f385a7005e038433281b9129e2db454980c90c1506e601681c3005e177c070c12d01c2149202fc8f7147a140c5268a43143a07ec215402f838600b403d81b9005e0b7419a894f1efa177c02f42dd80f600b40e181b9005e141c84183251efa01cc02f86170f9e008c73082e3053a0d9c15f8185067100be7be802e8373070c0da81c300f600b407c812d0bce0a6c16e86650a0e420c0dc4327864e2a421b3c2bf13f90c9e4a682bf14210b765b1894514122d4c0c281bd15110a6e52685df148507e63328a9114f615e43dc849714e9070e03d81b3801203e62c2862d0c123c9c13840a980d62c7c4a28b3d119e03e405441ad8af20bc40e141239ba21e3c7939134805b00b403d81f9035a048c0ec8a92824742342d3806b0456048c2c781d905b6199c48589c9143a29d45488a810d1e0bc4135849309de1c4c3958327053606cc202427d89e22b1c512826b1af509162c286731fce15dc13e8ecb004a12ba0fcc455001102f64da8a4d129e2df45498b5d04d6061416c8d0e805b06b416e802d01c20ba418e820d0b0615342c982db03f234b2016c1ad05ba42342d380bd210600b4122866503731f3c70985df06cd00b68468395022e0ba42d380bd016e00b40dc82e30ffe0ee6841848708ea2e443e785eb1cc228945578ab51226345c5554395a1060ba484685a7017a0c7410685830a9a0b6c5c68d2d0ae213da16ec009035b115403dc2dd072a01ec2e68009036a169c11c847107ae2c241c189e7140623ac50989c913b606b433381fb102d0e0e0048b0900d6169c0da83830772199c59185d316510ee63d487cf0e6a384c7d2851c8143) (q (ReplayFast.packedGroup 6 0x8dc10988390ce6041c0a440dd80e62a245768b77128a2d8c1a48558814314bc05040959db602541b0826c8193003c00e80c90652032c014c3a1003a0ca4793867305ea05f418e810502260d2c3308e3700523c045f084d6819719cc00e857d005a19840be833f09fa018c26b40c9801e0be400e83a7005a0ca410e827100e301c4195402d803a0e9c339857d046a1984138832b004237fa007c00f019200b423681050b9a08e421440c9805a027e41c85cc80e300841ab402d801e0074174802d0652045c7ca82691e4e027c19d80c900e208a40344071801e00b400e83291e4e0ba403840c99216297c5468a93139217fc4b4409f86523c9c089810505d200241408071030a2fc2038c2f500b705cc35a402d85d2003c00e82f904523bac83485cd005a0cac00481830676147402d82ef00d1016e19d83d1136a253c57c8b5d168a172c02d8b6c80930fdc008402d803a0be48348eeb04520ba42bf859906e2027c024802d019201c433040c986761a442c68dd107fe09a40348a5f152629d43db8a6c809315fc2cc83710091027e2bf8599071a11bc030c061110901c623d856680d301a44da894f15f2284c5bd82d9048501a62e982e316ae2c8c4d789bd15e5012627c85e909be037428b402f86560c7417b825f00d2211a007c31d05ea003c012c2390b99003e00e831d05ea0bdc194804b17e2087426b800f099e027a007c21d00960e14007401d804a0124087802f003a157444180711ca6102c252867501921c9c71e81e1065e3f040448209088a404c24640c9805e01c400e8355004a15744418e53081a129433a8103045e032205dc2e9108d0126038802f004a0074729840d06aa0c741b2841f056e03e200ec02500e200bc0938673003a043c02480cb142e03fc11b834b02450126024802f024e19cc08180bb07a603e603980090b1e03e429b40bb805e049c339857d04a6198200ec127004a01c401780bb003a0c74004841f037a04440084127804a01c40178127011a27ac0c5810f13da285c07f8231046e0af4072802b081a24c4296837b1c61049e05d85cd004a00bc0878071051a0b840ca81971bda0ada064ce3d1e0502ee024802500120d940d6404980e20094017841104820f3416f858d032a012418e810f05f20874117856b06863eda024c3cd00920bd45f8856b05f63eda038c0bb005e394c0ee802f004a02ec2ae888300e2129433a810f040e040c71e85e1097a082403c869881770094038802f0176032406580110b9a19cc0818231046e0394015834b0762221a081c7270049032e0138195083e37b408140c9804a01c405d810f107102ee05d8127019200244fa80730b9e03e42f940c98176002409389f506664274017802500e2043c103813902960e3c17490b50196051c278814f152626d406482d90365053e24384751b56053617181e6819700244fa909d021e1c9c11d809303a207d400483330b4e163c33380cb068a06da0a3c21501a9049e017802507da01c2066c2bb019902ee05d84550b9902ee0938025005e04e41c780ba8273065404d40bb8afe00940178071021e081c0a590b500f226443c78187045e217c1c8806280f318cc31880b480e300bc0128071003a02ec03c4123846208dc07e407980e2007403c8216803b0094017831d083e00a4013801d01c705ec34a818680f311c4038c02f004a01c403c855d030202ea03cc0790246049c019831d00120c1c29280e30a9a0dd41168db71aca0d1c5e54127805e1fec012412388aa01c203cc07900e2002408ac6730c5a048a05dc6751ca615742e3407180e2173403cc025063a057401782b7035a19d42ae842d075e053a038c025063a00bc00485cd009315fc15b84130956163405d40438be62c7a01cc3e305f100be0128147021e00bc09c8673007201c403c808d142e01241cc81cf03ea010c01380f10aae0be433082290b0a179c3578371073e3b5c09381d9008601cc28382e303f64244198854f147a28e45218a3109de191a03cc071004a051c09c8673007200bc2838437066601e4039814d0086173c3e78e1309fe03e62ef80cb949a284c178832280f3043c8328da505ae0be411280c701123b641a5909680e304e401c802f00f201c406581d91525032e03990890966032c57c8a4d09b203245948b7716fa0b3c1318f9a819712cc06583310535032e03990890a0e032a03cc079005e00940a3813900724224259810f1cd603e41e58371024e04540ec41278a0e29345098b5d09b22ddc5be8b4505e219942bc89c6822b42242838127019619945b18b5315da2cf408a8b74824f0cc42a78a27147a28e408a8a3081970b8c2ef85511c3901e601780392112032c039814d0b9e01e44df40cb805e0ccc0128147027200e484484b30a0e39ac03c8a1d13922a2453a82f108aa19c40fc4079804a051c0178333027200e484484b30a0e043c22a85370cca1f5c3e785c30e221e9c70981f50a2607440e585bb00f2060c7d5812712c500e609c802f007240b40b380cb1525059e0128147005e04e40ea8039205a043c41c814d211a010c283858f0cce170c0fa81d103963d542ab8178829b03e409c4039804a04e40ea802f211200e45498a8114da199c7be8a5f08ee186453d8507066625a43d487cf05b61ecc73086450bd6188c0b88a5721a22a447d18a748073) (ReplayFast.packedGroup 6 0x177c2e5402d801e19dc33085810afe431c17c8597047600b4702825707c2126a016c06f1d12029c06b802c807313142cb82f8805b22fc1fa4017801e19dc00b883905f2087411b802d05fa0cac1338319000e00e478480f10c920d0c2db83a2807319dc18c82fd07b612043a08199033e19242b28e4708c21e5c008402d802e003c17c8237043a20e42b582690cee00b41458fef1e7e1a6405780b304160c642b28f0b018a05140728533004e39742fb83ff0066077c00581b50b4e253403585e71f9602a2016c017001e0be411b821d107215ac016821300720f0c1068033013a00ac07880ef0e7a096c4e1800704e100e604f8016805b005c00786770cc209d41df809e802f003c33b801705fa0cac4f1831906f200762c2851f0301005e00b89e105f1005e707800f0cee005c32f82f91ece02bc1af40179c1e19dc3308f7b063215d43028f0b0a65003e00e8329001e005c016801d1d461c9c0878675043a00e410c82a305ca009c253805b084500e600b801d001e00b4751827f0e4e087408786750076005432f84a7095200e4180856b0082014c02dcedf03a1014e0bc82d30766004201dcea3021e19d4330827f002a15fc2b581d104120e1c7fe402d803a0ca40168017003a003c33a898f023209dc15a812f1e0204243cd4017801e19d400e8017007612942ae805b065a067c030805302be138c780845680a711b417c823100a5018618e814305ea0bdc2768f0106a1016e00e800f0cea00ec2ae84a5002e09dc02d846d00a6138c780802080a719d404b80530055016e33084651c6900ee00e8329002e003c33a801d04ee00ec02d846d00420ad478084e31ebe03ca02dc01d0076005c13b831d05ea08e411b85cd00fe10e201dc98f002e007417c8237107209dc007803b09321124015865f026a012e76b80108077027c00bc01d002e0ca201cc57f007100a62c2862d0f49005e0078675003a005c252855d21561a6200bc01d06560ba400786751e4e09a40148f5f0ac23c2412f81a306ae19847bd82f9003213742bf8597207208a4004803b002e0cec83480690a3900a600e832b204e012c174800f0cea00a47938699059a396c8558dff03d2018479e805b05f10186007801d21de19d414083010226025417c404b803a0ca4016c00f0cea007418e802985ea0bdc025821d056a133c263400f803a003c79a8061003a00a411b800f0462039401683db004e0c4203bc2a9055a021c1764061803a0bd418e82f9022604140078029062212ac1ed802d80c21732014c01d001e00b4030807708ba026400e806100ee117417a802905f101de030801d001e01dc0be4099833a08940a5809905ee012c2ca409985e60ca479e8bf107560256020817880ef02642ca402d803a00b4030c077012a0024007801d0656067c11d823501aa116c0304095803a01dc007823b046a094c2bf866101c61a4c82b407785ea0be418e8105022610a2033c9b3132a13ec4c6406580ea0534549402982e60e9c17486b4801f003c00e87270052019c1188219083201940468295057a0ca413f829300210196007801d0e4e00a40338077001208a420c806501ea043c08e8eed05e600cc6728db30ee6114421e812480cb003c00e87270052019c1188219074e0bdc18e80110b9a19cc032832d032600ac1a583b10b81019613f856b012a02fc0c982d302d6019204ac67300560d2c1d885c50c6a0b4c0e84077803a08640804067803a003c0148015005b0e9c13885cc80530074007838f005243b417082fe8053007400787270472005408a8329003a003c1c790ed0052018422d802705fd00a6134800f0e4e08e411486630a16074c2eb85e9066e0b645aa8e0d15e1008608281130055003e00e802106523c9c0168673001e403403f802905e60a7c0338105047e0d0c2a04067806635c412e8d8c80530074016800f004240343398094801f00b4007801d004200a4194402d8b9a003e010800f0ce601dc065400f801e0074010832901ea06c4016821d09ae0e044918067130e0cec05b8a9312d229d453d8a6d1502186c27785f4816f003c0d88067003a0084194802d043a135c1c082f3079e0ba401980751b19019e007801d03620084194802d043a046c26b402d85ea0f3c18e40218042007417b831d001e00b4033832880e318d40f5406785f208c41eb8273054600440bb867300ce2c0c195844308820d0c0cc829280cf0cac34c81691ebe0c842b2402f81860042016c673003a0be41d3802d065208941a3821d00e21614316866103c6030c2574021801e070c2e6802f003a0be4007823500ce00248568021211a02dc2cc83290cb6404472d8572816f261c19d892306e20e242788f870bb626345948a6d162e2a9416d847880cf15fc2cc800f0712046c030402f85ee0c7400780b70b99003e00e800f0ce603240338077201a01fc0ed83291e4e03e40178541047d00be00e8329019203e414f8f27005d03e600e800f019219cc033900d012b0ca479382f5063a0414089802b06963c042e0407f80fe134203bc2390afa04b444a850080cf007400780c910720be411b8231074e0bdc18e867301f20254008806707620ed401581030b7a197c0958076820711ec2d9406780220c7433983e90b8216fc1a586370c6a04ac05a806707f103e617c82370462084c26282f90462))) (q (q (ReplayFast.packedGroup 6 0x3c33b807b00c1005e00b802a8047173400782f900020f2400bc67708110036027880e800b000424e800f00723efa000c00f0cee000400282fd04c20cac4f18319048e042c18a82f3008603a4015804d007e004473386491e121d041fc40058002003c33b8017006a001400b8001001e19dc0068023049200c47f78077001e19dc0008017000a0034021803101ea00ec01989a505d208ac00485a700ce02a429d822d029a358a018c4bb0b0a0eec80e4023801a003c0028001002e006c33b82710062008c156808b01ce048201dc00900d5003600780050002005c07a8677008600346dc8033123600ec00485a701ba177c29d400d8b0a0f0c0068180808715f4265859e8077150c0da4005802e00040078677000a00d617982ea800b000400b801b001e19dc00283e70b9a093c2cd80310cbe039c01d4005800a003c0008017003619dc0118e0f049a1f9405280af0166082c34c80fb10de22fc2b2831507763afc7408035071601341d140358b3600d432f8532806b00cc174803508660fe42464035851e111401a83891ad201b44b840058002005c00d8043000a093428d80a50121001600780430002005c00d8677000a089c018c28b00620c62002c00f05ea000425d867700b20abc15682c51dee408400280618afe132c0314059800212ec00786771dc2096402281530afe00160df83fd0009010e0008017003603d411582e91f2a008c70787e50066246c2e6828f1ba225fc02140238002003c33b80e70045010e00480668047000400b8121007e0ba402c40178002003c00b802304c2018400b8043001e000401182610bee047c086828906960a5c25f824707ca09e48258ee105421ad2021c00f0002008c13080170086018617982328087003c0008023002e0d6408f810d05ea0a2425f80431dee014c0434043801e0004011811f021a005c1a58297048e19dc18c80c501460244157403b8cee0bd415482ad077a033c17680af0ef100c605780fa805f3b8477b82a6805b0d642e640178002047c0078677002e00b417981ba805b003c33b80010046098401685f7007600bc018865f07ca042a01dc455004500c6260903b099900b600780010046098433b802d0cbe127c0b8802f0216091c1f282f3062500be14383a9015e123a016c023001e000408f810d0511008e2e680178002043400b8f6d01721aaa00bc001023e04340078677002e0b541074017800204340078677002e1984250822f0002003c33b80170cc20cfc2cf4017878e000600b8329001e000410682f9046208dc00b806905ee20e4016865f0cee084c01980730b9a3f9c01189c31f1e096c2ea8009111e22741b488d88047197c07783090b823c040154001800200b432f8017001e19dc0118fe7006200bc01d84ad05f2010c0308f0b0a4e1a6418c85b7000e01d609483a280c300cc4d2820d04561cf400585a701c202a2021c2f9001e19dc016865f0062011c0478ed901460d7a01dc02d000200c401780428063008c00b802d0cbe00047f380d1001e0be411d902d00de136c1068677007603c407785a100c21cf40478031014e0b24207800b1149018643985eb10fd00ee146800080471734016865f0b36094c016865f0002166c11d80230066003c33b803b051a009c07880ef00c2023c01880a7117e1074231840f093501860078599041a1cf41c48adb0b42002c440403b805a197c2cd823b046a003c33b815906fe157a011c0010992030c1c980048003003c00082f9107200b432f86770046048c0304023800200b401182f9046208dc25180808003000400b802302ae003c33b803b041a00cc17c9069068e08945e5801100ea1cf478581a1014602c42458319000e0ff203ac22b04b60024019897b0b4e02a42ef85188077003c00b802d0046055c000849f0946069c01d4001805a0be4129802300fe003c17c90690452005c016815712fe00cc48d820d0456197c33b842700ea0c0c25780f10e7a002c050800111ee238c13585f880eb005c0118157084e01fc17482f920d225fc115800903ee000403a83b88047027c2e6802d0046094c17c4023802e00b404b807f12fe0ba4019820d001215ec01180750aaa34d204bcee906d60d7203fc02d0946128411782f880870be41a3827a80770ba40058ae10a2a177c05e402d802e0be404b803b00d208dc261800f005a01fc33b86610b0a00cc1068073008600441fe83f9090612143a085ad017e02641448435001606d403585e70d320c642a481df0192096a021c2f90986003c016807f0cee19842c2822906e200cc039800b008606d403585e70b4e0b9c07b40c98b72242a05fc2371e6619dc3308585083a110c152828905a202d405bc13d0631026633b84070a65025e016807f20760be4112823d0082013c00786770cc200441fc87410b5a1a6404ad0d50631016601980ea8077003c016807f05f2130c33b86610b0a018401d8007080e0db201dc00f005a01fc17c84c30076018411b80330022003c1068f33179619dc330858506da0254785819b1386096c1fc83fb0e8211f43e2813100b100ee016800f00fe0be42618f33179640ec11e82e9008200441fc8741007502561b68a65034202c420b408787fa004203fc02d0b9901a67708e4d0555018600581f70bbe13d202dc0a32175014e23e9020807708340058bbf04ca) (ReplayFast.packedGroup 6 0x842011c00f00023d8400d8009002619dc00b8139001a0d1c5e5801100460d040ff40238cee18d431684170d2a14c44f18319000e399a00dc00f00020024009813905f20464160801b03fd003633b90ed218e15f4006825300370f941cd8340802f3d2c0ea83d28013002400b8019801e004c000867700320424254802305f1005e007801300121264000801700360b0409782470052091c24c8677045e0794455859e805b16cc0244029a0b60042004c001002e004c014810902320b041ed849102fe12bc00786771e02004c04e8001002e04242b3836f01ea003c1748001002e3d840198acb002618b479f842712fe0024199806507be113c6bd4029801e004c000867705f2006c00c802301e2026a00dc00100360be200fc5b307f1005e08e8f4b03aa089400d4013801e00047b086770026005c00f832b08320ca417e81931f0608741e4831306860054179821900563c0400e83a2803f17340008013001e3d8401680290002003c00982390cee005c1148f61006e00e400e90b301e203b40ca86610b2e0acc0e2801e807302bc7ba8034806f0a3401440358cee02da014c0290b9900c60d490b28053004c00780011ec200a4016c10905e608d411c86770792131c1e081550059007e00482e900ca05444698889111e236400f88d6805300040078013047208d433b90ed1ec20334014818d01da00d40188092806b19dc0e8821100630294128402d81f6429a014c00d0035005e009800f00023d8433b80170656106419482fd0502064c102834307920bfc097856b008207441088011004b036c1fe40219ec219dc0108a17011a031c0e7818d01e20844330882d01b2036c1f788bc804319dc11280c7010a011c76c825500f20c640f78f18803b3b8406981d0802f00040078013002e173200dc0cd018e011c29f40178cee43b411c82350afe157c0ac837f0cc1004e2e682c30003003c000801b0026126422c80010036004c00780370276091c18d801d002e07c411e401d801e006c0008013218e0ae40f940138036003c0008017002600747dc8231046e04140ff401d802e006c0078001003a091c0108347069d008600b801d001e006c12380130476035200ec00f0cee000418d83128027005c00d800f000219dc0098fb9046208e411b8117020a007400380750522122200ec00f1f72041411b82310cee0d2c0eb80208027003c0008017003619dc0128013022e0414089801d1db1009600b801b0002003c33b8013022e044c0118e37067e0274780824a8047431c76e401d8afa00142cc401b801e00043c8800f000219dc00d801d002e086c0038f751d7202cc0998343117e0e8a00ec01b001e000418d81370cee005c11a8f7504763ae43f280b302661a64117830b0aca12ac330401b8b9a003c33b800106360c5c00981651fd202ea00bc00f03e60002009c00f1f720002006c30b01f900162cb85668003001400783290656000433b800d01d2005c00e83f107ba0484179804500260b2c18483790036068c4f4855d0401006e05182ed055d004e0068005001e0cac0748001002e0fc4090804d008a00fc1ee82f30cee0c6481381ef13d212942ae857d0c92004485585ad07ee004c157401786520cac33b8f830632409c4f4855d0c920b343008ead0ab618e2006c00f000a000419583290cee0be410e800d06323e0c1658499003a0a1411b8301005616c4561400d86520cac33b902701da12942ae8649215608dc72980551d59001600b800f00020014014801b046e003417980230cee009409081af202e15740b04025848e0092014c017000a0004007802913d216c472b4029801e00040028017001a008c0148e0f02ae017a014c00f002e003400282470002009624c810a804719dc2be839d02a6132c11d90d6801b003c0028017048e000400682f705f20c2411b84eb0aba091c2758057015a158c0d2400d8046003400b80050002003c01289e90aba106c1848200804b008c0068001004a0012011c00f000a000486382b905f100360078005002e091c0008fbf093a16c417c81c1001a08dc17b830909d602b42ae81a4802f003c00080050036008c11b82310932005a011c01b00020014011800d0be200a402f4023803600142708000801b003c33b839d093a3b7408f800c8037006c002800100220edc72b80230002001400d802580220edc0b04023801e00040028fbf0b12126426a401b8002003c002839d0afa19dc17c84cb21ad001601180051eea086c000800f0fca3c8c2ae8677015e06942e683c9056204fc7608452800b0014011801b06b60f9a00dc5cd001e001401180010cee0be425d801b00c209343f280a51e463a042ae8e39006a110482583891c6100160118f830002003c7df8223049a02941638025000a01f40b74005801e00047df8223000a3b6408f87de800b003c0008fbf0b02042c0024025801e19dc0008fbf044613cc17c4023807200942e68023005a006c0188039001e000433b85f102c600ec2cd80590086013c1564059924a013e0458409061500ee00d803b044e010e1628fdc8077006c49282a9078a0242016c02d0073008c000800f0cee00e41798317027e112c24e84c6807300042f885cd0062008c01d803905d23eec35a403b801e008c00083c71f7d00e61868035884e25fc004805d08fd00c601185cd0002)) (q (ReplayFast.packedGroup 5 0x15429e4011821208c40978343013a24c2006c08d01fe02ac0c481cd058a40847ff88bd0a560cfa005c00900020014046800f1ec219dc17c8839142e073c11881e90422029402880d913d603c47d78021226d0016000800f0026001424c801900160464160812f07b6091c00683c9005100360078013048e3f7c1cd87a48017001400c8013001e126400080091ec219dc17c83c900161294729855d061e015481d8529065e3f04108869901b600b2005c677018e00c40238141001500160048013001e00047b08677000a00340848119058207fc1ed824706260bcc7ef839b200202541d4400d801e00047b082f9001a3b8474881d0801b003c0008f61001219dc00282f900260ddc0cb800d068e004400b8e0f1db204a4733869902ae0aec0448fc108d607b421f4017801e00047b0867706ee0c62002c0010012004c0028109023a04641ed817f002e0a3411e4017801e004c0008005023a042408c83db1c6e027433b82c10ace00247b082f5002e3b8475f80d7087d005e00080050212046408e8013001e0f6c33b82c10a0238dc78085670745001600780011ec219dc17c8377000a0894063804700173b6418c40058002003c7b0800905f20ba4009867703aa431c816823500de001401380f11c06073c85988931dca02bc12282c9050a2fbc005806504fa25ca002d02d03aa3d84018822f000a1b9c04e843a8013005c00d800f002600040048017003a042408c81ff04620f6c255841f1ec2007c77080239dee0aba00fc00f00023d840048017003a0474009810902323df4019801103fe08c412383fb00a603aa00ec00f0026000433b82f9024608dc1a58585063d005e00b801300020074160800f00123df424c812f048e00a200ec00f0026002400b8f7d09320be411b8231005612a409f804a802f0024009800f000219dc00b8239046200741608025025d007600780011ec2008c0048017046e08e40098677005e3b6c008801f003a001c34c83a307f6016c0ad401d806a01c400e84e907f6036c041401f85ee08dc11c8f610c6a18dc00f80a31d1213a200fc2391db602d4859808301e205d400f402f801e002411882370472004c33b834b0056009618180108047002400b8231046e000408e8546802f003c004801300023d8433b82f51e960be4084811905820f6c2b3817f095e09bc04e8f01002e161c81b824907863f7434c805b05da0aa200bc62d1e7e00bc1d140098012005c00dc00f13d2394c2ae8fc31e45005e000800f001204e4009800d0036005c08c82f30391005e00780011ec219dc00480170036004c09c800d068e2f2c00880cd032200f401184bd004a) (ReplayFast.packedGroup 2 0x7867700023d84009800506560ca40c98003043209dc17f834b08923c041b180df1efa0e8c00386771ec2080c19582f9038e008a001c32b03263cd400a80c10786060404e84671ce2000c110818f0bd9001600080090026003c33b8005011a002c084811907b6004407f80ab031200340e682c505da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26131 : (runProg 6 (evenMask 217) (s26131,get4 s26131 0) p26131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6651 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h69 h84 h89 h90 h94 h95 h108 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s26131 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4242 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z779,(R (R Z5491 u112 112) u120 120),Z779,Z779⟩,⟨Z1879,Z6889,Z1879,Z1879⟩,Z2758⟩,⟨⟨Z270,(R Z4749 u124 124),Z270,Z270⟩,⟨Z1067,(R (R (R Z5636 u96 96) u112 112) u124 124),Z1067,Z1067⟩,⟨Z2056,(R Z7114 u108 108),Z2056,Z2056⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z466 u26 26),(R (R Z4984 u96 96) u112 112),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1358,Z5757,Z1358,Z1358⟩,⟨Z2252,(R Z7283 u108 108),Z2252,Z2252⟩,Z3503⟩,⟨⟨(R Z598 u108 108),(R Z5265 u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1743,Z6043,Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z7667,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4458 u96 96) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5525 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z6910,Z1925,Z1925⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z319 71),Z4840,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5668,Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z7159 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3335⟩,⟨⟨Z488,(R Z5010 u124 124),Z488,Z488⟩,⟨Z1461,(R Z5780 u120 120),Z1461,Z1461⟩,⟨Z2319,(R Z7407 u108 108),Z2319,Z2319⟩,Z3579⟩,⟨⟨(R Z646 u69 69),(R (R Z5296 u112 112) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1763,Z6713,Z1763,Z1763⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7714 u108 108),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4578 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z924 20),(R Z5574 u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6983 u95 95),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u52 Z2891 52)⟩,⟨⟨(R u7 Z340 7),(R Z4881 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5699 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7197,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3386⟩,⟨⟨Z538,Z5042,Z538,Z538⟩,⟨Z1559,(R Z5809 u124 124),Z1559,Z1559⟩,⟨(R u62 Z2364 62),(R (R Z7457 u95 95) u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3635⟩,⟨⟨Z678,(R Z5434 u96 96),Z678,Z678⟩,⟨Z1816,Z6782,Z1816,Z1816⟩,⟨(R Z2663 u116 116),(R Z7781 u95 95),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3859⟩⟩,⟨⟨⟨Z141,(R Z4681 u120 120),Z141,Z141⟩,⟨(R u20 Z982 20),(R Z5608 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2012 71),Z7046,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z389 1),(R Z4934 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1199 20),(R Z5732 u112 112),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2233,(R (R Z7248 u28 28) u95 95),Z2233,Z2233⟩,Z3443⟩,⟨⟨(R Z571 u28 28),(R Z5232 u120 120),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1694 65),(R (R Z5840 u112 112) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2444 127),(R Z7508 u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3691⟩,⟨⟨(R u7 Z720 7),(R Z5466 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u52 Z1832 52),(R Z6841 u28 28),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2680 52),Z7836,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4338,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z795,(R Z5497 u124 124),Z795,Z795⟩,⟨Z1897,Z6893,Z1897,Z1897⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z291,(R Z4782 u124 124),Z291,Z291⟩,⟨(R Z1074 u69 69),(R (R Z5641 u96 96) u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2078 u112 112),Z7123,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u90 Z472 90),(R (R Z4988 u96 96) u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1375,Z5764,Z1375,Z1375⟩,⟨Z2256,(R Z7298 u95 95),Z2256,Z2256⟩,Z3524⟩,⟨⟨Z621,Z5273,Z621,Z621⟩,⟨Z1750,(R Z6335 u108 108),Z1750,Z1750⟩,⟨(R u121 Z2548 121),Z7681,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4478,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R Z5544 u112 112),Z864,Z864⟩,⟨Z1937,Z6920,Z1937,Z1937⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z327 71),Z4859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5676,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),Z7177,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351⟩,⟨⟨Z515,Z5016,Z515,Z515⟩,⟨(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R Z5786 u120 120) u124 124),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125)⟩,⟨Z2336,Z7429,Z2336,Z2336⟩,Z3595⟩,⟨⟨(R Z651 u69 69),(R Z5301 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1789,(R Z6727 u108 108),Z1789,Z1789⟩,⟨(R u52 Z2623 52),Z7722,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4594 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R Z5581 u120 120),Z961,Z961⟩,⟨(R u7 Z1981 7),Z6991,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z4887 u112 112) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R (R Z5705 u120 120) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7229 u95 95),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3413⟩,⟨⟨Z544,(R Z5049 u124 124),Z544,Z544⟩,⟨Z1614,(R (R Z5820 u112 112) u120 120),Z1614,Z1614⟩,⟨Z2401,Z7468,Z2401,Z2401⟩,Z3647⟩,⟨⟨(R Z699 u94 94),(R (R Z5441 u96 96) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1820,Z6793,Z1820,Z1820⟩,⟨(R u52 Z2668 52),(R Z7788 u95 95),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3864⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4695,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1023,(R Z5613 u96 96),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z7052,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),(R Z4963 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5739,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2239 u108 108),(R Z7258 u95 95),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3449⟩,⟨⟨Z577,(R (R Z5245 u96 96) u124 124),Z577,Z577⟩,⟨(R u65 Z1701 65),(R (R Z5847 u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,(R Z7548 u108 108),Z2461,Z2461⟩,Z3708⟩,⟨⟨(R u71 Z733 71),Z5473,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u52 Z1837 52),Z6856,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u52 (R u20 Z2684 20) 52),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4362 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5504 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1905,(R Z6897 u108 108),Z1905,Z1905⟩,(R u62 Z2777 62)⟩,⟨⟨(R Z295 u69 69),(R Z4826 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1079,(R (R Z5648 u96 96) u124 124),Z1079,Z1079⟩,⟨Z2083,(R Z7140 u95 95),Z2083,Z2083⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z479,(R Z4995 u112 112),Z479,Z479⟩,⟨(R (R Z1388 u89 89) u95 95),(R Z5769 u112 112),(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨Z2260,(R Z7339 u108 108),Z2260,Z2260⟩,Z3531⟩,⟨⟨Z629,Z5279,Z629,Z629⟩,⟨Z1754,Z6513,Z1754,Z1754⟩,⟨Z2560,(R Z7700 u95 95),Z2560,Z2560⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z895 90),(R Z5557 u124 124),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1950,Z6939,Z1950,Z1950⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 Z331 71),(R Z4865 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z5689 u112 112),Z1129,Z1129⟩,⟨Z2136,Z7188,Z2136,Z2136⟩,Z3372⟩,⟨⟨Z520,(R Z5029 u112 112),Z520,Z520⟩,⟨(R u62 Z1504 62),(R Z5796 u112 112),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7438,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3613⟩,⟨⟨Z655,(R Z5307 u120 120),Z655,Z655⟩,⟨Z1794,(R Z6744 u108 108),Z1794,Z1794⟩,⟨Z2655,(R Z7729 u108 108),Z2655,Z2655⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4631,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R Z5589 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z7021,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z364 71),(R Z4895 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1177 u95 95),(R Z5714 u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2196,(R Z7239 u95 95),Z2196,Z2196⟩,Z3425⟩,⟨⟨Z548,Z5210,Z548,Z548⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5825 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2412,Z7474,Z2412,Z2412⟩,Z3668⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5447 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u52 Z1824 52),Z6807,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2672 52),(R Z7799 u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4722 u120 120) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z5619 u96 96),Z1049,Z1049⟩,⟨Z2030,(R Z7073 u95 95),Z2030,Z2030⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),Z4969,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5744 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,(R Z7262 u95 95),Z2244,Z2244⟩,Z3456⟩,⟨⟨Z584,(R Z5255 u120 120),Z584,Z584⟩,⟨Z1712,(R Z5855 u124 124),Z1712,Z1712⟩,⟨(R Z2477 u64 64),(R (R Z7593 u28 28) u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3716⟩,⟨⟨(R u71 Z746 71),(R Z5478 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1851,(R Z6865 u108 108),Z1851,Z1851⟩,Z2719,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4446 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5515 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u69 69),Z6905,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u62 Z2786 62)⟩,⟨⟨(R u7 Z306 7),(R Z4834 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1098,Z5657,Z1098,Z1098⟩,⟨(R u57 Z2100 57),Z7153,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨(R u90 Z483 90),Z5004,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1393 u89 89) u95 95),Z5774,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨Z2295,(R Z7365 u95 95),Z2295,Z2295⟩,Z3550⟩,⟨⟨Z637,Z5288,Z637,Z637⟩,⟨Z1759,Z6649,Z1759,Z1759⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7707,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4535,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z908 90),(R Z5564 u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1963,Z6960,Z1963,Z1963⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z336 7),(R Z4874 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5694,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,(R Z7193 u95 95),Z2159,Z2159⟩,Z3378⟩,⟨⟨Z526,(R Z5036 u112 112),Z526,Z526⟩,⟨(R u62 Z1516 62),Z5803,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2356 62),(R (R Z7449 u28 28) u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3618⟩,⟨⟨Z664,(R Z5428 u120 120),Z664,Z664⟩,⟨Z1805,(R Z6760 u108 108),Z1805,Z1805⟩,⟨Z2659,(R (R Z7750 u28 28) u108 108),Z2659,Z2659⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4655 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5598 u96 96),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u7 Z1996 7),Z7038,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z4901 u120 120) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1193 20),(R Z5725 u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2226,Z7243,Z2226,Z2226⟩,Z3434⟩,⟨⟨Z555,(R Z5220 u124 124),Z555,Z555⟩,⟨(R u1 Z1666 1),(R Z5832 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2427 u63 63),Z7482,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3677⟩,⟨⟨(R u7 Z713 7),(R Z5461 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1828 52),(R Z6825 u108 108),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z7823 u108 108),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,Z3878⟩⟩,⟨⟨⟨Z247,Z4745,Z247,Z247⟩,⟨Z1056,(R (R Z5629 u96 96) u120 120),Z1056,Z1056⟩,⟨Z2047,(R Z7078 u108 108),Z2047,Z2047⟩,(R u121 Z3058 121)⟩,⟨⟨Z453,(R Z4979 u96 96),Z453,Z453⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5750 u120 120) u124 124),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2248,Z7271,Z2248,Z2248⟩,Z3471⟩,⟨⟨(R Z594 u108 108),Z5260,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1735,(R Z5863 u120 120),Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z7637,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨Z771,Z5484,Z771,Z771⟩,⟨(R (R Z1868 u108 108) u116 116),Z6885,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2741,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4246 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,(R (R Z5492 u112 112) u124 124),Z780,Z780⟩,⟨Z1885,Z6890,Z1885,Z1885⟩,Z2761⟩,⟨⟨Z287,Z4774,Z287,Z287⟩,⟨(R Z1070 u69 69),(R Z5638 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2057,(R Z7119 u95 95),Z2057,Z2057⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z467,(R Z4985 u96 96),Z467,Z467⟩,⟨Z1360,(R Z5758 u120 120),Z1360,Z1360⟩,⟨Z2253,Z7286,Z2253,Z2253⟩,Z3505⟩,⟨⟨Z599,(R Z5266 u124 124),Z599,Z599⟩,⟨Z1744,(R Z6217 u108 108),Z1744,Z1744⟩,⟨(R u121 Z2542 121),(R Z7669 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4459 u96 96) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z5529 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1927,Z6912,Z1927,Z1927⟩,Z2825⟩,⟨⟨(R u71 Z320 71),(R Z4842 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5669 u120 120),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z7163 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337⟩,⟨⟨Z493,Z5013,Z493,Z493⟩,⟨Z1469,(R Z5781 u124 124),Z1469,Z1469⟩,⟨Z2320,Z7412,Z2320,Z2320⟩,Z3589⟩,⟨⟨(R Z647 u69 69),Z5298,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1764,Z6718,Z1764,Z1764⟩,⟨Z2613,Z7717,Z2613,Z2613⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4581 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z926 20),(R Z5575 u124 124),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6985,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u52 Z2897 52)⟩,⟨⟨(R u7 Z341 7),(R Z4883 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z5700 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7198 u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3388⟩,⟨⟨Z540,(R Z5044 u120 120),Z540,Z540⟩,⟨Z1574,(R Z5812 u124 124),Z1574,Z1574⟩,⟨(R u62 Z2365 62),(R Z7458 u95 95),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3642⟩,⟨⟨Z679,(R Z5435 u96 96),Z679,Z679⟩,⟨Z1817,(R Z6783 u28 28),Z1817,Z1817⟩,⟨(R Z2664 u116 116),(R (R Z7783 u95 95) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4682 u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5609 u96 96),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u71 Z2013 71),Z7048,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z392 1),(R Z4935 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1200 20),(R (R Z5735 u112 112) u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2236 u108 108),(R Z7252 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3445⟩,⟨⟨(R Z572 u28 28),(R Z5233 u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1695 65),(R (R Z5841 u112 112) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2446 127),(R Z7518 u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3694⟩,⟨⟨(R u7 Z722 7),Z5469,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1834 52),(R (R Z6844 u28 28) u108 108),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z7839 u108 108),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4342 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z805 u96 96),(R Z5500 u120 120),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1899,Z6894,Z1899,Z1899⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z292,(R Z4810 u120 120),Z292,Z292⟩,⟨(R Z1075 u69 69),(R (R Z5644 u96 96) u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7124 u108 108),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u62 Z3192 62)⟩,⟨⟨Z473,(R (R Z4989 u96 96) u124 124),Z473,Z473⟩,⟨Z1376,(R Z5765 u120 120),Z1376,Z1376⟩,⟨Z2257,Z7302,Z2257,Z2257⟩,Z3527⟩,⟨⟨Z625,(R Z5274 u120 120),Z625,Z625⟩,⟨Z1751,Z6407,Z1751,Z1751⟩,⟨(R u121 Z2550 121),(R Z7684 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3758⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4482,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z871,Z5545,Z871,Z871⟩,⟨Z1945,Z6926,Z1945,Z1945⟩,(R Z2851 u63 63)⟩,⟨⟨(R u71 Z328 71),Z4860,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5678 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),(R Z7179 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨Z517,(R Z5018 u120 120),Z517,Z517⟩,⟨(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R Z5789 u112 112),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125)⟩,⟨Z2339,(R Z7430 u108 108),Z2339,Z2339⟩,Z3596⟩,⟨⟨Z652,Z5303,Z652,Z652⟩,⟨Z1790,Z6735,Z1790,Z1790⟩,⟨Z2632,(R Z7723 u108 108),Z2632,Z2632⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4603,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z5582 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),(R Z7004 u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z361 71),Z4890,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5709,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z7231,Z2189,Z2189⟩,Z3415⟩,⟨⟨Z545,(R Z5051 u120 120),Z545,Z545⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5821 u112 112) u124 124),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2402,Z7469,Z2402,Z2402⟩,Z3649⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5443,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u52 Z1821 52),Z6795,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2669 52),(R Z7790 u95 95),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3866⟩⟩,⟨⟨⟨Z189,(R Z4699 u120 120),Z189,Z189⟩,⟨Z1032,(R (R Z5614 u96 96) u120 120),Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z7063,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z422 65),(R Z4964 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5740 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2240 u108 108),(R Z7259 u95 95),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3451⟩,⟨⟨Z578,Z5248,Z578,Z578⟩,⟨(R u65 Z1703 65),(R (R Z5848 u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z7578 u28 28),Z2463,Z2463⟩,Z3710⟩,⟨⟨(R u71 Z736 71),(R Z5474 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u52 Z1838 52),(R Z6859 u108 108),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u52 (R u20 Z2685 20) 52),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4403,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5506 u120 120) u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1914,Z6898,Z1914,Z1914⟩,(R u62 Z2780 62)⟩,⟨⟨(R Z296 u69 69),(R Z4828 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1082,(R (R (R Z5650 u96 96) u120 120) u124 124),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R (R Z7141 u95 95) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R u90 Z480 90),(R Z5000 u124 124),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R Z1389 u89 89) u95 95),(R Z5770 u112 112),(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩,⟨Z2261,Z7346,Z2261,Z2261⟩,Z3534⟩,⟨⟨Z631,(R Z5282 u120 120),Z631,Z631⟩,⟨Z1755,(R (R Z6587 u95 95) u108 108),Z1755,Z1755⟩,⟨(R u52 Z2576 52),(R (R Z7701 u95 95) u108 108),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4498,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z5561,Z897,Z897⟩,⟨Z1951,Z6941,Z1951,Z1951⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 Z332 71),(R Z4866 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R Z5690 u112 112) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z7190,Z2145,Z2145⟩,Z3373⟩,⟨⟨Z522,Z5030,Z522,Z522⟩,⟨(R u62 Z1509 62),(R (R Z5799 u112 112) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7439,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3614⟩,⟨⟨Z657,(R Z5308 u124 124),Z657,Z657⟩,⟨Z1796,Z6753,Z1796,Z1796⟩,⟨Z2656,(R (R Z7734 u28 28) u95 95),Z2656,Z2656⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4642 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R Z5591 u96 96) u112 112),Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z7023 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z365 71),(R Z4896 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z5715 u124 124),Z1182,Z1182⟩,⟨Z2198,Z7240,Z2198,Z2198⟩,Z3427⟩,⟨⟨Z550,Z5212,Z550,Z550⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5826 u124 124),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2422 u63 63),(R Z7475 u108 108),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3670⟩,⟨⟨Z705,Z5450,Z705,Z705⟩,⟨Z1825,(R Z6808 u28 28),Z1825,Z1825⟩,⟨(R u52 (R u20 Z2673 20) 52),Z7802,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4739,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R (R Z5622 u96 96) u120 120),Z1051,Z1051⟩,⟨Z2041,Z7075,Z2041,Z2041⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z436 u89 89),Z4973,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u90 Z1328 90),(R Z5745 u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2245,(R Z7264 u95 95),Z2245,Z2245⟩,Z3458⟩,⟨⟨Z586,(R Z5256 u124 124),Z586,Z586⟩,⟨Z1723,(R Z5857 u120 120),Z1723,Z1723⟩,⟨(R Z2478 u64 64),Z7613,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3719⟩,⟨⟨(R u71 Z749 71),(R Z5479 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1857,Z6866,Z1857,Z1857⟩,Z2731,(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4450 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z5518 u96 96) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u69 69),Z6906,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u7 Z309 7),(R (R Z4835 u96 96) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1100,(R Z5661 u124 124),Z1100,Z1100⟩,⟨(R u57 Z2102 57),(R Z7154 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3319⟩,⟨⟨Z484,(R Z5005 u112 112),Z484,Z484⟩,⟨(R u90 Z1423 90),Z5775,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2310,(R (R Z7366 u95 95) u108 108),Z2310,Z2310⟩,Z3572⟩,⟨⟨Z638,(R Z5289 u120 120),Z638,Z638⟩,⟨Z1760,Z6651,Z1760,Z1760⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7708 u108 108),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4554,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z910 90),(R (R Z5569 u112 112) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6971,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u52 Z2884 52)⟩,⟨⟨(R u7 Z337 7),(R Z4876 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5695 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,Z7194,Z2161,Z2161⟩,Z3382⟩,⟨⟨Z529,(R Z5037 u112 112),Z529,Z529⟩,⟨(R u62 Z1520 62),(R Z5804 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2358 62),(R Z7454 u95 95),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3619⟩,⟨⟨Z675,(R Z5429 u124 124),Z675,Z675⟩,⟨Z1813,Z6772,Z1813,Z1813⟩,⟨(R Z2660 u116 116),(R Z7771 u95 95),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4662 u112 112) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z976 20),(R Z5600 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1997 7),Z7042,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z369 71),Z4923,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u20 Z1195 20),Z5728,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2228,(R Z7244 u108 108),Z2228,Z2228⟩,Z3437⟩,⟨⟨Z557,(R Z5222 u96 96),Z557,Z557⟩,⟨(R u1 Z1672 1),(R Z5833 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2438,(R Z7485 u108 108),Z2438,Z2438⟩,Z3679⟩,⟨⟨(R u7 Z714 7),(R Z5462 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,(R Z6829 u28 28),Z1829,Z1829⟩,⟨(R u52 Z2677 52),Z7826,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3879⟩⟩,⟨⟨⟨Z267,Z4746,Z267,Z267⟩,⟨Z1058,(R (R Z5630 u96 96) u124 124),Z1058,Z1058⟩,⟨Z2052,Z7096,Z2052,Z2052⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z461 u26 26),(R Z4980 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5754 u112 112),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2249,(R Z7274 u108 108),Z2249,Z2249⟩,Z3472⟩,⟨⟨(R Z595 u108 108),Z5262,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1739,(R (R Z5866 u120 120) u124 124),Z1739,Z1739⟩,⟨(R u57 Z2518 57),(R Z7639 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨Z774,(R Z5485 u120 120),Z774,Z774⟩,⟨(R (R Z1869 u108 108) u116 116),Z6886,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z2743,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4330,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z783,Z5495,Z783,Z783⟩,⟨Z1893,(R Z6891 u28 28),Z1893,Z1893⟩,Z2764⟩,⟨⟨Z288,Z4775,Z288,Z288⟩,⟨(R Z1072 u69 69),(R Z5639 u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2069,Z7121,Z2069,Z2069⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u90 Z469 90),(R Z4986 u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1363 u28 28),(R Z5759 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R Z7287 u108 108),Z2254,Z2254⟩,Z3519⟩,⟨⟨Z609,Z5268,Z609,Z609⟩,⟨Z1746,(R Z6219 u108 108),Z1746,Z1746⟩,⟨(R u121 Z2544 121),(R Z7674 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4462 u96 96) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z5530 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z6913 u108 108),Z1928,Z1928⟩,Z2826⟩,⟨⟨(R u71 Z321 71),(R Z4847 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z5670 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z7166,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3339⟩,⟨⟨Z503,(R Z5014 u112 112),Z503,Z503⟩,⟨Z1470,(R Z5783 u120 120),Z1470,Z1470⟩,⟨Z2332,(R Z7413 u28 28),Z2332,Z2332⟩,Z3591⟩,⟨⟨(R Z649 u69 69),Z5299,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1787,Z6720,Z1787,Z1787⟩,⟨(R u52 Z2619 52),Z7718,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4582 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R Z5578 u120 120),Z943,Z943⟩,⟨(R (R Z1976 u110 110) u118 118),Z6987,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4884 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5702 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7199,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3390⟩,⟨⟨Z541,(R Z5045 u124 124),Z541,Z541⟩,⟨(R Z1578 u63 63),(R (R Z5814 u120 120) u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2367 62),Z7463,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3644⟩,⟨⟨Z680,(R (R Z5436 u96 96) u112 112),Z680,Z680⟩,⟨Z1818,Z6786,Z1818,Z1818⟩,⟨Z2665,(R Z7786 u95 95),Z2665,Z2665⟩,Z3861⟩⟩,⟨⟨⟨Z163,(R Z4683 u120 120),Z163,Z163⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z5610 u96 96) u112 112),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u71 Z2016 71),(R Z7049 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u1 Z398 1),Z4954,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1206,(R (R Z5736 u112 112) u124 124),Z1206,Z1206⟩,⟨(R Z2237 u108 108),(R (R Z7253 u28 28) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3446⟩,⟨⟨Z574,(R Z5235 u96 96),Z574,Z574⟩,⟨(R u65 Z1698 65),(R (R Z5844 u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u112 112),(R (R Z7527 u28 28) u108 108),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3696⟩,⟨⟨(R u7 Z723 7),(R Z5470 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1835 52),(R Z6849 u95 95),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z7845 u108 108),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4350,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5501 u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1902,Z6895,Z1902,Z1902⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z293,(R Z4811 u124 124),Z293,Z293⟩,⟨Z1076,(R (R Z5645 u96 96) u124 124),Z1076,Z1076⟩,⟨(R (R Z2081 u112 112) u120 120),Z7127,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u90 Z476 90),Z4991,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1377,(R Z5766 u124 124),Z1377,Z1377⟩,⟨Z2258,(R Z7303 u108 108),Z2258,Z2258⟩,Z3528⟩,⟨⟨Z626,(R Z5275 u124 124),Z626,Z626⟩,⟨Z1752,(R Z6493 u28 28),Z1752,Z1752⟩,⟨(R u121 Z2551 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4486 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z877 20),(R Z5548 u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1948,Z6927,Z1948,Z1948⟩,(R u127 Z2862 127)⟩,⟨⟨(R u71 Z329 71),(R Z4861 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5684 u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z7183,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨Z518,(R Z5019 u124 124),Z518,Z518⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5790,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7434 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3610⟩,⟨⟨Z653,(R Z5304 u120 120),Z653,Z653⟩,⟨Z1791,Z6737,Z1791,Z1791⟩,⟨Z2651,Z7724,Z2651,Z2651⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4610 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z5584 u120 120) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z7005 u95 95) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z362 71),(R Z4891 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5710 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2193,(R Z7234 u108 108),Z2193,Z2193⟩,Z3422⟩,⟨⟨Z546,(R Z5052 u124 124),Z546,Z546⟩,⟨(R (R Z1629 u28 28) u64 64),Z5823,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2406,(R Z7470 u108 108),Z2406,Z2406⟩,Z3651⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5444,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1822,Z6799,Z1822,Z1822⟩,⟨(R u52 (R u20 Z2670 20) 52),(R (R Z7791 u95 95) u108 108),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z3868⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4702 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1044,(R (R Z5615 u96 96) u124 124),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R Z7064 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z424 65),(R Z4966 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5741 u124 124),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2241,(R Z7260 u95 95),Z2241,Z2241⟩,Z3452⟩,⟨⟨Z580,(R Z5251 u112 112),Z580,Z580⟩,⟨(R u65 Z1704 65),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,(R Z7584 u108 108),Z2472,Z2472⟩,Z3712⟩,⟨⟨(R u71 Z740 71),Z5475,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1845,Z6863,Z1845,Z1845⟩,(R u52 (R u20 Z2686 20) 52),(R Z4022 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4411 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z5509 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u69 69),Z6900,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u62 Z2781 62)⟩,⟨⟨(R Z298 u69 69),(R Z4829 u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1088,Z5653,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z7147,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z481,Z5002,Z481,Z481⟩,⟨(R (R Z1390 u89 89) u95 95),(R (R Z5771 u112 112) u120 120),(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩,⟨Z2262,Z7350,Z2262,Z2262⟩,Z3545⟩,⟨⟨Z632,(R Z5283 u124 124),Z632,Z632⟩,⟨Z1757,(R Z6615 u108 108),Z1757,Z1757⟩,⟨Z2585,Z7705,Z2585,Z2585⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4502 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z899 90),Z5562,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1954,(R Z6942 u108 108),Z1954,Z1954⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4869 u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5691 u112 112) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z7191,Z2151,Z2151⟩,Z3375⟩,⟨⟨Z523,(R Z5033 u120 120),Z523,Z523⟩,⟨(R u62 Z1510 62),(R (R Z5800 u112 112) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2351 62),(R Z7440 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3615⟩,⟨⟨Z658,(R (R Z5310 u120 120) u124 124),Z658,Z658⟩,⟨Z1797,(R Z6754 u28 28),Z1797,Z1797⟩,⟨Z2657,(R (R (R Z7737 u28 28) u95 95) u108 108),Z2657,Z2657⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4650 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z971 20),(R (R Z5595 u96 96) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1993 7),(R Z7027 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z366 71),(R Z4898 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,(R Z5722 u120 120),Z1184,Z1184⟩,⟨Z2207,Z7241,Z2207,Z2207⟩,Z3428⟩,⟨⟨Z551,Z5214,Z551,Z551⟩,⟨Z1659,(R Z5829 u120 120),Z1659,Z1659⟩,⟨Z2423,Z7478,Z2423,Z2423⟩,Z3674⟩,⟨⟨(R u7 Z707 7),(R Z5451 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 Z1826 52),Z6811,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2674 52),(R Z7819 u108 108),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4741,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R (R Z5623 u96 96) u124 124),Z1053,Z1053⟩,⟨Z2042,Z7076,Z2042,Z2042⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z440,(R Z4976 u120 120),Z440,Z440⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5747 u120 120),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2246,Z7265,Z2246,Z2246⟩,Z3469⟩,⟨⟨Z589,Z5258,Z589,Z589⟩,⟨Z1729,(R Z5858 u124 124),Z1729,Z1729⟩,⟨(R Z2480 u64 64),(R Z7614 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3722⟩,⟨⟨Z758,(R Z5481 u112 112),Z758,Z758⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6874 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2735,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4451 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z5519 u96 96) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u69 69),(R Z6908 u95 95),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z315 7),(R (R Z4836 u96 96) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1102,Z5663,Z1102,Z1102⟩,⟨(R u121 Z2112 121),Z7157,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326⟩,⟨⟨(R u90 Z485 90),Z5006,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5776 u120 120),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2316,Z7377,Z2316,Z2316⟩,Z3574⟩,⟨⟨Z641,(R Z5290 u124 124),Z641,Z641⟩,⟨Z1761,(R Z6675 u108 108),Z1761,Z1761⟩,⟨(R (R Z2610 u116 116) u122 122),Z7712,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4562 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z913 u84 84),(R (R Z5570 u112 112) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1972 u110 110),(R Z6978 u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u52 Z2885 52)⟩,⟨⟨(R u7 Z338 7),Z4877,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5696 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,Z7195,Z2162,Z2162⟩,Z3384⟩,⟨⟨Z531,(R (R Z5039 u112 112) u120 120),Z531,Z531⟩,⟨Z1554,(R Z5805 u124 124),Z1554,Z1554⟩,⟨(R u62 Z2360 62),(R Z7455 u95 95),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3620⟩,⟨⟨Z676,(R Z5431 u96 96),Z676,Z676⟩,⟨Z1814,(R Z6775 u108 108),Z1814,Z1814⟩,⟨(R Z2661 u116 116),(R Z7776 u95 95),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4666 u112 112) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5605 u96 96) u120 120),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u71 Z2007 71),(R Z7044 u95 95),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z370 71),(R Z4924 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1196,(R Z5729 u120 120),Z1196,Z1196⟩,⟨Z2230,Z7245,Z2230,Z2230⟩,Z3439⟩,⟨⟨Z559,Z5223,Z559,Z559⟩,⟨(R u65 Z1689 65),(R (R Z5835 u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2439 127),Z7490,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3689⟩,⟨⟨(R u7 Z716 7),Z5464,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1830 52),Z6832,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2678 52),(R Z7827 u108 108),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3881⟩⟩,⟨⟨⟨Z268,Z4747,Z268,Z268⟩,⟨Z1062,(R (R Z5632 u96 96) u112 112),Z1062,Z1062⟩,⟨Z2053,Z7107,Z2053,Z2053⟩,(R u121 Z3060 121)⟩,⟨⟨Z462,(R Z4981 u96 96),Z462,Z462⟩,⟨Z1341,Z5755,Z1341,Z1341⟩,⟨Z2250,Z7275,Z2250,Z2250⟩,Z3475⟩,⟨⟨(R Z596 u108 108),Z5263,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1740,(R (R Z5869 u120 120) u124 124),Z1740,Z1740⟩,⟨(R u121 Z2535 121),(R Z7655 u95 95),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩,⟨⟨Z777,(R Z5486 u124 124),Z777,Z777⟩,⟨(R (R Z1870 u108 108) u116 116),Z6887,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z2744,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4334,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z785,(R Z5496 u120 120),Z785,Z785⟩,⟨Z1894,(R Z6892 u95 95),Z1894,Z1894⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z289,(R Z4781 u120 120),Z289,Z289⟩,⟨(R Z1073 u69 69),(R (R Z5640 u96 96) u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7122,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u62 Z3182 62)⟩,⟨⟨Z470,(R Z4987 u96 96),Z470,Z470⟩,⟨(R Z1364 u28 28),(R Z5761 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2255,(R Z7289 u108 108),Z2255,Z2255⟩,Z3522⟩,⟨⟨Z620,Z5269,Z620,Z620⟩,⟨Z1749,Z6271,Z1749,Z1749⟩,⟨(R u121 Z2547 121),(R Z7678 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z859 u89 89),(R Z5540 u124 124),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1931,Z6916,Z1931,Z1931⟩,Z2848⟩,⟨⟨(R u71 Z322 71),(R Z4857 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),(R Z5673 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),Z7173,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3341⟩,⟨⟨Z514,Z5015,Z514,Z514⟩,⟨Z1472,(R Z5784 u124 124),Z1472,Z1472⟩,⟨Z2334,Z7423,Z2334,Z2334⟩,Z3594⟩,⟨⟨(R Z650 u69 69),(R Z5300 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1788,Z6724,Z1788,Z1788⟩,⟨(R u52 Z2620 52),(R Z7719 u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4583 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R Z5579 u124 124),Z958,Z958⟩,⟨Z1977,(R Z6988 u108 108),Z1977,Z1977⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z4886 u112 112) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5703 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7201,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3412⟩,⟨⟨Z543,(R Z5048 u120 120),Z543,Z543⟩,⟨(R Z1579 u63 63),(R Z5819 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2368 62),(R Z7464 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3645⟩,⟨⟨Z683,(R (R Z5440 u96 96) u120 120),Z683,Z683⟩,⟨Z1819,(R Z6789 u108 108),Z1819,Z1819⟩,⟨(R u52 Z2667 52),(R (R Z7787 u95 95) u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3863⟩⟩,⟨⟨⟨Z185,(R Z4686 u124 124),Z185,Z185⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z5611 u96 96),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u71 Z2018 71),Z7050,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z415 65),Z4955,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5738,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2238 u108 108),(R Z7257 u95 95),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3447⟩,⟨⟨Z575,(R (R Z5244 u96 96) u120 120),Z575,Z575⟩,⟨(R u65 Z1700 65),(R (R Z5845 u112 112) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z7547,Z2459,Z2459⟩,Z3707⟩,⟨⟨(R u7 Z725 7),(R Z5471 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,(R (R Z6852 u95 95) u108 108),Z1836,Z1836⟩,⟨(R u52 Z2683 52),Z7847,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5503 u120 120),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1903,Z6896,Z1903,Z1903⟩,(R u62 Z2774 62)⟩,⟨⟨(R Z294 u69 69),(R Z4824 u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1077,(R (R Z5647 u96 96) u120 120),Z1077,Z1077⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7132 u28 28),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u90 Z478 90),Z4992,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1387,(R Z5768 u112 112),Z1387,Z1387⟩,⟨Z2259,Z7332,Z2259,Z2259⟩,Z3530⟩,⟨⟨Z628,Z5277,Z628,Z628⟩,⟨Z1753,(R Z6495 u28 28),Z1753,Z1753⟩,⟨Z2556,(R Z7698 u95 95),Z2556,Z2556⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4487 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R Z5549 u124 124),Z883,Z883⟩,⟨Z1949,(R Z6928 u108 108),Z1949,Z1949⟩,Z2863⟩,⟨⟨(R u71 Z330 71),Z4862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5685 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2131,(R Z7184 u108 108),Z2131,Z2131⟩,Z3359⟩,⟨⟨Z519,(R Z5027 u124 124),Z519,Z519⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),(R Z5794 u124 124),(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7437,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3611⟩,⟨⟨Z654,(R Z5305 u124 124),Z654,Z654⟩,⟨Z1793,Z6741,Z1793,Z1793⟩,⟨Z2652,Z7726,Z2652,Z2652⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4614 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R Z5588 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z7016,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z363 71),(R Z4892 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5713,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z7237,Z2194,Z2194⟩,Z3424⟩,⟨⟨Z547,(R (R Z5054 u120 120) u124 124),Z547,Z547⟩,⟨(R Z1630 u64 64),Z5824,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2408,Z7473,Z2408,Z2408⟩,Z3663⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5446,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1823,(R Z6802 u108 108),Z1823,Z1823⟩,⟨(R u52 Z2671 52),(R (R Z7793 u95 95) u108 108),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3873⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4703 u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1046,(R Z5617 u96 96),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z7071,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z428 65),Z4968,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5743,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2243,(R (R Z7261 u95 95) u108 108),Z2243,Z2243⟩,Z3454⟩,⟨⟨Z583,Z5254,Z583,Z583⟩,⟨Z1706,(R Z5854 u120 120),Z1706,Z1706⟩,⟨(R Z2475 u64 64),(R Z7590 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3713⟩,⟨⟨(R u71 Z742 71),Z5476,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1848,Z6864,Z1848,Z1848⟩,(R u52 Z2687 52),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4430 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z5511 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u69 69),Z6902,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u62 Z2783 62)⟩,⟨⟨(R u7 Z304 7),(R Z4832 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1092,(R Z5656 u112 112),Z1092,Z1092⟩,⟨(R u57 Z2095 57),Z7152,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u90 Z482 90),Z5003,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R Z1391 u89 89),(R (R Z5772 u112 112) u124 124),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2267,(R Z7356 u28 28),Z2267,Z2267⟩,Z3548⟩,⟨⟨Z635,Z5286,Z635,Z635⟩,⟨Z1758,(R Z6639 u108 108),Z1758,Z1758⟩,⟨Z2596,Z7706,Z2596,Z2596⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4506 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z907 90),(R Z5563 u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1957,(R Z6955 u108 108),Z1957,Z1957⟩,(R u127 Z2869 127)⟩,⟨⟨Z334,(R Z4873 u120 120),Z334,Z334⟩,⟨(R u7 Z1137 7),Z5693,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2157,(R Z7192 u28 28),Z2157,Z2157⟩,Z3376⟩,⟨⟨Z525,(R Z5034 u124 124),Z525,Z525⟩,⟨(R u62 Z1515 62),Z5802,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2354 62),Z7443,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3616⟩,⟨⟨Z663,Z5423,Z663,Z663⟩,⟨Z1799,Z6757,Z1799,Z1799⟩,⟨Z2658,(R (R Z7744 u28 28) u108 108),Z2658,Z2658⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4654 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z973 20),(R (R Z5596 u96 96) u124 124),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1995 7),Z7030,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z367 71),(R Z4899 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u20 Z1187 20),(R Z5723 u124 124),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2212,Z7242,Z2212,Z2212⟩,Z3430⟩,⟨⟨Z553,(R Z5219 u120 120),Z553,Z553⟩,⟨(R u1 Z1663 1),(R Z5830 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2426 u63 63),(R Z7479 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3675⟩,⟨⟨(R u7 Z710 7),(R Z5452 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1827,(R Z6814 u108 108),Z1827,Z1827⟩,⟨(R u52 (R u20 Z2675 20) 52),Z7822,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4742,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R Z5626 u96 96),Z1054,Z1054⟩,⟨Z2044,Z7077,Z2044,Z2044⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z441,(R Z4977 u124 124),Z441,Z441⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5748 u124 124),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2247,(R Z7268 u108 108),Z2247,Z2247⟩,Z3470⟩,⟨⟨Z593,Z5259,Z593,Z593⟩,⟨Z1734,(R (R Z5860 u120 120) u124 124),Z1734,Z1734⟩,⟨Z2507,Z7636,Z2507,Z2507⟩,Z3732⟩,⟨⟨Z770,Z5482,Z770,Z770⟩,⟨(R Z1867 u116 116),Z6884,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2740,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4457 u96 96) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5522,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z6909,Z1924,Z1924⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z317 7),Z4839,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5665 u112 112),Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z7158,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3328⟩,⟨⟨(R u90 Z486 90),(R Z5009 u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1447,(R Z5777 u124 124),Z1447,Z1447⟩,⟨Z2318,(R Z7388 u108 108),Z2318,Z2318⟩,Z3575⟩,⟨⟨Z644,(R (R Z5295 u112 112) u120 120),Z644,Z644⟩,⟨Z1762,(R Z6699 u108 108),Z1762,Z1762⟩,⟨(R (R Z2611 u118 118) u122 122),Z7713,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4571,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z922 20),Z5572,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1973 u118 118),(R Z6982 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2888⟩,⟨⟨(R u7 Z339 7),(R Z4880 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5698,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z7196,Z2171,Z2171⟩,Z3385⟩,⟨⟨Z535,(R (R Z5040 u112 112) u124 124),Z535,Z535⟩,⟨Z1558,(R Z5808 u120 120),Z1558,Z1558⟩,⟨(R u62 Z2362 62),(R Z7456 u95 95),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3633⟩,⟨⟨Z677,(R Z5433 u96 96),Z677,Z677⟩,⟨Z1815,Z6780,Z1815,Z1815⟩,⟨(R Z2662 u116 116),(R Z7777 u95 95),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4675,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R Z5606 u96 96) u124 124),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u71 Z2010 71),Z7045,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z387,Z4925,Z387,Z387⟩,⟨Z1197,(R Z5730 u124 124),Z1197,Z1197⟩,⟨Z2232,Z7247,Z2232,Z2232⟩,Z3441⟩,⟨⟨Z564,Z5227,Z564,Z564⟩,⟨(R u65 Z1692 65),(R Z5838 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,(R Z7497 u108 108),Z2440,Z2440⟩,Z3690⟩,⟨⟨(R u7 Z719 7),Z5465,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R Z6835 u108 108),Z1831,Z1831⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z7829 u108 108),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,Z3955⟩⟩,⟨⟨⟨Z269,(R Z4748 u120 120),Z269,Z269⟩,⟨Z1064,(R (R (R Z5635 u96 96) u112 112) u120 120),Z1064,Z1064⟩,⟨Z2055,Z7113,Z2055,Z2055⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R Z464 u26 26),(R Z4983 u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1353,Z5756,Z1353,Z1353⟩,⟨Z2251,(R Z7279 u108 108),Z2251,Z2251⟩,Z3501⟩,⟨⟨(R Z597 u108 108),Z5264,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1741,Z6041,Z1741,Z1741⟩,⟨(R u121 Z2538 121),(R (R Z7656 u95 95) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3738⟩,⟨⟨Z778,(R Z5489 u112 112),Z778,Z778⟩,⟨Z1871,Z6888,Z1871,Z1871⟩,Z2757,Z4235⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26131 ok26131)
