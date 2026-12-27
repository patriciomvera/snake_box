import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s37421 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 8191246169420499304480) (lf 57349)) (node (lf 2214846487) (lf 1116992772206690358) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405433594008) (lf 8486484153190006341676) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14430134467) (lf 1117009263874408532) (lf 14430134467) (lf 14430134467))) (node (node (lf 9740205138888510980100) (lf 3350935) (lf 909828291610361904) (lf 9740205138888510980100)) (node (lf 12148056227) (lf 963886874261880843) (lf 12148056227) (lf 12148056227)) (node (lf 141300197744817) (lf 9150593965840568942644) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825498701915) (lf 882806691161735176) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 14026940557) (lf 3482023) (lf 122059079008326) (lf 14026940557)) (node (lf 26941055131685) (lf 7822194189957278826520) (lf 26941055131685) (lf 26941055131685)) (node (lf 118211393167559) (lf 7527136375461634375738) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 7674701295563557027852) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7895918115861830975622) (lf 900814492534374444) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 810742498443296812) (lf 12148170915) (lf 12148170915)) (node (lf 121510062301381) (lf 1116998268758130752) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 999900282413105174) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335429) (lf 3293463) (lf 936849888569327652) (lf 1335429)) (node (lf 12819095703) (lf 1116994971229945914) (lf 12819095703) (lf 12819095703)) (node (lf 12953559227) (lf 7822239241346715402292) (lf 12953559227) (lf 12953559227)) (node (lf 990909030104334484) (lf 1008926170815397978) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 1269899) (lf 3408201) (lf 936853188446388286) (lf 1269899)) (node (lf 10847144907794593103878) (lf 981902372551442443) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033730115) (lf 837769594705231926) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 8191291192222633558024) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (node (lf 846771849111306380) (lf 7084387477402337886232) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729259986953) (lf 9150503897146556252218) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 8560289126291302236172) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 88520954912905) (lf 1116987274916986924) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571364) (lf 7379535393577343860780) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7449731143) (lf 963880278936961096) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 8191291199919214952470) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 1044936279760633894) (lf 2483101701)) (node (lf 12953329817) (lf 105560632983559) (lf 12953329817) (lf 12953329817)) (node (lf 69823350956087) (lf 7822284277342989189172) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108003719927611542) (lf 1117019159881777254) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 385035) (lf 3490133) (lf 1044946176573243466) (lf 385035)) (node (lf 12416508041) (lf 119854284357643) (lf 12416508041) (lf 12416508041)) (node (lf 112713432342723) (lf 7896125297933001785398) (lf 112713432342723) (lf 112713432342723)) (node (lf 193520556703776) (lf 8781343810401557757964) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 117108257235091) (lf 774702707851493400) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 9150485864056349065240) (lf 11745452199) (lf 11745452199)) (node (lf 128106595131529) (lf 7527172407557188288576) (lf 128106595131529) (lf 128106595131529)) (node (lf 1654954) (lf 96766955749396) (lf 1654954) (lf 1654954))) (node (node (lf 12550660251) (lf 981883680853491723) (lf 12550660251) (lf 12550660251)) (node (lf 135802505339063) (lf 864785693971841068) (lf 135802505339063) (lf 135802505339063)) (node (lf 62128917192783) (lf 954875279644983372) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905708339384) (lf 855785094605422618) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 13221666949) (lf 3473717) (lf 8560289140584953397286) (lf 13221666949)) (node (lf 11208532131) (lf 109960223391816) (lf 11208532131) (lf 11208532131)) (node (lf 864796144299327646) (lf 918833287546896436) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 999920078253801626) (lf 6493974564656153624584) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1695903) (lf 3342687) (lf 114361960628286) (lf 1695903)) (node (lf 1044936279761125512) (lf 1117019159478976523) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7822338331541218279556) (lf 963870384271835190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1900740) (lf 93467883945996) (lf 1900740) (lf 1900740))) (node (node (lf 47830433718291) (lf 1008889888475185176) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783085) (lf 981868290106933272) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698520779) (lf 9150539929242110165056) (lf 14698520779) (lf 14698520779)) (node (lf 7584211049) (lf 828750302432985110) (lf 7584211049) (lf 7584211049))) (node (node (lf 14832328845) (lf 918834388602028086) (lf 14832328845) (lf 14832328845)) (node (lf 12953526455) (lf 918828889500385324) (lf 12953526455) (lf 12953526455)) (node (lf 941365585509941392) (lf 112158642667596) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3187075) (lf 8191102054232423186464) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548869) (lf 3293453) (lf 122056528871456) (lf 548869)) (node (lf 4228112411) (lf 864793387331960843) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629402) (lf 1008900882047959084) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8043744303020015894674) (lf 9150566962934502342742) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 10268778629) (lf 3506497) (lf 1044936280431722544) (lf 10268778629)) (node (lf 12148056197) (lf 1008922873824018516) (lf 12148056197) (lf 12148056197)) (node (lf 106115557105825) (lf 1035926878798266420) (lf 106115557105825) (lf 106115557105825)) (node (lf 52232909938767) (lf 999900281473581064) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11879587985) (lf 3539315) (lf 8781650087062056714310) (lf 11879587985)) (node (lf 3020251173) (lf 9150359763266782461976) (lf 3020251173) (lf 3020251173)) (node (lf 127008023044291) (lf 8486367067296275890234) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941351) (lf 7453376395475658784780) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1253401) (lf 918828891312324652) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 7084369473998944649260) (lf 12282388627) (lf 12282388627)) (node (lf 990906280989769868) (lf 7896125307828606435400) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147495) (lf 7674701301061115166742) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335431) (lf 3490073) (lf 104464611000356) (lf 1335431)) (node (lf 35736342749209) (lf 918839886160166976) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559221) (lf 8486322028001467220020) (lf 12953559221) (lf 12953559221)) (node (lf 52232641470487) (lf 9150621008329054142554) (lf 52232641470487) (lf 52232641470487))) (node (node (lf 9887797105876965343236) (lf 3195211) (lf 891820490707484740) (lf 9887797105876965343236)) (node (lf 12282290339) (lf 1035945568885194763) (lf 12282290339) (lf 12282290339)) (node (lf 13356277955) (lf 7896071254737473241142) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 828744804203675660) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 7896071238244798824472) (lf 3288719399) (lf 3288719399)) (node (lf 57729796874249) (lf 954865384040333370) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 828744804740546580) (lf 15638257865) (lf 15638257865))) (node (node (lf 6789122479188201341064) (lf 837768495797583924) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 8264979109117012951084) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027448519) (lf 981894677446475848) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 130851950936086) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 8191210143922015158310) (lf 2483200005)) (node (lf 15101075617) (lf 1116998269764829248) (lf 15101075617) (lf 15101075617)) (node (lf 69823216672799) (lf 864790092957876276) (lf 69823216672799) (lf 69823216672799)) (node (lf 52232909840411) (lf 6493920521460625080328) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1187979) (lf 3424599) (lf 14899675230) (lf 1187979)) (node (lf 11879620745) (lf 119855223881739) (lf 11879620745) (lf 11879620745)) (node (lf 13758931139) (lf 9150503894947532996662) (lf 13758931139) (lf 13758931139)) (node (lf 141302345490593) (lf 90169349013516) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10268876933) (lf 837753102634795032) (lf 10268876933) (lf 10268876933)) (node (lf 16040452263) (lf 918817894384107544) (lf 16040452263) (lf 16040452263)) (node (lf 8560226109437932765320) (lf 9150485886046581620800) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 630829) (lf 104463537258516) (lf 630829) (lf 630829))) (node (node (lf 14698373275) (lf 1035926877187244043) (lf 14698373275) (lf 14698373275)) (node (lf 100617327796375) (lf 7822320301741961707564) (lf 100617327796375) (lf 100617327796375)) (node (lf 53331750395921) (lf 9150548943038434689100) (lf 53331750395921) (lf 53331750395921)) (node (lf 1810621) (lf 7453340374375221149722) (lf 1810621) (lf 1810621)))) (node (node (node (lf 73735) (lf 3408183) (lf 909828291207708714) (lf 73735)) (node (lf 12013854883) (lf 109960223506504) (lf 12013854883) (lf 12013854883)) (node (lf 1581121) (lf 954862084565925940) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 8191075019440519381000) (lf 14832853205) (lf 14832853205))) (node (node (lf 2214731789) (lf 3490145) (lf 127556100358206) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 136348502524016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47834058006599) (lf 9150566945342316298294) (lf 47834058006599) (lf 47834058006599)) (node (lf 15570862244) (lf 7010555458514021908492) (lf 15570862244) (lf 15570862244))) (node (node (lf 84022336846697872777953286) (lf 83571944325144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751766673) (lf 1116976278525575192) (lf 106114751766673) (lf 106114751766673)) (node (lf 8043708269824413548682) (lf 9150548936441364922432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856913457) (lf 828752501456273430) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684894349) (lf 954863185889493046) (lf 12684894349) (lf 12684894349)) (node (lf 16711622839) (lf 8043735273822407524396) (lf 16711622839) (lf 16711622839)) (node (lf 1728595) (lf 963886876006727764) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 96767761055776) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3260687) (lf 91270471270436) (lf 548875)) (node (lf 6375858207) (lf 954865384644313146) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276715) (lf 9150620983040286703660) (lf 105015911276715) (lf 105015911276715)) (node (lf 1531270608053633044) (lf 1008923972731666518) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 13490135177) (lf 3195205) (lf 107763951239216) (lf 13490135177)) (node (lf 12148121765) (lf 116555749425159) (lf 12148121765) (lf 12148121765)) (node (lf 141300197630113) (lf 7527109351664846848054) (lf 141300197630113) (lf 141300197630113)) (node (lf 69825364418591) (lf 104462731952136) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1543675923) (lf 3424633) (lf 122059750096976) (lf 1543675923)) (node (lf 3020201997) (lf 810731503327019032) (lf 3020201997) (lf 3020201997)) (node (lf 8486466157489772093574) (lf 900822187572265018) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365787996326) (lf 8781541968785162420236) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 18143619751945) (lf 963864884028997643) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 7896026213243641315372) (lf 1482805) (lf 1482805)) (node (lf 5436465227) (lf 918844283602698312) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 107762206408726) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597579) (lf 3277083) (lf 114360215797796) (lf 1597579)) (node (lf 53330676293649) (lf 963875882433953856) (lf 53330676293649) (lf 53330676293649)) (node (lf 1548469) (lf 7379535397975390371892) (lf 1548469) (lf 1548469)) (node (lf 12618104422856248672326) (lf 1117012562812010586) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 112711552868493) (lf 3391821) (lf 1044942878038360132) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 117656804900950) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 864791191529979958) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926440472734) (lf 6272586616372495335436) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 29138736029715) (lf 102263641554955) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 9150449835259330035736) (lf 4228243499) (lf 4228243499)) (node (lf 114912455614661) (lf 1008908578629353530) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 828750302298767380) (lf 15638257865) (lf 15638257865))) (node (node (lf 828750302635278472) (lf 864790093830291508) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 30239992635415) (lf 837764097147093036) (lf 30239992635415) (lf 30239992635415)) (node (lf 14966972619) (lf 1008916276150272072) (lf 14966972619) (lf 14966972619)) (node (lf 25233924200) (lf 828752501724708890) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 9463472261) (lf 3260715) (lf 7674737338654227218470) (lf 9463472261)) (node (lf 1335331) (lf 918844280247222283) (lf 1335331) (lf 1335331)) (node (lf 106115691405487) (lf 8486403092794760036404) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558295504352788506) (lf 6124994647185017716744) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1695889) (lf 3391835) (lf 1071984267011932264) (lf 1695889)) (node (lf 15637717129) (lf 123152819290123) (lf 15637717129) (lf 15637717129)) (node (lf 112713432342661) (lf 8486457137089800208438) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714698912) (lf 7305658327697637818380) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 117108257235077) (lf 900803497418096664) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446959) (lf 954846691403137048) (lf 62126769446959) (lf 62126769446959)) (node (lf 1663051) (lf 8043699256020504772672) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 114359142055956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043618172539877081226) (lf 1116991672695062580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925142) (lf 900814490990870572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 101553901350691461298487312) (lf 9150566957436944203852) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1720444884563640382) (lf 114359544709146) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1122439) (lf 3391803) (lf 7453340383171314171946) (lf 1122439)) (node (lf 29140078338053) (lf 1035940073541779532) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047604256) (lf 963869283820683316) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305037) (lf 90169080578056) (lf 15101305037) (lf 15101305037))) (node (node (lf 3288473609) (lf 3457383) (lf 111063828348996) (lf 3288473609)) (node (lf 102815948431523) (lf 8456634379) (lf 102815948431523) (lf 102815948431523)) (node (lf 56630687948871) (lf 1008906380545622070) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616103) (lf 882806691430170636) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 100615582834835) (lf 83571944439832) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421747) (lf 7084360466799689891884) (lf 3691421747) (lf 3691421747)) (node (lf 5167996997) (lf 981890279399964736) (lf 5167996997) (lf 5167996997)) (node (lf 62129454063665) (lf 91269531746326) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 846764701211852940) (lf 981884780365135883) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 136902151184565) (lf 9150539918246993887276) (lf 136902151184565) (lf 136902151184565)) (node (lf 5704933395) (lf 981901274516242516) (lf 5704933395) (lf 5704933395)) (node (lf 3514795) (lf 936849888300892192) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 96768029491236) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 1008908580172857402) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844221082) (lf 1116987274044571692) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510330671253) (lf 1117010363386036310) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 221195) (lf 3227975) (lf 127555160834096) (lf 221195)) (node (lf 30239724199971) (lf 116557293273172) (lf 30239724199971) (lf 30239724199971)) (node (lf 9445602264933595480224) (lf 8264979114614571089974) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 105785658223678075989245982) (lf 108860778528776) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 5570224147) (lf 3539321) (lf 127558247841886) (lf 5570224147)) (node (lf 95119232770189) (lf 7822239225953552613400) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 8043699252721969889338) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8191291194421656813580) (lf 1908841) (lf 1908841))) (node (node (lf 88520954929301) (lf 94565516541959) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347742228) (lf 819749697698054188) (lf 169328347742228) (lf 169328347742228)) (node (lf 5302214727) (lf 954873080621727816) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 8560181045397803286550) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 3244321) (lf 891813892429758502) (lf 7158066364012550996100)) (node (lf 10805829785) (lf 1008911878707740736) (lf 10805829785) (lf 10805829785)) (node (lf 35738356244527) (lf 837768494254080052) (lf 35738356244527) (lf 35738356244527)) (node (lf 135804653068439) (lf 123153758945376) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 7527046280383705464964) (lf 3342673) (lf 1044943977549987910) (lf 7527046280383705464964)) (node (lf 15637733541) (lf 1035947770123173978) (lf 15637733541) (lf 15637733541)) (node (lf 46734412161093) (lf 7896107283534492270646) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818512) (lf 7453178237092054122508) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 46732801122309) (lf 126452897726475) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702699) (lf 7896107267041817853976) (lf 11879702699) (lf 11879702699)) (node (lf 114912455614601) (lf 1035930177333149754) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016073) (lf 90169885884436) (lf 16712016073) (lf 16712016073))) (node (node (lf 10404224882845061103626) (lf 954862086109429812) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11437512784544503578646) (lf 7896071249239915102252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040845519) (lf 109959619412040) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 7453250302382673575962) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 8560226090190170095654) (lf 10000375941)) (node (lf 6644080675) (lf 1008916276754251848) (lf 6644080675) (lf 6644080675)) (node (lf 105015911309487) (lf 7822338320538517733428) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 7305586267904576503816) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1302663) (lf 3539291) (lf 8191246185913173721150) (lf 1302663)) (node (lf 15637880969) (lf 123153758814219) (lf 15637880969) (lf 15637880969)) (node (lf 14295867589) (lf 8265105215404137693238) (lf 14295867589) (lf 14295867589)) (node (lf 1153045214430625952) (lf 8781397853597086302220) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 14295670933) (lf 963853892201398296) (lf 14295670933) (lf 14295670933)) (node (lf 11215908654132681342992) (lf 963853891597418520) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410416455883) (lf 918839885556187200) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584177088541343790) (lf 6272586621870053474326) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14832378011) (lf 837769590141796363) (lf 14832378011) (lf 14832378011)) (node (lf 106115288719541) (lf 7896125292435443646508) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709085556881) (lf 1008918475173527628) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018049) (lf 828752502127362080) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122313) (lf 3244351) (lf 111062083518506) (lf 1122313)) (node (lf 12148056227) (lf 1117004866834595916) (lf 12148056227) (lf 12148056227)) (node (lf 106115691421857) (lf 981883682330198068) (lf 106115691421857) (lf 106115691421857)) (node (lf 1810637) (lf 93467615510536) (lf 1810637) (lf 1810637))) (node (node (lf 5436219409) (lf 3244399) (lf 111063962566726) (lf 5436219409)) (node (lf 12550791339) (lf 6862963498122637312024) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821735768159698950) (lf 1116992771199991862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 56631493189671) (lf 12349177868) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 100615985488019) (lf 819749693805658123) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 7896017206044386557996) (lf 3959873587) (lf 3959873587)) (node (lf 12248998395249496195084) (lf 1008911878103760960) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 679987) (lf 855785094336987158) (lf 679987) (lf 679987))) (node (node (lf 990895282450497676) (lf 1035927978913873974) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12953526425) (lf 963864885774172204) (lf 12953526425) (lf 12953526425)) (node (lf 14698586323) (lf 1008922873220038740) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 7674701306558673305632) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 8560181050895361425440) (lf 90117)) (node (lf 4228128799) (lf 100064618856502) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 981879284283686956) (lf 1531963) (lf 1531963)) (node (lf 14430134419) (lf 116556689178708) (lf 14430134419) (lf 14430134419))) (node (node (lf 9740205143286557491204) (lf 3375425) (lf 936849889374634032) (lf 9740205143286557491204)) (node (lf 12148121765) (lf 981901276059746388) (lf 12148121765) (lf 12148121765)) (node (lf 141300197744801) (lf 1008905281033994292) (lf 141300197744801) (lf 141300197744801)) (node (lf 69825498701911) (lf 891813890416492552) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 10805715081) (lf 3359091) (lf 127556637229126) (lf 10805715081)) (node (lf 26941055131661) (lf 7895981166252251250712) (lf 26941055131661) (lf 26941055131661)) (node (lf 127007486189767) (lf 7822284280641524072506) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726957799) (lf 104463000387596) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7896026202252887867526) (lf 900814488306286603) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170899) (lf 9150395803058917769260) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 105561572900928) (lf 114912724033677) (lf 114912724033677)) (node (lf 16510501042) (lf 1044936278686892054) (lf 16510501042) (lf 16510501042)))) (node (node (node (lf 1597573) (lf 3326231) (lf 12349374500) (lf 1597573)) (node (lf 14966579351) (lf 102263642112058) (lf 14966579351) (lf 14966579351)) (node (lf 12685107381) (lf 7896026217641687826484) (lf 12685107381) (lf 12685107381)) (node (lf 120960574849172) (lf 9150593986731289870426) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 1400971) (lf 3424585) (lf 12752191550) (lf 1400971)) (node (lf 10847144912193109417990) (lf 1008923973335646294) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5033746499) (lf 7379562420672666271798) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 122054918258696) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580074636) (lf 7527109335172172431384) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 57729796874309) (lf 8265096210403906191418) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551800392) (lf 8781650055176219508748) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 101715631349909) (lf 94566456066059) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163571348) (lf 7527109346167288709164) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 7449862223) (lf 9150548940839411433544) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 8560226081394077073430) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 1071957877524906022) (lf 4630585349)) (node (lf 15100813465) (lf 105562176880704) (lf 15100813465) (lf 15100813465)) (node (lf 69823350956079) (lf 8265006135112823734324) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108007568553853078) (lf 136347898544240) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 647179) (lf 3539285) (lf 13960151120) (lf 647179)) (node (lf 15637880999) (lf 1117012563415990362) (lf 15637880999) (lf 15637880999)) (node (lf 117111478853827) (lf 8043699250522946633782) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212113) (lf 87970325725196) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 12147925139) (lf 774702701744422923) (lf 12147925139) (lf 12147925139)) (node (lf 12819226795) (lf 900803496814116888) (lf 12819226795) (lf 12819226795)) (node (lf 128107132035209) (lf 7822320312737077985344) (lf 128107132035209) (lf 128107132035209)) (node (lf 15973564586) (lf 12349243412) (lf 15973564586) (lf 15973564586))) (node (node (lf 14698143899) (lf 1008905279020367879) (lf 14698143899) (lf 14698143899)) (node (lf 135802102669463) (lf 9150449846254446313516) (lf 135802102669463) (lf 135802102669463)) (node (lf 53331750395977) (lf 8043744298613848326220) (lf 53331750395977) (lf 53331750395977)) (node (lf 140754200363192) (lf 909828290133966874) (lf 140754200363192) (lf 140754200363192)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 8781650069469870669862) (lf 13221798021)) (node (lf 11476967587) (lf 109958679560203) (lf 11476967587) (lf 11476967587)) (node (lf 864796144299262110) (lf 9150503893848021368884) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 990912328639266970) (lf 828750301493461000) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1695919) (lf 3375457) (lf 8560226103384309628990) (lf 1695919)) (node (lf 1044936280432230536) (lf 126452897923174) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630279) (lf 8265123229802647207990) (lf 1630279) (lf 1630279)) (node (lf 1900708) (lf 8191120057635816423436) (lf 1900708) (lf 1900708))) (node (node (lf 30238650343447) (lf 1008889885857349643) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460911) (lf 1008889886931681304) (lf 12953460911) (lf 12953460911)) (node (lf 13893198019) (lf 954868682575216704) (lf 13893198019) (lf 13893198019)) (node (lf 7584211025) (lf 7010483406417541988374) (lf 7584211025) (lf 7584211025))) (node (node (lf 10805747853) (lf 918834384642424843) (lf 10805747853) (lf 10805747853)) (node (lf 106115288719513) (lf 9150503889449974857772) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008921229322190992) (lf 1117004866230616140) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195139) (lf 828755800662294560) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3162383) (lf 127554087092256) (lf 286727)) (node (lf 6375596059) (lf 900822189115768890) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814563866) (lf 9150593961442522431532) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1744981) (lf 981902374967394390) (lf 1744981) (lf 1744981))) (node (node (lf 13490004101) (lf 3522881) (lf 7305766433879904206896) (lf 13490004101)) (node (lf 1482917) (lf 1008922871206674443) (lf 1482917) (lf 1482917)) (node (lf 106115288670369) (lf 1116991671688364084) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825364451415) (lf 1044936277747367944) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 14027071633) (lf 3252619) (lf 114362765934666) (lf 14027071633)) (node (lf 26941055082509) (lf 774702707247513624) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 864793390553235514) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 108861046964236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 18143619768341) (lf 954857688062918700) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 7379517379178834346028) (lf 12550824099) (lf 12550824099)) (node (lf 990904631520952460) (lf 8486421118188385828936) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147479) (lf 104463671476246) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597575) (lf 3162395) (lf 107763145932836) (lf 1597575)) (node (lf 53330676293663) (lf 918839882200645643) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559213) (lf 819754095744565300) (lf 12953559213) (lf 12953559213)) (node (lf 47834326425623) (lf 1035947769519194202) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 81000834017446539126980612) (lf 3244363) (lf 909834889216999492) (lf 81000834017446539126980612)) (node (lf 12282355879) (lf 117656804786262) (lf 12282355879) (lf 12282355879)) (node (lf 13624713411) (lf 8043645207327418089526) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 7010438364923710062604) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 8043645190834743672856) (lf 4228259887) (lf 4228259887)) (node (lf 12101532530700077023300) (lf 963872582355566650) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1908967) (lf 82473304375316) (lf 1908967) (lf 1908967))) (node (node (lf 720660063086346376) (lf 837768490630152203) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499191) (lf 8486340038001930223660) (lf 1499191) (lf 1499191)) (node (lf 14966989007) (lf 981894678385999944) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 8560289131788860375062) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 8560145025396877279270) (lf 4630683653)) (node (lf 106113677861009) (lf 105562176995392) (lf 106113677861009) (lf 106113677861009)) (node (lf 96111964126363120197550110) (lf 7527172400960118521908) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558297154224275530) (lf 828743704423596040) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1187975) (lf 3490135) (lf 15570763880) (lf 1187975)) (node (lf 15637815461) (lf 1035951068658057312) (lf 15637815461) (lf 15637815461)) (node (lf 14295802051) (lf 918834387998048310) (lf 14295802051) (lf 14295802051)) (node (lf 123709890896033) (lf 6272640659568023879692) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 12147957909) (lf 837753097467133963) (lf 12147957909) (lf 12147957909)) (node (lf 16040583343) (lf 9150503878454858579992) (lf 16040583343) (lf 16040583343)) (node (lf 1044945627757707400) (lf 900825487046672448) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 107762072190996) (lf 1957999) (lf 1957999))) (node (node (lf 120407194820755) (lf 98965107114036) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322647) (lf 7896107278036934131756) (lf 135802505322647) (lf 135802505322647)) (node (lf 62128917192777) (lf 963882478899740748) (lf 62128917192777) (lf 62128917192777)) (node (lf 17181671612) (lf 104463939911706) (lf 17181671612) (lf 17181671612)))) (node (node (node (lf 188423) (lf 3424567) (lf 936849888971980842) (lf 188423)) (node (lf 12013887651) (lf 109959619084299) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 954862085505450036) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 8560009900915381501960) (lf 14832853197) (lf 14832853197))) (node (node (lf 3288473613) (lf 3514795) (lf 130854635290686) (lf 3288473613)) (node (lf 10994466657705893576714) (lf 136347495825419) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 56630151028807) (lf 981884782781349942) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 7674638245168773726220) (lf 1892455) (lf 1892455))) (node (node (lf 84023517438318590189256710) (lf 83570400100363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460881) (lf 83571340345368) (lf 12953460881) (lf 12953460881)) (node (lf 1679437) (lf 963875881829974080) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 90170020102166) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832377997) (lf 963870384875814966) (lf 14832377997) (lf 14832377997)) (node (lf 136901614297241) (lf 8265096202707324796972) (lf 136901614297241) (lf 136901614297241)) (node (lf 5839167571) (lf 963886876946251860) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 855785095008075808) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3293455) (lf 828755800930730020) (lf 286739)) (node (lf 10805829787) (lf 954865381221548043) (lf 10805829787) (lf 10805829787)) (node (lf 105015911211163) (lf 1035922480751755308) (lf 105015911211163) (lf 105015911211163)) (node (lf 1531270608053633044) (lf 1035945569556414550) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 7379382255801213173892) (lf 3227973) (lf 108863462883376) (lf 7379382255801213173892)) (node (lf 11611185285) (lf 116557293158484) (lf 11611185285) (lf 11611185285)) (node (lf 7121298999747529801888) (lf 7822257256844736544822) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 105784551419033653416149022) (lf 8191210127429340741640) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1812111379) (lf 3449251) (lf 127557308317776) (lf 1812111379)) (node (lf 97318390292645) (lf 6863008534118911098904) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489704943750) (lf 900822188511789114) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166769830) (lf 111060070252556) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1261025489527685140) (lf 981879282806915083) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 169328347856932) (lf 8043600165833586163756) (lf 169328347856932) (lf 169328347856932)) (node (lf 5436465223) (lf 8265096218100487585864) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 8560172038198548529174) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335443) (lf 3293467) (lf 122056797306916) (lf 1335443)) (node (lf 10625612834976808763408) (lf 963875879145439243) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1548461) (lf 7822257255745224917044) (lf 1548461) (lf 1548461)) (node (lf 12618104422856248672278) (lf 1035951067114553440) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 11610988677) (lf 3457357) (lf 936857586492899398) (lf 11610988677)) (node (lf 11879637157) (lf 117656200593419) (lf 11879637157) (lf 11879637157)) (node (lf 945866985711370435) (lf 9150449851752004452406) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1004422578034032798) (lf 6493947545257412608012) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 46732801122323) (lf 105562176487435) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 864774699795087384) (lf 4228243495) (lf 4228243495)) (node (lf 128106595147973) (lf 1008908579568877626) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 87970862596116) (lf 16712016073) (lf 16712016073))) (node (node (lf 828750302635262088) (lf 900818890580885556) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 34638307581975) (lf 7379562415175108132908) (lf 34638307581975) (lf 34638307581975)) (node (lf 16040714443) (lf 9150620998433449492552) (lf 16040714443) (lf 16040714443)) (node (lf 141303956300009) (lf 6272640667264605274138) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 108862791794726) (lf 10000343173)) (node (lf 2617548835) (lf 954873081225707592) (lf 2617548835) (lf 2617548835)) (node (lf 106115691405471) (lf 900818889037381684) (lf 106115691405471) (lf 106115691405471)) (node (lf 12765570287405265141786) (lf 6493929528659879837704) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1302667) (lf 3440987) (lf 107764890763326) (lf 1302667)) (node (lf 12416589961) (lf 123154631360608) (lf 12416589961) (lf 12416589961)) (node (lf 14295834821) (lf 954863184077553718) (lf 14295834821) (lf 14295834821)) (node (lf 1153045214564941984) (lf 7453232280287582666764) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 117110136316053) (lf 918817895927611416) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605713) (lf 8043744270026546003992) (lf 35737416605713) (lf 35737416605713)) (node (lf 99739700883462732043010058) (lf 8486421113790339317824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 8191291198819703324692) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805797013) (lf 98965107228724) (lf 10805797013) (lf 10805797013)) (node (lf 9076626847213796245654) (lf 9150485875051465343020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085573325) (lf 981896877409255500) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563509310) (lf 8191291202118238208026) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1237127) (lf 3440955) (lf 7674701312056231444522) (lf 1237127)) (node (lf 10773132750418740527108) (lf 1035940071326973963) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926222913568) (lf 963869284760207412) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843421) (lf 828753600028393480) (lf 1843421) (lf 1843421))) (node (node (lf 5435957257) (lf 3178857) (lf 114362363281476) (lf 5435957257)) (node (lf 11611234467) (lf 136348502573176) (lf 11611234467) (lf 11611234467)) (node (lf 98530627489893313900199942) (lf 1035927977370370102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 891813890684928012) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 118207768879251) (lf 83571339624459) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 7379508371979579588652) (lf 3959857203) (lf 3959857203)) (node (lf 42336231399437) (lf 9150566950839874437184) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931))) (node (node (lf 990879889287708812) (lf 981884783653765174) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12416622745) (lf 954857687458938924) (lf 12416622745) (lf 12416622745)) (node (lf 6107619411) (lf 981901275455766612) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 12349341728) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3211543) (lf 855785095276511268) (lf 1106053)) (node (lf 10671579287) (lf 1035930177937129530) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844155546) (lf 6863008549512073887796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120960574963908) (lf 117656200806486) (lf 120960574963908) (lf 120960574963908))) (node (node (lf 352267) (lf 3260743) (lf 130853695766576) (lf 352267)) (node (lf 56628540137507) (lf 116556688949259) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602264933327044768) (lf 8486340043499488362550) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025195735) (lf 8560181037701221892104) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 10134659219) (lf 3187075) (lf 130857453863016) (lf 10134659219)) (node (lf 97318390243469) (lf 8043600154838469885976) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 8265060181606887161914) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 122055186694156) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 101715094462613) (lf 94565516541963) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973740181) (lf 9150404810258172526636) (lf 101716973740181) (lf 101716973740181)) (node (lf 6375989323) (lf 8043744296414825070664) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 8781541974282720559126) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1089541) (lf 3277089) (lf 936849888703545382) (lf 1089541)) (node (lf 12953329823) (lf 1008911876090232843) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956091) (lf 837768495193604148) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108007568553951430) (lf 1117015861346893920) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 139271) (lf 3375445) (lf 1071965575314260038) (lf 139271)) (node (lf 12416589991) (lf 1035947767908483083) (lf 12416589991) (lf 12416589991)) (node (lf 11953868503918762827842) (lf 900819988549009462) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 193520556818464) (lf 84671790792716) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 10182981044251920580612) (lf 9060614155) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879702695) (lf 8265042148516679974936) (lf 11879702695) (lf 11879702695)) (node (lf 128106595147913) (lf 1116994970223247418) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040681643) (lf 7010510426915794632724) (lf 16040681643) (lf 16040681643))) (node (node (lf 10404368998033136959498) (lf 954862082686615563) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1712209) (lf 1117002667207360584) (lf 1712209) (lf 1712209)) (node (lf 140754200477928) (lf 93468823470106) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 8781587019075087368230) (lf 11074117765)) (node (lf 2886000675) (lf 1035937874518523976) (lf 2886000675) (lf 2886000675)) (node (lf 105015911309471) (lf 7896125296833490157620) (lf 105015911309471) (lf 105015911309471)) (node (lf 120410684874907) (lf 82472499068936) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1433735) (lf 3162463) (lf 8560181067388035842110) (lf 1433735)) (node (lf 828759099600830600) (lf 126452897808486) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111747289221) (lf 8486466144289054965814) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024067) (lf 828755799320117260) (lf 6913024067) (lf 6913024067))) (node (node (lf 7822230218758660702340) (lf 981868287690473479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914795126800) (lf 8265123213309972791320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13893214411) (lf 8265096213702441074752) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 7305604289999667413014) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094669) (lf 864791193073483830) (lf 10403094669) (lf 10403094669)) (node (lf 12416639157) (lf 8043699245025388494892) (lf 12416639157) (lf 12416639157)) (node (lf 123709085524113) (lf 1035940071998275660) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248821441) (lf 90170691190816) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40133852209157) (lf 3277119) (lf 114360618450986) (lf 40133852209157)) (node (lf 1351843) (lf 1117004865827602443) (lf 1351843) (lf 1351843)) (node (lf 106115691389089) (lf 981883683269722164) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 828759097586614280) (lf 1826911) (lf 1826911))) (node (node (lf 9731940489) (lf 3285391) (lf 114362497499206) (lf 9731940489)) (node (lf 12550758563) (lf 7084324427007554584600) (lf 12550758563) (lf 12550758563)) (node (lf 113812943986883) (lf 100064014762038) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029808136231) (lf 1044936278015803404) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 118209782145171) (lf 837764092583575563) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840803) (lf 8043591158634331406380) (lf 3959840803) (lf 3959840803)) (node (lf 114912724082885) (lf 1035933474928508992) (lf 114912724082885) (lf 114912724082885)) (node (lf 1666396739890462770) (lf 891813891356016662) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 990895282853150860) (lf 1035927976698888203) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 16711688377) (lf 9150548925446248644652) (lf 16711688377) (lf 16711688377)) (node (lf 14295916739) (lf 1035944470044786772) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 104464342564896) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 114359947362336) (lf 155653)) (node (lf 6375612447) (lf 100064014286859) (lf 6375612447) (lf 6375612447)) (node (lf 34638576050203) (lf 9150566939844758159404) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569923) (lf 8265123247394833252438) (lf 14698569923) (lf 14698569923))) (node (node (lf 9740205143287027277830) (lf 3408193) (lf 12349472816) (lf 9740205143287027277830)) (node (lf 11611185285) (lf 981901273039798283) (lf 11611185285) (lf 11611185285)) (node (lf 106115557171377) (lf 1035926877858742324) (lf 106115557171377) (lf 106115557171377)) (node (lf 69825498701903) (lf 936849886690279432) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 11879456905) (lf 3391859) (lf 130855172161606) (lf 11879456905)) (node (lf 3288703019) (lf 8043555118842196099096) (lf 3288703019) (lf 3288703019)) (node (lf 127008023060679) (lf 7896071256936496496698) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 8191210129628363997196) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7896026205551489900678) (lf 918828891043889196) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550856883) (lf 810742499382820908) (lf 12550856883) (lf 12550856883)) (node (lf 990906280989769924) (lf 1116998269160849472) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023543) (lf 7231979443291280621590) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1138823) (lf 3408153) (lf 1044936279626416164) (lf 1138823)) (node (lf 14966841503) (lf 102263037575179) (lf 14966841503) (lf 14966841503)) (node (lf 12685107373) (lf 8043600170231632674868) (lf 12685107373) (lf 12685107373)) (node (lf 1761367) (lf 1008926171754922074) (lf 1761367) (lf 1761367))) (node (node (lf 1663115) (lf 3457353) (lf 999903583229689918) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 1008923970718318603) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5570617411) (lf 7527136373262611120182) (lf 5570617411) (lf 5570617411)) (node (lf 122610245099727) (lf 127552476479496) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 837753101091291160) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 8486457139288823463994) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860044872) (lf 8781695091172493295628) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 101715094446217) (lf 819754097288069172) (lf 101715094446217) (lf 101715094446217)) (node (lf 828761849185206420) (lf 7822257251347178405932) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 100949364644900102929465414) (lf 963880279876485192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577650871) (lf 122055857782806) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 7305766428382346068006) (lf 1409392645)) (node (lf 12953329809) (lf 105560632983563) (lf 12953329809) (lf 12953329809)) (node (lf 69823216705591) (lf 8486367063997741006900) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076798001593970114710) (lf 828739306377019400) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 385055) (lf 3359063) (lf 999913478834339920) (lf 385055)) (node (lf 15637733513) (lf 119855223881735) (lf 15637733513) (lf 15637733513)) (node (lf 13490495683) (lf 8265060179407863906358) (lf 13490495683) (lf 13490495683)) (node (lf 141302345490641) (lf 828752500785184780) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 14295408787) (lf 810731504870522904) (lf 14295408787) (lf 14295408787)) (node (lf 16040452267) (lf 8043699234030272217112) (lf 16040452267) (lf 16040452267)) (node (lf 1044949476249747652) (lf 7896107289032050409536) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 925773) (lf 1044936278552674324) (lf 925773) (lf 925773))) (node (node (lf 12550627475) (lf 1008905281637974068) (lf 12550627475) (lf 12550627475)) (node (lf 105015642841255) (lf 864785694911365164) (lf 105015642841255) (lf 105015642841255)) (node (lf 62127843418185) (lf 8486466156383682871372) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105565) (lf 12349292570) (lf 2105565) (lf 2105565)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 96768432144426) (lf 7231862348606289805445)) (node (lf 12013838499) (lf 109960491827272) (lf 12013838499) (lf 12013838499)) (node (lf 864796144030826654) (lf 918833288486420532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999919527894007962) (lf 7010483398720960593928) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 7600842271574581133446) (lf 3408225) (lf 8781587032269226901566) (lf 7600842271574581133446)) (node (lf 1044936280432214152) (lf 126452293746699) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 47833655337027) (lf 8486484158687564480566) (lf 47833655337027) (lf 47833655337027)) (node (lf 15570862244) (lf 8560054939110678544396) (lf 15570862244) (lf 15570862244))) (node (node (lf 47832447000599) (lf 1035911486239457304) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460909) (lf 1008889887871205400) (lf 12953460909) (lf 12953460909)) (node (lf 14698537163) (lf 8043744292016778559552) (lf 14698537163) (lf 14698537163)) (node (lf 7584210993) (lf 87970996813846) (lf 7584210993) (lf 7584210993))) (node (node (lf 12684894357) (lf 954863185621057590) (lf 12684894357) (lf 12684894357)) (node (lf 136902151184567) (lf 918828890439909420) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008921229322158224) (lf 8043744303011894837332) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227907) (lf 7010528447911373914144) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 130852622024736) (lf 155659)) (node (lf 4228112407) (lf 900822184887795723) (lf 4228112407) (lf 4228112407)) (node (lf 1414162721943142426) (lf 1008900882987483180) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 186922681647172) (lf 1008923971792142422) (lf 186922681647172) (lf 186922681647172))) (node (node (lf 10268844169) (lf 3547567) (lf 7453340386469849055280) (lf 10268844169)) (node (lf 1351813) (lf 1035944471588290644) (lf 1351813) (lf 1351813)) (node (lf 141300197695665) (lf 98964503134260) (lf 141300197695665) (lf 141300197695665)) (node (lf 69825364451407) (lf 7305766411889671651336) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 14027202705) (lf 3375481) (lf 122059347443786) (lf 14027202705)) (node (lf 3288703013) (lf 7527082313574408159256) (lf 3288703013) (lf 3288703013)) (node (lf 8486430125394151096454) (lf 9150449853951027707962) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 8191246158425383026700) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13745439023113) (lf 954857684640038923) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824083) (lf 7527091331768779194412) (lf 12550824083) (lf 12550824083)) (node (lf 990906280989720716) (lf 918844282663174216) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147447) (lf 8191210135125922136086) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204363) (lf 3195163) (lf 108862657576996) (lf 1204363)) (node (lf 35736342700049) (lf 954868683179196480) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581245) (lf 819754096684089396) (lf 1581245) (lf 1581245)) (node (lf 52232641372183) (lf 1117012562409291866) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 11611021453) (lf 3293515) (lf 936856486981271620) (lf 11611021453)) (node (lf 15503581351) (lf 117655261069323) (lf 15503581351) (lf 15503581351)) (node (lf 14161584323) (lf 8265006136212335362102) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973726) (lf 82472767504396) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 7748434236364146507923) (lf 83571943604235) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 8265006119719660945432) (lf 7449485359) (lf 7449485359)) (node (lf 12101532530700077023240) (lf 963872583295090746) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835915977) (lf 8559964871516177481748) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 828750302635278484) (lf 864790093561856052) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 34638307680295) (lf 837764096207568940) (lf 34638307680295) (lf 34638307680295)) (node (lf 16040730831) (lf 1008916275210747976) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161192) (lf 8781695096670051434518) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 4630814725) (lf 3195179) (lf 8781505954281794551846) (lf 4630814725)) (node (lf 123708011454617) (lf 105561572507659) (lf 123708011454617) (lf 123708011454617)) (node (lf 96114251522628260181950494) (lf 7896107282434980642868) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558297154224275482) (lf 81372987424776) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1302673) (lf 3539287) (lf 15973417070) (lf 1302673)) (node (lf 12416491657) (lf 1035951066443415563) (lf 12416491657) (lf 12416491657)) (node (lf 117111747322053) (lf 7896161326730020814902) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345375905) (lf 828753600296828940) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14295441557) (lf 864774700399067160) (lf 14295441557) (lf 14295441557)) (node (lf 1450033) (lf 918817895323631640) (lf 1450033) (lf 1450033)) (node (lf 1044949476249747592) (lf 7822338327135587500096) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826572574823) (lf 108861583835156) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120409073901723) (lf 98963563118603) (lf 120409073901723) (lf 120409073901723)) (node (lf 7010591510958326464662) (lf 8043681230626878980140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750363153) (lf 8265123241897275113548) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438225983) (lf 108861986488346) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 319495) (lf 3522871) (lf 12349423658) (lf 319495)) (node (lf 801734203301724323) (lf 963882479503720524) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 175926223028272) (lf 8043744285419708792884) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810651) (lf 828752500516749320) (lf 1810651) (lf 1810651))) (node (node (lf 5435957261) (lf 3539297) (lf 8781695118660283990078) (lf 5435957261)) (node (lf 102816082665643) (lf 136348770959472) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630687899719) (lf 1008906379606097974) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273482311) (lf 96766418878476) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 84023517546408279848181766) (lf 83572212760600) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864788446912544912) (lf 1116976278928293912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535388921925) (lf 8265123235300205346880) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161873) (lf 828753600967917590) (lf 7584161873) (lf 7584161873))) (node (node (lf 12684796045) (lf 963870381587218443) (lf 12684796045) (lf 12684796045)) (node (lf 12953526453) (lf 8486457131592242069548) (lf 12953526453) (lf 12953526453)) (node (lf 6107603027) (lf 8265123246295321624660) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 891813892027105312) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 3326223) (lf 93469494558756) (lf 548883)) (node (lf 10805829783) (lf 963872583899070522) (lf 10805829783) (lf 10805829783)) (node (lf 102816351084699) (lf 1116987273641852972) (lf 102816351084699) (lf 102816351084699)) (node (lf 186922681532436) (lf 9150621006130030886998) (lf 186922681532436) (lf 186922681532436))) (node (node (lf 1138699) (lf 3162439) (lf 114361021104176) (lf 1138699)) (node (lf 12148056197) (lf 116555749425163) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545776) (lf 7896044233139708969014) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 105785658228184424664121374) (lf 8560145008904202862600) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1812127763) (lf 3473785) (lf 130855843250256) (lf 1812127763)) (node (lf 97318390292621) (lf 7084369463003828371480) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 7822338323837052616762) (lf 1646665) (lf 1646665)) (node (lf 1108013067185733798) (lf 8560199054298754662412) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1261021641035644936) (lf 1008900880973791243) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 169328347856916) (lf 8264961094718503436332) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376005711) (lf 954873079682203720) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 108861718052886) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597587) (lf 3178785) (lf 127554355527716) (lf 1597587)) (node (lf 10625756950164884619280) (lf 981890280943468608) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1564735) (lf 8264979113515059462196) (lf 1564735) (lf 1564735)) (node (lf 12618104419007622332438) (lf 9150621011627589025888) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 13758472325) (lf 3490127) (lf 13289062470) (lf 13758472325)) (node (lf 12416508069) (lf 1008926169741606919) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 864791192469504054) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 7010456379322219577356) (lf 1843297) (lf 1843297))) (node (node (lf 29138736029701) (lf 117656804573195) (lf 29138736029701) (lf 29138736029701)) (node (lf 7449468967) (lf 7527172385566955733016) (lf 7449468967) (lf 7449468967)) (node (lf 110514274869385) (lf 1035930176393625658) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040041) (lf 8560009907512451268628) (lf 2040041) (lf 2040041))) (node (node (lf 1269787) (lf 900818890849321012) (lf 1269787) (lf 1269787)) (node (lf 65424633159703) (lf 7527136367765052981292) (lf 65424633159703) (lf 65424633159703)) (node (lf 14966972615) (lf 1035937873914544200) (lf 14966972615) (lf 14966972615)) (node (lf 141303956299961) (lf 828755800259641370) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 8191246172719034187814) (lf 11074084997)) (node (lf 2885984291) (lf 963880280480464968) (lf 2885984291) (lf 2885984291)) (node (lf 106115691372719) (lf 9150485879449511854132) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610379350219) (lf 828744803935240200) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1433739) (lf 3473755) (lf 7674737351848366751806) (lf 1433739)) (node (lf 15637881009) (lf 1117015861950873696) (lf 15637881009) (lf 15637881009)) (node (lf 117111478853765) (lf 954863185017077814) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005126304) (lf 8191102043237306908684) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 12147925125) (lf 954846692946640920) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446957) (lf 8265105198911463276568) (lf 62126769446957) (lf 62126769446957)) (node (lf 12175202411205714526218) (lf 918839884616663104) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 69826438291503) (lf 122055723565076) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805797005) (lf 98964502642699) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651826838) (lf 900814491930394668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085573321) (lf 1008918474234003532) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884026638398) (lf 127553684439066) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1368199) (lf 3506491) (lf 8191210146121038413866) (lf 1368199)) (node (lf 1315075282931302404) (lf 112159246647372) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 106115691421881) (lf 8265123228703135580212) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832804045) (lf 91268592222216) (lf 14832804045) (lf 14832804045))) (node (node (lf 3288604689) (lf 3309929) (lf 122058944790596) (lf 3288604689)) (node (lf 12550774955) (lf 6641602569237720039448) (lf 12550774955) (lf 12550774955)) (node (lf 98531217785703672605851654) (lf 9150620988537844842550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 909828289194442764) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 100615985504407) (lf 810742499986800684) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187619) (lf 7527082324569524437036) (lf 3557187619) (lf 3557187619)) (node (lf 5436448837) (lf 981890280339488832) (lf 5436448837) (lf 5436448837)) (node (lf 974899) (lf 93468555034646) (lf 974899) (lf 974899))) (node (node (lf 990895282853200020) (lf 1008906381149601846) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16711622837) (lf 8043744281021662281772) (lf 16711622837) (lf 16711622837)) (node (lf 6107586627) (lf 1008922872280514644) (lf 6107586627) (lf 6107586627)) (node (lf 3383707) (lf 999900283084193824) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3227927) (lf 891813892295540772) (lf 1138821)) (node (lf 12819095707) (lf 1035930175722176523) (lf 12819095707) (lf 12819095707)) (node (lf 846779546229620890) (lf 7084369478396991160372) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120960574963860) (lf 1117010363788755030) (lf 120960574963860) (lf 120960574963860))) (node (node (lf 614411) (lf 3293511) (lf 891817192172601406) (lf 614411)) (node (lf 56628540203047) (lf 116557561708628) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602263833815416992) (lf 837769593765707830) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025195727) (lf 111059801817096) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 10403094675) (lf 3219847) (lf 8781695136252470034526) (lf 10403094675)) (node (lf 846773498580123812) (lf 819738702581776408) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729796874311) (lf 8486421110491804434490) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243913) (lf 127552744914956) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 88520954929289) (lf 1116987274648551468) (lf 88520954929289) (lf 88520954929289)) (node (lf 99517816152213) (lf 819749698637578284) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449731147) (lf 8265105225299742343240) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 111060741341206) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 872488965) (lf 3195173) (lf 12349390886) (lf 872488965)) (node (lf 15100813471) (lf 1035933476472012864) (lf 15100813471) (lf 15100813471)) (node (lf 35738356211759) (lf 7379562419573154644020) (lf 35738356211759) (lf 35738356211759)) (node (lf 999917328870719638) (lf 1117019159479058534) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 253969) (lf 3391829) (lf 936859785516154954) (lf 253969)) (node (lf 11879637129) (lf 119854284357639) (lf 11879637129) (lf 11879637129)) (node (lf 11953832472922519257092) (lf 900819989488533558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1585320401457250336) (lf 8191048000041778364428) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10268876947) (lf 136348502523915) (lf 10268876947) (lf 10268876947)) (node (lf 12819243183) (lf 8486403077401597247512) (lf 12819243183) (lf 12819243183)) (node (lf 128107132035269) (lf 102263038017594) (lf 128107132035269) (lf 128107132035269)) (node (lf 1949898) (lf 91269397528596) (lf 1949898) (lf 1949898))) (node (node (lf 85232590957989897410068490) (lf 963869285364187188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957911) (lf 8265006130714777223212) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750412361) (lf 954875278705459276) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153058410315186360) (lf 828759098794573850) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 122056931524646) (lf 13221601413)) (node (lf 3422871587) (lf 1035937872303685643) (lf 3422871587) (lf 3422871587)) (node (lf 7084410014100092207262) (lf 8043699249423435006004) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867210) (lf 8559964864919107715080) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1695879) (lf 3277151) (lf 8781541996272953114686) (lf 1695879)) (node (lf 1044936280432230564) (lf 126451354222603) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13758931077) (lf 963870383332311094) (lf 13758931077) (lf 13758931077)) (node (lf 6913024035) (lf 7010528436916257636364) (lf 6913024035) (lf 6913024035))) (node (node (lf 1237015) (lf 981868290710913048) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333678096) (lf 8486484142194890063896) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 120410282221763) (lf 8486457142587358347328) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 84672461881366) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684845205) (lf 864791188308672523) (lf 12684845205) (lf 12684845205)) (node (lf 101717107974297) (lf 8265060173910305767468) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008921229322191048) (lf 9150621000632472748108) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303889002688) (lf 828753601639006240) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 9739988966106397196292) (lf 3309887) (lf 882806693846089776) (lf 9739988966106397196292)) (node (lf 99517413499043) (lf 112159246762060) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744825) (lf 8486511179185817124916) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690034775) (lf 96766150443016) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 10805715085) (lf 3309935) (lf 8560226107782356140102) (lf 10805715085)) (node (lf 6862972516324592599178) (lf 7379472332187444281368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118210990497987) (lf 1116992771602710582) (lf 118210990497987) (lf 118210990497987)) (node (lf 65427854647335) (lf 7305766414088694906892) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 118209782210711) (lf 864785690750451723) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 8264952087519248678956) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082829) (lf 9150620994035402981440) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 936849887629803542) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 100064618741814) (lf 1302559) (lf 1302559)) (node (lf 136902151184537) (lf 963864886713696300) (lf 136902151184537) (lf 136902151184537)) (node (lf 14295916691) (lf 9150621005030519259220) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 107762877497376) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 8191291205416773091360) (lf 286725)) (node (lf 2080595991) (lf 864793392096739386) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629418) (lf 981879285223211052) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14698569875) (lf 981902374027870294) (lf 14698569875) (lf 14698569875))) (node (node (lf 9731907717) (lf 3440961) (lf 999900284157935664) (lf 9731907717)) (node (lf 1417381) (lf 1008922871206674439) (lf 1417381) (lf 1417381)) (node (lf 106115557171361) (lf 9150620987438333214772) (lf 106115557171361) (lf 106115557171361)) (node (lf 69825498701855) (lf 12349145096) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 14026940553) (lf 3424627) (lf 8560289158177139441734) (lf 14026940553)) (node (lf 24741897609229) (lf 774702706307989528) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211393151171) (lf 8265006138411358617658) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941383) (lf 107761535320076) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7896026205551422750854) (lf 918828887084204043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388643) (lf 6863008545114027376684) (lf 12282388643) (lf 12282388643)) (node (lf 8117504253868195217548) (lf 7822338331533634011208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523817079) (lf 7305766419586253045782) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1204359) (lf 3424537) (lf 7674701308757696561188) (lf 1204359)) (node (lf 1318945) (lf 900825487650652224) (lf 1318945) (lf 1318945)) (node (lf 1548475) (lf 8264961099116549947444) (lf 1548475) (lf 1548475)) (node (lf 52232641470535) (lf 1035947768579670106) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 9887652990688889487364) (lf 3539273) (lf 1044939579503476798) (lf 9887652990688889487364)) (node (lf 11745419427) (lf 1035945571099918422) (lf 11745419427) (lf 11745419427)) (node (lf 6644359235) (lf 7822284278442500816950) (lf 6644359235) (lf 6644359235)) (node (lf 122610245099679) (lf 81373255860236) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 837753102030815256) (lf 3288719403) (lf 3288719403)) (node (lf 57729259970569) (lf 954865383100809274) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 6493929535256949604372) (lf 16712016103) (lf 16712016103))) (node (node (lf 101715631349897) (lf 819754091852234763) (lf 101715631349897) (lf 101715631349897)) (node (lf 846776247694688404) (lf 8043618180232095678508) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14027448523) (lf 8265123239698251857992) (lf 14027448523) (lf 14027448523)) (node (lf 1117028512710705334) (lf 127553416003606) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 104464745218086) (lf 2483134469)) (node (lf 15100813457) (lf 105562445316160) (lf 15100813457) (lf 15100813457)) (node (lf 69823216672815) (lf 864790092018352180) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794139) (lf 76974940848136) (lf 1794139) (lf 1794139))) (node (node (lf 81605370723245044590002182) (lf 3408215) (lf 1044949475108126800) (lf 81605370723245044590002182)) (node (lf 12416589989) (lf 119855828156506) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289283) (lf 918834387058524214) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 7010501415318493364236) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 117110136283283) (lf 819738704125280280) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 8265060162915189489688) (lf 12819226791) (lf 12819226791)) (node (lf 936859236700815496) (lf 900825486107148352) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 925741) (lf 7305766418486741418004) (lf 925741) (lf 925741))) (node (node (lf 14698111123) (lf 1035926879402246196) (lf 14698111123) (lf 14698111123)) (node (lf 105015642841239) (lf 7527172396562072010796) (lf 105015642841239) (lf 105015642841239)) (node (lf 62128917192781) (lf 963882477960216652) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105533) (lf 999900282681540634) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1105927) (lf 3359031) (lf 891813892698193962) (lf 1105927)) (node (lf 11476983971) (lf 1117002667811340360) (lf 11476983971) (lf 11476983971)) (node (lf 860289795624386718) (lf 7896161325630509187124) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305051) (lf 87970057289736) (lf 15101305051) (lf 15101305051))) (node (node (lf 1140957193) (lf 3440993) (lf 122058542137406) (lf 1140957193)) (node (lf 1400875) (lf 136347495825415) (lf 1400875) (lf 1400875)) (node (lf 56629748359235) (lf 981884781841825846) (lf 56629748359235) (lf 56629748359235)) (node (lf 1605796) (lf 828759097855049740) (lf 1605796) (lf 1605796))) (node (node (lf 47832447049751) (lf 1035911484024225803) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686289) (lf 9150620972045170425880) (lf 11879686289) (lf 11879686289)) (node (lf 14698504387) (lf 963875880890449984) (lf 14698504387) (lf 14698504387)) (node (lf 62129856913489) (lf 8560009908611962896406) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832378005) (lf 954863182198259723) (lf 14832378005) (lf 14832378005)) (node (lf 12416639129) (lf 7896161321232462676012) (lf 12416639129) (lf 12416639129)) (node (lf 1008921229187940496) (lf 8265105231896812109908) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260675) (lf 8191120068630932701216) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286731) (lf 3244303) (lf 828753601907441700) (lf 286731)) (node (lf 6375596055) (lf 918836583665713163) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559963) (lf 1035922479812231212) (lf 105016045559963) (lf 105016045559963)) (node (lf 186922681647124) (lf 9150593984532266614870) (lf 186922681647124) (lf 186922681647124))) (node (node (lf 13490069641) (lf 3178821) (lf 104465416306736) (lf 13490069641)) (node (lf 99517413499013) (lf 1035944469373550603) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197695649) (lf 7379535399074901999670) (lf 141300197695649) (lf 141300197695649)) (node (lf 69825364418639) (lf 7674701293364533772296) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1204243) (lf 3408249) (lf 127556905664586) (lf 1204243)) (node (lf 3288702989) (lf 8486313005409049673752) (lf 3288702989) (lf 3288702989)) (node (lf 8486466154191170060422) (lf 7896107285733515526202) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365787996358) (lf 8560181039900245147660) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 18143619768329) (lf 963864887317676076) (lf 18143619768329) (lf 18143619768329)) (node (lf 6863008549520194945170) (lf 7822239236948668891180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 8560145016600784257046) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335435) (lf 3244315) (lf 111061680865316) (lf 1335435)) (node (lf 53330676293657) (lf 954868679756480523) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685058221) (lf 7084387492795500675124) (lf 12685058221) (lf 12685058221)) (node (lf 65426780905495) (lf 119855224062042) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 13758505101) (lf 3342667) (lf 13154844740) (lf 13758505101)) (node (lf 15503646887) (lf 1117010364392734806) (lf 15503646887) (lf 15503646887)) (node (lf 13624729795) (lf 8486367065097252634678) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708908190) (lf 6125012663782550487052) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1220629) (lf 100064618266635) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 864774698855563288) (lf 3154468903) (lf 3154468903)) (node (lf 12101532530700077006856) (lf 981886980865081402) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16712016103) (lf 6493974571253223391252) (lf 16712016103) (lf 16712016103))) (node (node (lf 828746454143238280) (lf 864790088797028363) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638307680279) (lf 9150422824656682041388) (lf 34638307680279) (lf 34638307680279)) (node (lf 13893198023) (lf 9150593976835685220424) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 7453205266386399789082) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 78582687194285503361908741) (lf 3244331) (lf 107763280150566) (lf 78582687194285503361908741)) (node (lf 8265006124671624741008) (lf 918844284206678088) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691405495) (lf 8265042163909842763828) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224209946) (lf 8559955857719852957704) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1433745) (lf 3359067) (lf 1044957171689521246) (lf 1433745)) (node (lf 15637880997) (lf 123154362925152) (lf 15637880997) (lf 15637880997)) (node (lf 13758963909) (lf 8043735279319965663286) (lf 13758963909) (lf 13758963909)) (node (lf 1153045214564942032) (lf 7010510422517748121612) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 99516071190661) (lf 864774695634010123) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416622125) (lf 8043735262827291246616) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044949476249731208) (lf 7896125303430559924288) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826572574799) (lf 8560181044298291658772) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120409073868947) (lf 98965375549492) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925158) (lf 8486403088396713525292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 101553901283135817486237712) (lf 981896876469731404) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1720444884563640414) (lf 111061009776666) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 581639) (lf 3359035) (lf 999900283755282474) (lf 581639)) (node (lf 1351717) (lf 981896874993221643) (lf 1351717) (lf 1351717)) (node (lf 175926223028256) (lf 8265105214304626065460) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305045) (lf 7010501413119470108680) (lf 15101305045) (lf 15101305045))) (node (node (lf 2214731785) (lf 3424615) (lf 108864805060676) (lf 2214731785)) (node (lf 11745468587) (lf 9060728944) (lf 11745468587) (lf 11745468587)) (node (lf 56630687883331) (lf 9150593966940080570422) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 8191147079233580695564) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 84023517546408279781031942) (lf 1116976279532273688) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 6715425585324827770924) (lf 1466419) (lf 1466419)) (node (lf 44535388921869) (lf 8486484164185122619456) (lf 44535388921869) (lf 44535388921869)) (node (lf 7583965233) (lf 7305658333195195957270) (lf 7583965233) (lf 7583965233))) (node (node (lf 14832279693) (lf 981884783385329718) (lf 14832279693) (lf 14832279693)) (node (lf 106115288703129) (lf 954857686519414828) (lf 106115288703129) (lf 106115288703129)) (node (lf 5704933443) (lf 8486484175180238897236) (lf 5704933443) (lf 5704933443)) (node (lf 3457285) (lf 909828290536620064) (lf 3457285) (lf 3457285))))) (node (node (node (node (lf 548899) (lf 3195157) (lf 7010555471708161441828) (lf 548899)) (node (lf 12819112095) (lf 963872580610506763) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221098) (lf 94566456623148) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 117112149942421) (lf 1035945570495938646) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 106507) (lf 3211591) (lf 122057602613296) (lf 106507)) (node (lf 1368103) (lf 1117009264881107028) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 8043618185729653817398) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 105785658228184424395685918) (lf 107761266884616) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 3422740499) (lf 3506553) (lf 8781695128555888640080) (lf 3422740499)) (node (lf 103915460059301) (lf 7527091320773662916632) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120453701) (lf 7896125300132025040954) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 114358605185036) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1261025489527668744) (lf 1035922479140667403) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1387137825643986964) (lf 8486322023603420708908) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7449747535) (lf 9150539933640156676168) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 8191246163922941165590) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597603) (lf 3211553) (lf 855785095410728998) (lf 1597603)) (node (lf 87046201075363972919787536) (lf 981890277923356683) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356244535) (lf 8486340042399976734772) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609976631447) (lf 1117015860944175200) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 13758734477) (lf 3178833) (lf 999907981276201030) (lf 13758734477)) (node (lf 11208532105) (lf 1008926169741606923) (lf 11208532105) (lf 11208532105)) (node (lf 46734143692867) (lf 7527172402059630149686) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332689952801) (lf 7305604284502109274124) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 46732801155093) (lf 123154362793995) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 7822320290746845429784) (lf 7449600047) (lf 7449600047)) (node (lf 128107132035271) (lf 9150620990736868098106) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908937) (lf 828752501322055700) (lf 1908937) (lf 1908937))) (node (node (lf 50031738740763) (lf 918833285130780683) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437512784544503578662) (lf 7822284272944942678060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16040714439) (lf 1117002666804641864) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456441) (lf 7010528444612839030810) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 114360350015526) (lf 13221568645)) (node (lf 3422855203) (lf 981894678989979720) (lf 3422855203) (lf 3422855203)) (node (lf 106115691372703) (lf 900818889976905780) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066907) (lf 7010438362724686807048) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1695883) (lf 3490139) (lf 108864402407486) (lf 1695883)) (node (lf 15637815433) (lf 123154363039840) (lf 15637815433) (lf 15637815433)) (node (lf 13490495621) (lf 8043744286519220420662) (lf 13490495621) (lf 13490495621)) (node (lf 1153045214564843680) (lf 8560036924712169029644) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 14295408773) (lf 954846689523597323) (lf 14295408773) (lf 14295408773)) (node (lf 62126769446929) (lf 963853890657894424) (lf 62126769446929) (lf 62126769446929)) (node (lf 113813212455107) (lf 9150503900445091135552) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503521126143398363182) (lf 127553281785876) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12684894363) (lf 837769595309211702) (lf 12684894363) (lf 12684894363)) (node (lf 9076653868811560468630) (lf 7822338316140471222316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085556937) (lf 9150593979034708475980) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018081) (lf 8781650062872800903194) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1630343) (lf 3522875) (lf 108863060230186) (lf 1630343)) (node (lf 11611185315) (lf 112157702848523) (lf 11611185315) (lf 11611185315)) (node (lf 106115691421873) (lf 8486484157588052852788) (lf 106115691421873) (lf 106115691421873)) (node (lf 1810645) (lf 8191102041038283653128) (lf 1810645) (lf 1810645))) (node (node (lf 5436088337) (lf 3342697) (lf 127556503011396) (lf 5436088337)) (node (lf 11745452195) (lf 6715389545532692463640) (lf 11745452195) (lf 11745452195)) (node (lf 98531217821735768226848774) (lf 1035927978309894198) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808365607) (lf 936849886958714892) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 118209782161559) (lf 810742494416699403) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187603) (lf 7822230229749414133804) (lf 3557187603) (lf 3557187603)) (node (lf 44535388872717) (lf 1008911877164236864) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 96767089967126) (lf 811059) (lf 811059))) (node (node (lf 990895282853200012) (lf 1008906378532012043) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 136901614280857) (lf 8486466138791496826924) (lf 136901614280857) (lf 136901614280857)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 7453340377673756033056) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 909828290805055524) (lf 1204357)) (node (lf 14966579355) (lf 102262098051083) (lf 14966579355) (lf 14966579355)) (node (lf 855786745484361882) (lf 7527091336166825705524) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 117112082825364) (lf 8486511200076538052698) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 1155211) (lf 3342663) (lf 909831590682116158) (lf 1155211)) (node (lf 10846928735012479320070) (lf 981902375571374166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4765294659) (lf 9150422830154240180278) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195679) (lf 114358336749576) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 846773498580123788) (lf 819738703521300504) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535120453641) (lf 918836586081779770) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 130851279847436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 101715631349911) (lf 1116987273641295883) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973625493) (lf 7084387488397454164012) (lf 101716973625493) (lf 101716973625493)) (node (lf 6375989319) (lf 8486466154184659615816) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 114359276273686) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 999900283486847014) (lf 1409359877)) (node (lf 10805780625) (lf 1035933474257109003) (lf 10805780625) (lf 10805780625)) (node (lf 35738356211743) (lf 7527136372163099492404) (lf 35738356211743) (lf 35738356211743)) (node (lf 1108007568553951382) (lf 126452293828710) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 253963) (lf 3424597) (lf 13557497930) (lf 253963)) (node (lf 15637815463) (lf 119855828041818) (lf 15637815463) (lf 15637815463)) (node (lf 11953868503918561476612) (lf 7822338321638029361206) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457250336) (lf 8559982881516640485388) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 99516071190675) (lf 9060728843) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 900803495874592792) (lf 16040468655) (lf 16040468655)) (node (lf 114912455598217) (lf 1116994970625966138) (lf 114912455598217) (lf 114912455598217)) (node (lf 1949866) (lf 8191120062033862934548) (lf 1949866) (lf 1949866))) (node (node (lf 10671579283) (lf 963869282075574283) (lf 10671579283) (lf 10671579283)) (node (lf 105015777091735) (lf 8486367059599694495788) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843434569) (lf 9150539935839179931724) (lf 62127843434569) (lf 62127843434569)) (node (lf 140754200477880) (lf 8191147086930162090010) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 127554489745446) (lf 11074183301)) (node (lf 6644097059) (lf 109958679560199) (lf 6644097059) (lf 6644097059)) (node (lf 864796144299327662) (lf 8486421107193269551156) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 999920078253867162) (lf 84671522357256) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1433759) (lf 3318163) (lf 111063425695806) (lf 1433759)) (node (lf 1044931881714614408) (lf 1117019160485757030) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14295801989) (lf 9150548930943806783542) (lf 14295801989) (lf 14295801989)) (node (lf 15637979301) (lf 7305676342096147333132) (lf 15637979301) (lf 15637979301))) (node (node (lf 30238247673875) (lf 981868287690473483) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702701) (lf 981868289167409176) (lf 11879702701) (lf 11879702701)) (node (lf 13758980291) (lf 954868681635692608) (lf 13758980291) (lf 13758980291)) (node (lf 131407076245678) (lf 6493974572352735019030) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12684845197) (lf 900819990092513334) (lf 12684845197) (lf 12684845197)) (node (lf 136901614297269) (lf 8486421102795223040044) (lf 136901614297269) (lf 136901614297269)) (node (lf 8265082710607389065360) (lf 1117004865827897420) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162371) (lf 91270202834976) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760533807327459983364) (lf 3326271) (lf 891813893100847152) (lf 79791760533807327459983364)) (node (lf 11611185315) (lf 963886877550231636) (lf 11611185315) (lf 11611185315)) (node (lf 106115691323553) (lf 1008905280094470196) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034767) (lf 855785093397463048) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 11879456909) (lf 3342703) (lf 8781587036667273412678) (lf 11879456909)) (node (lf 1417261) (lf 7527046284777389129752) (lf 1417261) (lf 1417261)) (node (lf 127007083520195) (lf 7379562422871689527354) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798918) (lf 7453340366678639755276) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6715326495144419672198) (lf 900814488306286599) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550840499) (lf 8486313016404165951532) (lf 12550840499) (lf 12550840499)) (node (lf 112713566560397) (lf 1035933475868033088) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 12349259798) (lf 2023603) (lf 2023603))) (node (node (lf 2214846491) (lf 100063074762763) (lf 2214846491) (lf 2214846491)) (node (lf 16711622809) (lf 8265123224305089069100) (lf 16711622809) (lf 16711622809)) (node (lf 14698602707) (lf 1035944470984310868) (lf 14698602707) (lf 14698602707)) (node (lf 3293449) (lf 108862389141536) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p37421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aae1b180e4912b22543fb522b87ce0f3a454c32f240d226648e88a8901f031c915816a9017031c405880f1236242c3fb889900fe002427952a980ea0cec07252a787661ffa952c0b70b194a8e01e80aa916f164403484a3116d4a8603488b78a3e13d22e7c8b70b9d4a7e92180a6a41b48340634815902a031a94ec7cd08994a6e034818f02d54a6640580c690ab21541ae5295a4120a82482d295018d212648f89050ef520260538809109148d6034923488971014225408580d2021291ac04100f9484e0c780ef06521ffe03487ff11be212414f8013000e484a3ffc0690ffe208491a52978876325a94ac81110f723ec43d482f903a20ba90dc019018e486c3f1485391be214a949c20901324a4a449c90b1125227e440889ea527112c0dc887d11be20ca921d243018d203640680c6a43b1014063921d03714a4693e8472a51f495c119528d80d2039c053807f25171fec4025289822a05a2174c40505d14a1e2f9867d0c994a1604d82e8a50710ec2365281924a21c648f887090a323ec428527f90a6202646f8808a4fb244444347e98fd222e293dc5050c8947ce2f691f28fe31fc446052798bce1aea93bc7870f5946fe49288d1923e2342437d1bf10dd244648989109027204c0635275919623ac49448bd923e22f2939c18b072949c61b98394a4df11b48e7d1cf10dd49b68f08392a4d71e4434187d2a4d30dcc1c95267843a119a932c78724c1498e1c9926190ca223448c87aea4bf0de422284089243248c49091e4a4bb16e4357525b80e608841df817ea4a70dcc929484d85d6031c90d884ca4b3242c422525790721fee48587faa49701b4925525580d6031c915816ea4a70e4c8d68408a4a3248c437524f81c2119a926d1e10f5948c6426923106b5068602981a0a49700fc03e51e3a3c61eb2401c91d10054816902835aa473026c036825b24720bac924c843248f2474426524584921272921c80b12362002913c0eb06160d6a420c05100a607e23f5c89f0fd3031c3f588148fc3210442487e10fd21fdc44e9226a483203c0635227a44e020291fc90b113148f642488df113948ee2d886b2a473096c1505237822a48a291ac07d000a05a2919c0a706b2200c918c91d10ad48be052922d8b4e0392914d229018d2076485881ca4572074485880ea45320448b78168a44f002427a481992362062912c06b008203bc0c7807d2407031c90187f6a44723ec4184835912a20d2907d20f108148861038168a43f246c420482d923a20b244ac91b11294876416921b923a203290cc47f08c5485e41a8234a41b483440952158466031c9018834908f046c0bf481f903e23ec423521382d201f4908c819241f246c3fb4817923a205a906c29f24171fa442452099092031c3f4881283a302840e8520784b60a7a0e8c12303a14816063885590aa480e48d880aa403033c23351ffa2761eaa8fec28b22f547ee05081d0a27f1e1c89f44618b6a1b3a22fc46101be117a8fcc0e108c546162e58721230947de266886d8cea186a3f9c7f310d946b68d6886ea3eb1cb43dd51f38c1e47c646087af0fe31fc448b51efa3861fd63fa8920a3db02340d851eb82ee0f4a8f4c0af0b19479e46083730fe2218c1ca51e58f0e1f4a8d0d1a110dd478e1ca91e1921e217648f885ca3bf243c3d747ed92221fb4443846c918b23143fac7f5121a1eba8eec79509da18c28edc37d0745476607186b0a3af1e7c3ec83e50f7d47563bc8394a3a71e1c3d751d1a2d600e28e7c7f51105473635d85eb11ce472e45f860ea39323a43f891c7911211ba8e2c5ed0c99470e3c987d2a38308bc23751bf8fea220c23751bd88de0ee48ddc88310cf248c43351b98d7246de45e891f11c946d611f814d03e946ce2fb91b18cee053430e485f90be11bc3f68886a35f24848d6c92310b546ae1b88394a35305941dc4907920e1dea45fc913117d469e0cb88298fe220a28d2c8d711d621d28d1c8bb119f248c46751a1924624328cfc2490db146763f6886b0771466e31891999176465e49188c4a32b244c42f51938cf202bc12381f6a3231e648c7c1650c65463621687caa3170d0c17e518986ae08b423951878cd615842c251858f56460e35c85e79222244c47345dd8bba03442f351818f2611041db517f8bd618328bec01f006a138218bc263062e0bf2321c4af0c8545ee1f6917988520e828bbce9f0a3a3a628bac7d70f8545ce212841ca2e310ac3e541a180e2040c0d08092a2df23ec40f516d88460dfc1d0516b84ca1e0a8b4c0770b5e142a8b3c0770f761e6c3ce8512a2cb16e407251638ce216228b0c7d90f85457e3cd87c091b7246c46d515d8ce216328adc5ab0bc94566084836ca2af0cfc3af4643814a16bc2b4463d8c861df431e51558d9a1b2c3e551518d8a1b0c3e546ad814a12ac8a846a98d5a0384354515380e2041c29f8092a2a315ec2d38568a29f18043018781229b0e84140c295050200e231bc6370359452e21987caa29319e43e5514784ce0bf28a2c6710f95450e090812b03e945062ea85db01c944fe3d6913d8fa244ee48691399246248289bc78b0f5d44d63be91338fae0fac3df51318f1a1eba897c5fb0bfa00e2896c7af0eea0e4a895c379086e101a894c26706820ac2893c67d224b17cc32551238b86447a890c5c50b96375a88fc4ed0a55) (ReplayFast.packedGroup 6 0x198c20c811f071600e42ae857514e54e360978ae50132026c35d867b0d021a0c55d8aa90bfe4e2c4878871117a183c3bc937d8cda10349be865ea717474c57253898686118a9c3c8e511ce22f4488860f0ee61eba9c2c22f0d814e0e05b87c705ea1d041908eb10abe0a4c13f81c500714e061ca89c8a6ff183c306812f096a07ec2c682270b761b029bec1c914394dee2fc865ca6a3026404d8425085e4d429bcc749132d4dde21287caa6eb194455d53738f164dc63d7936fa4fa11ba9b6c247047a03929b5c159074d4da63a2856114e54d9e3a28a72a6c7026404e86670cde4d8a9b2c099013a19dc336936395764d1c5475361886a11ba9afc67526bb29cc9adc74515b94d6617a873ea6af265c9aac74715b94d4e17a8416a6a328744e4934f86e610329a6d2872697234c9a4c9110f5d4d1e2f68650a4cf0d0c2099266a68b01b444e923f2416490400782a0a68719ac33148979006225a9a0c4f5112b2254040533f8ce607ea99ec89500fd4cee84990918a36424299cc6a50bfe197299bc7670dde1d5a36bc6d70f8a1b4299ac19b02fd4cce2358203251d4cc610683b302d14cbe2ff86670d361972918c30104aa48c2906c09900da0ccc104920ca65b085c127532b83d21f2a994c035023e048428993278e0e1e0a992c6770f954c8e19e836ca43b12c43c1433181360cc490e520f88620e82041c5210de6020c90782a0a6434a842704489892212243e5531f82b619dc0fb531d8bee186a98dc67903e94c662f6864aa62f094c91a920f053d4c561be83a0a62716d428953118a661432987c6c7049d4c36111817ea6170cfc1b6530188c611942139300a61315ac054530781ce00f403e53058cea1f2a981c3ab08c94c061c2841ca5ff10cc19052fd88a6039297dc33d044a4ab28b2c22522c9213e12a82eb109e09d297cc5f723ed4bde440884a8797046c0c343c787960f1c3c152f586521bc43b48756a2cb0d2c8b252f38b6a142a959c30725654bc61b98406a5df0eac22e4f158cea1872784cf090de63c52976c5a90a154bae1c9885d110a11b2974c81f05494b9e0b58019a2de0062972c0fd123d4b8e11381aaa5c311f43e552df8952138296ec7fd107608d22e7c88d0b9d485e4469216a5b705ac41781baa5b312a428952d78b6e4b56254850ca5a70d2c3af52d180660602967c49f09e94b3611092cb823605fa918c32724620baa964c34b08c54b1e26786e0a58b1fec03e52c383fe00fc94752c18202160c05c52b3808e0954053927f05d54a8e445846ea54312b43c1529b8696119294cc6c90f954a56433885a909f20fc427528d91d21ae2921c329247b03ac023830b122548e608585de87ab0f540c052338bda12e4306522581d60ca4023825306160a7c42192139006029a491c3e1049d247e8aa85e487ab1e941e743cd879a1dfc1ea491d85fe15ac05c491ba47a13d243ec21110f9244e04b92329013025c404490b812e490a484c06d25291f8603787e0920f080491242e981360ba2481c0972519240610092b291ff080494d48fd8402484a47dc593254123de04b92a291eb0cbc91c408180d2020203ec06900f9020e034808280ff01a403f41b9813206e214fc06d053d02ae04b80aa85d7026c17541bb813206ea0dec099037913d603784f4814f025c0534555813a1552279c06f09e513e603784f889ef01bc27b42a580da0a92151c06d054505be035816e82d701ac0b5416d80d605b20b4c06b02d1154e04e85528153025c05448ef9226241a475c91311dd232648988c89147244c451486b922621aa413c913104d22c648f88b08fcb242c3f2483f921620fa446c91b25311f7e48d87de911722344454877911a21da432c88d10c9169647585a491d323ac47448d791d6235a465c8eb1195230647588c0809f240402748f1920223c2459c9011165229648088a48fcf248c3f34881910223fa470c88111ed237e44088e09173220445c48dd91be23f245ac8df11e9224647d88dc907723ec41d47e3923a1f8a41ec91d11211fbe48e883c8ef724243bd47e792061dea2d2c8b50b49013e3f7804e80331f9c00c47e58fca00623f1c7e300311f7e3ef8018a51f03bc034928e915301b44545221822a01ac91051b58cee46d2089c1ff02254afe3ce87bea317028c8c5431781460c5a2b4c0a50ad102e604f80b8856301d415842fd81460bf28a3c0a3228d143603b850c82ff01cc0bf418580e606120c3c073030d024e0388092830701cc0c1418180e60602287c0770a1d144603b85108a1701dc2855169895e45a2894c07522514af60398215033e05fa947d28f00f9211e10a80730332211a089c09902254aee2c185e0a5731f743e5524b81e2492a0f9c42b063907c60f987c903e14a2624787caa40f1e743dd4905841201b41d9928890fb21f492a816f0d1a208424d844c90fb1a2c34489050899144e03b851290f31abc35888518bfe198a418c8511061126e46f887c88970ccc03682090896126c90348458f8a1f2424a449b908a242c43c449389361f1c24952b7841a1ffa457c881115d20ae48d882a90130ca407592070606202295ac5ad0b114ace088818b02d14ac608e8038a55f05c409651538a0a190242ac05722a5031e063876b10a90a8603682a0902320440634113822606e2956c10d0b560392921d2430155)) (q (ReplayFast.packedGroup 6 0x46fc3264f9b80ee18f27b7cf991f361bc47b7527f860649fa9e7c5251f214f3602f815aa4ff029c93f9284a7971c2c15853c98fae1f2a9e3c207022a06e2984c0e7007a1b1c98485dea78b028c1a180e4a78704a48fd521380fa484c3fc480f80d6203a9e0c207037220bc0b553bf80c600e29dec37f08bd4eee3d18782a773168437784f486bb1dac1ae53b78436048c0c353b58b6a14424b3c5af12cd4ece1be843107454ec6209918aa75f03fc05c53ada32a221a9ccc49703ce1f2a9c7c44f070a105a8f7c44523dd4d9e33c80b703f54bee97d849ca6cb16e48ab535fa2721f3a97dd2fb0db14d762f5860ea1e317ac87853578d0649ac9aac6bb221723a449450f1a4d6183c83cc8bf124d40be33986d295c30fec8b04add82960e8a566c28307412aee3ec87ca955319bc30d45798bfe197a2bac5790aea2b843998add0dc2133c9b34a8f86861192539c5f90c350c5e1a2831694bb16e43af49fb8202178a4cbc7d907fa1efa2bcc57515c215e439a86e092cf12bc28648d58e6a1eea2bcd35d0af2136454748b3816e0c8a2bcd35d26aa265c459812f14ba15e4566938f26be158455d45798af215d457087d7229522ce46a8a5d12ce22cc566809713f644d456e85cb1e2e15ec2ee49fb91aa29744598acd013a4d7c53985c30bba442a46aca5d12ce2a3c46a85790aea2b8404e809b13f612e45398aa920f2162c18c87350dd12aa652e8967151e15e445988d5086627ec25c8a73016e16342d385e5021607ea4fdca5d11662b3404e809721e23c1c56e85cb21e615f42ee48d594ba259c55488d5205e1b8452e88b3159a025c031935726be15fc2bd89fb1e2d4d7e04e80971e26160c4fd910aa6af29744b388b3159a027404b8a7309c2170c2558f132216477e08080b8a05f027404b8ec9205e1ba489ac05d0afe2b9625584e0955309bc37188d58aea1cd457048b394ba259c54785790aea2b843eb87cb08664d5a2bcc5790ce62b322bcd365013a025c46a88b315522aec3358a730b8612e42bc4aa991a2239457286810d7227ee2e58adc92cf4d7c9c58abb15ca027404b86230c3a17a42fb91df1552234c46b88d10f221a2c464892911ca18cc3e98967159a1aa435c910d1e36170c2bf8a7292cf1df42ba8ae10fae1efc2ba8ae1226a259c0b283e913f544d62ba8ae115ca44d41fe939913f54e4634086baa71719a42fc861ca6c70dfc20e535b8d16194a458c5eb117a18322bac57515ca4e2c487890d117a234489c88b1159a4d8c9ad8a7327222aec9d68a8f274615842f487410e7a0d143af85ad0c1a12d48c353ada3be4eb29c8c099013a4d1c3288a8f0bd24eb29bfc5f90c414d4621d840a943b0a441d348b1a6ba4d5c04e938b121e234404c857511624ebc5479347157619ac48b88e9117a21c404d9351016e4ec49bf939114394ec633580b7039207e29d1c66b0f0e158432e93a30e794ebe5728099013a025c8ef9375157619a431084b509a6136452e8a730b8615e29d6c4d90c414eae3d28644a75317dc30f53a789a6188a9d2c42905160ea29d1c74b0cf61f3a9d0c37108820ee29cfc6e30dc2018c25684e0a71b17dc30e4a3f88521f2a4e4c429074524e626c86e68aeb04bc2ba8acd147e272449c8a1d271a4e0e439919524e124e63398939012a026404b809b084e1f2c56e87450e8e29cc9c18996a6f31e940bb83d0947f28fc55d812f02b24e3c547536985ea45ca51fc575159a04bc5728787147e17a42fc8a8f0c1e22ec460913924a2245c3d5938d143a4e7c3e8876115b928fe2ba8acd0cce04bc51f865d26d22b7251fc66715ca1e1c33d9379124a1f4c9d08a1d087628fc8c6c7db23194e86572867b0f0e4de449287d3273f10d43338ae5084e072420c83850f9627ec3ed9399888228fa9bcc69d0d3e199c42e8871271a28740e49378a71b2b9404c809b081a497c205837313f610d421d89c9147e0f6421887db2703092424b5379927202542139381083210741a180e526da464c0fb8a73015a4de29c0c36f06fe4e029bec435083115d69c68a8f025e4e1c0978575271a2a3c9cc938f15761ae433d938b121e21c445e860f0ef24df29cec66b0ac219729bec09901364df29cdc66d26954e669c78abb15ca17a42ff860f155222f43419396a71b15d4572938d0bf2477c55d88d10d024e5e47286b8a72b1e940bb863ea71b15d40978ae50f0e19dc0ac89c90f5e243c48b885d11d249c435c8a1d0cf61a0455d934b8392197a327c4d30dc115d62ba8a8f025e2b943c38099013a4d2c3d5890f121a21744689139271a193c3e98abb086a05644e49271143a109c0e4841906de0e529c6c575151e23448ef885d025e2b9433d8681157619a432f8159039227249388a1ca69715d4547809726962aec9c6867b0d6e19a42fc865f03b6074c761538d95ca1e1c9c687aea6972b943c38099013a1a049a5864ea72719dc30d538d921a44e43e7876715b94dd6340864ea3bf026404e85e90bf24dd22bac5bb025e4e3c55d91df11ca22f430a84b50aea461c53951df825e4e3c55d91df27194e3e04c809d268e472e2f691cb11a5477e097938f143a2b943c391df0132026c43888bd0c1e4e463bc840ca71f19b435b822715ca1e1c21381c903ee01643d7812f15ca1e1c49c8095121e243445e91390c1e18543e985e9086a) (q (ReplayFast.packedGroup 6 0x25a431280770346440c8778fff00e601dc7ca820100ea414c01486df205a010491a82530fee1fe440c87ef11fe05b413a800d022a0ecc17f89071f9a435c19793b120ed394623290d694eb17c43f5c07100ee3a622f8c5bd0b9a172c794851d0a3e145c57487b1121e243448b88bd2272219c4748a75152645fc30a860d0d761dcc3bc85f10bde207c3f5818b292e25a23f5c93b00ea01cc03880671ca22bbc3e987cf04060ccc37d87eb09f1525e0c4893b0402203c0b58823113e13e41fc83e729be27f414e949694eb172c2e18a750a2e147c03884d91d2d53be23d824ea9db094ca4554eb88764792a74c0d9004e52148fd54e781b6036423a8464a86750cc3d854e583161aeaa71c0d90196062412782a4a9c342a474154df9472172c521534187d252da003c017000e4d02a57c427295d20f625e883d0ff153762f591dc854b01cc03882a4a9b7058c0af921aa153147c29290a8912f225c054544f8f3e0f94a2754d982ca3e92a6bc1370c29535603b80711d46147c88054d380ee01cc28f8f95031e3ffaa68c5cb12d1533e91a87f7053a2232975c37125d5530606c807700e63e7c87d83b30df6438494d91149e533ca4a604e4b81ba036403b80730d62392c35754cd886a0f5aa65c07500e601c473a8f71031e3f7aa63c0dd0196531aa64c07700e617dc32054c78e661792a60d4c107f601d482e80731f4a5314a6080db01b2032ca63824f2012063c1f489470766119487354c787fe5302a62c0711d45530e1179008a9833ca4864511d81ba032c2f291109e631ce43e04f2981ba036403b80730d621abc3ce8e4b8bfe190240fc0711d0d0a96152881f1c9601cc038818b1ca9207e03982a500e2398a152c2a5031e064479442a59e6206347b0416f854a207c0b75109831e3fd2831c0d9019610b41275061a20e418482a86ef20c5441e88e91070de2442288ec6f30df64472a5fc74d12d152f603b80750f361c52a5dc077216d52e63e9928da51a24a2a5bc0db01b201d403983cd0f3e0f4ca27838508c552d622091c3296711b4a58c88b12554d9e2199366a95f19b40e481f4a9530dc409b94a8a95b21741ca54aba9264642a54c395232a239aa53c7cb0cee529633c84e0a94710c48a454a18cda1f2aa4fc07700e601c47bd8e83031e3fb2a4ec96512a213b44ac549b85221b9aa4cc07500e60df41e95497887a0edaa4ac07700ea1c52a49d19711c5524606e80cb0bc9523e2f5948d23324642a46c13726b9522e19489088fc31f841505489a37611baa43c129023e07d293fc66d03f5237612988ad866a0a82455d39302b5214e02880fb012520ce44988aa900f16dc28647578eb61c3a32bc57f080b12ac2b442e98cae47ea0dcc5550eae23744564013880a0c0c17481b9000a004c93f42e99066488c429880705d2001c0535485884e452294ec211066e4a7293fc32724fd520e103811502dd5206035820f102551fe06580c90956018401c419983320602a3ec20d02dd1566335855926714b6e103811503164b6aa3dc4df00be1b9aa3cc22f1bb74dbc3d84c0f9bb61d246075477886607dc99f811d23f54e3e210938e849b01cc038824d035551d621087caa8e71e243d554718bee51be3d28782a2e31f6c8b8546d8f3e0fa43df546b8f4a18faa11c7730eea508aa34c6730da94ece1ee93b2a8cf085c9e2546587f6513aa31c1f703ea016405c43178e820c5c39e54618ac2162a572c6e30dc2018c572545f85de1cfaa2ec7a50c75516e3e2855b0b115166340864aa8af10cc05b831ea8ab131426b8038a8a7110423754518f36513e3ec87bca89b21741cb5417813e028ca0b544b85060ea2a24c4d30a95511e8cb8632a88b1df43df54438e521b82a20c0a5014219b4330543f8946486aa09c0d70192029404f9412a87b1f6439c87bca877175c36c54398cf21622a1bc74b0fa150d614586e2a867243c42e9270a86349841ca5387a70e1aeaa15c42d013e0284a1551538f42454aa17c66f271950b6222913e9dd30c1c1808ee8a02f243c42e92689d8f3b1c1819016a85719cc12481f6a85317b43075427814a0284334941aa3531e648d454258bda04dca11c60f28430e54a0fc86511854c7e04f802d003a028498f81f0a83b027c051831ea83717e43315419813e028c190541785060c82a0ac78d282946768ce8926a82b0ee43d787f31231504e2f28588a8231a04326540f814a0284428540d807a01fc94588f6a817090424b5409813e0284339824303ed46f63c68379086e46f2a03c0a501461d02a02c7f10c1d500e3ce94018fb21efa9ffc05d01710c4642e831107314ff61358782a7f7234447286baa7f310cc8ef53f78d6203342f153f5821a178a9f9c06d04a61f7a988c4a92621166e04e859b11194fc6199821124814fbe1298272a7db053c1d453eb81fe0c5405c53e98f1e1f429f3c10927cb086407253e3a15e149486153e18b6e1442189c33906264f7e13182fca7bb0454103806b101a490492a87e324b213bc1524f459df601147a253d388de2214443885d122244b202ac05501254ef69e9821708be10049de843108ca0d0c20e81d305160e9a9edc74718314f663a68db6924324844864f9b80e63e6a9a5c5ff26954f5e9e280e5014210729ead36f22614f4e10b824f0ce61f5c22f84270f954cf699e84f2a7a3) (ReplayFast.packedGroup 6 0x3c4e96e807c9ca301342428f4b0ad615eca89858305fe3f6c728809d1e25544e7a5857b01b600a421395129fb70ca42b5857b1ca23be47618f13059e16644838ec89ca30ca4078807300ce00f405588050ff6496403e94f5031e0b3c7ed82531216058c14f47fd8b7e1f2a242c3b10df201342df848500ee145487d852521de5474a8f44858df20134a9285bf01b201dc03a80730d861b1c85a8f9520a63ffc077818f04021ff488187cb090a424c19488fd254e0eac86b847525361c4c88286f10ed22b6a242c077090a0b1c816804100ee01d482980db019601f43fc87ef06da094c450c2ff04e91ff6026807300ee3e5437c95250d8e3ffc0c780ef216a203445090ef008601f403980771f2a1b1c7ff8201031e03bc03a905301b603643fe883b046e11a416a909311fa11ac1d58e5091431c6403980771f2a1be402695250d8e3ffc0c780ef00ea414c85a85bb096a0b3c295902d11420104129923510ba1fe43f782d5212623f48d5830d04e554ae5168355152554a657483551491549e173912aaa4b01dc88045bf80ee16fca6a90b52a461b14880552380ee53a416a9092a9ab147c290893f0d8a444ca8290c2927f432488c82d5212d16fe28a80dd019601d4039806701e216fc28f851b0a4224fc90490c921ea44447d29119059e1b342f09033201215ac2c180410402242c78d52098fb6036c06c80730d921b148028f9f11fa0eac1d9846521c124fe82e86c520ad16fe03b90b52a1216fc03b9101205a1b1416794e89277083495345bfa1b21f5c3ed80770b7e548c129832901e223f49048907127a24fc49d872124ee44ec8e150d980ee01cc7ca45bf8fae1f6c2df952521b2290c524872129a9549603b9523a2021b247ff50d98fb6036c06c807700e611ac86c8465075623f47ca50d9a1aa1b1486c54d59486292452592770f0e1d3c89d87ce8b7f1f5c3ed80770a5253542cb85bf0d922bbc5218ae91ffe11ac89f404d8df20ec403b8071009a3a6440f807700e245dca6285151d3e3a9428b85931d2e54741678e712a3e01d40388e7504a63a940398e5b01b6036403387db0fae1b2416a8e671cfa080407b832924123a4423283ab053e4964920893d127e24ec3b5913ea4130ca41008067076611ac14f8933241154864909276aa3f543c36c551d8056006c30c95158ce21382026c0711d0e145406e80cb009a178242bc7ef10ad3d2e28a8f4a809b1be41d894c50d8e01dc03a807300e2019c2b595152a363a6472d8e751cce39c474b8201009a146475282d51cfa03d48a8890b03da391a485c32904a60c2c48580ab09d6201492c82a0aa370b3c37055158df253148a884272a2954663c69517a49a46aaa8ac6f9298a15ec8a880db005210cca89c2fd0e81543e0f287caa9ff07241c28418a6bf252488ed26124e11bf696e92348df353fc406851501ba036437c935f0a3e148437e8acb2a021ac488e46fd8a2a01d437e949120ad4d7e9af851501ba032c03b80711d4a17948bb535f8df253fc40680dd01b201d403887191d4639d437e8acb2a021ac237ecf2915aa1bf437d87ab121a4d7c56b46f9a9fe145406e80cb00e2544ca878e970a2e1be2a87c80d1e522b5454480712a26145403b84b5292245dca875513901a3ca456a94ff0a361484544950fa93a1ec2a7fc80d2a1e53faa88c0d9019601dc0d1824f03c611a49218f0aaa1f16ec06e80db00ee01c474c90b529d21cac16a8acf21261dac3af9104aa1b243ca85c85d2355542603b807520a553a687d85292205527648788bd0c290ec603b83b11e9948fe2c181f0876353cc2908f5729e614541d894912423147c7a843b18a2a53cc28d851f07623d547a8807300e21b1c7958f330356063c395949c9e97037406585e087633d54a17869b07623d421dad21111fd0ec6015801b0d8a1b1c7a584e10b0653a40f8425f84be09743f340158df60cd4920923f09f2005425384a524aa0ed41d887ab29fb1f9c48654f380e23932a6dc07100e64b8a406c6b502da53cc28a80dd019601c437cc5e51d3d045e1948067101a204ca4587e324161bf437c811702320a7c3f394db121a1eac4b754f3a9fa1c640b694f129e5541e19992a6aa0b0b5484a54f985420eaca6054f3a9fa53e4a79816d0a2a3ca406e80cb00ea179482b82cf2062010412982d5212a03c4194950312de01f498b83f907ce1fdca60921f0541540e03a9057065201cc7cf80d9019606240c79005049e078c234923d1e2d53fe28a94feaa031e84a6454ff81ba032c03b94fea9fb05b428a80dd019601dca7e94ff8bca43eaa7ec52102da145406e80cb0bca444aa7dc85d073153e60b6851529223d42a79c16d0a2a037406594f2a9ef42d429090caa9eb3dfc0c78ff2a9e7179486154f1a3061ec2a6fc51b215917c628a949082db01dc2f8816d2169419e833830320fd534e2bf81f0a5131fc48bf416d82da037406c86b129a905b653a816d0312537ca6980d90196418c12781e72511537e0b68a750be201dc03994df031a3e52a6fc5f129a301dc7a65497831e3caa0b6ca750be2170c2e6816d29a2525c292807721dd525e29480772206189436f807700e601c47ca8f4d035640b401f8111246a1fdc3fc8819100605ac1038fcd03aa02a478550778f0e1f3a2dec5610e7905b653a85250a5217c42de85cd0b96)))) (q (q (ReplayFast.packedGroup 6 0xac00d857b0d5a4e2c270493ba1b2063401f80772a12492c3fc87ef059e40b47858253061609d22cdc20f0b35029e1858253065248f40538469100a20fc92c93ef053e0e441d58400814f0c2c053482b865203c449d41bd83fe1fac00a8077037a3ce2344c35508e506f62f886c70d963d2c48f80770a2a036c06c807500e6019c99d80f11f2a414c0c6811124960ca43fb881910564cc486b949122aa1b1c0eb91011f9a082c04c9221111a05ac1d5868908ba100c0de4f5b858e1b8a79cd0ef0a4a43ea48fc2d500ee1454a74891f08663ce248fc0dd0196247a79cc48b01b6032c1b646fda9d2160c37e41ff83fe01dc7ff4f13841a541a0ffc07700e607fc78982011f293c4e03b90fb0fd600540c880ef007e05b4789413b8c1604ea0b6c6b502d93c1e100928e9217492c1949202918b1e2c4628630881f036c06c840f08b907fe06d80d900ee01cc485820103fe080c7bd8f5b1f0e3c1c23a840f08c53c1e485820100e601dc1028f9722a217c2485c51501ba032c2f287eb002a0644077803f12164b1441c490b8d6a1fac00a819101de08d20b6c6b702d902a607480a8920f3e6c557481f8cee4e323ffc02b003619bca8a47e980ee01d43d087148da31d1453646c3876623f2055c30b0155186634988df104516fe53687451555139e3f485d0891b1d3422093e886af0364013842723f5045e4618865073101363308649153d005600a8673009901ee3f8860c809b013400a851501ba032c33c85de809b0054026851500ee00ac00d86f90b7e01ec3f590fb0a4a43bc30c94a480f719cc0f384850cf63e6c03a80730d86147c82b8f9f200a063c8089504802b013433d8f9b00ea01cc038848d002a1be42df807b0fd6167c2428e7d1d3e396c73a80f9065218b449a82cf290239c49058253053e0eac1d98e91022e40d4367411781b2032c36181a329dd01ee37c807b00ee53a4a84867b00e643ec8498f9501e61654194820f059e40b402081172a223ffc35b8937120d045e03b80670da2078c785809706164a7a03dc6f90cf63e6c03a80730b3e0ec4290851f20ae3e7c84a82cf041e18b40789011206224d40c4807b04a6540ca4586cf09ce1ee408b4015891a013433d851501ba032c0398067002a0d5c2f887ff0a3614849088f071e563ddc7c88fa7103e03c416791551ed617847b280410ad6160c102890b1d593c1e28a804d091a00541ab85f10ffe146c29092110cf63e6c7838f572132207c8089155031e402a783c04d0ffe18b428a848d002a0d5c2f8851b0a42484433d8f9b1e0e3d04808818f059e3ccc79c9155086607a44c7830b1d4d3c1e316820f0a2a146c33d8f9b01ba032c033881f0bc22aac2b58f75212203c4808807b031e0b3c7fe902b25ca242c78352118cf63e6c06e80cb00ea01cc79e8f71209e417c40f862d24211ffe03b807520a601dc0398f95091a01dc3ff9092a42317847ba8aaa8fff013400a85f10cf601dc3ff818f1e9a3ffc40f91548fff0ca400a80f1009a083c2f8867b0ffe4a9c1d580771e9a435c40f87cb206b036c06c87db08c940462cf8067041e18b449a8fdb81e20ca4446880f0fee001403e4357802a01dca7b848d00ea01c485a851b215e1b7c16d401580e23a1c2f894f3091a013433d807700e601c440f8e7d1d32396c2cf820f0c5a3f6c7cd807115561c6449a80751cea01cc72d80771d32019c3e58f4b22aa1ee45188e67155e2ac41ab846b002a44fa7edc04d00ee01c474c867b29e6207c3e587d71fb53dd6167858306461d1c4c7481f8f8e207a7a5c7db0f96121c369448d80e21234726848d29a214847ab82d51e8516fe03b94f324223d32246c04d091a3d2c2df86f89e971f1c33d851501ba032c2f2881f83ca1b4a246c04d00e2123474386f90a2a037406580770bca42d437c867b1f3601cc0388f7f0c5a45540d894f512b11be603b881f216a147c861448d891a16fa242c3b1090912363e5848d0a2a037406d80cb00e60b542f285e1058e0db43eb86cd0ad60bfc7ba8fdb0df214842c1900b1f4e40d47a58f1c9fb7013433d8f9b00e601c472d8ea50c5a3f6a7bac0cb0a2a03742f0807700e23dd474c4fdb95561c845574f758ad601dc03986fd0b0640b47ff8f951e163d2e077818f008248d494580aa8dfb43bc29391028df3146c29090f68d8719ec7cd807300e2399c74f8e5b0d6e18b455145bf869a0b5424283b12a45121603b807122ee3a921d8c51f0a42444a026c51507621be402684850a3e146c36186fd0a2a147c28d86c30b7e036c06587cb086610b41b64e5180822036077818f04023c4a3fed0af05aa43da361d51d21ea1b0c87946fd809a0ec437c85bf0ffa1bf40f286d88dfb0ec437c804d090a1ff428d807500e6079437e8ffd215e3e44827909101de063c10088fd06524a9c1d594e721a5202612d89088dfb0ec437c804d090a1ff40f2852100ee01d403986fd29ee402c82f8fa7213203bc0c7820111fa0ca495383ab29ce43a237ec3b10df201343fe81e500e61bf47b28f7f1eee03bc1678f6b008210cc213807303da3ab403a8f710652036c06c80670052077417e8f5d1eea07fc404801307563e2c216845c8dfb0ec402681e5101a39448428fe9059e03bc0c782010dfa4062728c3b1009a0794406807501e2394481e8fdf29960b3c10086fd2021) (q (ReplayFast.packedGroup 6 0x1d4039807100ce07a40d5892d06620a641518959285e1a6c4aa897112ba17b430688bb119e192c32685990946081c0b5881b104620b43f1889f09f21e3c36e825f0fce3f7c1bd811285470054026818d037a01c4097807303d206ac49685210a3601d403384e90546413c3fe8ffd212203bc100890a854706f427484ed02da0054026818d00e204bc03981e9035624b428a852100fa01d403381ff0be23b0c8058fdf01ce0b547f4924b06521fdc90f888d02ce0a8a2f8c6b5007e203214cc515037a146c00a812f21ea3ce40ff8298866319ec3168f9b12b107a60b68515037a013400a818d022204bc3638f9b06623ce40ff81e912b218b414c433182da1b1c7cd8015009a06340de85210a3601d482790f50ffa404484841e9802a04bc0b6824d0d8e3e6c11386b50a2a06f4026818d0a42044403e80671e7207fc14c820f0b3e18b437e81e9126a28c441188df0f621a4c34b8919111611bc2398441088610ec078887c853306f42908015007e01f403a911920ba3c6c886893f012e128c92587f727e60b3c81941e98c5a03a20b6c015009a06340de807d02da07a433d862d1f3603a44ac41e9837a05b40f4804d002a063428f811100fa04bc03a807300e23ca44b781ab044e1afc476888b0be2121482b83f914920b5484a924b0fee2064998846e83d32b540f48f2882db145406e80cb0bca05b20f4c67b0c5a3e6c551416d802a01340c681bd0a42147c03e807700e612140b6863d0cf653c40f48960827701cc03b863d01ba036409d41e980ea415c1fc83e70e5627d4a608aca82db06f4026851f090a14840b684ed0c5a18bc3d5891711d21ae43958aca82db0054026818d037a148428f812f00e601c455189590f6206ac48b822711d21b0209dd38b0d5d03a61ff8aae815304bc0f8404d802a04440de812f0a2a01cc038804d0276399c0d5820101d2164c27584e90b323a7c4b2895902d63a74a80881b1e7225544018e970972012c4a980a90afa391a074c04d00e200540978073027606ac4968e6700ea39d403e81bd0a2a0374065806701d20eac1d98e9102da07a475285191d2e3ce40ff8e9d1c8e128c14c856b0bbe4cfc0f88475081d05b60388015025e01cc0d58e67037a145474f851702da3a5c4b087ff206a1b620f4c20100ea01c473a80dd0196019c16a8e7d065203d4408883b0bca036c06c86b5046e11a423240e9925a080403881110a2a019c4a381e9245203dc07480f51d3e391c73e81ff1d2e146416a8ea483d301d40388e75065239f416a8ea512d20fa4390896e8277013403e81bd002a145403881e9090a3a7c28b85931d2e1fac36587f906620444038806702d248a440d8097013a000c40b8e471d3a15fc09d43318a2a01c40de81e91d3e145c74b87e50ffe081c72f81d706611b2e03881bd03d23a7c03e8015022201342c986cb00ea39d406d80d907560ecc2328e908fcb0364038801500fa044402681bd03d2121474f859310023a4436580db260601f40de81e9090a01c474f8015022201342c986cb0ff2036406587e5049e1fac0339229041e29d41f389f48fd701d40388e7506521faa3fcc0710ff1200603887e500ea39d403383330766083491487f981f21fae16a8e7c8fcb025c04c8e4703aa397a365c07500e239d4033848b08f639f4748832901f20ecc1069229125a0f8c49741e9809a06f428a80dd019607a42f2448791d222220f4c0710d8e3e6c751862d04862562026c07100fa06f400a812f0a2a036406581890316399c0268e970a2e3a7c0f4824f0d9a1b2c36386231f363a8c3168a7f097204dc53694a3137907a624784870492037406591490bbd013603880150316399c0c4807d0a2a0364065802b003601341279063091e529a026c515002a01f4038818b1cce1ffc026848f090e1f2a026c5150ffe06f40388015025e062c733804d1d3e07a4198c1bd00e23a7c2c9807722ee121403a8e75002a044403e87cb05aa1ee43648e7d1f363a8c19480f9041e18b45558935155e2ac43b59255076644fa0f4c59300ea01c473a811101b60364033802903d2075c21984271c8e397c17e8097008a03b41038e79065e096c19893dd25de3a42026c0711e723a74a4887ff0d8e45547cd8ea30c5a075c0268e5e80fb0054038807d0df2063474346f980e63dfa2cdc3b313d50a6602280970222080405480e9100a200440e87e5111a0a640b4407d80e201f474341ff81ba032c95d407d80fa039c0de851b0a2a037406586f90bc23be42c190ae80fb005401f807d0df207fc2cd80731efe01c40de8015025e145403981af29221b1c7cd90c90c5a25622cdc7f710321fe400a803f037a04bc28a807500e601c403381a9125a1fac7f98f7f207a3ce44808201022242fc2cc84a30b351fae0388015025e01cc0d4892d0fee20643fc81bd0a3e00fc03a80671fe23df481d8901040204440b584e509d2166e2cd87e28dfb083c316816a8b370a6444641ff837a146c85741bd80ee42d40ff87eb00ee247c84981bd03fe00543f5803f00ee43640c6859b0dfa542492587f90fde0b3c8168253061a09d209dc02b003604ec27046fd80ee145406e80cb00361bf4a7485df27f245522cdd0d9025e145403b893b29d23c2c79c818d01e20374065807700ea019c82990f90652492c3fb87f910064c242cd91009e73) (ReplayFast.packedGroup 6 0x47a2a9fc1370c1d54f609b92e4aa270abca89553b826e3e4245ad4210c29227645a889caa731a0c3e755378f3e0f941e7553589da1c7ca9a87aea05f09bc25a902eaa6b245447886fea6c3089c9b052c591d2232c4608791258954cea8f830d08d94b162f58683258954c61c2952f8f460f4a994c5eb265246aaa96c9670c7554962ff945ca4db49b4898526386e2498aa91d4212919547e1b8839291d719b421388eaaa3b16cc072551588420e142278418aa271e8c4065423869a0c727c8d4231f21544630381cf0cbd473634191ccaa131e8438752a3a54624aaa82c2870639540e25590d8aa03005452c526d86e249b2a7dc46b0f9a2932a7cc5a70bc91c5e3cd8716a9ef1e8438b5235885648d2972d2e50f5d53d6052912f0c36187425594f3828a00e2a78c76508d947868f087b0a9df1a2c32554e981c211922f3c6bb0bce1eaa958c0a50c36187425592b0a6931e1c9a454e787c20f32a6ac43727a9534600a8a68a99700545334a27802a289aa60c44127a9529e1a194a5843a118aa45c8d1272d52060da934ea8ef00d4011815aa8e751cc6445461806647eaa0bc137072f0dc41cb53f7886602dc81a53f3844e11ba9f8c60100714a4694887aea7df04dc8f953dd82ee18f29e5c77907254f063c984410fa14ef611c80e4a76724a43e751ada35a4bc29adc43b24ee4684978534ba4e2478493b533d89561b828eac71b25de4754493533ba35e1f4299bc4cf28854cd63a6871b227d4cce38c87b09f231ebc487885d117a3e42994d41f0c1d4c5e08585e4a6131cac37052ed8e4e4bb28e5d1cb25b94c0e39386e0a06b0d9481a52ef8f1e1d343e752ed8f361c3a6f2c6810d063792972d4fb121d4b762f69458a58b183431885170d714b0e01c838d0cb7180c3c143b18762196a8d1d4592346183295dc6812a414a9e239927d0f594a969f18e8692270cac489529fa32a234a92dc3690645495606f824ea4974d3c8d69268924324843d7523586ca0c8a910c5d70d9d484e3968710a423133c37352098e561b8a268c4d10b19480e4618865235547fe26e91ef85261b9a8eac91124ed45de3a693e8a28f084c072510d89ba163287cc6f30df9436614386e6a1230f8c1e6504f802a26ca81dc2870dc540d61438322a05f045c30a4a53802a294a815c0910355404639b86e89ffb0d9c1914ff1888a497c7efd2810fa13e767998f510d6e3d527c8d1d50c1d3df63a6859d8d061bf20dcc59d03713dd6339947680270cac0094ee98f2647ba489c0eb12253b1e7748ec686bb03e41ae4f5d80da4fc27adc5ab27ed3d2e2d093369e7316dc99440ab808e02aa74ec66b28c139e6121902e9ceb04549e04e5f8be64d6a481c191258500f601e8902920319b448048198cd220621abc21f06ad2b762188adc827750bc09d4ae18cf24a920ccc215033129d61a493ca94db11048e1493f8cda4d2a49dc3ed274923de07388f690030dfc400412b843e04aa49ac42f282d24be3eb92be923f052c9d9490b87fa500a1a0c341228d24060e4866091d7072446fc65f0f021072456c09901364d3a446c5b910fb0d14072483b8b8e1ae2411c24928d120660e48700902f1c9c3dd480d870a0f3a405c73915c120163c887ce9003108c20b40039016000c008933c8fff03c400347fd8f020f4a3fcc47b27791f861bf84230831001e00387e08feb089435747eb8bd618d23f2c66f0c391e563ca878b0f2239021d8c3b122ed196e75283b1876253a2174c03d0cb504ae09582e8853f094c199829e8e0317e432f46fd8f0e47fc3e746dd89524bb2365c1070a86024a32dc0e72425103e095865b23f50d5e2d886590d5d082e091925a83ff157c39e41e982360ef499a41bd84c20ac2054c2f50639029e3a687d1124e21ac47583b70eee1c0203ec0570a82024a026c6fb115900560398515037a0134365851f1f3e52440398075009a06f400a807d0d963dc428a80710a3e3e7c28d8f910a423e9c16a8f7703fe3ab4073803f025e07a47d286c722a206ac7b282cf03224ccc7b5842d01523e2c05383e9081d07a628a80730d96146c7c887ff0a3e3e7c0ff812f0cf607a436987c7267d07a628a86cb00e6147c7cf851b1f221ffc33d8f9b00ea3dc42908fa705aa3ddc0ff8ead01ce04bc79c8f9d007e45541678f6b061607a421981d7014e263c7ae86610e5e13b43248ab883d301cc03a86cb1ee214847d3851b1f220b3c7b582530cf63e6c28a851f1f3e0b547bb832903fe3ab4073812f1e723e742518599013a00fc033818924961fdc44681e904164e2c1ab8f5c8d9701cc0388e5a849b19e40fd41e980ce487c15086eb09da093449a87df07e604cc0f446978cea1882317c5ed0c1917c647286c089d31fd43e7448590860a7a1bdc6470d550cc616a8f5a8547080407a880e8533036c06583f906d901ee3d885ed00f5093653f84ed151907a64de84ed138d05b63048782809b005403e81bd025e01d4026851f031a05b40f4848520ae0a6412682d5212a03c492583290fee487c1679031262e094ca7c42998a2a05b40de804d0a3e146c0f490f30ffe01d482b8485002a063403e833122220a6436c950500ea415c0c6811101e2492c19487f71032487c16793312062438498b825308f653e214cc1bd0a3e4824a6a41e982da0054026818d037a146c01f8111025e))) (q (ReplayFast.packedGroup 6 0x3252b50c2430dad327e9e08c9f0fa15a6eb4d8f8aad3f171488f569da14642142358ff29bdb10ec2034b27886e2c9a6f3cde70d1637b2b4dc18d1d212d4e5a98b5b0d162d52b4ccb610cfa2d62001c06f00055a5e6818445194d5a562208c9f8876327ab49ccd51a5244ac6b1569182fa4eaab47c43b080e4a043ea568d90d6249a08fc11f02421e0ab45c13723995a2606880e1049d4ef610c86b0847f08fc9de5687843207d2b42c6790b155a0e336865cad030fac1e7567fa4d210ec8d6567d849e07c2b3dc441183d286650c8683142959e680b9276aa071d042d982872a0559de0928640aceb4a7c9345673887645dab38c07301b2118c1e6566f815a07dab36d36d01ca02b47ba566b8c0e197a70bc7891c2d540e21986e3063a1cac8ab5495983a111461748df88660bd439f802b292a072433688df08360d2c1129300a92b5254a81566798c2170c629549585ea10cc05b8287064100ae17a873f0e8216cc052966700561dfcb34966b2a0659a417a87410e7e16ccb33802b0efe029421980b70cf247fca2b855f064256348ab94950e521b7c2f2858caa070bd43a0873f0b66540c2b452fd88a24bf2b35d6670866072433688df0836392c8b256698ce645c2015c0a5086645cc20b81c103921144072802b0ad252142409456accf10cc0568369063d59962da854ca61b1904986863a832b146c0ca56638f0e1e2c70d56618f0e1e3467d565fa76e07d2b2ec0151301596e0e4866285d30c2c17456598ed6139ab2bc7d728d9595606780cd08c9594e13782daaca30aa41e9564f8952143ab26c2e300aa0b72a66c7912999463e345918eac97567c3d556498bda17ac70356478fb628fab22c1651efd590e220846ca31f17cc8c7493f8d3624fa2c3c5ed0ce606d432693470cf6154436b81d50b0d590612187f8ac7f1e4493a87ceac7b52c43e8563b88824a8c9e051f58f361f5c8fa56398fae50eab1bc0d10d6558d621396338ce64f22aa3c5ed2a8d58c62ec85d301c958be33b861cac5b539489b5279844e49e2a66d197227217cc34586330fa60574a66562b83921062b14c68b26f9589e3c8816514da49d693a8632a6fb243c48688d122724df432654e5921e243448b88bd232e23a4a7249218f0e24829a4d26b2692249aa23d4471219589621381c9127e1a9c547562386e21e4c47755c18f4a5702b10c6012a99587e3409411237e470ab0ec7930f323842b0dd29507295866345864c8d2720444488692a7a31e442f9868b27a21f4ab0bc8bd26b9397e3458e5f237e29b2126c0b5049958560b284ed1f29584e1aa8f76ac230dc409b8394ac1f06d40fa5355a6aa1f4aa28c3fb28a1583633b931c9e630fd4798560b87fe1f02b04c6810d06381ab03ca6d235e547ab02c7910f26308a5a9c6810d062d4ab01d1c12c034eb41ca55ff899a557aafec0210066056aafdc5b10d55506e33b81c9283557e60978614abef19f435d55f58c7e19042da86aea84304dca1055f383ea07dc02c815aabe30dc4a1255ef826e22d2af6c0d10d6144f689e87aea69b1e2c9a655eb81c2177aaf4d3f5021a038c1b655e78e66481aaf2c127030552aea5586b8abc7042c12795e181c2178aa1bd139286d53969ae94e50c65577e1bf91fc87df0fbc56e55dd85161b92aedc6010f0557660aa8295074d55fe2e3957eabaf46e431743fd87fa4582aeac68325dd574e2e385c31b295746ada95cf80ba07e2ae6c5f30cfa4642ae5c3e90f812a3e20e8a8f083157263c78d9ea8cb1cd4a325523826e548aae3c353069e2042ae2c4b922fd570e09b9428ab830f9c8f5537987c64de2a84c5052a1156fe2828714ab7b0fe40d955bb845e11caadcc78d23e218ba8c1d1830f5d56de09b8b40ab6b07d40fc80fd017156ce010803709c150462f69410ab631324373512d918623044328917225956be2679584a93b567ca4e87aaa21b19e405a910c814f1e4c05355ad8b621ac2ad5c01512a1009605080252b2956a603881b0ab4f563420b55a58d06523aad1cf7f207a3a1c8428f4321464ade19983b3031a03c495b55a187f206c2acfc7870f1a1e2467b559d84f61b9a625c5c70b96312a8dac677029a46d49ff81f8ab37566c63d867d18e5566e341868118d9566610b81f4ab2f19dc3115473a4ee51caacac4190836028cac655938142028c20d531f8192034c127931eab231adc84a558f9ff6438435b90e6ab1b0e2c1c68038ab17028404f81f8ab13093c0fb558783ea07e407e824eab0b1cdc370558387161e0a3dec2b50f7948de0359236ab03171c2e18da8aaff170c5e8557d85961b9aabdc683251a41daaafc6772abd55e63d182af0e561c42abbc77d0f7552cea5987d0900b1a2c40255758d1641daab9c7150e2216dc2855571a7821104a59556f825e50c2ab6c4d3288555ae0da8650a9df17cca7755698e5e1ef2a28c72f28a1559e397915eaacb1cd43e051a38bda468aab1c88508e529ce3348a72a3c347841cc556182fe1912aafc14d0c455576220926a9c1f1a2c3408e0eaab708bcaa955598cea02d426d858caaaf170c35c5555870a51c2aa9d2790f5d554609791aaaa9f09ec371554d8f421e0aaa5c6690bf2018c02f8620a6fb47940da937caa930e143cf8782aa8f17cc5f347ed8fda1eb2aa2c465082d550e8c19276aa83110497551e98cf2) (q (ReplayFast.packedGroup 6 0x11c21d6d13d15ad095e03b807500e63dec1e686fb2ded020e03b80731f2a1be412b83f3138a0f9c4fa837107f228e4a808189002a29647b88ad50f1624dc03980711cb6498ca0a943104a6010421f843d025e020c0d58fa7044e1cc49488acb01e213c4a6742578df200547b8950115aa1e2c312807300e2258472d83ad1cce3d9443f80ef04ae0fb41ed839f147227d47b591370452094c020890d010244e48cb81590fee2a2490f88db0bd647cc02686332782167c34a425780e601c4a808ad512c2396c3128f710df20eb47b280ef1cce00543c58937138a44dca1892e5121a1de412b8041232e020431987f70ff6167c56b921f1eba013489e43ad80e601c472d8961002a24dc06e80d90196093c23d846907da0f842458f8b138a27d47bb83ad066603c47568f2b026e00fc544808127161fec3558fa50b3e3d72756c227025e078c0c98ead104a48f4a264f7180e601d47b8550180ea01cca808f711e5219ec7cd8aa32a0201dc03a862d20a55406a8089f50e6a4d02a80d5011e5219ec03b8f9b154618b40b2896107fe42d2a80c0db01b201cca8089610e6a4d044fa8ad707fa28e423284411f155406bb487392a015da603a80712ed227141fa82e1050601d403882e301b6032c03b80731f063dec3798acb28a20db2bb4d34113ea5da41fd8a390312032c06c824f13ea0dc406d807300e22b5c232879308824e8472b8f6310d20644a56576980ee01d4039807105c23e0c7bd826f15ae1bcc3c98acb252a514451c57678bd65016a0287aaaecb0de421b83b6a6a710949a95035885640d2910c67124410d76196835caec7062cbb15685816e5a12b52c4312d4958e63389638acb719b4b2d55d988625762411c7db104502a621280a8815703ac0554e798fae39e2b86c6672e1959ae336966aa92f108ca4b419982360662899c79f2265533e03694cea45301ac9145399885a4e6240bc79b102d246e37d891b00995d8e10096eeaac70c3c188956286d30da41b080e4aec319bc36c5421a91a0dcca10575f886658cabaec05301252b362178accaeb71b84aa79454aeb310bc3e5575780c21382baac38307454dbe9b787acac035804b6e57539e863a1c0c68f7eaea31a048e1525b815a496aba7c05d00c207c2921d08520463be4921903ca02b028404f9014ae9b027c052858aae9702840528662ae9305ecba3c6412dc618fab62d6bb2d895d161e08782acfb028404f80c901a659f2ba1c17107a55d063be877f02595cfe3bf95f4ae7b1364370530187ce59c2012c4270142028c06980d526020092b89d58d007204f40e286032e255cee3d182af2ae55ce607d80b8ae6f132c370401381d6004ab93c66d2e4d394e0c8818b1ca55cd613d82a9070e09b2b99c27b2e630aa4136572f8e121e0ab96c42d04924cfab95c67b0da52c4e21d8b12ae5308942315727ad06198c99c821f01c95c963d18714ae4717e42fe91faae4319dcac5814d263d5c7e13f86e2ae3b033c92a571b842647eab8cc1fb03ee04749e64e2380c2056a6f3ce0f1bce388ab6fd6df1b095c5e01c81c52b295c5630084b2ae2705cc09655db870a47aa957c7a52bb5385e09e92ae8f2b1e5470b57118d024df2b67c14d04861b4c0f8812b0c390a5614a96cea67710ec99d9268ae1f1a6cb8681d70da55c3634d8578ae1705349c55709860211b2ac4c4cb0bf61882a30c30125e1196e3d0865aa12f0284051841ca0cb1f1c0fd5019a8c20bf280ac0c901a65622770c73d0af62b92440c0a511013b26112841886070c0c8328eed060e4062181c30306020c2c77043039d920c0c80a503385ce4d4278dd0331e360c2c84b5707888210ec5c3570588761022b81d6bb28dd5c062d586b0adff10dc616566b838e59aaa37c5ff28dd5bf643c8660adf704bc8f0433f86720cfc39f56f986720bf2af5c0cd2bd55bde21a913eadeb408c77c830b21095bce10d8180ade3018c3705591ab223fa2a4bc37f07453cce10d812302fd393610e91fa87df0dfc1f74881895600e243fce671e66525c72647598eb2220443f56ef822205aa733ce671cb606447b24e678316063473356ed87a60f3c110818090bf217c1c95637819a58dab75c14b035d5b3e21896ceadd3392c7cd56e7ab5a198ab72c1d503b606cab71c5b50a1906fe0df81f5042a04b2b70c79327415b7e69f843719f95b7621d846eadb70df4a3756d98aba1612b6bc5670e790f561ea83ccadab4024873846b212d4a56a8f929527415b4e0e1865eada319dc21381c90bf2197c54794710d615a6eb4d8f48ad9f0a04b6096cead2b1e8cb5d87829c135a5470456cf82860e8a647c43b191d5b3625496c0ad970f4cb64c1270f055b1e28e85291d055b163d2865aad87050c01c56c187020e0c01c56bb870e5aeab38c07501b659c2b5fd68323f54b0602e92c0ad7b17fcb415503aa061cfab5dc389007144f63c3913c89d31e1c2744fdb80da3f6ab5cc7730c195a1eb4395869feb40fc74490871f0223f47fa4e099a1a11146594de78d0638226f2cde51bcd5ade33e8deaad6b05fc31e56b388761f4c940840aad6305641d456af95ae2b1c33e8ab0ad5b1e9430183890f055aae2f9868b23b95aa633b912f0072051430e51eb8f4a47aaa1cc0b728715a9e0bb83ccad4b052c1d456a38f020f3a7efc43b1fbe102a64ac43b0882) (ReplayFast.packedGroup 6 0x1ea423487850f4e0eac0b08ab90e9a2afa0b0d137122e23a44869197121e21742f9934d0d7618cc0b0818b24e24a4a7a3c95d1e771e143d784e9121e1d2c46891270aa21cf273bc0dd000a0364358825707f2432256bc01514a92b5603b807520ba440451c8aa70f4627ac756892082cf037400280d90d622b2c46d877d02ce19a456b8ab1226e00544878a6910ba2b5256bc16701ba001406c86b104ae236c0418e770f0a00543d78921122e23a43be8ead13be47dc56b4ead80ea01cc82e83b31f4939de12b88db00ea01cca738835886a2482119c8710df1059e75681b501ba001406c86b104ae2b2c04188db0f0a01cc038816704661e8c37683e31cee10d422787d3124a090443881a90df204bc50a90f114211bb603b807500e601c4013801b02b641747d28ea322023d540c68a3912c908ce3d4807700ea1e9c1198a530dda13a2119c7a90f4e01dc03a8233002a13a452a86ed8e961ca438942338f521e9c37584690f0a1ebc2f5890f121a245ca7288bd2272465c47492c522fe479483b86310d721aec24f82030b4208ca0b3c7a908d21e145588a990bd61bb479d87a729a2280c3758515291e1ebcaa9890f121a245c45e919711d245fc31986310d72127c0b38593046703dc119883509e93cee2f58e772c5a25c2376c5eb0f0a1df421a8f3b0f46113c5718a2306e61be44398911119223bc3d586ed0c613cee06d80d92736119a756c0dd000a0364358877d0cda197a73bc07500e6424256bc9e1107627f2498c8ad273624c2416c1190222183a40dc81b2aa2187a40dc01509a6295237cc3730811095e12b820f1596020c46d80050f0a1df44e28e771562005449b86f914320dcc40d8961286204bc09b866d15ae29fa40dc3730c8e1e14039807103121ebca18890f025e0444b778871103620b412081bb0352497c1f189ea9cef020c34188db000a2714565877d002a44dc49b890f10ba22f437c8a2324d249c4137812f0cda2b5c54c8e6ba2fe399e25a86e68df300144e2867b0efa4e6a12bc67b1596020c46d80050efa271412b8683002a24dc37c8e6707f22582733d137121e22f442e948d153219a456acad5025e2b5e269862095ab49c49cd8a2284af001446d8acb15ae27ac3d18aa71562271433d80830f0a1df43d7890f10ba095c1f1896127362864938812f026e2b5212bc07700ea01cc7bd8f6d0de6095a56bcab1138a19ec3be8371282a11149cd8a1895ab4e2c53f4acf8bd618c2565c8db010600144de80dd01b201dc03986b113a61a0c5658f97159e25140b294bb07c22692567c07500ee41540398f97124242dc1d983e313492b2e0418005137a274c34180dd01b21ac446d807514b24172551c083137a274c341807500e6037406c86b11ee601c473b89451513063c35d4a598f0a01dc03a8a39138e1e8c4d289a90c56296438c87130e9613a252cc0731f561cc48274a398df643e24d4c9210766511c89b48db800a020c46d89d1137a3ca434189d280ff495c03f48db800a236c4d48aaf152e020c06e80d90d622bcc3fc89f58bd601dc03a807300e241747d2910113ea249449488bd11d24b1430686b914ce288625a8a1b8b76151a4fac7850fa61f3c1d986fb14021e8c56f49a9800a020c4d48f28938b020cb5786830d022a7a4d4c80b002a24da4b0c9710d06256246dc0050106005446d8f29101624de52a868314d1236e00288db07c228041fc896f06e22abc50081650106005453387850efa037406c807700ea1ac457987f90f4e1cc4389874b0f9e58fc49385f310d62b0c1dc86690cbe11140e48a2091b7001404180dd01b21ac486487f995e61a0c55743ad93d61a0c50140058efa001446d886d000a00541d687f891b700541d684d90ff3293c3a28a60875b037406c8f9b0d5e134c53940058f4a1e7406e80d91f3619ec3578005134a27444e9877f124210d422288db1351001606e80d91f361abc33d87a10f4a1dfc04183ad0ff2001457189f9124210d42228a1b11b71084b1540059f3619ec31284690f0a01cc03888db2aa6005474380051efd236e7cd867b07f225c4a5f84e88ff3020c1d68f9b0cf61e140398071004e006c0c4815b0f5e49e443f43ad81ba03647cd86af0f421e943ce877f019601cc0388adf152e236c49b896f026e21fc1d68f4320c61fe4b15493780e601c412081aa91b701cc03880270036056c3fdc2412b4100160778201046620e43fd881d00fe00140b543ad94022bcc06d80d900ee01d4510846724e2111442d8f3b1e8e44e437d93e88107540456a808315460eb45658acf0e362b5c3a686fd0d5719ec7cd443f8cf654821d6c0831546005452c87310fd1020e03a8071010610fc56583ad138a005452c873111b627d40b286ab12c1236e3d183db29310eb621f8acb075a27d403b8075002a2964398972489e3062c23743ad887e2b2c041862501ba036403b807506e2005452c87310e261d2c56b86b1075a0ecc27843ad80ea10fc5658077002a296439887130e9654041d68ad489e3020c24584f114724f04b469180891701dc03a90390c5a40fa21fd50115aa1e2c21f848b002a1eb452c890f117a1b8425a84d322fe2a22355c3f305160b82245d50109162b5234ac18d031639aa21fc015087d13c604183f907c225840b289f489171c6c567443f8e6e296221ec0f101de))))) (q (q (q (ReplayFast.packedGroup 6 0x28520b3c161138a037406c86b102ce037406c86b1298a3ca40658073219205344b78fa502ca063c50089232011059e3c8808300ea41740398fa500ee440431589a9298a05340b3818f01de08044ae879112420ccc2a4416781061e44aa9416181ba036435885f90cd2197c0b08167298a16440398fa52362074c35589448b2329cc2c885be8d57063c80445bf9e52134ca654591a98a1e442fc86690cbe46c40398fa5025e4e6c0e99009031e4d7a0b3c5f9002a29548fb85be82c3020c539801509a624da042d4b12db900162c88005010a059c06e862501b21ac47948af3010605843be80cb13ea2a5c8d8896f049e530a2c8c005010a05840b38f2901ba036c06c807700ea2abc3d287a114022b7c57984650882435c82386fb0ebe43aa0b3c005010a058404180db01b201dc03a867b02ce241c3cf879b0f3a11941d68aa71562110485190d7208e1edc37990e882cf0214041862502ce1fe21dac07700e642d43168f7e82cf020c3418625000a02140b0807700ea1e6c5718015126e059c39c83ff219642d4379903c82cf1e7c04186831406189406c80cb00e6093c4b0822f02ca3d920b0c08314923ca43ce8166810b00140b080850cf6020c7cd816794621a0c5254161810a19ec04187850efa05843d7890f10ba22f40b385910d560ed433e887b2a3e206c1378a7f1cce18ba1dac167010a020c0b080150ffe23f435585910f0a1ebc48c888b122e23a448788d1117a1dfc3be807300e22a7c4f78a5706e250c409781ab010601dc038822708de46c41da8931a2fe288436048fd92ba1a044b847ff810a059c2c88785010605843d7891911161ea4002807500e206241178473069a1004a71812f2ca64b922c8c7a51389059e3368785010605843d7890f10e2021433d80050efa01dc039865f036a164411787ff02ce23f431e85c891fb10dc37c4167800a02140b0877d0cf6197c0da8591010608bc3ff83ab0f52036c06c88fd08024e6c22e8949086e059a47ec083010a05843c280050efa19ec32f81b50b2208bc3ff8371286204bca6d47ff810619ec3c287af121e21c43ff868314061df44b8939b26011ffe3be887b0f4a1ffc37c85c890f701dc039863d13d51646042859102c11ffe3be87a5157210ec2e4d39b142916463c280830f5e24644458473122e23a4360876f0f0a020c3d7891711d21b043be867b0cbe06d43be867b27361e143d78919111611bc239832b0422165407c8067121e21c4498881110f621742c894c1086e288a2c8c77d0cf64e6c2c88a030876275a2c8c77d0cf64e6c19582110f4a1644226926924624d3a2c8c43b14310586042816113a5059e03b80731ef218b484e41618cf6020c03b80730d0618f44de408582c2062404180050f0a037406c80670f5e243c48b88d111d2021431281670f461ac42c88933147a292c49084e90e960cdc3a9873d0aa2449c51a856114521ae435d85c9040648522c8c3ab0f0a1ebc48c888b00ea01cc038859108de11b4113834d1fea0f048248e9311fa3e322c8c07500e610d41f383cc8a931ebc48b88e9121a465c48788d10be64d3489386b90c6602642c8923682cf0374042862501b21ac43c287af02ce05843bf877d0a92280c8d88921087627944eb85eb084e4e6c9be89ee8a93059c3ff80830f0a1ebc48b88e9010a243489c890f117a00540b0877d00ee01c45368a6923622a648bf86b9096a16ec3988548929b03e423947ff8f52021431287a6876b10d421b8a11084e10640da81c9250e2a0a0b3c08502c2020c00287850efa059c8d88a2c82cf289c3d7891711d2243c45e807700e245fc51086b8810b00143bf80dd01b201dc03981670ffe02144ed8a4b0c7a248435784452c4a281a042c16701b6036400281610ffe11943c287af121a44e43bf80dd00ee01cc04283b5140618f421d86af2c4a275a1dac0dd01b201dc0398a6d086e288c31e96250d5d02163d78919111624344338015031201c44908a0313a60dc41dc8e9128620444237843d076a02123ffc7850f5e243489c8a3113d629b4558416781ba03643d28ab90d622b520b0c083000a1e1406e80d9019601dc03a8071049e059c4a6801502c226b43d28a310d621ffa4d6c1610106059c002894d1242032c06c824f0f5201d4200949f0dda1e847f9822f147a28e481e46ed946211044f54161800a253406580d9049e1ea406e807300e21894358816108023e048848e8882c3189406e816701b21ac43d186ed0756253400280cb049e020c3c2877f0efa01dc3d7891711d205844d68aa3045e2964800416181061ebc4878871124213a419b874b002a037406c86250d6201dc03a80710ffe058433b8a350cbe5b440da8a070e7e0b9c9a747ff924213a419b822f1fc2400473492910b4228e43ff494d82ce020c002877d01ba03644a68921088210ec4a389490f4a25643588f3b2736257255cc7a51561246e0e488db884e106212bc5a104a6246a0b3c00501061e14525955b12e100163c28083000a236c565825702ce39dc55c8ab1158e25c42f99137269a243c4868917036a21748cb88e9232218cc35d8a03031654549388a22957339dc0b380dd000a036435882571596020c46d8ad508d21e1403b80751e8e44dc49084e9121a1d2c19b919715721c4c7ae918f02c13d7600a873114ad2ae649084e9066e) (ReplayFast.packedGroup 6 0x9ca848c427083a0e6c1c6815aa0c70cac91e505d806e00bc0148021084e569a82ac5f720931e940bb8640a06f1a0483b49978f2249d43e948338bd61e44935868324e912f633b8996894312842aa8833097901460289738a00317dc9ca4ff580c2186a7f0d17f0bd6466a7d5c44506f2101a7cbd09d0de640da2aec55d09653e363be96a29a1335fc6848445195d205610180f710293dee2d485109eef44ac21b926e9ee70abc16e4f7190d623241dc87790c693daea5894529ecb1c543af4f5d9d0e063c7bf4f479cfa063c7bb4f3d885a58ca79dc42d03ed3cae9fe82fc9e4f16c432c84048dbb16c420240078de6001a298c5310db93ab63c6878b19713a4e09381869ca70de42044e49844606122e4c5c91ca63922744c063099600e2063c32d018d39de01b8035071e4a82734c57b0bc12f1e39c885295df1f5c36c4ae38e4e1b8a56fd587042a07d256ac1232de52b2e029815a9587040c1274ab9830a060c066801f01252a8e2d784af0a252a7e37888dd109623843914011a68a13d4008801712112a262d185970d712a0e035806d077529f642982da94b315849a1474f8e9e1a143e7419b8336292e08d8182949304dca564a218842197c33185b109564bf4aca49fb82ee06c24c4ca2117c62f84390871b178e2f7ca218a2117c62f843908bc709a62f5c25a898917b245fc3f89136931328845f189890f4227ea4c4ca2117c626245e3872117c126265108be317c21c6c5ef87190a0a26144c4975b1473180cb3b878294431c6451c8bd9147a2f7451089f516ea0ffc1f483fb15fe2e345da837117ca1104b01812f026e207c5eb4a3d8fae481a51cca2113ea2dd451c8bd707fe0fa457f8b8d026e1e6451e8be4947328844fa8b750e3228e45ee87d70f761df43c2879f17ca1f945c6812f147b0dc41ff83fb15fe2ed40b2961b274128e651089f516ea2f9451e8b8d06e20ffc1fd8aff176a059451c4a3d87d2288251cc441007d288638c87c30e322f8451c8bc70e3a288251cc7d717ba1f1438c8be5145a2f6451c8bd70f821df4269861a94731a0c3c88be10e32230c45e8a35a2fe28c625a86e0945b1e743e04a21a2be2f7a50cd6c1007204fc1d14a1188460e9a503d17f17b127ee5ef871b17c127d638c943493b7142438a49c58b6215a24d6c7810efe18fa4d4c74d0e3650b24cbd12f0c35250622b8492920b10a4482493d88520a2c48249338ace1972491c6030c81241e1f1824109250f661ec91da920b0f6498a48fd80c622022bec57d13f5230e47289250d721d9c3e7489b8fae1eea40dd28923a520660399595024600e23ffc79325291fe637d86f121711c063c9919d23851bb610980a1021648b2355c1eb265518ae10b921889e7166425184f288f3120c23c87ca8b9306440c78f268b7f1cdc371459b8e6e40ea119c2331109164633487008a9310b4992447ba07a0ecc8514439a4e2507c9ae43d381e202021dac7392681097e4a0874712d105ae21c846c82c30c24427403f8f224674935401981ba0364358808302c2006401f416992c23ca201fc07300e206bcba98961219100660b080dd01b21ac4041807700ea01cc1da80190f0e474c4869139007e1a0c93594c5220241747d28f551d5a0ccc3158a39022208340c6816904be4ba201fc019076a474c48788bd0f0e020c0b080dd01b21ac44de803f138a4e2c53f816b12b204dc88e860f0bd217220b5d38b14fe005452a91d31232222c48b88e9121e22f403b807300e206ac11386c10b76151c25a82410c1a28c42f496dd0b9100fe00a807700ea01cc038910120ba3e947518f5509d2248451c85a109ee0444106818d113645bc0b54019876a058406e80d90d6201cc0388019137a2abc79489c5271629fc1ff8959026e3cac43f80d9019601d44ac824f026e11ec1f28f490b363cf200cc08300ee01d4039807100ce1a0c3c88f29298a440482e8fa51eaa24f401f862b031a04444b781ab044e0f4c54b938b15861aec47288e311a244e412f9127250e49ac251801912090f4e31587910d061aec47288e3117a44e412f917f24d6127c00c9330876b0584039807113a60ed40d5822707a60ffc57943d3802a29a4558808300ee01c489b890f122e22f447486bb138a4e2c4988a98876b2ac404180d9019601cc038897110fe089c12783fb15e644dc4878917117a23a4a468a992716271435d4161825e05844e983b5002a29a40a6897107a62bcc79489c515de17e48fb874514f90f4e55880dd01b21ac404180730f16447489b8a23122e206447489c5298a2a247d243b582c22ac44e9812f000a020c0398071004e006c54c815b26ba230c46088bd10ca245c47283d30362089c1da86ba87a72ac406e80d90d62036c9388a23084e44dc5798f29132e0fac4e28465273607240b3c7810831058609780dd01b21ac4041807500e6009c00d816102b606240b38683298a3ca482e8fa52192068c80480ef0402541c341892121e22a5a0b3c027003605840ad8083025e037406c86b1000a26f453f854902ce3e443fc899707fe19b406d80d900ea01cc03881b103a6197c3c083d308ca1bb48514549938a059e7948f91155d058606e80d90d6200140b089c51e52059c4de8aaf0a9227ac2c8812f23ca542c49245918a923ab44f545498f0e04bc03a8073124210d41eb8385223a)) (q (ReplayFast.packedGroup 6 0x5ece33885d7099e1612bbfc7d92efd5ec6b6e927d23a55ebe3dc911aaf5b1a0ca5c57ab886e52c2bd4c86b076d5e9e3b19542af4b05947cf57a3885a0dac122849caf431a04a5c579f8f361b8c15a87148a9f153c96c854ca2b7456c2d580cd0d61502e216940aaf3b135430f560b8e6a582abcdc22f0d7552c61bc91a8a2671e4421d928329621f4a749c1812266061a1e5ce930796187297dc7db0ce610b497d9380aeb71cdcbad57998bda50a4326960f825e583abcbc2af29cd1ef63cd872715c61ef4ab95795896a510a937c67324dd4dde3389376a7670ffc8ba48cb8f2217ac31888cb276554dea9b90faaf271cb48af550588560d94a825227af0244a420b4feb9fd639fa401c5ad0bc902ae4219259100621640558745244d080e10282032a415e46b93856501ca533e35394ceaf1f109c33681c92b695e36092838eaf171d0439e9789868a1d7a426c09b10995e1e320811b26195e163ce960a877705941dd578385f609b2739cfdd1eda063c7395781868e0ac2bbfc42907e20e843bf87beaefb1cd437151bba3760edabbdc5ff27395c16380892512562174438888b24e25b7496d9704aef3405c8e95777a3620ffca225775887649aabb9c67703f607c42139722aee3403c80d83b31ed15dbe3ed87ca94f31d1453c4f07831e3c1abb6c7db0fae1002bb5c4cf0dd15b3603b96ccaed34874285575d873e4f32b5cd6b90f5d5d363ed9474a8170f8ca0544f98b3e18b427c41038206519ab83c6432e0e151ab9cc437088a352ab83c5a70ad14fc60fb805903e9225602f805b03f113ce44a84f2a6c702749b151eb855247aa8f6c12127e1092e12591eca3b70f9c15584552d4d1a8635086d70b5218f21efc3df23b55bf63a587190df95bde64a8ca8a7f71a049fd864c8caf1d0419085b30cad5bce6f38e3aadd31a7ca6756df806e0bf41a281feada70fccb5256d185ea109419056c98f3e1f028d7d51f235e4f021ecc429120a017c1ec56c5886607d2b57c6010a1219021eec37d07ba47aa50ec42f14395a8e60a8c0b0b8e2f8aa8ec0a500ea0d24a8e53e5814a16c49f256998cfa386ab3bce212c1238ba719ce330d0238fa5a5cb690e8a2d2aafdc21f2bf5597e10f91faa7031f6c2169380aa6f34e42928e98a89f1f64a279537057e1252a79c07529e5202619788089ebb3d747f956538bee4642b1fc42f0706050c50e563d8e961cfab14c5f32c514dae218936aab5b109cad6483181ea48120ddcfab24be0bac41881baac5b12d440d5625972a1d1c676561bacbe06a2ad6d39b2b5a596ab00c3711492243c89b55ad9cb256b2af5c2250d61572e17a874088fb0f0423e8464ab9315843a055bd898e187a992c42726494906143920896430014b744b1f81ea4902589cb13163e11042228b20ab4310b424c50658f8a4192ac5c42907b1556e02e8880aaa31d7c2d98740aa17027c21380b52e2d541e2ad873caa0315fc9ff4a1186fe2842a79c261277d5396254850aa9c70bfc1ad40818a3e0202920c32d2481499e9338492a59f164c28b92ce8e1b1c343c154db8046024a14fc3b3053d520e2bd95ea82df08840c3400d801a003c0b753c7824a5b229dfd2a1277d02060798080913b227427a42a18de60a8244ec89d0e45202604d880891eb0c0447a52f7a5ee0a8248ed3830df1174607c85970ed6174448e835a905f520c41793c69fc71c0c3c14e09886602b40fd4d399a723a5c28f90f29a73145c28d8e9e9a131adc7f14cf79a1234e421b8cf699373424220843b19352e7e5938b89173e11145e24b27ae0e2e7421b8bb0963f2c4c5938b32837b06f41724b1396262c7a683ce092dbd32b665684451a0d2c562128b14a9a305f4a3554cf8cda5b4aa06c6790b094ee607a9230a453127c9dc5173822248a2073c0e728192c568b9821d082d2c4e5898b14993310ec2208c98a8471abca1180e4820f041cbae4c8f8882323aa62ccd51a5210dc6b154c39a5a338421b8d6aa97f1e44ae45079a0f218baa5dc52321f5527e0ac84310cee562aa47c28b24115136164854c883f029405180a10836107c3e487810cc5468689891a12255511e33a84d92e9950fe269931c9ed73dac536542381ae034c05280a12df940563e287c72029504e04f80a30f8e0c828e6c22f23994e8621090968e1f1dfc3874feb9fd6063c7bc539586e658029bec79f2b954d8e2cc943ea6bf504c267974ca0cf1bcc8338ef2a69b1dfc38a534591c2212a9a1c7c5240d4cc605180a108464d8a995c037006a0e3a98ac2832d494c0601c81cf2b2947be26f91ee84ff09fc49c52e9850e24e294ac42f05060c72945c43b2c7a5b72119c43b04665b72944c34b0e7d4a1e2d992d291ef4a2c47b52798206015212ec25304ba0e4a926c78d249a547a93ac1c92a2949be12486d2a4c70bd49c7489781da13cc2b788968213042419152578f1a4dba91bc1ab05b206b2916c2412b792d965b38137190d2d4e5a9969916c9031e07c80c6a4331e8c1eb4f83a0823e0c1d990a6a42b10dc895846d05ce508a8fbc4332649467608f803885e30bc48b9519b80b253ca8c8c67509b2186a884d6c5007124062b08900a1f30b7416f8091080142de2dc8ec98b621cf272cc21f1d910d66034835890af2f145df917717810d66035806f1cb10956078832704aa0104180835910ae) (q (ReplayFast.packedGroup 6 0x27ac4f287f10f5d3de603980712ea5288e03991bd1ef2110451157cf80e63fae03881592ea51fc63f8935c9bb7376c7f555a980e656a26edc9612996376c51356eb82b210c430f87810745376e11380151bb65bac4ef4ddb80ea01cc1e68435002a01dc03a846f1bb6221c38c89112e4a1ebc3c48a5aadd70054a608a68a96f0534be14feb80e601c40d88f5d2b5539ce14582da9453428c03a83b3207925864b08735296d1c5e03b80750e961d3438b8a5a92c31cd451380db01b2032c03a807300e211948ba8a2d01063ca41d68a2912c2093c1178e731fd60ecc7b04a299452290e03980712dd528a68ba8a2d0031289e5218a2700ee01c439b854b099e28a2be6c4d32b0928a63a28a28ae4313a43b19182adfb5c847c554f780ee01d43f496fd29ed59be122966eaf971e04b7797c985f61072ae7c0612b9d5f1e17a936908360e14112929b26b110563c184151e555f163c5878d13d55f0e0388073035d5f0639e8741068a3caabdfd1690e795ef6399864eac171e74b055583ab064b0aacdc11f0c2e0132130c2610dc5426e3b387712135451e3e381f49dcf10cc18e4c758142451a637d59b18de31d2063c597018d03b60768ef701f23b9a076c0eb01da420abddc7c70da55ee62198322a9771464a5d57b7a1ee440c28b91129d73025c04e8eb8ae8b109420b57318f4a19043c0910891f31e2c47c4ec381da03dc761572ba25e1882b93c4451a1544269579108ae43439c31690d6ae2f1d3481b570f8f065bbe30396eeae0b090cb7fc6732d895bbe3028038adb343343b59084ad9f1ccc96356cb8db2086436756c9a4b65e2ab20d5cb0b664d62afdcd471b6e36e4629935b1a210bae12d832f05d554e6179873eaa6b109417a831ea89710bca2554fd8c0e04b2446c0a3111953d606680e10bc931be641868b18dd4676340867d1b49405e80b87aaa27744c489d93c0a1a301c4029919ca08317fc31f47f9a1a21fe482054e386864a223a1c5670e85507e2b2941ea99344543b49094a95b117cac68a8ea8775aecba2541f8cce1a7433053eb92ce1e8431f53cda79a07c29eac1f103f619b472653cda4fe0742003d0cd2046430c85a800720793b7e04d80971dbd4dae3c085fb0bfa0a049b552a3a54645da9bdc77f0e214c561379268a61f0bccb9852db811a0b6a8ddd1bb08dd4b3ea0f9428a34b46949ba486f886e21bc7b352ad886e580a954c5f70c36415480084a92dc5344e3ba94ac9073323c689481d8e521b8a33fc43b24f90c9e21b837922624f54a0a890f1232062c10281112ec621c4445881d2256394c236883901360c9c96d80f5054619fc11a47c98b6615a2230c7c90f8e16a4230527d88de49f493b52858eca4a0a937cd5f0e8a353292dc75d0e790a1613b8285007149662fb8aa8a48f089cb9551e7a3ce50a2917c4410876306a914d6ff18753d9e21b8e529e6b3cd434a8f66a4431cd481d51d1886e0de4b828a6ca31f0014a644f4ba25239a615883490e7d23563ce88d49b4f00147254d9b88761be2073c56f01cd18c62f9868b0c61276e222926a91f711148e148f98f1a1e1c67048e19bce38c245cc5cb0b8a373245bc14102a200e2125c3f9049522863c89538913f0864987487d885a496a252d49f2e41082633984a480270824009484b8fb649ba421c3eb2d91040e03881028fef0ffcab3462b87e64c5219ec33d0c5515f63d089da8063169c2be4025806200920dec7a903791fbe3eb9220843719a49bd41d1843607423cac7352869186633786228ba3109cb8b44f98bfe5c9a27bc3892d9513d63c59534894f19ccb6744a58f8e5c3a1aec2472c810c1e3c8918e84e719dca7a4025803a009212bc66b2db106f63c38794834b19c4a1d419d9b3636ac3418da6820f1864b7740c58e7a1d042db887c815706f417140818cb257ea026c05f23a100460d281068013017c01c93cd099612f2003c253009a487c3fb925910b2212c470889f10861fbc92386fb066a16841378297259e42bc0088ef900ba001c28a84f509ee002425184a7094a020485f8e870afe150412b805121964fac17f87670e4a41b413992850f1644dc1b994fc80230674129804d243e1fdc92c86fb066a168402380ed0102242474388f9219602ac16b9084800f094c026884b113e1bec96790af24b2216442187ef066a09bc14b8011217e15fc12b80ff018a001c00488a084af421416d80f90ed6538c028401184a60134425889f0df64b3c857805d033a496442c88b910860cd42d0806f094622dc0628e87210a03ec42980f906ba1744008890904563fca0cec6fb0e960a5c27185750e561c4a008c1a1033a3d0c7bf804902221f8a003c6fb11ba487c3fb884b113e496419a85a1259e42bc06280090946020485f8e872a020b5c77c90cb01da001c28e8010818b1bec46e884b113e095c47d851d1d0e0b5c86540bd8b4e39a2003d229215e501c0fe80c5017a23e4861810d060e13d425190bf0b4e15ec95485e1207a14fc0038e86860f04340fe9229215e501c00a85211d0e215415e82c9207a408c129804711ba210c3f78275060e41b419c922f255a42fc86484a309f208147bf819d1fe523e606288f91e955ed620980cd019e393480c811d1c1154de10e93c488ef11dc24087caa453146491447fd8efa1ff269ccd392a6e43baa70d4e12165) (ReplayFast.packedGroup 6 0xfdc51380e913960d54143897487ef0fdc936803c87ef019c39b80e900060ffc1a680752a52267414390f8849f001403b80730032392c31e40f388824d5a074c00307e603a401e80f30e6e0374065807700e215342a58153899e178a079c00307fe01cc0388243035604bc0a9824f01e62742127c5eb00ee01c489b890f10ba22f48d58611138e12d411ac7310a95054e0388073035604bc00183ff0bd61e6407989d113961c6ca0240f3a356218c46085eb00ee01c430984b50e6e152a077c48708e103a607780e901e600f4513807700e618f433d94b515e503a6074800282771d348d740ef807a03bc555813b154e4cdc368413b807a1e34513871b0f5a24644458747131e11b421b88df142903be3c68a2701ba036c03b807300e218f433d80ef0d36090c0d5812f029604ec3d687190a9a152c3f486ad0ebe1cf209dc90f121a217489c91ab14da274a077c67b00e601c40418da72aa6052c971407f80ea01c414382de80cf0fcc001403d800603bc03f867b10f600f403b807100cd01fe01e807700e201fc4f580f31402019e4fe813b00ce153209dc9fd0f161c643d6813b00cf175c033413b921e22f403b80710a8e12d48bf89e5099a019a079c3ff000501fe0018a0301de53dc4fc91d513f900f601e807300e206ac097807f029a279203fc07f00064d744608917226e03be1ff8a0080ff00f4039807113d621ec33d81ab1e5204bc500807f13ca3e440a589a480ff054c8c7403d8106089c01e89eb10f619ec7948a012aa61e2435d89f911ce1fa44889332807b000c0d182270106189401e8a0107ee006201ec07700e244dc4878917117a23a4afb89ef271624c44f240039bb601dc03887f1007a01fc00185470bae25a43a2895280071fc401e8ddb0006134c4aa407f8fe2000c01e895500fe04ec0ac918e80ff036401e80cb049e020c3f8800312aa25844b78a2712b2006489b8391121e03bc43889470cee056421881f5292e06d47b38948807b00f45588083000652dc03f8a7f226e2464445891711d2289c3f8807700ea01cc03881b1216a3dfc743903d044e18b435f80f31e2611ba03fcab1296e020c01e80031bb601dc03a807300e218f4ad497c30cf6089c097814b1372001432087fd13ca1e341b891ab23c6218c38c88e90a9a16ec35e40678e8a278201ec00312c252dc54b400392c2000c01e89d10fe2290c4b740038fe2289c03a8073000601fc0338435079a251c220897080cf08d44ac91371232222c486913926e624b403a807300ce11744b891e5227a3954348868f087a485c19a848a88bb19ec4908970846b3e6c33d897129ee548411a8964864f01dc03891550a9901fe0018ab10105000e01e87f1000601fc11395a901df01cc03a83cd086a1ff44a296db12b24d244b8407f8d6a0364065807f049e3fca03fc07300ea000c1e68435007a289c193891f26e626f2001ca27007a01fc00180ef064e26f4be289eb0f5e2464445814b292e285421b846e864f01dc039863d2f8619ec097938681df000c03f86b5144e1fc406c80cb00ee01d40398071125a093c4a38f611fda3f74731878d22620eccaa989190b3e083c4458fdb08e1000e03f8a27007a1fc41138231045656a44a289470f1a44c4487890d117a44e44338003025e525c4a4832701dd000e3f889471bb6145451380db01b201dc038860f0ef225c42328a6d27821a1422091811cfe0cd4001909c80ff00f43f880db01b201cc03891370bd6243c45e860f025e01fc11381a9128a251ca4b8f7f08ba28a203fd137121e22f48bf84b5122e23a46ed807700e2286c360403d8fe2376c4b08a2700e601c401e812f00fe06bc1c8800512de00644ae867b01de1e1c4b840ef8f5e243489c80ef12e1257603b8073144619144a385ff24da25741378e672b7101fe09c812f00fd122e2458f6c9cab01dc03980711caa18b474140ef80ea01cc4908a6d086a03ba03fc6b50a2a01d403997c312de01fc4ac8f9b0cf625c4a7b8965046a548421a844101dd08d638d896881df0f344a3407f80e601c43c591371efe3a1c48c888b237a0804077807f046946f603a807300e24a44237834d086a568a01ecf9100792ac60398071156100f651389611bb61fc428a807300e225bc0d881af044e078c7438ef92ac600f2558c24303611fc60398071004e006c0c487f1237a182c55851bd8312376c4b080d9019601cc03891bd152e2bcc7ae824f2532471c500529980ea01cc3fe84d31551471e51380db01b20eac2208465214546f63f8807300e23de47ae80db01b201d403991bd0756119423dc47b1efd46f606c807300e25d4c0e981e5025e089c51387f1237a26945018787272a275c547836f286146f6039822700ea0f34b3884352aaa54c40de9371144d3de60c4807300e2009c00d8ab182b65d4a3f8c07300e21fc47ae4a2380ee01d403987fd27551fc60c4896101b2032c12784310ce61fc451191bd155d288e4b097cf0fe22a5c7bc812f044e289c03a80731446059450083cd086a471c460935c9447089c0c9961710491fc694c87f1075603647bc81d3044e289c06d84650fc2288c0b28ab12f62285294cc0d9019606241278673086246f23f8c0d901960624127867308621fc48ded2991f351fc67bc812f044e5f3c513807500e61fc41e69499086a1e149b847f1af8a)))) (q (q (ReplayFast.packedGroup 6 0x2b5a00ac015000a3ca433d808300ea006403b807314aa1e7432285ff14ae1a045344019803201c40398feb0c4a00a4002802702d2020a013c003000a1f6400c87e900e100663128027003101c60388075800a202c0014071800a1e5401480151ef22542014c0051562000c4859161000a3ca4041807700e2531c39986df1a7224da013c00500371cd48ba40058006006c03f8153004e00140ad83ed019601d4038828b0e6e0b82002c0cb000a00a416385be805300a4001800506ca01fc152825e8053000c12480050052032c06e807700e21cdc26793f50a9900a6002802905aa0b1c37440298196001403b807105be0e5c06c80290596152a014c003085a00141b2846901b601d4039807100520ea48b68f69201e39b417e818f20263f6423f81d320365dc42258fb0872f000c16f826f01b201c421683a9000a01cc7ae847f09224e6216fc01b00fe054c013815b000a000c1b2807300e25d4c12f41538196000c216807700e219dc0a9931d05be5bac00c854722a2212a16fc1530196001403b807105aa152a0a9c4d30195036603f800500060d9412f40cb800a000c00a836514c21d1c4c0407f800601cc03887fa800b0364002800300ea01c41fc82e2800b036416f88b3000a01fc065807700e2152c06e815280ff000c06580270036175c239815b00fe02e4b9642df81b222cc001807500e20b7c171826f07c20054a65904f24da277a06cc00300e601c43fd871911660014490891f0fe214f41cb824f0f5a243c46888bd0006037406c87db0492212cad0867b086a5484496845d14e61aca22ec003109609240398071004e006c0ad887f08b924b6001884b0cf619cc124842d24b21a6c54c9799158d1fc648f8003085a001449687f10cee5dbca48492d8006037406587170bc9248600183e10e2e093a48fc737299522ce038800307da01d4739487b85220c8a400c6712c8d1fa63378a3e872f1e343c4873113f10016002807700e206c639b854c800b06c4002866f00061f6c8cf40058362000c03b807301060e5c00a94cb07c20fb44ef80050032413c3c685f706e2191433d956f002a000c1f089df2262245c474861f09b2293c41d8a60887f09bc9364397836201d40388397087e17dc17182db0dbe187a21fc39700064e9400c4397a9961fa400a812f00ea01c417182db0e3209bc21f89df2262243c42e83970516413a3f4c1b102b200620d8d4cb0fe21fa403a80711ce61fc4001807300e2009c00d815b048206c23f8c003002a294c1fc83e107da56ac4ef89b30f1a04dcb0093ef223a295452b8a0b127e2c823f4c07300e206bc3f4443f800601d403994e7144610d421f8a688fd301dc03a807300e25d4c4a882e305b61b7c69c47178fb610b492246d1826e447235fd13911f5167e0b1821128290fde3409798876b19a49bf432791361df43f2413b884e53fa074c6470ad100f605c81f08007005407480030e561cdc52d4003827601d403b8713007a289c06e80db01b201cc7b294bd0f461e84232800312de2bcc5008aaf088205947c54003807a000ca5e80db00ee01d438980dd1eca1e8c20087a10f461df400a832714d20eb614585be864f036c06c846500ea01dc389874b144e13a489d913d0cf60eb44f5843b01061a2c4eb89ef1002199c39d865c827703a400a807700e2296c56d854d0276175c1fb413b80e201dc00a8a5b0a9a152c06e80cb02a503a6074813b0e6e1cd4a65413b81d20374065807700e2167c2a5854d09a6133c2f183b514f203a42cf807700e2152c26984cf0a9a032c06e85e3076a01c403b854d0a96133c06580dd0bc6226c3cf8a27007a000c06d807507ea40ec1b682df04de0c9c4b8894702762512193c0710196036c03b854d0a96133c06e85e32076134c01e802700060fd471186eb0ebe01cc014887f064e109c17e873e876b00f40018ae912d22a4c51e83f5076a2aac4e589fd0c270dc4a91459f81d2005451380db01b2532c9a08a6913be11942208a6114d21bac06e80db00ee01d438b875f090f43b482686f321b903a601e80030f12121c38d87ad1232222c2cf95ab01d21b8c16382870c265972074c003002a1e2438d87ad1232222c01e95ab05aa184c4c082cf087a0054074459f8e6e167a309ca2700e601c41aa8f470d11167e3c4848700ee01c42a584cf0e8e166c3a28984890f005406e80cb00ee01c453087370a96153425a84d3099e2a4c2f187af121e22f4317917f157e2aac34d8f9a853310dcb84912a80cf07d49fc81f0807b000c1f38003002a00f403383ff14cd019e033803d209e005453089df144e01dc03a8299090e296c389874b227629a2243c71b249a11c613786e28533005401e89df144e29843c687190e561eb452d890d2272123453440e98e8a293a01ec29901d200f400183f3059e09bc143847108e701dc038944888e3289c4dc84872a822a621fbc74514e10a6600183ff01d20a642458a96853311c4074803d144e0374065807700e601c43c6829900ce0fdc0a695ff0356089c12185e30a9a1c6495343f78f1a26e454983f70f5a1c6c9208a8c87ef289c0398071121e246442e888b235611cc09792e28533000c14c83f68917053433b93a6890f54ac4c54471869a0fde03a807108e103a603a807101d20d341fb84718e6e0b7a21ec43311650fde00183f304de) (q (ReplayFast.packedGroup 6 0x54f486e4f418e321b8c146826f0dc2413c57489a5280e1e8c15795790e2a1d2c29884a91fd2251cb9d899d1e7213dc7cd812707c20b1c90c84351e8221fc89e822727a6358a7a0c1371ea21dc47a050dd8e8e2fb2855c7471601413e5748abb95761c64370903b0e36413c26790778e8e1d145ef504f8e421c6c3a38bce95771c64371828d2a9e40ec37089a5280e1e8c15795790e2a1d2c2548fe9128e5cec4ce8abb024e0f5c21a913d209b1d1c5854ae9934a501c38c96630dc61b8481d954f04de0a34465953d1c0637a48e992e52ef224340978d27070a41346fd871f15d236546f884cf2f1d41363d182af13f253346f848cb8e321b8481d88cb209a37ec5f7871f1b2a133c3a48dbca09b1c6481d86e1134a41dc38f904f0e321b8481d90ab099e4134b1686e0a17b35543a48bc0a1571c6437084b51036368283bc8cb0e321b8425a8e3f134a206c709504f9b72305c26787491bc141365fc87491b8d232e38c86e10dc60a34aa789a5280e1e8c15795790e2a1d2c27184a9128e5cec4fc8abb16be2d5c5a88b6b0d16232a80dc6732319404e4f7865ca01f3d947f54ff587c20d9438b49a58f4a501c38c86e30dc25ab481d954f1fd623f44d284ad070a5f027f5c28d04f600e27f4d4070e324824aa7828d00713f7622a83cc82f304847114005878605e40024fdb819e038c2f1447588ea4b826edc4df1bb530d661a843b18853f66a03871912621b821f1c3e308ae05d41e64fb1a3e218327cdc5351ef30adc38a4f6d823e06ba7b4c1c70259313ea9d8c4e9ecf1e94ba44f6589521b827b0c4c90dc13d1e8e989191116243c438843b2ef251849414f3d825e31d663a813a9e53130c4a94f138cce1f2a778c01f01713a2611d842d0cda070c73fd3f101723cea736c5ff299d399e11d84969cc710b493f4e55819a57b2729c05d03f5392e2fc87829bb71fc44ce48b19162249222dc45908b603926d3c78107921912499cd8712653676358821f0cc5364e00c81fa9b0f3fd430e4cff8f0e1a048c148598b525da21adc85906b5323e34594ea98eb4d84a574b218d065e6a579c69b2a492ba6345878b2272465c83b86ef0c612aee04883e7280e1c6455d82e1134a00e490e854a95bf1fc456dc8b70fc92b5e1f08ac786d6124a55fc7c70db12aee1c49742956349a49d69282906b04ec33d8834955f0f844254aab838e53f2553c43502752a6621d913c952f113c1f095128edb13dcb7647618eda1d84abd4a9387da525c1bf917b04f20a244de954c951b5b6486142a5854a361a418c32d106129fe9f8800294f31a6c8204a71833a1a043458d9c94d34fac31e4a678866298605b867903ed296e222913924a2296c8e1403f82ca00fa52dc67b1ca606d42c84a578cde45c24f0d49f13c129561b28a7d2469272e3ed82492b41202622283790f0e44ec89894d5121e243448c8ee9040a21c4433888b0b463eac1db928301ea2022425c2492856272c425445d8cf211723aec75b0eba039241cc839194620e4b9c8cfe912f1d6c3ab85af0e7920e641c8437191e32f22bbc7f10c3915ce10a8184808b011444b456d8ae615dc2b7856d1de115de85585771de915ce77b90bd0ae642b2014c02903f1294e8fd8f3a949f1584a0d4a439e8e3fa2514c437045e5224a584a2786e64ab211cc1b3035e08e40c342df88660b7a511c07d05b52886082809294370b44b0d4a199e662b7a4f0c67702b2278430e4a15a6565da22c1c21d2b31129e33b84a72362053412195970db21b4c02e85830256019a4c0c36b1301000e00197ca9417000cacd4a0380065caa446c003111928060018c7493fb000cb9849f980065c3a4f7c0032ddd27ae001910893cb000cac1404d800601324f0c00326d50a160018284916f000c45b49df800650ea4ebc0032959031600180c493a7000cbc849d1800654da4e5c00325f500260018008938f000c9f249bd800647b24dcc0032a1526ce001955a934b000c9df48fd800623f24cec0032d29263e00193009317000ca11498580064b0a4c0c003255525d6001919a92e3000c74444bd800612f24b7c0032b4d0da6001836892d3000c51046ed80061bb24b2c00314312586001975a8ba3000c2e8495d80065c4a11fc003047d13e600184f89103000c440495980065c0a14ac0030529255600192fc92a7000cb54495180065b024a4c0032c61251e00196ba928b000cb36493f8006563249bc0032b2924ce00192b084e7000c139493180065152496c00328cd248600193e6923f000c9e2490b80064f5a459c00326d921b600191648503000c140480b8006453a072c00301c91fee00191408073000c01c47f1800644ba3f4c11729190f4656a83d08dd31d146c7447f8e8e2f4a239c24315dd117621980b72d0a07e42a8956a872f10b433c8aba85bf02dc19042a5aba6364a12fc6430e79093e21297c682d30cfc0a9c0ff06d90376ae4841314b1036e2dc8878810719b400184230392020c9cd81552f95036621394a08197000cb7789330071020e508837f08460724480889526d256d203fc003229901de056953480eb0b9cb1e407387f2124a038d1c90d8100a6b8d81fa804f131c436401980060554b61401582360602002d3c70301000e00a80051e7a000a00ac005002a000cbbf824e802b000c00283fb000a006403a8015125e) (ReplayFast.packedGroup 6 0xba62348e71168e3a7c7cf80411e0e40140f381e309123c5c174907a84ab524c21492a713c21384254922d120a45f40c183a92b66212c2ee846907223d740f381e3091240d416d82b122520c941818255179659145c542559ce241ec12a923d269a391a83dce7d212a147c84942559d3e095483d549385161b9aa48c0af0bc948b60a5922c9d2f157ca0645239d2e524429185251d49524674f852722253e8e6db8d8f0b8e36ba34ac6951cb92cd659f8b350b8e2cea7c9cfa30a4a3e4aa44c7f10c3d519e9ef8740a8c35454227945595aa0f32a27cb53222150263bf97c0a69b147c7854b47a69a2d8c2e28b46a7d745a49f0873ca69b170c2e58b48857b0b5c15e934c80ff02942af807ea1772554a0450438d524faa81cd0390de21bcc85d5039a0721bbc8215449a8621b9aa1dd1690a2d50c64408740a8471d74156873d0ac60392a04d18b0e814fe68b487050e794fae0ce90c8a7af0d1417e5201aaa21cfa8cec42907e21f6424e50f783420ea2816d00b1d4a063c7d34e97a1ee43cc2948e969ce339c4818851f205941f683f907d0a3639ea81fd0a51f020ecc81f4ead9d5a5d9a6d8d17f17f129c692794f5240217920ceca71033a46746d850b38b561b4a858c5b529c942b615a95729d0342b485885290a463a02858ce8b0a4a42c2742d0b327ad145ea70851729be3a129f3c4d90bb9426e84d911b21321dac88953d79d16431c28f90b8a15342a49eb53c5a78a42ba9f2c5c31bbd4f5e7068e390d1659da854d6092d3259da28bd0a90a2e3a02927c0e3249d4f4e11295eb01c6119a085c10b0bc54f1ea4995cca78b3a1c28d90b4a15b431c742852721594c763378a3d0bee4e343ce931d0a665e1a9dfc94728e1304e71f874718251b5e9ff91df2c6e1b5a9d7c8b327e148de8d99236992f49a464b4293a7821d94b21427f9272136413f829314054eaea148c7888bb50a4317812f08b935566af8d471aaa48cc6b84d4d9a9a18bc6a852b9886619b495c53a78fba0362735c2911cd54db62e8936d00714e963a38b7685033d8414086e2a477196410f923aa7333fac9045237a46e4e1e3e38427094d48dea048673048646c40a681fb03ea565c9db84df09b206ac3f88051246e5c7a9bfcbb90e8e359a6c4c7451b11095e2648256a6e70b9c7d553718a124c329b6c1c50b06275a53ed241050e0c748948a7d0e6e0b729b5cb8f28522e4a593c689164d49cea6092732dc14da63a38bf2986b137c8764635986a320a27ec77f230613f44a84195832a18d29b1c74717210cee19d82b0a6c32e943a38d26832b0654308403d830a4edc52580cd042a00f25ecc74717b14d765fb93498e8e384a53ec31d064644a453e41bf8306061409281bea6833274999c747170d491628784b10c3504fe39b813ea33f1cdc922518fa93e467a20fc41f231d2a4e9988a929b4f1dfc6d34083a882020a995c42b2cdd18c63c88630801b030400653018e5254220bcc61702f111ce3398472913f042c44f4eb981323ae297ec5fb2b79195e32b873e87cb0f94a2752fb87fe06b24b4d74b12d13dc6037936293a71e647b8498f8e4e5e7a05fc5ff13a5003605f800c92eb107c4c7409f813e25d240cd593103125beac9896e9ffb109497d4b0197ce2e3cb228b009393292c0c18383139102c60588ffca5f72c54aa252e38f4214142fb930ca5c31e0c95086172ead4b0e22090a680cb02d403252b18882380a956c4312d614aae0c68fa6a54f0a2403083a8a31b00d4284918c8fd705943f5407f87e6254403f529b850e0d94172509ba1365322744c2490ce65cb408e8f3a88bb12d422e4965829a19dcb62455d89fe1304302855c874b0334744407f92ca00cc03f413f851649141f983a5027e25828cdc69b23354a661f6884aa523168c349527f838e5c32922c381070624c4aee521982ca5b8218dc31b275d47c6b24860ca3db17ec55451c986e232728e3c21d25351336266858ca37b071401c502b83820be407241cd839a40ac33087811cb140ae0e6866299ef39645474c9b993633da0b9c1732055336e3c48cdaa33f0fb40ac84312dd60e8c26a84c312a10a5614a917aa33739b42ff966b2ac1463e213893f2c554636300930ca3071e041c1930ca2f710c490783a902aa25428b2c431003225441d1514f844a088431e514d8f4256fa66dc78b0f1a336a8a0c749160d44ee337974ca26f0a2cb6950b3ad8e3a1429090b2a25f1e1c3e8511d8c5e31e2884c85b10ce4602876c4cb12a53d9e047854e9bb7016c02f81fa9b171c54254957295d3180c7b34a998996376a327cc39191a2a646234005800a1c6432789a515d21c8438d80050e32362c827c7190dc1362e26c84cb2e761d146c54ae98e3240ec370800509b2134c574871f17a2303e3a48d8c95d31c6481d94070dc20014b9b954f1bb613646074abb8bf6232e2fe8fea800b1c64371828b20762ba455d871b21f22aec46587190dc60a2c81d818915d226940028fe98e8e2e1255dc8cb0e321b84371828b2076062457489a5170232340028c850e3e413c62940058e321b8c14686e1280e1e8c157957921da1c543a584a9227a3fa44a38435000a4862465cabb119543e63a38b7ea1db1c6437087a3055e1c5427b84a91fd1413e2678f418e923182574c9a50e322ba438d904f0dc640ec1378f41037a))) (q (ReplayFast.packedGroup 6 0xf2073d6df09f900f6003803d0fba528a01ec7950079021e6998d79086e33c2029c0cf01a21d7a01ec053007a2b743c0862b2811014e029903b00a62b343c08283007a021c3b8854105ae12cca0e8256810f1c6400387dd13c22b343c083830efe4c34a258a4b025e0bfc22f949b010e145429e975903ce07bc7ae8b1301cd021e25a845f0bba0c0c40592410511014ea1a8737000e278401e85dd060608d4168805307520e8406480cf010e050c3c08381052a0bf4a1884b2846b34e48be92a709c256cc256828b07421dfc49a403da26e00f405282950956526a0d4cc95298500f601e816f8516483a01ec0a5052a1cec25585b30efe460c0b78f31007a178c7ed808f046a1d7a01ec0a5052a008c01e84ab2dd615442ae85470a8a0ea404782d70e321cc40978567035105be052829500461dfc8c1803d0e7612ac003845f060617740b7430388be1b2a0b7c0071a722414429816f05ae0b14168969d08f60c0c5c44cdb8f261f44bd48926992b5bdc2228c951a092c066f48a938e8e2f9a538d3691c05272617c84fc920b5edca5d90f30a3a43ba27dc56709650a26683949d067509e674a90e30a3e436a073cf0321c2437c0738e90829f12bc27d978a80ff0a2403f814f04f224f219dd4c52d2e10ec2208c9285130a249f642e585ca0cec170414f87520e840a787810efe241249ec74127ae1cf249dd1211f4524d637388812f81241603f97c091c3199ca8848978c2a2fc2405d0e11d22147c86b477180a6214c082c10506451d5ebc384af0e87141c284978a827f0dfc4a896df027d1b2e41c90a28afb037c066836c8a2f177428b413f89fa2542003c00702aa501c09f4007a532001a1eec6a907b915762a282d10a8d152ea0389ea8a770ae486544fd8abe1d0224ed1a7122d119e39e8741068a519a214c08f05c50fb6b73865e87bb0fbc86443d9a4b6519a15ec5652671001e1458006851f1f142488f3a8503567c3d74007857a0fb421483a922f21dfc1c08905280e0a3c86881550116023c1c183d9000e0b7421e9235063a07bc0f191290926508c44b92cd044a178c065828107ba432a1f7cde72de6238433e8e1c87bb430c86490850ee242a2003c3d9057a0fb421483a922f21dfc1c09407051e43440aa808b011e1e0416286cb00fa14ec259831d0e76001a1ecc2bd07da10a41d491790efe0e044829407051e43440aa808f0f020f741ec82dd07de19b423382b12f02037c07184930d62074c32f44678f020ab427f870f0aba0e94072951d0b725a0a1f7c3ed22da0af41ec82dd068245e4482828f070239a41f6916d05ba10a41d491790efe0e04a0390d102aa023c1c184ff28461d5c11d849d09261f1472690bb03ee157c02843d982aa463c1f691790efe50f41ee89051392501c15e842907520e0414790d10116023c3c0916d0e321cc416286cb00fa14ec2598567025e1aa41ec918b2dbe11ec05c83ef1736337c6748cef0cfa3c6a1f7c6a92c96243c45e936b1e361d1c85443d98aa204bc0d486791d5a155c9698006835302e418183d903510f760aa83ed22f22414a03828f011613f215ec15507da45e43bf9407051e10a41d483650702434415e916d06c6015215ec4ff05790a3e0aa83ed22f224141c0828f05ca0b6c3988f4a87b3336c58094050bd6551c5fa428f82aa0fb48bc940722da0e048bd836306ca015439884ff0e1e152c2a684c10b5a4fd2140c77f0f0249ea0d4cc19181630148e58bf080ab0bf4900405380aa024c02983a882ab0fb40d48155050224141ec837d056e0f740498279019227aa140c1a902aa10a4a038295006e00d4140824107de052cb52862b05a20b2415b849d092615f43e2918b03ea493c72692d30e850a06a038295004606a40aa842910a605bc04980cf019a0dac24e84930f8a119c0fb8a9303925ed4900427d89961b9a0d4c93d07da212c1f68155085206a4148963f293624d440596a5241e45ec254877f2619095e8bd827d051e45920d4d5df280e0fb414a80370852055440581a904823cd412b828b1e960b6a12bc15507da501c21482410476396c122836323fa03943bf89ad0b6a460a0d4d40707da0a5401180350852055440581a90926127453887c505020fc42c181f508ce3934067825701710a0601b814b1e6a5e0473941a9a80e0fb414a8023006a10a40aa880b12760a0472e814b2d4a06a418d93cc9cbb0fb40aa8f3506c60a2c738493b9276501c1f6842902aa052c16591fd0efe460c72e86e69e6b00d43d0937094e329c42494ae9806a2ba2796d40709293ab624981e30b190956b71850d04aa18fa738d17905c20e041584e5da54e5b3272dc8472eaa05fa723c39b0f052cde7ab92ab1d49201e79a8191031e3cb23dfcf931cb9125632d9621007110164b388070e790e8e202978a84ab0384965416fa4f243da0aac15507da0954214958b07520e8c1648383092a1274249906502de06b44294495848249e20aac3ed04aa052c0aa81a10126033c066836b09260a2c482916d08cd0fc683293d50931095612a87d907e21efc8b0977f05964674214877f0746079c23c849485d33e7c9e78e5a84ab0a2c371949307da212c12a86790dbe13249af917a84ab48b41f6884b0852524c95387190bba278436f917d09c224141d48183095204bc395825505d22d0459b8ead1671) (q (ReplayFast.packedGroup 6 0xb5425a940707e6029c1cf913f2a421d2c2d1873f0e7a0b9c255843113c20d7c89a8755085e49f42368227040a03d406395b309c201546c995d92e9e037c33693c2818f10c41cf845f0ad6528c33c857b0fba07dc35a81b51e661dc49a88359143e139a053c7ad121a219c89c8915114a351c6bd8cb11a1629045978a45285a11148e183790b3e0edc37d852b018e422a041c00700320eb4a479493007a0a2c37182d50e3212d41fa83f30106341c0538dbb1a7e39045b68d8519fa0de43cb874718324a54173840710e621c443588a3110a0ee4237818f0a5e171421e8de2814f001c01e83f50032020c1d6948f29260a2c37182d905860b541f989e1096a0a0c683845f0eae1b8c38c8431014e21ecb1f843d226a02cc270873d2f1612b407085b902fe5a0c8fd815f01e2411c129902882bf391c31e87a6814f1d1c5d78c1116122e6c5f883790f1e45dc95180a7053a24944938229053621c445e886b0c5e0ee40af81ba8507341c5988d7d196634348bb8379124a249c45e886b23521d146b48d57127235843178d73028f15642b0978a8107001c00c845f075a523ca498757007a0a2c37182d905aa1c6425a83f507e6567c3d6890f10e222f4041814708622784141887b2c7e4a5421e913501660b9c270873d2f165a4c25680e10b5a16e40bf8e6b2bf228743bf86451b4a06a440542838862567c37187190f5a246444584b5050604bc1d387810efe0e041c1893500aa137402e80e3074619b40fd8227164e11ba141d59f0f5a2464445828306aa0a2423642838f5a2434433890f10e22ec45858b9d17e62e7cbd58379081251e48f98bfd036a3034b868c06828f020c003803d291e567c14586e30e321eb44869139121e21c400c82d5075a524c21889e10e8e051c43d843d226a1cf43a5913f0e8a0a520a3cb9f028e081e03a913e828f2e7c8bb8bab22562e5a041c007007a0fd4a47959f05161b8c38c87ad121a465c48788bd075a524c3ab84b507e6020c6a58d7f166632d40a3812f086227841d38d630efe18bc6ba94a10fba466c6b584ed0fd5051e0039493096a051c26c87451ab1051e30a8d628107001c01e948f2b3e0a2c37187190f5a243489c8019075a524c3ab82d507e6020c21889e1074e1e043bf8383028e21ec21e91350e7a5e2c3a580e10b7244fc0bf86452d06081c0d44083800e00f41fa948f2b3e0a2c37187190f5a243489c801905aa524c1d6812f00c227840a180832b6610f40a3c747173e215a041c4b511021cf43a58289227d0066a49828b007a0fd41418a111012020c60a801909921d246ef408390120a2c508812f000e523cacf81470106278471791f31c05051e0039493075a0a2c508842306fe2264404948f2b3e1b8c38c87ad121e22f40a3890d22720a0c44b8019099212ac39e874b0e924f04663489780c22e649e0874b0e7a050c440414780c2501c0a388810072132c26484ad2cb635520a3c12f096a051c30a8d5e9013524c1458a11000e108c1bf889905061b8c38c948f007a0fd440493db0e8e001c01e83f5291e524c141828b1422108c1bf88990dc61c644048c95025e12d46088b9b091a249445e874517c624e444b4cdf8e8e304264ac007007a0fd4a47949305161b8c38c82831422108c1bf889910121d1c5e1480980c2501c40481430072132456ec7470e8a2f924fac74717892026acf87ad121a44e4030837f0846501c40489f5227e1d1c9e0843508321d1408e8b8d099200e24fad59f10121eb448c888b00c20dfc211874b0e7a220408e8419086a53c2404c7ad121e22f4030837f084612d4a038809227e10d420c811d0072132c26486cb0e8a3532404c74d0e8e2efa1cfc43b088232721afcd3519e620246bd401986fe108c998803d000e0e7c44c801881070dfc21181c919ee020a141c37f000e0a0c17a80a906be3ff244cd78305f60a9c232483780fe1e9a403cf33151e088420c47958e7e0d04388410d821a0e82232c41708ca105c10e841c8ee3409c7478f891ca23fe23abc96725ae1cf2217c42f0645081e14a95750e8a081c2228d2e8e631d1c7004207a52e32aa078ce91208e423c8148f491f16437c7e590d701e201041948111040e3dc234ac4ab0e7918ae40386951c9d118602b8092807b10c401e43a9842a0f2a0c2ce49030a085436943a1867e0db218dc4610a210c0ea2287e4852b0a5422284411a010a56648843b194908d6a7c858a82df141cbc5414b93de197a09fd5b515ba00a201ec3a1007a05ba03fc69b019500f6a47803d280e0a54011813f060618ac0a596a504861e5403f8235267d0c0e1458302846b0c6c05c805104690e7644c8836860700f4b1983a9025e4ab41c1813f291e501c14a802307021dfc3c0800708be467c373893513ea4fac25a84ab0e7a5e2c3b883030b5a0a24405413fa80e0a54011877f0f0200f43398731027e5a941d487810efe501c3ab8294827f0e741418383005204fcada8add817203348fd4acd96d21d1c5844a1b9a0e428a3cac67302965a941218a1a8e6319ccba5932f0d360a54257863a8d97072433686050ace198a2aec217158513fe07194e8807b00f41d0c28b22d9079e8558b50807b00f40f342578de21bbc8224235819e02aa01ec03d0e7a12aca49403d807a079ea038294807b00f42549492829f13fc0a7403d8f2a) (ReplayFast.packedGroup 6 0xc37384b50d9a1e343f587a90fba1eb4487890d10ba44e44f08add0cee4c9426980752a1a547c904812f271a2ed43c687ad122a229420f889895bb1fac3c687ad0dce12d42df920906f927863f586cd0f52000c3ee80d9241201d43c687ad121a44e4487885d2a3e278427d841f8f1a1eb448c888b121e21c467e4003885a1b9c371800315ba16fc9048bdb07462bfc1cd80e301a2038413695b320324ffc33b8549236a3cec147807d083d2b7600187eb0f1a1b343d686e7096a501c2df92090746038c90082fb186a0df64869139121e22f45da8be10e920df223cc90f117a31743a28c9887e30714ae840038fd6001c366842d0dce5284001920917b6015c336878d0f5a2dd4a86812f2ba206d41f8878d0f5a2b74487887124be13ea1f8c78d0f5a2cc44864057a41216fc21686e722fa56cc02a80cf01c60d8cb64950109562204bab805707e2107e24782da800710b4a50866d0dce501c0e486cb2b9e24fc20f80032b5a3434796847508f212047a58f3b00a20b6a52dd1ef21d920de1c786730486347c0a4883725c101d63f5878d0f5a243489c890f10e2001c9048a5b185e01d47f44a5b991a01d461c46cd9a66296c21987eb0ce6001c3d486e3280e1b9c46f85c50cae406c8a5845f05ce166c680920907461d5c06880e12a3204bc69f86cd0486100403e8b6c9a7f19cc7ba96c5016647ec01a895322f934ce52d84331012237ca8182e71a02117c17786e72942504c44b87eb0f1a1eac487885d000e1ea48d5812f24122f6c68f86c9047a090cb35817f080211ea68fc4330ce63824b62933f017e071c683c0b30f4e39dc01c4d018fd61e343d589191116243489c890f10e2001c6809209185e485462489a91889340662391a11871296e80d87eb0f1a1eac4869139000e296c91b8d191a021e343d5891911162434433890f10e221745ba8d0719fa547a68cc6e709be132ca03893f12a63436bc1920917b5296e80d8a5b0dce12d43f5878d0f56243489c890f117a34045734d059a4e45fc6954a5b8fd61e343d5890f10ba406ca0386e719de30dc48c888b121a44e44388d05246e340452d4cf79afe35646a5969f1ad5296ea8f88671a0e296c67b4d0786e2342c69e9273164934163d487eb0f1a1eac487885d000e30dc8d5812f280e1b9c677901b0ce616fc9048bdb22fa56cc02a80cf01c60cfcb6493ff1102015c16d8401048641940f886590da5340690489e099fb01d467bcd830532305a03ad42d00ea3eaa61bc00716e930be61d8c37091a30ba677d01b0ce6109c0e486cb2b9e24dc00196e913ad33a62e58cfe97c330245f08c032afe33fc60b437d86fa373a659c90f117a1d1468c862f1a2932b6717862f1c05327e697862f1a4d0af6736887d0cda10cc15e80bf06d20bbc18e4c99a23a31a25bacb751e822e025c6c7470e8a2e3262ecc590c5e31725eec7450e8e2f725bac7450e8e2dd264ad1e32a2e0dcc64e4befa75631a236ed17d0eae1b725edd1291e960a9c90046dd874603840bf86dd0c7a2f5e2dc873c976b1d143a3907717b62f74b8b8be4942345fc50848f791ee4c1a5d1c45f214642d441cc1a9107213b464d4b6da14642d474390c30a3e20e25b4cd1522fe345a5a3c8b727152cd63d08984942328446e34ae78a5618bc5734b3189f610bc52d8b279bc21d2460b4aff87460e6c071826b24012b9e6e78749180529065208782940f1d145034a418bd22876306852a940f14ac3a38a06942314ac3a48db093c31d1483b874717ca2ed42468b8c9153154443d48a38d420e8a44ccd1f1a6234ac69a91231a21225e179950290f71d2c39e48578f9607ec12187dc8dbb0e8c36e80e12d6905b63d3816c82eb05d49c4480b9aa255d46a748098fb63c4a3f5c7190dc51dc6333865e820f083c08344fb89f62e8c3a28bac8b930334af045c585e6195a175c8a924920baa2cfc55b01c9012e02584a08ab32254ada452b8a5636f43a48bee8a571d1c3a28bd689f71d243a38d1e88631774861442f97321d2466344238e524fe2204c37f17c61d1460a43f58e921d1c5a443f38e8a2f6a1edc0cf0bc90eb626e86e6874f59942a742838efa538c141439f89a640421cdc05501c60e8a1c1c2a9055601521a7c34f00710e061cd92e086ff1d243a38dde86fb18bc6de42958b923cbc730818d1ebd0a2e5a38b34800f0a2c00383db05290d7e1af874522810d7e5a4874715fd05b6950816c86b3515420c434f93de13ea14ac37d241d0a26073803885075294b94865e83771cfc05196d70071057e96d80e4814f16e4bc540878b961282041c087193232b201ece65031a3d8a00cc22f00e1001e1458007007a0fd41f9948f29260eb437182d50032117c04180a71c7a2da45758d8119f2390c6838ae71a761e3c1bc843113c238040af8c1510f64a5489a82e70e7a37b43a5887712564fa20afc0c7045e08a411684b502be0b9c76391350e81057e1bc8ded1eee21cc43b834f10d622fc49597ab0c5e327c94891c281e309b4a2440c7adba4a2c442874b10e2549c39f40a78106001c00c845f007a0a2c37182d90e32523c1f9959f0f5a243c48c88711116029c5b58d3d1b0633ec21b925722560de4236822d282a48c40c78e6e814f001c01e83f5291e567c14586e30e321eb448c888b121e21c4041801908be0eb4a49875705b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a245fe8be52d3e2f52405d7b1217a1d1453e874d1015281e34e856504351b5e00182490dce0fd436b8033028a0e6c02a81c7019e4ffc0f846d78dce092400183f51662001c3f584df0ce6281c1d186d701c247ec0fb87c70db342cc36c4a07837a1eb4487885d10474e2c2f0c12f16ea49c427d43f5a80e1b9c26584df128e250461a42498b7e0fd42f08057104619cc8a586c9112e0e7c37387eb0f62243489c890f117a21c425a8003000e1d5c8be8e230ff610cca03867315e6517401487810491178602b87eb000e0e7c3d8890f1046081a1fac823073e1b9c00383f50b7e45f47118a7887eb001c373839f104616fc33995b322fa015471180cf01c64ffc2f090650db1081e438852b16ea13eca9d837307ea2c2c1038afa9047015c3f587b1121a44e448788bd10e21b9c25a8003000e1fec46f83850f62243c45e84b50f4a29021cfc0570dce000c121839f1046001c3f58a0694f345f42198673267e07d4059913509c21cf4bc584ad01c216e4b5f4a11ab6645f41f3838300aa038c19f978b05b602244404a07896a228e3d8890f10e222f448691390ff5208e121940709be132cb85814d23622b7c1d1889701c21b5cbb947fb9146237ca8182e70ff6208c3a28dc122fe372a411ce0322fe386a3fdc7fb0e8a208c5b4917f24de4d6c62c47fb9a0a1fec937935b18d11fee306917f0ef2081c3fd48a38a56281c508439f8f4a05dc53c88a284fb0e7c13e4b31a80e20dc3734aff8e8e2f52573c74717f92b7667b8d8294fb2f7c68e8c5f1e8e354a529c74917a1288e3a38da093c327845ec8dc693c31d243a28bf892cb2d5c3a38b0292830aa4bc148999c261d146e248238ff61d146e296731a2d1fee6b387451a9d081e6f6843b040d0926373805d13d506ee07282490ff6208c34e81ba86b31e941ac483789be132c9df427da002415413e96e2903319dc00f8157005106ee7268ef1037509261248673085a39fa2e2c72b1ee511e624a80390f021424322428f8bee1e940bb95f4837709243398e8914a505b60bb81ac827f10b409f4057a41205b400180570dce132c26f86e3074606ec07180d101c20d9415f920127fe11e480c828f0a9111e6210844f05f62064a7341bb80060f840b680570dce501c21685c50dce0e8c071920101c2034437181bb20320e0c8da8a228377501c17d8c3483031aa486490b521863a1c28f819c82db000c02b86e70996501c26f894728e2406c2fc866911324eec1f0816d074a0e0c0c083ed06d611dc24481c727fe0f540a68e6282db501c0b695048303000ca0386e700ae137c2658947113217e49dd83e108d20e0c16d80512485015e37385bf22fa56cc00183e1241212d437187eb085a015c1d180d101c206041b282bf07364ffc1c2844f07aa48aca0582410f0a1f140fd87ab025e243c45e86150a55060600192090dce015c1d180e324020b9c07080d1203616fc3ab85dd22fa0f8425a86e3000e1fac0dd9235015202cc89a84e10e7a12b43a5925d28ba06f43d58479128210d4483947700fa0604ba988369283243c438913f25e232cc69e41bb8dce48240018057203616fc25a87eb06fa1ec202bd4070dce16fc8be95b3241219b402b9235016644d40dd80a70195015e93a842d294248241c1805691331084227938f05f625d241bc28b289d1b7611d89408b871d243a28c1680e710cca82836514fa09049338964800701cc3f580030dce1b7421791f709a6501c3d487dd0b8601d43c38745198a32dc2e5918519fe1a0c66182bd1981170e6638ced19f632ec2e1954319fe1a0c67382bd19b91b7603986e709be132ca0386dd112e254a36ec007000601cc37384d32036346436e84b50fd648243d8890d22722454452881b266650cc097942f106e22646098ccb197a5a7c67048999e8e59cc5cb4837994a32bc651969f1951206e3a38b6e8dbb30ac5cc8c9d19f63d1c65840738fd6000c37384b500e6206c3d8890f117a1d1436e481b99a601ec67346dd997e18bc66146cd89ae13142e8407380e61ea433686cd0dba1f748a546dd800610ba366c0030dce12d4a03842f057a1b3403a8745197e206c66046cd99a633ec32bc81b19b910be5c6842e80eb1d1466540738dce000c00387eb203601d436680730dba10cc32b82e70e8a329460f8c9126b6332a36ec6cd00ea1b9c2df92092b660e6a366c00300ea1b9c25a87eb11be4824acf87ad121e22f45c68ae680eb406c3739407000e1ea467780750866540c44b82ef0b7e49048be8757106e100453e8367017e2e8a03ac7eb000e000c80d94070dce33bc5c680739962334c6159661193a54ec64a87ad163a04bc487842f10e25c140da8d9b19f5000e03986e70006501c21980750b8b171452d4075800601cc3d486cd00ea107e3ee91f682db0bcc52d407580e617e400186e709961ea421991ef0cee501c36682bd248254143d382f31c9600e4094948704760fb2039c00311be01d437384330cae0b9c25a878d0fd601cc3d6890f123221c445e888b0b7e05b43c687ad0e8a243c45e8cb3234235320b6cd55242a327a039c7a9000e000c46f80750dce10cc32b82ef0b8a0d942df9235248245f489a838f0e7a45f43af816d249e1b74120807280eb000c36680750f524ae203ac7a900061b9c46f9407000e0af42df9235248256cc8be8d068007) (ReplayFast.packedGroup 6 0x854968476d8efa1db268ec2d124852b86002913e909b01b412d432f8e6a4df212dc25b065e213243ed1ef0fe11fd634091b9285109f6bd3859c846b34749c84177a4821e9481a93f719de08d40bb8c9104fa5ab486c875700ba1384440860117b6191211ac365050e40d49208a5505520aac36e887d016602fc3fa83c913d502c657080b1046934768db942899fb10f40ba4b3d93de4e8a401c80322252b7e143817524820d9481a8a5519fa1b7405982a90cda27bc1f681c71a3a00e238bc66f15be1fc4265861a8113022401c8f610992179e16886e689672a8c7bd964f281906ee39b87db0ce61c5c9c097a3258e12ccba683630375173e3ed946d08121364ace913b00aa13dc06f80150c31165e5c18747191506f60de820395fe36e20dec249037a001459e8a230d06548437e85e72a861d1c3a48337040603dc2cb8a5f14c6173a59ecbd117963df45e74b3996722cfcaea8b3c99df56142df96ad098a3faa27bc3831fba01521cdd5850b7e135c267827b12c233bc1cd87a3055e13da677c1c52a290e6e1c1839b00aa27bc06f845506c6211467783cc851f19a41474d9ba33250a26c9c72b2e7529ce3c79354851f17e40138a731b0e05d4265827b12a509f6954827d0cd20a3a6c2c72b1ec25cea2e2c0e700723fac1d642498f461cacabc82af2e4a16dc2e289810492362c37045c5855e1e8c39584f72e4a403c2e24027804e24e4465919090871ccc4214d7f8d0635ca6bcd64f0dc135ce35c910b25dd03162d780c49ad74b144944d67906e58326acc79f0e4e4c0c37182af0e2a13dc2548fea9aab1b84371806313d50f461c283d10831354601080330172056c9ea4d4d8aca1cf26a5c4c909ba251a69fc33f240134ce0ed831e9a3f0f340cc84969a3b159c5ed80ca86cf17b49fd4235846a1772124c45702fa0f3203bc38526a61164124836700ed3156adb8c549a3348041c18d0da7be0b6a683c4f700710f961c2844f08420f92682c1d5063d33de67b8c5899530e1c6544d018cee055cae7861e99fb1aa41f785dd02a2444267bc1572f39086e5ed821a99df2b541f64cc7828e3292259c42d08ae399a0a7c14f0abe12ca3b6c7810ed933161da8157028a0d3a660c739145932f62af968489b7009c4a984db02ae188a221c443243505262168241029132ce2e583a0916322c44504caf870a4d4a49dce9d171a52448c348b780a64c2a0a8c93b1c6e4f946db41418282054445b8285128e4c3a654c277261d32969ce85bd2b92296472a821f111902360469322955705c45554ca3a73a327e2b08bda992b0abca974c91870e47aa4fdc38512811fd63d28ae92bea180401c428fa00241542da828f0fea0864b5382b713f5317e4f7939c98bb02cc40c480d889e203262ccf29097930d62139559186a225a5cbc55f0982503211fcb9705f2156c11f4b97884e19e45cb4c35898e3a5a617c85d10e229fa58ac0b7086619e49b38b1503ed134633c80b509a1305e17982de982750eca064be1a2c61cf43a080af11192f7e0e2841c82e75eec0fa413d827a05ca5edc0a70e792f662af8936976b157c01c4ba3a5ca04dc57d40db884e036a5cbc14916d22bca065c66d2cd6032a5c6c55b16db2cc439e4b69838a04f40fa4b318ab616b4a06480380a6200a593cf330c7d2c5608e8e2295e707fc39f82fb0071167e3ae859e82930524126459f8e7e1cf417c859e81b719e42b085bd120207240e680da95bb19e42b081c30cc129fe938960f0df129f60e4866d14fe4e6a44bc8970ba129e6799817f071a236a520c8db071a57ca508ced70df63c3a4ced0db0df6412a451c2f508c9225e17d896e9047547c5b9480b8e964d623fed037115251623fdc37323911fa61c597828daf1d1c5bd44f58e9a13d22f0c1370fd11506a0380c4804f17ec01343f58a823e6a065c1ef01950e863c897ac873f572cb20856886fb1e3466a426d9cb21ac2124c2f526b22c543ae9200840f0cb4b2c41ef8142029433041eb885a52820bdd4270bf226720bad20900ad0366440901280fb1e940bd86032be9015e2df80d900ae1ea403e87dd0006001c3f594070dce2cc48fb932509be132c0de87ad121e21740ba8953006607ac1d180d101c25a249ff91fb0bc207c20f5c0d90006015c3d4807d0fba47dc9928b310fd606f43d6890f10ba001c411417581b21b9c26f94070006132c4a380570f5201f43ee91f7264a0e0c1f391b112a63e343fe817504d903663d4807d00ae1fac0f587b1121a44e448788bd10e21f7400180070dce1d5c25a917d1c46036421988df29420e8c070968923f607c4ba7913509c21cf4256925d28ba1fea06cc6e7096a1ea403e80570fd607ac3d8890f0fba001c1be80d9040d07ae02b80070fd61b9c25a88a30f521b8c373805700fa1f7400182490866237ca81914b29420bbc1d191f907ce5a9c15f97b9058a07ac0f781b28493000c0bb87a50dc60f9c3738a11070a576c97082c5035d04b62138385038a04f40b89143025903c60a48e5280fb1b9ca03824900fa225c52d407d8dc61b9c12484d300060fd41c194070996137c4a38b31073e12d402b80070fd61b5c113824700fa0e8416d880b0bf2392c50383c3116603c40a28f6881e3501c01c82f701e1202e0de87ad1232222c4869139122a2294520880b09f5290656e8c13164e)) (q (ReplayFast.packedGroup 6 0x2464445878714c6299452f913f2a4249f4236874b065a168c33d8227040a03d490b81890e7e001c1738c532bf6109c53e82fb1b524fbc3458d95072e0b74a17965300060514004408d803611a43ee8dad1b6e49dc48c888b121a44e4487885d000e314c04683d107260e64934877906de04bc688842718ea5c446d443d188d2006c6db92771232222c1378175290a3444afd928305ce0c0416f8bd0811b006c6db8cbb2a3e1104137808d02e90c0e8d6927085bb5554a90868b072d023600d8db7225e47943a586810b7a36a2042c16523521c04435867b110e4fcc369401b865e0214688801b08be36e465d844515be428a042ccbb15be0214ab3834d0036351c0038c5315be023416e82e18e6a1f0a16ec67b1b721f143eb8dad0d061a041cb8da90f3a17fc31d89670cb902366dc844106e22b7c1819607052e09bc39a82dc8037006c59f873507f9021665d80850fb2237c5e88749290a3632042c00718a60dc46dc87931a8e1104aa094b308da09bc3a5888710d65b848c0815d052e2a7c9ac801b167e2b7c39a82e105ba02347c1401b96a636e40428d11003636b42a483e51a8e08bc1e884352382220c89c926b181e0e5a1e8c01b1b5a021468881890a920f946a3822f070a2b7c6dc8a6507a2365409b8235123636a21e8c79f28da1f1c6b383d08a93006c6d68adf1b7232ec4978bcb0882351c3ec854897970dc46dc803f072e500c95f85f71a8e1f1430e812f2c0524be65d8db9003636b456f8d95026e56941cb879d03d650046a343038f260edcb4691c283d70dc4220960280372b7c00d408595be36e41b980850fae595c4978cbb072e11148d4886910ba29248d58d95025e0c0a042c37315be36b40428d470fb22f2c6ca942503d636a25e5c0851a8e1f641b98db917964afc65d8397088a00fa042cdb906e610ec1179603026e365433b8084989f08bcb454adf87d22b7a607c3851b725554a378d951b5204dc11a4adf95be48845e84adf95be0ffc59f4adf989e0e5c56f8cbb000e314c1b88c0f1972365267ec735147932e6a128da90e92051c6c64c0f989e0e5cb298c0e84ab17dc3ce960d2c5e132c12a9786989f36e465d800718a60ffc59f81650e6a0fec6a384710ffd3136393879b21592b7e3cd872719761eec3cd800718a636e43ec87d715c6351c6d6826f2c0e1ffc33d86830d02057456f90411b512db642e88bd16d92f2e6dc86772cae36b45e591d71a8d2f2e1178085a72a0214097938d072d0216042977496a7001c6294a23a7b236ca1cbcb53144635145e58da1072e36225e5cda1144635146d1874717962f861b2828719f92db61ca87792a7d288e6d28adf1b3e2db45f08d0f15be52fc62791af197236846268da3144610d4a59835524422f2a511cc4f235e288c65c4c4d95c210d43a38c4c989f2f846878adf297e09bc62794b31b420d341aa80a91795313e2208cb9086a288e5f08d0f144631366578bca97c32b7ca5f837308762f8499d87d104de24944958871111637b494182e7069a0c047738bca97c32b7c6cf8b6d8e9a36825a9c00718992a663d18a99070a4c8256fcda124821d1c5e54acbaf7e4bb252ad407054b17ec3be85f72f7a1c9cab985fd0f020a94a798ae2942b1cbc44d49038f5a49dc3c48db48c7318e4ba04013a10a428c8368ef900263f12480cea907663b32132c2652f19228e3c1916b025223f2425c1fb03ee0474565419d9d0a0674867483d9cb21aca0e6c4270cda158448081cd22a22f82267c4cf266e1db65b6978a8b0b45a47bd964f0b090d2e212935905ea47fc27e896f127e0d2c45146dd8fb645122e7d5c90b7a158417781812871142e50a850a89b705349c38243267d13362eb84cc8967243c48688d122721ff2240c2b90dcd112eb44805324aa1d7a1e9c2ef06410e6e294851d1d190b5eb449238854b187c311877d0f8a1eea147d689262d0a2e288850f01a2536a034c06900de3a0a0ded0cb0756214c16b82d11df24214912902283771f1c3e2906503f2084c56141818b5a1d7a021c67509b5005600a80431fea0f840dd404387c2166c1cd401587c2212c2e7800507c2005423490cb0086214c16b8d1c80870f8400a85cf000a0604865872b1d0e010c02b85dd050e1b7c86193e305160a940de8c4e80870f840218199850e2952021c56b07c23a1c00290cb0e56066416d90850dbe42bc02184b3216a4f1424f883d07a50666a308469085a4524240819908963d0a0c0d0cb0e56009c02b85dd05a20a3c9f581808b9f0f8400a876d1096475c1f082ab886232941ee4015802a010616282b70dc500561f080150e6e4a6c48185ce802b0aac15791d707c211a42168e8710962b7c2e7800521960afc15c86dd210a015c8118015229201047bf8f071fe6120c0f190a31df2244eb7a89128b9f0f8442582af23ae0f7493a83828863054421842ab87c20aac39b929b0b9d240e00290ca8b9f0f840dd83e107350aae1f085cf1e86475c15782ab05520f84425890324ea015456fd3f715bd173e15782a916a619bc2e78d1f051a15da68fc93900ad173e15783e116a619bc8b885ce96a70abc8eb83e1004e4e2c1ee80050a76015a481c6a921922d4c63781371bca37ccb5b8df8833310b41e68d1f15aa066408d87c52be5112e81e83ab079a428c56a8fc50896240c8368ff32df2) (q (ReplayFast.packedGroup 6 0x6647148e3d0b9e05da0ccc00919ea111480d8e352ea2249443888d11f564b7417385510e81060e094838e82fb41e4ba84179887a05de3a28ddc82e338f43a281471bb9057e66f8e3c828337743a28e3c827f001c64340f7a80e1d72078c34922524802076c6830ec209f2075c683251a228203ec659138901761d5818902ca017403e8f9505b215cc0cd8e991ffe06447a6407d8a2a0a2cb27850f1ef600d40c182e880bb062428a805d0516593c2878f7b006a060c3df405d83123e542b9819b1572400c7a781911d35015e153826908c9011e3a38af4808b3114587822f18f9005632386a88013001ca038009008a0052004c009280e2abc1f08176808b002486c859b248240d402e82871952475ca038aaf07c2011401c84ad0992015c155404580124fdc1c48035001243642cd9241050e475ca038aaf07c245f42ee8141155604fa004d40707c2001c01d800919de16fc4b0801504f60e240b88c9509ed00268eb9407155e0f84003803b008e00543d296ad049201142e2807d1fd6180400497c0808b0f84a038007008e005412489a50076008401b83872e660aa49df840505ee40f40de80451a31011e8eb9407155e0f8401d8469008e09241c180eb07c609ec1c3973305ee03c4120858f2a9e1c641c3973305ee567413d825100660e0c9f58189075603b435491fb02be1d2c39d8181218640f47f990bf1f8a0f7486480f70d6e1924906913f1c4904fe354813e82bf1aa439e95070d5a04fe02b854881db03b46a640f19302057a076c64705ee1cec3af818117b6086c2c795b3216a430c7f990bf219215ac07b86b7094608142a9839d046d03ae1f09407049200ec02a8455067e241a023d40707c200ec8ed8c9104920152004c03b280e17144b091d7155e0f84124807d1fd64cf415c8007280e00541f08249008e0f341f08007280e005412483c7001101f602b843080135ab4a0387a507c2001c01d803700461804957807d079203ac0cc8289126a5f0416580090ace211409f40eba67a40ecbe0407d804600dca03807d1eca27f203ed40715d21e941f0807d006e011c4fe83cd0952120203ec039128e5942023c45507c200ec01b92af00aa0f140cc4045808a0dac05f803b155e01f48fd8981085a0d941f0800702b6011ca2e87810a960aa41ea833d26363542022c3650089011e9b28ec8808b115c0be803b29ce5e5c1c1403b889e0f849c0803b0cf2545407883e1152e4e3c17c844f008a124c0ea863b0b11011601d86792a2a07040788421070a4e84003938f05f6113c4c0804526f21e94244854b02f21e0a022c03b01e20e149d08007271e0bec22780150292174439e84c9166100eea8a81c1038a49d4210838527420f9407883e1152e4e3c17c82fb24c6113c01d849715ae124c3e28045008e150402b873d12c22f6c16482cb030235540ce404787ca0e14210844f271e545493193a105f60be454b83e101e249d40e2803b15ae124c24b87c5008a1cf44b08bdb0302054486390c5057e0fbc9bc824c808b18ec38c86e1000a4ffc0fd806117b6152c1f790c51fb2054201dd515038a03c41f0838527422a5c003938f05f2498c22783e5048209140e981d503b200541268a010f4a00ec4d2862508d218ec244804529e60ae415b8e810ada03ac2808d8e808b03b415982c5008a428429d8ef6808b18940a896a30a2a14040228ec51dea3bcc7538e45009213ca022c0450616011c2e14045a03e40740228f368567431c77d908907fa4092075c2b305720adc8608efb1e8a422485c8e8b01d613ca31dc1810e7914ee8109063210500ee00383852742090400a938f089e0bec1f0951503aa093400281d908d214ec244854b0076428c77c89132109170e73d907f09e642022c5c5c317ca1d1c6f0454987de054486244919bba377c9778de287fb0c2cb5140f1aa2a15243ed8357271e1cec1f082f9089e100c07884930dda0eac8668a8d21920ff485140f1aa2a07040e2858b08420e149d085490f8a4e3c1f082fb092226042b180390c760afc12680f10dcd18ee371858ba71e0beca8a81c511fa162c16586e08b174e3c17d83852742001c2278907002a0a342a5454988420f8422784972a2a0764a3a43fd866e168c94e87cd0eb10f4612280e486b32f6c32e424d889e10841c28359101905e612680b502f2162a1b1c1570fe10b76097822702ba06b200dc225123d000e001801b000e314c38c8db7000a1b8c137926d1975000e6dc83631b1a000c6a3815518a6006c6db9277121e217416e826f24d2344446f8a5286c7000c6a3815518a6006c6db9277121e217416e826f24d2344433c974d1b5a243c42e92691a22006c6db80db1b524f2c25942dd8006351c0aa8c53085a006c6db9277121e21c442e878714ca05d433c82dd1a224d2c09789391b2a1b4459f824103ea29fc0da8435088a4d3c65d82e707c2241c124836324010b7600d8db70006351c93b890f117a006c6db817502aa314c49c86e71b2a12d430a81370c5e04bc59f8da9048252ba001c01b1b6e49dc4869139121e23445328003086a110421d8cbb1a220e14213841705ba05d41d682fb2b62174216ec43508763444213844119760e1420b826311b606d409d8da9003636dc532828d13d60e5c2f99575011b1d2c3e6873d0aa2194a001c08d0d6a11a400d8db724ee) (ReplayFast.packedGroup 6 0x2c846a142b59b5e36ec6a48d97168231548e6415b8ad2056c16786e702ea12d46dd8a230ad9056e1f383310dc61b841f28ae5059a0ad425a917d26421cf40ad83c307821d2c2b6800521323a9482f8b371f4e20ac874456d9b5e36ec4588d968ad31cac9cf93ba85970b2ca0383850ad21e949578feb1282237c3738003130a13740ba847e8ad300ec9d390428597501c019801f2d5a410c4f78ca522fa1b8437380030bba0b2c861876f210914ee197853a8aa71cd4aa783e90f3e501c91086e30dc20f946ac838308ce12ac683454b84de10c22a4c7470e8a2f4c9748d8e8a77000c0048541000a0f1c2a4853b04de4824481890d22721d1c5ea8bb32ce62f3a2a4c74717411506001847f00060504374453bacf22bfa287c7eb0fd913de097978e84a3000c1288cb702821d1c5c544a3800a49da12dcc7f005700ac245850f09ee31f4640853b184e26a4641402b84b600ac251453b8012096a16fc8bd11a20b7a12dc25b18fa13de92084a284b7096c27b850f190113de38d8c7e84b71bac62184a305fe270c641878f0a1e3204a39890f121a2464438913910ce222c27b8c27278229b43a587530a76122cb6e928322565d9410280f504b514ee9ac84a289ef31fc375850f190251cc486913909ed143e91084a289ef320c8bb84a3086a32bc31a44f38cf65372251c4a316f913be3cd87271b161b92267c3e91ab1128e3a38c7e893317dc67b449781c615a2245cd310e8a1d1c68d8141175109fe33a827e8903390c21d8d8088cb199c9e4445d94223c9222bcb09170604dc5f84117822e184222ac71b0e3e000a228d3c72bed10f639b973c886324e40ba43fd8f362852023c04707fa2c32023c04716210ff63a28b10808f050402343ef8bf24e7a02ec4ed00b90f96b7886e287c71e3ca59434f97662f5489f86fd2aea10ec33d8bcd174223841a743e1975e306421d8bc287bb40e43fc43d58a0a1e8449192e2837f292caf281be8793001c61543c58eba4d621cec53f01550e6e429884a84f309e41cd90d50a423a3a0c1cd6b2ab905de118894d0d8102361e28c8d18720e74046843b2036311a046cc8d073a0f141e38c39011a060c63c89cf02ee30ac0028ae1043649dc3a5868b16ea243c48c873f0e7a31c4073887111160b9c1a096ad0816101c0da836f2036311cb6e82271fd6570437383ad02b6534a0bbcc8d078a30e48e9913d121e1d2c4388176878f050411b43c591be109c646839d0ce6406c623808d18d2060c63c89cf23a6243c48c8b75117a23444458c9917de12d409786e706d60f14113915508de50348868587086a2f621e2c4271bb607d40da81c503824d1c57980f70aa22cc4bc5439d830631e40468c6918fe09248e941ffa42205d20c1c18303fe05d20c1c08d073a31fc2b085bd0e9657243358c69139e3234267893b096a137426488b118e217fc4ac814710a21e844f2878327fa060a1ced01b0b7a1d2c0e6864e849317b425941ff850e2dd2046c08d16ea08dc046c08d18fe136482789cf0f62243489c8c8d03fe31e42fc93a283ff136482787b1121a44e448788d1127205043fe8cff0d0240dc2f485bb2a421d2c34b84350e7e051461a82630b89023664684d9209e594cb3187ab121a44e448788d1139e24e40a08c710cea406c6238249084e293c63c85f30d1655d4a90874b086a02340ff8897036a2252124cc8d187209246478c7886d717648f443658d1617ccaba88a90c950d863c3972085bf17b422e42458cf210cc05b824505bd0cf627786db0dfd0c8e3cd930315c655a44c7806325bd0afe19182bf24422faa191cdf7057e2fac11b82bf02822faa185c43b15c10ba66fb80091ab637e400282e91a4619fc21d821b040a2b8493b8919111611b43b28a87057e168c545883085d30afc5f58caf1bf20b1621a880b15c10afe3a38df48567416488b86fb21f90aae82d86f321fd0a9e7cb90a68517367435442898c8e1ab213ec5b901c909a61b89109235509463a28002849b1e5c220874d296509262b08466848b07e41739480846f0a1c0ba421b800a54820ecc79f2d0106f60598322833b09bc3f5419986aa55020bccf611fd61b8a0b8c79b0f75057e2ad92b50e790506219814114c24d9c08e815f23fe501c1428c170071057e2648cbc828310cc33c81410f964fdc91087dc8283501c33c84330f9602dc8aa950328b60bbc459413f827e34dc71e874711be3042084c7c5086602b40848e08827f390409f815f1afa0504934967f10ba22140b841418282057c6be817918220d5471e41799c7a0504137834d02f105060af8d7d087611b4558888504de21c497882e70612304416f814082e3057c6be9283069a0e441738305182210cc18e931502be35f421d8c8710b62174928888525e24a0c17383052a0630420afc19d02e234dc0af842b03320bb41b0841b1a0a38f40ce815f03320d844e58e3502e234dc17694571bba171c215841b039238a407180cf0bc65d143c080df000e124c24c8e410d5e1f14340831f03b60e8c3108f5307f22d946fe419982be05c40cc8d36833b05c469b815f08a2066617a920082ef4dcc39f41719c82002467a8793088a38f480d8e3502ee36cc2e581992f4205c471441999c6a172c1d08e1482ef05dc6fe901b1c6a19dc0048cf5088a0de4245943f16ce00fc70a417782be)))) (q (q (ReplayFast.packedGroup 6 0x47d42ba8099012e026cb1986ab03ae07941d184cd1d623a9c44681371d822a6c3a68a9486370b6cb19831b08871cd49d9439f92f21e4cb59431b884e110c67e84270fae0e7c22e83fd084e283450b8099012e15d418d84ed1e16077c7e6445d871204bc39a83268887110c16dc2db12ed110e1d181370712107e4bd83d58e8e287a1d1c9430e8e25aa1cfca2f12ae2a0450988ad10e621acbd5946d13cd0e269c188ac870f0b84178431f8aea025c04d831f070e3b2c768873b0dde3b6218fc575063e025c04d8ee50e7611721c3c0970de21bcc788873b1dbd0c7e04e80971e123b4a178caeb05e205043a28a7a85e3267c3a38aea85b71d1c4e642bd8bfa17e42fd84f9073e110c01c41b989ca06e213ec4270bf21b2c0e495ad1a0224fa13bc679281a163405a827c814724fc3c1407f808e49c42c340738bc6096a026c5f72c5e00b602685f7086600b468091b30cee007403f87cb014601cc2478f3b057a09dc18c82730e810af601684330cee1f2c00e91b3009a17dc9c9807f014601cc2478a67280e0af427c8a5a80e7007403f91b3009a01cc051c3c708be100450d407f8bee4e4c0a28433005a34048d98677003a01fc9958969014624dc17892cd08a650acb9f9096814717dc265939280ff10cc01282f109524c343bf88db229e2a3a026d60d236619dc9c6801d0bee1e74bc384a9028a0b848a587d7202a0134571850e805b46cc00e85f701423ccc40f8157028a076c016879d2c1a19042548039009a0e1a016c81f03b619dc21987cb005a40d43ee402d903e0514050815702b2074c8d9801d1e664964350802d05ea0bcc1c7803905b601fcb1083a2805b46cc00e8f33103e074c3508a570142055c21981db005a17dc18f87410e7e0cfc1398a69238e417435184c6805b00748d9960d09aa028c97183d5006600b409284948147107cb0684c325f2028c24c838904ee0af220fc41f086650bcb0684c325f2028c24c82f32a720e243a085b322ae34ccb86441f883e46cc00e84330bee1e74af387c5271a5e1c280861f04ee4ff418e91572a71187e21991b32c1a130c26a800705c2007498e89530adf00bc01686528a13443c78e856f222513e601b83888147028ca13802887a7028c014438985e600a2178c039127e0bc21c3d3fd25fd04161c9833c803b17dc0039471070e0e2400e810507a602944408039095e415445543d38e82028c41b83d2898f1a6c4a243d387a651c43a080a3020a0e1c1c4803920025c542848bda87a70414a388389000e00742fb88aa85b709f43a080a30072131cb42427d814a2ed2082c157003900a639f87c90e8100760149471070a007421991f701662064aa5810907a602fa014d42f28e20e241c38385086617dc30f94190072196c33f888109521cf43a0905505de041433b91f7021213e401483150d1e5b1434b827d091e369c16d4697ad0e5a44ac3468f87120e14b2f969123f504164298105012519fea3883870866187ca0c94888cb7130c9d4461fa8e20e1c1c4865b086617dc33b861f03f2220418c87408cb717dc32d821f29a1196ea388389070a4e2c8fd4653a63e00e2327d07f213a11ac7f6463b8f42463213ec21904f90fee1fd92f28c07255420c46018e661b8a1fdc5b526261cb48b342e187f60b82291d2bd024a196a12fc70504bd13061d8964f0a4506f63008603050a06f401c414f8982053a31ac74716f10b863ec82e08c23001c19e45e3a4e2122a2ecc00704b5173ea8d86e680cf07d40338abe8b8b17dcbc3458989fa25bc8e3873e8803001c20045878b12161a2e1c775000a1eb20cec78d232a2444a8f819d0f5916260a08af90e8e2c922c3cb230e8a2c922b6c18d1f3d15a6339914a8a9313b487d453b8b9635fa287d7bd2c1a20dc12a447fa59e46aa16ec44101e643c416e883280ff199c03f416d87d605b223cd3371b09110e2198c5c8787109c5b443c18712385a1cbc1cd01b509fea23827e804f511c013434f87ce324219ec08d19150cc63ad950685d31e8423c40c78f26031a03fd40f00fd03660f780d8859700fc3bc9626856b4d0c9c6415b8f1a5504220826f0a1d03b6128832f0a7603b40ad800311be11fa0adc003280e00ec1c28005059605d4143828d04f627ac1cb8aff056a1b84395815a856b00ec0ba826f000a501c1c289eb072e1e2c3d6890f10ba0e4c1bb837507322464445890d227224544788003096a2a6415a87170e8e25fc4c18bb3179e2bf4977874d22ee04d48c482110d1e0cf422142b5800a0ad41cb42cba80e0e1416583970f4a5ab49578feb12821b9c26e8984859700ec46f8005000618943c58d850f5a243c45e815b096a1364165917f1b310b2e00282b58f161eb44869139121e22f43a38bc9179e18bc8bb8aa71799056e3c587ad121a44e431293eb0006501cace86e7051a2bfc3a3834f0e9a2f3a076d4070a760cbc1c2815b28e20e5c15a80050f161eb4218890f04de0a3413d885d0fe20e640978f1508620a1c001858b01da2f7215ac5490005056ea03803b070a0b2c1f3815b0f4a5ab4a3792af1fd64e644a086e7130a13741d181750bba5a246d78d4916820544117900482b70f9c1c8839702b6361415a80051206243c45e82e9168652346cc42e987220e5c15a80051206245c474890d2272243c45e82e916722cea174d48d05d2) (q (ReplayFast.packedGroup 6 0x26404d935110ee24ac43d93c082d3026404e8a09149a28ec4ee844524be21d443b88d712564dd48e189db146e19ecb5e8a32801b02640b4867b043e00340d28a0913ba497c94088fa834b05a433d821f001a117c1ab8099034a122c4ec84411ed63f0411783ff12950696910809901365acc3c9820b13ed061e04c809b073e25ea006c21f02d219ec9108099000e05b4006897b12ee08cc1c48227025e06920b6d2210931003691084c7043e4884006834102d20d5c33d809902da22141058a1f06aa11b4add843512960fac0ec8fbd04d65be20b6c099013621c43a39351143d00360b483570132026c0068a4d144a11cc22f8a05086e3eda006c16906ae026404d800d08ba282404c809b08be27742228fb6801b05a41ab809901360034239845f13b211047db400d8cf6026404d96b308761e3c3c987911f6e117c1128463068e3ed47d983bf001a3d620b4d221098e026c0b48187099a025c77181d51fce48840b68a4d03ae08bc83a897303b6117a0b6c09b02d2061c26680971dc607547f3816d141208bc4a581db08be2764220907483b70fac837416d830e026c0b4809902da1e44b5981db07d241ba0edc09b05ed05b604d818702d2133404b8ee303b63cfc0ea81e103be0874519938d145e05b417bc45f13ba111483a416d87be05b44d78137129d087691081870417026c04c96b308761e3c1058574834b026404d899512fa25ec4d1822f2d66250c3c9879112f205b44c84187a442091c0c389950d02264c4cd87450ac2261a0c3c3d52442131c91081870aea069412386812442082c51b8a450ac207b2105c0990136102c43888852dba11b411787f70b6506960b484cd2442026c10f831f098e0bdc17e81d50349061e0b484cd2442026c10f831b03aa061c18f84c705fa069601883e90439061e266831b030e076c0b481d52442082c22f81a48417026c0b68031098e082c10ecd0920d5082e3ce958f043a082c207863e863713340b48187043e1e7404b809b05ee3b7422f821d0636103c76d820b0c7d0bde18f82f705f90c7e220844514110bf64ee843b13b10bde04b809b0789087e9108246830f48840c384c7043e091e4d1874715e1087e04c809b0d061e3c50b8fdf1465075e4d18747048d069604d8fe5006241cc35b84f8830f4884263850109c905a626694a724421cec0c381a5098e075c0ea8169043e563c84d8246843f077c0f087cb0e7605a40ea94a70f661ee4ac785d7048e2f1c10f80cf01be0bdca80840f0f0604a413b96d503d9087e1a08d0c83af488439d8187034a131c26694a7012e3c147918f19048e172c2e387670ed63c8477783390afa1ce4397840f2032331c52841a5830e1cec26685a70062025c79194a71e0a48841a082fd048e043477787691e4206942ee85430bc9069604b821f0a6e06942ba4187a44213342c681d70baa0bf4086818685fb1724b6794f4843f1e6c90941878b4e1cec1a0840f030e1e6c388872d07b63caa0c3c40f294e1cec0c385bd03a24f0c3c1879d043e2a8c1d141878aea103c26394a70682025c7ed82fd082a00cc3ce879f09ca061c551874d063e29344d18a050f6e0d54480908e8bab075c2c69221099a131c2ea96f90afa09ac20787830f3a1e6c27285750a031d3428045d5a442529c04b85d51dda3c0c3b582468bab025c7758f010f9a091c52683551345075e2c69221099a077c0f081db03aa00c43e584c702d217540eb45d783aa076cb7281ad00a216f40e841d783aa4014ac8876b03ae091c0e193891ff5175639d81690d6e17542eb84e487bb2a8c1ee45d7a1361ee486145d58d6e17540b6959108be53ec87045d58d6e56447ce85b3032208bc74f8a45178e426a2d9c943129e0d544b5458da4421cec26684c70b1a0754018900d0d6e44522c6c73b012e3c7a2a1c0cf0b7a4062280c74713451396578868315591336266873b2442026404b809b09ca3af47eb84f900623f4c0b48fbf0ed62bc40eb8a45143e19b42bc96b30f222ab2272c50109c9143e97a86f125ed140604c809700623aea272c09909ca3f4227cd221098d139691084c709ca2bc40eb86830cda15e455644e58b8e1d1c4c389a30b7a1a044c944cd8132026c7dd44c7932a1d1c568449992fa1d1c52244738136026422ec3e91f690f161f48eda8747025c7828efd1d5618b45528ab30d022a8210fc7cd043e2b6433e8ac88637025c04d83eb1db5091e5228af10876287a10fca33156610ec50b4209800e26ba0f6c7451455075e04c809d013629145788a1f158246949a840ad815a070417a80a9078a34fa011d75f0045069676a8f230df63c32011c387000e069418d91f50ce61f5cb1982470baa075c369802303ba087c0f683a30a8628f435986592f1507b6213812303a2082474940238ce61f5c369842723ea11740f680512582477c00f8023074611cc1118e9304125c1a239c099013a3f3a1d1c1ab10fe0e8a22ec5750132025c04d8eb11d720d0439d8eaf1d821bec3788eb70a6e3afa0ebc5d5012a58cc3eb8099012e026c36386ab03ae22cc75e8eb11d720d0c19c873b1d6a3acc76087cd13462bc41aa8a4c848f58cc21385750ce61f5c04c809701362bbc36796cb048e1aac0eb8eb11d7222341a08ec11d5e1bec75b8aa30412190a0d2c2db0fae0c6c0d282470ce6175cb6584730fde) (ReplayFast.packedGroup 6 0x38942e581051c5613b491086e127d643f42ee92c10af616040af978a820b490408241a582da38c407e8e2f0e3a1fdc71540fd81fa38c40b6c3c71c5e04163a38c0681fb2d840828e0b01fa05b40cac2e11ae905b60038c7b1be604dc2f58e2f02da595c67583710f320594b088a4910c6209446388c1032905b66f98e25045e172c0a985f081fb009c07e4105820a2d820a9c13716d904163ce94651aea1cd451e8e25045e001c63d937d1c5e33ac2e580fd004e37cca5486c081fb38bc3a28dd281870ef409292bc81830dd41c9409d8ef2265a04dd26d085d02663fd8104812f1ce41ff80912f0a5e4c11c803305c902563c98ff080472d2c0a08acc801f04bc122400d801a008c487800f00c700143d8400f801e02540068063012e008c487878d0f5a1c844d1859b14d5003e006816d012e008c487878d0f5a1fac137809500c6003c492844127821d2c3b4935925d6069204bc063001e237c0ed40958e8e018e4ff8023121e44c4006400f801e28940a9809b001a05b4502912b033a21ca007c023121e00340319277001e026404d816d001a1e1c7ef8023110a4a0c3b489fe801f026404d816d001a1e1c7ef8023121e21a400780c301825d947bb850f24ed018e011890f001a05b44ec9277124a4f0444296430ed2287a011c023050e018a011c0230139018e011800d012a001c07e80630e92082c119809681fb003413787eb00461ec204ec00d012f1fac3d84095801a10c4137800700c61d1c3a4802714ed018e011885d001a25dca8f83930b8625e2011c0070046018c16d4023812a018c011890d2272001c17a816d001a01344df89d50f16082421a8441195e269a04ac00700c621c40b680990136087a031c871115a018c20f809500c6008c04b826f1271025e2b58871115a182c42e8399025e07b204ac06310e222b40068a0f0e9208dc4bd40638046234442e8099013a237c0ec8063012a09bc1cc8393025e1de41da80970e921944537409781320274123409583b205d4006406383b2237c006802302ea217404a826f00c60e64a8f812f0996075c04b80b901fa19dc213978f2ba2225cbda8028812f003400286df012e3c720ecc02309b2008c42e81d904de0e6409792fd012a19d44658620848f19444c941df8afe1b9a0ecc9390045028e17d91bc8047076401188710282001c4db88ad0145008e011820b03be08ce3a38a7704f60a3404e809911a24d1c04a8ac10ac227bcb2d893c841726343a38a9483bf261c0d2809d013223449a3899310e222b41cb897a80472344438800d013202740ba800703be1d1c54a874715e2027404c88d1268e00340ba887102da11a456083970045076648c888b001a15ac0ec820b02ea027404c88d1268e21c442e816d04de1d244c9800712ee547c456839912f23cf44bd420b8416001c438816d0132026c46f821f93564d444ea420b90e222b43a288df143d07664388749131a001c4dd88ad11be284a0b6c00d03b21ebc006878702a600343c3878d140a082c0b6800d0f0e00ec512420b8132026c925826f001a1e24105421d8b7a2dd20edc74712f107660b681d9000e076c48788bd10ba0024210800d139a27fca8f826f24121b9c0ba8d1f096a1b7454a862f01b62b02105d2090ae9076e50f8007121e21c4456808d001907660b681d903b50826b1e87d083b700341e381da83db283c13f8a1283b70264006890f11a221c404e874712f2076c00381750862077e4bb898d115a4d1c4bd83971325076e48788d110ba026404e826f03b6264c9a3898d0e8a261c0ef87db13464dd44ca41df8cea28fca8f897683b7076c3a2898683b716f4ae48345072e4f7a0ecc00902db29140ed816d001a29340ec82c5195d07660ef890f10e207620efc00d02da128c526416d841229140b681db8e8e25f20b6c39113ba00345228095033a21cc0b6834b03d90766003816c834b001c4bb416d935e22b45044153800e2752051c8df141d008e04c809b143e4d44522400d85e20e1c01181db065e001c0a9816d001a02540d281d913ee096c0ef879d07fe258c10582bf0cee17dcb06938d1b0e5e1c25480a28417026404e9347253e58420ecd22102da054c003832f03b607640d2cab713e2270456481a506e20ffc4af803f03d62a840978137103e2a120edc32f02a605b491081db132627c456495670aea2b040f0c3550499076e197816d2442131c0ecc1d903b6091a0ecc1d912f1076e22081da83bf026404e8ad913ee397c55241db813202749ba91bf2ea1075e4bc874913c506964f884411591061e09b81ea82d304dc15f4153801a48841cb8153130e1d144cd41538e8e1d2453b400d82da054c006922102d20fa404c809d01363f0c83494a7213e10ec0eb416982a61e7c0069221013a025c04d848b02d210d40c383e91dea41a40ea83411fde0f3c235826b2df242020c3c099013a0fa47e141698132027404d81871f723f247e19389042e0fac0b48fae830f027404d8187294e0fa48344187813a025c77f909f03aa0fac7fb8169845e161a0a9c00d2442027404b809b08be05a40c3897b144a276422090711dfe287c1aa908d0672054a0c3d221048e488400681690132026c9a888771256069447d818703b31d1c4ff41a58132026c9a88877125621d446b809d0cf606944fb93752eea27c4b5e89ec834b))) (q (ReplayFast.packedGroup 6 0x1fac90486e70992025c1c3890d22721d1c60093352ce610d41ab8ba682df0f1c20240fd812e0eac0b6841f000e03c422080fd18f206744398887124e11bc9e082270e961cfc39e82e71f5634bc213926d04de05d437380a10cf215fc0fb40fd82da0f1c00380fd02b61b5a07ec16d08824cd41e3800706aa2dec600819d2412249c13793c10ed24932014c02927be125c23340f181e212840b640f182da00245f080970f0e03c407e83f30fd609bc930816e87e705b493b890f10ba21c40b78d2f1806339c1848faa81e303c407ec16d17c2002421b80fd02da025c93b891711d22454452890f10ba406c0048be10f0e11a43a383f317fe2e4c5f495af2a3e5464b088139000609bc8c285cb0dce1a1c36084b5251e14ba21bc16d0e42000cad783f281e305b40048ce701e208fe21f87ea81e305b40048ce7083e501c04b9277086e49344878df104de2174b08817524121b9c5af8679047e03c4264824107861fa401c44a1800e31e45f086d682db05b4250445b884e0e1422d84172056236a11fc73d047e1cfa0b6ce2d028205b2267c44110b6217489c888514da491c23744cd921a246489c888b29e244ba263c9191116243c43896dd25064ee46f644a38e6640ea250cdd10e8a38b224dc0f5035d12663a38bba890b054c47243f38e8e0fca07ec43701f911ce29d809688c71d143008dd086031e1c89f934b2cf21fb43a880490602213a185c0f5040a06ba0cbc30b032d0f7611289d113ad0c2e0a9882484a32dac09b8e0284071c2c53a80370a1903b621a81b52c3d000e1ee84730006001c1d5830b099e03b44da400386161214a28820300061d1c3a28bb302823502101c00304a21d1410181411b21094612884850616118c001874715c609bc243800716e5121e8d787652a8112161ee84738616000c3a39221179d0f761ee8463a4420c2a1eec0030e8e000c1ee8bd50e9a2f5418580070e6a2dcc0768471235d0f7618582e107ba2eca22ec441010910de2a5924c86170f7421b83ab01da000c21b800716e6237c62b830b001230f2185cc310a82018c4869139061659cc3a5957918a111362468244886f000c3a3854104a21e343d7800704a2243c42e843704de0a1c4114437921a44e42a0841f04a2000ca0392090dce05d4264843717aa2f3c8bb89a9086a0d5c5d04437878e150210fc329043d0f161e286e6883f0a3417b441587165f22051c6cb127e27e2050c0a1084e05d437385890992028a207c00701362dd2205c7471749021e35c80872631101600386d687eb551c32643dfa63244946f443dd8e8e000a1edccd307ab1d1c5c743cf8b321282043c5c1010d0f161c483bd859e4f121dac6fb20790ace1ee873c85570aac15943ada21e44643248fd487472c741cfc74715ed02663d480988713179c37042c9aafa1b8212bc2c90761026604c808c83df5bf418f8257090d052e0f7814a85570aac37886ef20a10366a8880d8870f018cb254245a78229b42d1844106e2222c43287f308da11bca8f918101ea0814122431fa6922fdc0a0889884af095c4ce400f868e003c9208d5c801f357c007874d1ac5003e18f8387001e154c6b0431f9abe237c18f400f9ac60e1c6af8ae1086a003c1c2874726a62eda007cd5f063e340c1c38063121e21c46b18387000a001c620967904de05d4007934a870f357c18f834b244235821a5c3471abe0d2c6ae8ca71ac626a446f8d0286af109c44b434b9abe490418f4347863e357a19cc2c109dd0c7e3a38bb68637189402e42fd8532547a17bc3ad02e90abe17e82f7070a1e8c39582af1b26487438a42f788f20c6c17b8063121e22f442e817504de49a418f8d151a2e45fc25a817504de49a486c84fa863f0bdc031890f10ba05d4137926906360bf445e87451a4e34acae2800286370bdc2189241063e19d418d431f80c6243c42e826f24d213ea18dc2fd05ee018c487885d086209bc1cc812f2b12364a17ed24100c6243c42e81ff04de0bdc1c987790e524cdc45e956d0dc212d450e42f7800e11e49208b7485e32b9c70d42e5a7ba18dc824421f843e1212006c00d25cd0b6e0069172840f003410342c5801a485a151c00d163d0a86006869284ff003440a424d801a486a123c00d2b8d091600694ec847300341514237801a139a119c00d101d087e00687e2841b00343ef420b801a2042104c00d121106be0069204802f1bcc391889d11e6005c90f82a083030b4495241278e521b843d1881d07ea13140c0940709ae251c9dd80050e52457c0938fea83031ca48654127824e047cba981af004502f602981810b5a02f4b6441ed9896599a0edc77f05a23de20ecd7271b05075e27f95ea834b154498c41958d021a2c66c416faa3e325a0b6c747180903f63a38b92812f05b471880fd1b565ef40b68e3101fa36ac6f9800718f605bc675819516c2582c7059329025e0694a8f826f012d06960b68e3101fa36ac3998863118228d20cac16d1c6203f46d58df30e66001c63d816f19d60dc409b8177946222d20b7c16d1c620654006800718f605b4718879f075603f46d58ac510861cccbde8b61113637cc7128137045e054c412888511ca064cadd846f02ee1b0435d820d0656165440988110936224422694210d3104164b3840502de4f8207ec51501fa05b471881a50e6a582c9d98e0b1c5e) (q (ReplayFast.packedGroup 6 0x33c72a951100a900fea0383e52a9e27bc3ec803f2ace328c6bd87451aa500fea0383e52a9e27bc3ec87c708ca1f143758ca306b200fc024800315ca28b402e8b29165a2ccc29d8b2e80bb159ca038b4680931f1c3ec87c5280e0f94aa789ef0dd60d643758cc1154600fc2b28567280e0f94aa789ef2442012494391570ebe25d41a4855305c60a9c0488b12807f15942b3940707ca553c4f786eb194648842328189007e3304551804900a64a1c8ab875f2f1202e44ba83490aa640f41538b9f20ce432a024c6eb05661cfc7a59549068100fe37583e50dc21b8c00187570bba3a145168093056e014c159402b826e1b8c81786e0801b00ac0018049001a03c46b8805d1ade1c740888b2b02de32ac04b803f063623546b2403f812e0124006805d1ade04cc6b680f11ae200ac00192bf007d025e0158003009200340788d7100ba35bc38e81331ada172c04b874d0a7635943ce95650f72200cbd74133830603c43eb8673001a01240888b2b02de32ac01580030d9e205c6b7821b1aca4ed4099421b99fa03c20c1c0f119fa0124006825d1ade03c43eb867302222cac0b78cab0056000c6b28f7b02670614b0a4111809200340788111088635b2088c0f12c1600ac0018049001a35c46b2805d08e635ba02ec049001a35c4920849880930b84078403f88e63592015c0f105c200346b8859b09310036003800d007e1fdc078400d801a31dc04b803f001a04446368049000603c463c853b088600aa01fc0f1001a31e401f802b0fae19cc0248003022231b4023816f184a059440b818518ee3dfc38e805c807f0034088816f184a011c35a803e8223025c078960b001a03c40238cfd0092000c006825b18f2172c0b78c2508820062024c00d01e231e43a384a316f500fe04b8441001a31b463782ca801b003401f814d01e2557c8d891b302de012466b8ce713e65ef426c9237054a000c45c85dd19ca593c2a44049812e003401f91b301e202140248111044e42a47b5411181e2003401f816f02221f1cbbb411181e205348d9867703ea4edc97d4085a3621e048d986770fae4e1c12184a71cf21b6441e4049807e03c4bde8003088202146598110807f03c43d4803f012e012400187330266121c137976b08c504ce078800d2c1600fc04b80851be2381c1ff82dc809300fc04b808501e2003402481112c16381a088c00d01e21d1c3a281110282582c6e1411181e20034b058bf4810b044471087470e8a0212088c0f108860032042cdcd02822ffa024c441030632cc6f8403f82de339c3a38b9302820442006c09702660bfc04286b502de00fc006821b19cd00fe1158677007e0124042822f012e03c41b88793088207ac10391bb025e09bc14b938d2f7a13ba01fc049010a08bc35a813305fe025c1158371088200340f59453007e19dc0978883271a44e49ae91771c0d08ae0b7823883c31c740014085826605bc118822b0cee04cc04b804901e20dc4220825503c21f5c2678085235604bca1787471c0d078670f81e11c41095604b813301e209743938e21033311c40cc42398472339a115c22b04aa09761fe80f0845709540b78133012e08ac6f88def03c2333a12ac16f012e0034671422b82de04cc115823084731d1c099422b81e21f5c33980490456025a118c74719cd081e1b8844110bd04ce07881330fae15a407881330fae19cc024816f012e2e4c1b8820717d208ae2679610840f2e4c22080f10fae19ccbde8085102e09545fa4133809205bc04b813317262ffc1038371088207ac01f8677025e4e345fa4133809205bc07880970866050409983710882003433b804d2f7a06fc00185dd045608bc01f8dc32b0201c2115c04d1c42381445c97a4826705bc67381118e8a330a024c09700922c14078816f2efa2c6c137819916bd01260248141168901263a28b5e801b0dc4220826906022d3c0068869110a2494b70918108da11bc536955d06521a1411c882d0222480a006c44110ba21c4a8f91ab001a09bc099804908da0d341868b0508660c7490a82f50b0d0126118822b06e2221c441888910d644e447496e123024f04aae8a89066a08ca006d1ab0266547c024826f12b611043c9837101e23dac8dd935708de1a1c12e888710d65b8400685ef2c461b6c5718b5c860311040f591c1026e220c89c93c100321d8c6f8426988822ad415f8b5b0c26584409b885b10ba09a489c8885278229b4236846f066a08142d180f50541086e04b8747040f2e4c5f48b05030e2ffa0b7c0f10e6a4df4078416da4d20dcc26340fd88760c049ad40f181e205b41e380fd093235c207ec16d083e501c1e3800701e203f40b78abd19ce31e46018063000a245448c88a511160e1c0ba920903fe1b9c2b584c91c4e000c25a8d4b012e3d1c69789fb290a0d5c4f587dd086a381c35a821b15c211b488f85a30d220d4c103438782da03f40b78ce700c6243c42e83c7000e31e420f940704de09ec1c9926907320dbc697812f13d60abc0ce8df1026e2d7c1f383872b0a0e2400193eb27890e1e031890f117a12d48f8419d884e09ec33b87f12b12280c78a83f11fd505be0ce827b04de05b407e816f012e1d1c0b6841f280e0f1c5c98063000a243cb3c885d174e0e4c1c2877713d60abc5fa8c01266a13d421a800306ae1314ac2419d82da107ca0383c702ea) (ReplayFast.packedGroup 6 0x1743d4833d0f62501c053901b0f0e096c1249185001a19ec62f40a7807e0a1c3d480071fd20cf202ec03f050e0172050c1371a264b9202ec097007e09bc003800301421c8404b803f04de001c053800f00ba1d1c5d18b70814f025c3d8890f10ba001c3a380a717e62c2c5c296111739033e25a807a814f025c3d8803f04de1d1c4869139000e029c0678b8f16de478409b8af6819f4934246872b16fd029e3c387a9012e00fc13787470802001c06792c30882495cb2a9323014d033e5c78b6f2a7a2bda053d0890f6211ac26640a18f52027e19e809bacc249b49728cd3026e2c7204bc03f0cee501c04b814d2b12026c46593928137025c26f809b280e19dc0a68576812f009c01f83c7012e10b404f86df2a9e00a626f84cb280e19dc4b88145033a15640e38028813f009c04b901b0bba00fc00186e1059e060204bc027007e1ea40018401012e177404f81810dc1027e36f8093aa9e137c2658092812f501c04b84cb09be254c04dc03f0dbe553a04bd407007e2aec554408f88464faa01fc08f001a05d437384b5086205043f5807b07b6026c3f5843100061b9c25a808f001a01ec04b891711d2243489c890f11a221c442e80070f52027c15f8ce9067a2a4401f9518813f1e1c0ba82f708621b9c33c87eb20360d2c9e0844114da1d2c9b7867b0e7e1cf411382e70af615fc36a8fab20ca1f1c09781f723560284619409b8fd610c437384b5011e003403d8175028229c204bd27706fa1eb2047c1750dc657242b08141072e24f4135808f0bfe23e43f587ad02ea1b8c21895c90ac205041cb893d04d6023c2ff85bd0e960b9c3f58003121e21c404b809b20360afc04f8e030b3a37a204fc2bf0e8e172c53880eb17cd026e19d913f2d25025e48788bd02ea1b8cae4856102820e5c49e826b011e17a437384b50c19023e2de8fe3194501fe335800c80f31dd43c3878d072630b202ec7870f1a32d2024c5a3058900fe3408ee90d025d4481b8cff2722555c22484471512173413f820b115e488c08993750c9a17d42aa401784c23d2a009c00d00921b8404b84c500ba00fc3e383e50dc6004c39f873d04c601e44ba80170fba023c067945f27fe032c3e387c50cb21b240fb401780261cfc37187c70dc2025c262826307ca01e44ba831300ba1cf42b294070fb6124c085809b277a25647a5807f0dc20c9428a82e30a6a426c86690b5219640f42d0801681371cfc371826307ca032a047c73f00fe1b8a03cc0970dc6004c39f834300f201fe2cd93de80f31b8404b84c50dc6004c39f82630e7a1594a038931068600fc3e387c507ca036449f8e5901ca01e422784771e9610a203cc7c504c603641a187c71cb203940e787dd2e1a1b1404783a680271f141f294070026553c4f7928706b1004e3708097098a017401f87c70f8a0f94371940700a6553c81d896113de25d423393d727fe015419f834905c601e429a809100fe004c3d380f08027025c1718091079a2b54009407fa80e25840038a390f0a01fc04d8f27024618f204dc6390af101fe097811d03ee089c03f8409093a1eba03fc02324c201fa04bd54f00ba0fbc04b87c507ca1b844408358812f1b8402e917d006a00cc1f28093a80e254a02ec3e50dc6501c2b085bd2b92098c4f780a727390126006804924821f1c06e80972e6e1f1437194071fd601743d0811f271901763e380dd012e0fbc3e294070dc65cdc7f5809307ca05ecaa7805d12660f62049c6e307ca1f1c06e80972e6e05ecaa794071fd601741ec91690aca0fbc01f87c50126047c30e40938f8e1f140a5809b000603dc04987dd277a095c249409380062b6c9c583b10126288404f80cf27be004a07bc7c505061f6c9e9405d8f8e1f14a03893f166a54440e790b700b903761f286e3280e3d842b083d92a9e25d44f780dc812f0f9437086e315ca138436583d88093003401f87c70f8a0f9437086e3280e4b1c26281272a9e40ec4b0804901ee4c04389870f0e7e1cf415693df0aca025a07bd4070dc61b841f2803f258e1314093954f2076258402489ef0f8e1d6c088972f021a1f7407b93f5289903de21483a501ed0436404810d085203dc34f81cb0ee10436086944c8223501c37186e107ca00fc96384c5024e553c81d8961009227bc00387c50efe24fc094826503b6052c32092c70f8e153404dd1511eb501264f7800704de140c282853502221c1c9938f39009224fc13297530046026c023411193de1cfc088870d127e0d02088c73f0f8e1f14171937b0626025ea8881cf00bb25d41368e591012275a024c78322d6254449f838f04ca3db201fca2d009200fcab387c708ca501c1f2954f13de32942ee800324421f643e286e106b21d5c2b3888115ca025c02e855300aa2c4c22f80cf012609e2024c03f280e0f94aa789ef2442001c3ec87c708ca1f14371826f0dc2258466084c5012e154cab380551e96037c19f83ed05c606d40488587008e2c4c929403fa80e0f94aa789ef24421f1c23287c50dc21b8c02495af12c233042628097007e119c3cd80f19146047cae8403f8fb20f943e384652a9e501c4f787c50092258466086e1098a025c2a9845f031200fc9108055067e5c74b4e40978fb21f1c3e289752a2255240eb40498312501c1f2954f13de488437080032ace328c1ac87570bba22047428a2d0126))))) (q (q (q (ReplayFast.packedGroup 6 0xddc09c89eb055e278433895af0006161403d84b7096a1b841c482c9059e0ae483e8069043e40f202ec03f085e56bc03d805d096a546a04dc09b0cf602fa04dc099025a028c93b890f10ba501c07b804b2a421bf43a585bd2dae05d47f5826f2cf20e4c1cc836f026e181c21a891b24fe071c0d483c10b0d026609680a324ee012c312809901360abc050800d017e04f433d91d50e8e2efc07e8baa8143243489c890f11a20d9204dc673013203dc312812d014649dc48788d110ba012c01f826f07320284097874704562bdc213824303ea52bc0da800d0d160fd204cc12d014649dc07b804b0132026c5e080cb175a109c1c281db027b20d405f409b8c4a0abc09680a324ee03dc025813d04de09c40ba809b001a327c05f413d8c4a0abc07b85eb025a028c93b890f10ba107c02596790732028409781390136003405f867b17b61bf446285612f1e2c9469a838307ce0ed204dc90d232e243c46888bd0c5e1a2c31891250e9205ec1e740998ce617ac93b890f11a221743c3804b000e00fc04d826f25ca090c04c812f084e07d4a5781b52c320032051c12d01ee012c002904f0fd612d4137814702b608fc65886570fd609bc3c3904f096a54f40028b1d04861c64aa7841f280e04f422a8cf31e8e44b43d08c9d0c5e028c006413d8e32553c09e8fd882b72f045cc8999235e056c3ff82072c0e168c196820f0935051e39080032b5e1d1c3a28988825b05b4025814701ee05ac137926d2a763e44097812c82d71fac373816b096a01ec006412d8b16083433894070f5209ec0e6800d02de33ec5b5842704860f9c42b812d03ea0224b72416f8b1619c4001841f280e1c843a3807b173a2c2c25a838502de0abc1f383890b0a4f120b5c1cd02e9051e0258147007e09bc0b5926d194105ae0b58147007e0a3413d826f0096001c93488651232501c3d781830f6223e424a87210f0209948a9800282db56bc2c5416b828e00fc137804b24da33ea0a3c0f70096018c487890d10ba22f48cb81471a7a49a4938826f025e09440ff920907ce090c0018e3f0dce1d5c25a82e5195a386c27980be828f00244fa81470e8e2ec20a3c063121e2174025926904de05d490480f724e204e409b8919111605ac1b98871000a1b9c3a38383096a213c585807b25e210341f3800d086a06d47c68a5881ef29c407b901b001d03de0259407083e474c486919701ee00140b68003043a09bc90481750dce051c6a589eb04aa24f42b0800d047203f41248d2484ab501c10e826f02ea03dc3738d4b083e051c4f5920902da000c8e9890d232e0734006823921ba0926b558a92847337ecb558de8843b03dc0b6800323a62464445890d232e243c42e841f280e012c3c392e52ef20e4c097877706de0874693808d13d60abc5808dfb2d5631d4006421d82da000c20f94070e8e2e9404689eb055e2c0427a8bec81ef012c01f826f24da0f5407b416dab5e14aa0a3c00500965cd44fd82e726b64d8201fc1ff007d032e487885d02d9023617d97348097001c025808d000e0f1c7f4404b878e001c04693a5000e0234025800d019656bc001872100f612d498486e1171a5e2c4b383c481970f1c61b404b878e001c025874b0439012e02580bf0cf613a205fd66b288219cc1e3901b017e258420f80cb006e09ecace939902ea00fc6a58ca3028e0e0c2de856115ba1df433092c907ae48ac56a404b800e023412d91d3121e22f4025800d047219ec20f80cb04f656740ba84b52ef608c211cc007011a0d8412d404b8f0e474c48691390e9e245c474890f11a222f4674868128524b74317883b009508c6317860d001a17a4652422baa3e49a45c3421b89a22e5c1ab420d8ce25d32105c43d012d076eb14800c83a351bc00641cfaef600320e5c5f90bf60f4c15e414b800a2b8495d874b029506e6216914883671974006419d8b2200320b5c35102d5060e031828083030e1413e87a51c9505ee48691972272243c46895750d1605ec19b91e482f717cc31891dd037244920b7c34f13d502fe0e4941f084e23ac53e82f9116502a621980a92296042418e81d105de02fa0a5c5bd001904ce820800c824f12e4001412384b20932089d4af001904463ee9484821b34e42a38002820b10ccb8c40f181e248849bf40f181e205049bf40f19a9e35a43a483c7177103768fa831e81b3247424540c188be07bc0d48083193619f483040a78f320eea02ed0cb00ba0b4401f405d807e09bc05396fb00ba090c0d940a7800600fc86586df278a3a1c9f185a900ba06243d885dd0bca4c5c487856b020206cc77c812f062223da04fc25f0c86041439e405d812e00fc13780070f52000c02e8721013d017602e8097007e09bc0038003014e03642b5809b0f62243c42e9269050e037407884210dba03049368b1881e349b464940c18f62243c42e91e1026204d448b88e9122a229415f85cb0d820644297852d00de127c25f888f0182083206ec7b1121e217403c953d249a0e7a04dc26f0135036613780d92cc21eac80b828d050e243c45e80dd01e203de9368cd281e312e491994d70c2a003427b858681bb36f4a9e8b4881b309bc3d8890f10ba1d1406c878701ba54f49368cbe81bb09bc9368b1681b3332c6e094171699029e01f8287186e001c01f8097050e1ea419e93a5007e09ec1468003000e) (q (ReplayFast.packedGroup 6 0x18f204dc01501364322064d407127e13245c640afa80e109c3e580a501c25454234837d082a006c201848304821224247841914f21e043bf80c50e7a1d6c2dc82b10c8a026c7c09087214a3f1c81f811506564a4a052c0d111be109c2ad85630b4e16bca31848306de0d5a018c8df06fa109ca03823b03ee4fc40528031019202bc0e640c9884e1054a8080b904b20e3413b40a5884e501c1be823b27e2006c0528015051a114c111835704ae5e2a052c37d084e501c11d81f527e207dc20a801b014a040407f80fb019211d40698363137a048415284ad09620432069c74108221e0cbc5873d0e061c2417140c9884e501c1be823b03ee07d49f880a501fe040405780cd082a006c3f0841909260e340f4978b05d2026c06495f318b2054488840c9884e10640fa80cd03ee03fc24981e90495029646f9407017209643c0893f029e1794264940c80a3440488882bd1d45006e131801b014a032406980d501ae0094143901b1315006e21382630f96006c80d837f082a0dec028878104ca106420e803906864eba028c42704c60dec20a88df001a0a0c364827f03ee07d49f880510172174401c965502360f0c4ef8f5d00450dfe13c827d050d006e21382630f960df400d827d17ae0a1a1bec42705f24a2420d401b84c60dec213841506fa07dc0fa93f10ba224fc01c841d0096046c1e1801b044a008c07d811f08fa3d721bec23b0fb9059e0b3800c847708ec1e8437b84ce09ec1414377ab9e22543734375899213742e8436f9082573c0864005800a03f21b2c0a327a205d21b0d443027d08fe43e823e86b309b4138898a850f07241318286867f233c89c80b102ea0cfc2a8873d0e962284051434f84be45c2062c0e101a2035c062434d8e8a01ea1a5c0cb0e8e028a1a4c08d0e8e01ea1a3c0070295027604e8700868309740d9433f8162449c0ba426184c206ca165c68308820b2a19ec9d3124d0ca6b2a84ff0bc90c9626993e6863b04bc18dc02904c2187218bc00718890c4e0e9819c81271c64049418184320dea04fc5ab06f5026e0c0809b0cfa027a188c07f04fe0a1a180c515097504b628a812c800714b400142f78a5e000a172c4eb00050b7628e80028593173400142c58a36000a15ec51f00050ae62928002856f14a400142b38a42000a157c51900050ab629380028553172c00142a789da000a152c6470c110a3632386ae801b197c00642878cc20032141c66300190a06332800c84ff1584006427d8aca00320e1c1c3001909ee2b3800c84f31a7400642738caa0032138c6a5001909b6353800c84d31a6c00641c983920032133c60500190996303800c84c719b400642618cd2003212fc667001909762ff800c84b31084301405784ce015a042d70b0109080e2db820284af1e84b57422b884e08aa12ac42726d90946609800280af0aa402b4249a80e2bca0edd673043d052e19e81db0e8a05040a5423f94b64e4a0f7d70103dd08e62a28905000508c62608002841b03f410688b481b3036412d422b871a2f7a0e3c1c70019087e920813e843b22149424005800a1cc2011c0050045083e0028480841b001422b420b800a0f8209fc005027d07fe002849083b700142cb41d1800a0dfa0a8c00502a10736002840883070014b514181800a383a0bdc00515d905d60028e1882df00146c0416d800a36fa0b5c0051991056e0028be2829700146314147800a37220a2c0051aad04f60028dde827700146eb412d800a1c9207ec00517e103de0028c1481b7001460540cf800a2f0a065c005183102fe00289a08163001471b40a3800a390a050c0051bc5027e0028e1c8137001471d4097800a3482046c005175d01ee0028d3a80f300145cd4077800a33e2034c00517f5018e0028e0080bb141c2ab9714809b104ca53404bacd60032024c433016e02c2014c5f9001900160148027000900a60028029009a01240258097000610c4a0396ad106e119c7f585cf071249642578516805300140258097000601741e38431055e09ec01493eb0b9e0e249e2405d800a0124218841f04f609cc18b40498092009402e80050096025c03b8427000610c404680290dc20b3c168809f27890176002804b012e0e1421385f9030204eca0d81c92e1a5ba49c58a0708b2242c8b48415028a51fc662404baf9a0012024c00917c2001404b81ff04de082c2074005878e001201fc0f5065a0122002c005075600fc137926d0095001602e87eb051a09ec1378069000a501c0258063057e33545c7878700f20e4c3bc87af121a12cc3a49139001a2cf465f407980ba00149328cd480c7017482784b500c6218c43288c112325ae2031c05d0fd609bc82784b5000a012c003807907261de47d8405d80ba026c031890f117a21740259407083e01ec137827b07261de41b789eb055e183425a95850dc20e2400193eb077901eea0380690136018c48788bd02ea1b9c25a8d4b00f60744118409b94e201a415f852b280e00240a5841f068e10d421d821d04de1b9c264809b06ae102a04dc3571a4d01761ed805d01332e743a38cfa80bb012c01f826f2cf201a4025842f2682017406d800c80d3406c096804b014649dc487885d00d20eaca8f826f007d01a609680a324ee243c42e80f70096026404d800d00d2033c373406980ba107ca03826f04f60e4c1cc836f06ea) (ReplayFast.packedGroup 6 0x1f40a380950dce020413d87432e2902563a2804300fa051c03480bf016a09743a280a1005a12ac25495cb0502517401881b5012a05aa05ac069005a501c0408745008601f40a3825d005a10cc03480a10dc6237c01880c504fa49042cd9311226a517481a832102d6051405a9526818b097413181b2817f1d14021802d01421d3410f407d80d21d1402180a102da02342f5868300fa12d430688b1117a1d8c9cb407d811a00b43a2816d00fa09eca0386e70103012c142407d8e8a0284a03873d0e9622c425a826300961b9c0d98267050901a63a28043014205b4016808d0d6a01a40a3807d0e7a2f6c3a580be80fb1d140a380a10d6a09cc13e827b01021ac49de80df00fa58f490080bf81d622c4bca815080fb501c17a82f3006210cc1bb81f5007204bc0a18439029501a633d8043005a023435a94070e8a10cc138826d00d209cc13d807d0f961f741b480bf05de4cac07240bf814207cc1378291050a237c0a596ad006249a40b586bf10b501a6016924117b5010e0a0802d868e1d1c04686b5039a56bc0168043027e032c6bf8d7300d201e633d8681039d010e3a38043001201e41b8808d039a0e4407e92090e564c241a5826f096a547c106885b10c60fe446788c10cf206e4216824107ee004a021c347008600141a440438806010a046c747000a02fc06d901b000e052c021c747019e02341a580c510e621dc8ca892b24d259cc1378042818b1d1c105834b019e02340e692f10df20b9c3a0963d04fe06dc06495af018903261a582e72c7a1d1c10580cf039a039c046940700f2032409f84792d5a4e62064c2e70e82156c39f87470dd61e3c95183e325a60e0c99d80f505d60d4413792b303be3b3a062c2e70e8215441b98747090e031c9e0957119b603d4494876f11ea213434682e50b4902fe00287450282007c05080312cd20514a81843b05ce02d49788346816b051443b892b03b502be09b80228153049c31740a5a39e4bc204dc2f3047d018612e954c80bb201c092817e80af0724006402d81ee0aa406d401d903e594c00e802d0399013610c828c803b0134b0597bd0f3a00742fb80570b8a4e4c96a84cb01c24b2cba340578e6a0ad2026d60b2ca65ef43ce82e1003a559c40b87270c761f1c3eb82b528f61b8437183810ade282a00ec32f2ca600740e6403b825e090c339817b0ad600ec02681fb03ea070c0e381cd1c1202cca8182ef05e60c6437380e5110200e413c8267036501362b58433039900ee2b5812f048619cc002803b00c64e1c26d91b12abe07d40e5812b25825a8201dc56b006b04bc00285ed007600d42a8901b00f6090c339817b039a10ccb6287410e7a07ec0da82f30e96028c1078319062a193404a8365015219ec03b81bd28d500ee002807b203605bc09782430ce6236443b81cd2d8a06d405190332a0500d62f682430ce64c64328867b036a05ca019c1450e8a05ba018c34d012d006e00380310e8a006c00286770cf2098c0a581cd0146018c0b7807b2a0610ec1b982e725e25a3c43a874b11ae069439e40318cf2006c0028097000e052c1b980a1028a10ec0e6813d2a060b9c978968f10e2087200dc67304c6006c3408679003f04ec3a280b0803719e4050874501450016002901b018a026a002c0310e8e184401881d100761d1c03b8679018a0014a03801b009a00cc00f803504aa04bc23f404d884e05e4026872b0abe13243b64043a41204fa01dc427070a00eca8a801b018a0014a0380310e8e028c0e884150cf245241bb87dd13d6464c0ba845b0d161e442ad8331171a5ecc09f84b5054e3f8201dc0a5070a00ec95781c5018a501c26495b11ec201744b082cf05a20dac12885d308b500ee05294070076109c0e2804c8063237c0188043038a02bc21380f7017e1d140ad804d9fd61b9c26e8039127e015cbc1403191be073401b8043038a070446f80af006202fc4e484fd129201341ba8276808700c4339842711be1054064815b008607d48aa8061006a132413b406191be03240ad8427006219cc02181f9016a07d411380cb2326105407b80af019e02fc4dc8255086a116c9518331027d010e21388df017e00c420a80c902b652140219193000e02bc0698243047a078c8aa947722ba516c030845b13ae0d5a069c8df0192056c069855f1ec21324395876c81a7109c018867327e207dc46f80bf082a03240ad948506ae00e48a183c30236008c00395af10a63d744ef976c8193237c3a280f6815f406c018c0c90b76237c065801b018a03f4057803b00f2036c05f80f703060aa433c821b01da00c2064c8df01b6006c0658681015e031407e80c902b619e401881b529164712064c8df0196006c06280fd01b603dc34095d71ae612d41b08126818b237c01381cc815f1f74a4280a591be0732002c8df0009026e46f81cd00bb19e402e803102210176a4287dd11be0174058874701b5017646f834b007607140da834700361a0402e806300ee50443c995f111ae008c49481490f9e1d2c124405d91be0d1c02e874701f9017600d868111be00ec0e081b5280e504446988d7117e24a43a395c325de01e4011813f2c3e0fe4120859f086a2b1a00dc1c9003500c6a8a88df084e105400d94070f9600c406880a5015e07d49f894630192106423a809b018a2574264805c818b0cc496680c517b6))) (q (ReplayFast.packedGroup 6 0xfa403e8005036a10d435a845f09fe30840e4868100865d449e8892518ce23443ce863f0bd21932032c00521860ffc023806501be3e7a032c00500fa06d486186c111ca2344a0881c901ed016e00283ff2185009603e8005086a016400380ab0d6a430c01280470742019402d826301660034b43842701ef0fa422f40b380fa011c12e801901e1016e35a86810086016a032c07d000a430c1f484fe80b701f47a98fa103160634803855d1d410096002807d086a016400380ab0d6a430c0c483eb08be13fc20180250d02010c7d08fd3074239d2012c07d000a0fac22f8025084e13fcb2a86b504c6160c0fc81f5123e2a3c0d3822b0f020e2c006828301ee26cc02d806501662dd207bc00500fa13fc0eb822510f21e7412e8641095e275a07ac0f70009016600290c3000e03d4002807d00b204bc00380ab0d6a430c0c4947707d203fc22f965509fe098c0e48427004a03949f895f321220f740254059800a430c1f4800700b2017e06b90e080b301f400380fb031202ac09780ff04c657f4a3b86b50806109c01285d100be016407e82f90392236c9f88781044e5a24050800d0d824ef449088e511ce238c31288bd104e44e40c990e101a2183c3b987cf066e40c478b8fd1212a20bc220923c81ff1fd461080d10f265e8207ec07d000e03ec213812f015603b420d87f503a6003c068822f1ff103ee002800701ef430c07ac3ff008d03b621381c90835039e870909520ae3d4474f92b71f3d039603e932c8157001c05540df83163d42055c0ab04b5035e03e922f292902ae03e800501ae430c1f480ab183a10ecb1a8c1a81b7109c0e4816681af01f400290c307fe011c055844107d2035407881650fae3e7c339818481ab33f400240d180fa003c2208c208157001486183e90ce62bbc1ae90e081230014660807d000a5e4c04887390a9e038c06880ab24420db2069c07d000a1d1c9108afa8037395413184270392006c52040cfaace0012011c01d2162008a065ce390e8e1d1460681411bb1032633b801d2c9e4912063c07d0d06311c15480eb0d721d2c472873d11a21544892827e818b00148fa873901a2176c7b340bf800a1f5c0b840b58faa1d8c35e40b185520062057c00718d102b61f4800480f301e47b540a5857201da051c0790bb9028633d868100af098c02b409f8f1e1e4418f401b8036005413181c908321e04141409b8e72001204bc73500090256340825c811f00143ce867b0d0219141318967036502360b4825a810f1bc446e9345025902060e488da80fb0b84002407b884e564c17a96d1015a106a03bc137032d018e1658cd2807731c46238c8d059630aa01cc07f050500d686990d7058a3a42019c0050e5a4532018c6771496579430e40278e5e00160028027280e026ca814027839a009c0024023a2d2008a00dc01b138d00b611886df0219008e01482608037037c8ec40099b360c1a002c039039a00d401c802d00c6028c00288df006600c421d800900ee1e4c0638379044e006c35a825f000e052c01191d10866540c61782e710d2249418183b9278204dc2d1810680130014016800902ea001c00d8023805a00e40518791000a237c0188033087604f4031814b2842008c01d801f860649c4173885b286e1cfa004c039000a237c018802d014600cc21d9407006a10cc12e96ad2db6052c00d825f04d21f2c00681b3036a070c13d827d2a06247414282ef025e04240724005801200e401a834f003e10ac016813d0146018c03b87930b36049c0aa815102960dc445a812f026e001413180230062090422281fb2d8a52e41d081b50cf605d4929825d04de06cc89a86e6806b0d1c01c803511be00c4016813d0146018c80d801f0d0201ec0048077088a05f203dc4b50ae21b9c98c826f2ce900d601688df00f600d40168062806b00b403e80b1068e00e4016820f2a060b9c1818035015d01f635a801b88661f7400d87ca80d315448d1827e808708941464039808600b403e8141000a00e4031834b203602c40348681010e4b742a884670dce12d431788bb22720202043c8d71252020647d800900ed01a613f81cf0e8224f45ed826b00c1010e1a3802d02de00b403e81410696050421d80f700860c3418480a52505010eb3f8305156100e6016814100c605d42f58043007201a4373834b0d1602043a58805124a23443258551000a119a040c02d0282018c0ba804300720d2c345873d0aa20f7c016814100c605d4021803906961a2c3c888d712521f4c016901b041e01f6002807a80d300b40a0806302ea010c01c84b522fe22ec46780690aa253bc0514069805a05d425a806322fe22ec89c8141008600e439e874b100a028a01cc671280e09fc034834b0e7a1d0425a84c909ba1e443a582e722fe22ec89c92510f9e1f4433d8311036606d4132803905f601ec107934f1002052a021c02d02ea018c0a080b1008609fc39e874b00d212d445880a280d309fc39e8741068a1b9c00293de808700b405881750cfa018cad78043096a1b841c49309011e04fc08682a729ea027c880404382ea45fc19f88ba805b00b40468745008605b405080690d0201f425a862f117644e492081fe80fb1d1405086810dce09bc148814b00fa237c04b407d8e8a479c934813910b6218c46788c111d2021c31740698e8a010c016940700d2) (q (ReplayFast.packedGroup 6 0x58449d6945280bb017400941058a0a013203bc013027a052c0a3807700ba07e203bc013027a052c0a3805d043e073407380770255039e0a38853034206ea03bc013041a04f40a5814700ba00b400387c70f8a089c03b80e7020a3a7c08f81cb0ada3d42082c01300ba001c0238b07028604b2073c013027a052c0a3820d00ba087c0e68013027a052c0a3802d02e6444c74f909b055a0acc87990fb023e5394101852301cd01de3b7813d0296051c03b8047020a2c1c0a1cb6b163a0c34103407782863a4403b8cd32562003a0a1c013027a052c0a387c70f8a0adc08f81cb166d01de03b8e91027330ac0908441191904ae73e9095056e426208ec1ff0c39043e0878138807f081cb0387ff235e5504102806b007d043e2e3812081f71f148a340d7a91a035a07ac0f50e8e03ea083c07f04ca06ca082c12b055204b2081c153110a03e647280e9ab761dbc9c240e599a204dc61440b799ba061c01d409598b6319460f82cb027101260fc80b7162a0414024408f812a023a071c1d10a21035e117800e819f04fc6b9867b0d020974a968340817319ec345825f0123051c3694089829a05ca02ac677003a0ea2026c13f0c8218f4026825c80a7211c0e54051805e01440a181a8805b05d40724013819e025c106814f020e05543e3877f2a9e070437083e500aa425c00992c7098a24c406b8091005a05cc2e8822b02ea24b2016c20d0026033c04b81550382053c37092c701ae0244be687c707ca1b8c3e28007005a05d405c9718805b025c083877f029e1f1c02a80130dc2553c84b86cc8027040c04b81f3041a041c3bf814f0f8e01540748419276e038c20b80cf1af2425caa792270dc212d41f281c10dc61e140aa8345017a078c02997890e762974016964d002603e40d6811d12e2022405c810f0c9e03c400781431fc103e60c4814f0026163c86181f3276e1f140ea81a102be043c23d910120a63e548498f4d04220ccc07c82da821f430c0f9815505ba11ec88c8509032a332a081c0e9012e053c3e381070efe015484b83e50dc2553c34a85d081d3015404b81070efe053c3e381f3041a03a411093b702cd03a604b814f020e1b8c0f980cf1af20554106823f005a1b840ba84610312430c0e081db03a24b4c0eb87c70efe0154aa792270efa1f140f7800d083a059c08181fd0e7a12ac47e80e90afe043c11e91052136440c88090530de238ca11ec2dd0b26417c7d38ec32236446419a862d046507be9d8873e81c7025c0a780cf03e635e4aa7820d020e1dfc3e38055244e1b840aa841901c64edc86180bd29ea07ba071d0e905ba435a06bcfdb047a0e7202ac20d0266025c0a786e103821b8caa781f3019e004c233805509562a8c07180e92b5e428c11d90b4805f00bc870403781ae48a408d402f9d220af486b4021806e00bc010835684870bec39f41438cfa1a2c065411f82860524371811f2eb909062da807d8cee007428992d90bf6186a01dc07d007508fe03e8328847b01f4af4408580fa0c5a002c0850009030603e80c0847701f441c4225ac6a0012111c07d05ad076603e81d883af01f40eb421f80fa5c7210ec3fb0009086603e84a4841f1ef4002420d865e0012105c323000907fe52a800483f701f4af141f980fa0a3a022c07d008907de626800483eb2b2c00241f3945a00120f4c07d089506ee03e81ba83c701f445b41df80fa59f20edc07d2645074603e84fe810701f404141a980fa06a20e7c07d238d073603e9158839701f450c41c780fa093a0e1c327000907069108004837b579c00241b980fa326a0dbc07d1625069603e8b9e833f01f419d4197aebe00120c6c07d113d060e03e8ac282ff226c002417b947a00120bac07d2ca905ce03e968882e358e4002416f80fa5a1a0b6d633000905ae8fa800482d355dc002416780fa2a3a0add207000905568ba800482a301f44d8414f8f8600120a5c7bb000905263dc8004828f1f5c00241458f6e00120a1c7b5000904fe3ce8004827b1e6c00240f180fa03c2007c07d001d04ee03e8a46827301f461f413380fa117a096c07d165d04ae03e8b2c824b01f4622412180fa311a08dc07d1891045603e8b88822301f460e410980fa32c2083c7c10009040603e8bc481fb01f457d40fb80fa2ef207bc07d178103d603e8d7681d701f465a40df80fa360a06ec07d1a1502ce0028a3d01b9019600282cd0671017e00282bb058e13ba02ec3ff0009016e3a2874700b332fc0a08b8e8087001486183e9004b01640038043004a034402e862500be239445e80b30882016c86180471f3e3d44416947d00ca063441090571d3e482c14f82cd206102ce002807d218630747cf8f510766415c1ff8065a186011c0c682c11d3d017e002805d0f3a02ac02186b90cf61a04099405d80fa00140558007004a0344b02805d183a03c434180eb0bd61ae43a588e711922b3c31984e3075e23bc37a92ed1889017600280072c0a02ac01280d10882308c34180eb0bd61ae43a588e511ce22f4464860d159e138c02e82a725da30a202ec005096a1ce411c4025804a4382021c025000e430c021819f042a29e402f4043804a016400380ab0086438406b80f5031229e41119110808719ec340811301ae563a012c07d000a430c01283bf0442117c21383ff00b9009600280ab000e016401280652186) (ReplayFast.packedGroup 6 0x2aa4049853f205a015201cc031010619bc06e803900ca186c3be809b029500e6018808301ba025c0a581c30efa00e4554405580ba06da018c1332f9a0154018866f01821b1c06a831b0c461f9414480d921be439c3248fca81b3084cb9140d580c6032401c80d880ab5f340998055006219bc04880730112041406c40738cde070c07b862280ab03bc018c01d006203c47088cd92c3a5f34003825b0916015406a80c30fa21d2c0fa40559c1a384466c80f1063e59cc02e80c316a900c609980dd003a01cc02a80310cee045408e86230c3a14f40b44115887a007408a85371eb65bf2018c073026600c408a41198b52142a08bc5ab2e02520c145411581ba19dc0a5877d0c36024c87440318266007408086770062186c311878110b20362018c01d00aa04cc298805d0062456cb7e405582660154082c093012e43a207bc66f01220c6c144802717b50156337813300aa024404480dd0c322aa43be814b0136036600880348113037400e853123da087202ac0630d8e0154b7e85a900f901ce099807301120306031866f01ba1b3c12080c100c619bc06e86cf0482070c11c814300710226039813300c6007402a808900ca0324b7e802f1caa045423040898cee018c00e861b0c4600a4044801500fa5bf2039c0ef0bb203bc099839100e60364065868b21cd0366077819d063606d409780d881df0374bb04073803a005433d839101961e443e9892510ba0c7403940ddaf9a037206cd58f01b1037606e80df020a1b8a06ec0dd003a04140a382312e7a177206ec105003a5f3437197370255035600e805d16ae49040138199160502ee11780ef2709000604b800080f30a9c74c406d824e57ba00cc22f090a1aea000c001041a1d341e4805d163a1d2c0e0873d0dc61b8413784b5085e136413f8cd30bda04dc08b4001800e0064000874d024100660368001000e1d3402e804700f2110406a825b009e07b400c40798002001c02e804700da11041d5874d007631c412d8165054e02744e9867b0d16221c12f846f044e0242036c001000e01b43a6805d0136011c03c8047075600ec12d817f0efa029cbe68c68814f0eac023803b04b6051c6388165088217acb1386730cf61a2c0c2805702663e2a03cc2ff02f6096c0278b7480db00043a6800703822e02027c3ab045e01e401d4001812e00043a6874b0e7e0b9c027885b24a23eac06e824310ce1cf409d8371267a0f9402e812d00da03c409f898480db0eac375874b0c4a46a40b280a715461f3437886fb1f323924883404faa3e09bc04b86e28003025c027837110b6465443380012301013e238951e80031e3c3aa8753000201b437b829b01765b8437d86f108820dc43a68887124e11bc2368a6d040a0d4c12382a322de224c3a4830d061e0e4c430885b114a1f9c314811904665d8c47f91c1046e0a8400185ed0bea0c04027824c81771104434886b10ba221ca99406b90d221ac42e8871110e0bf2005c681022500063a68001038203da000c3710e9a1d543c78441028a01ac000800b01762a0c3ff886b04ea221c41f835b08d905163a6814f029a04fc22083710ea61d543c7814523025b8437b815d02aa19ec0a48885109217a431f414988de0524236414f86e21d4c3a687550f1e053a0aacf6b029252d20a7c44100ba07045838999028a46a20a6c1c117f10526100849a828b1fcc435892b110e1f4c237830b08d9030e1b88925124e24ac42e886b11160e5427896e08183026c084802e80cb017406184d50986018c032814303d2007418d817303be10f40fd8145042e08541ab818100c6083404d854f008203020a2c43d03f6060c0d84143818619dc30e877d013605fa032c4c3003a018c2898533038605ca009c0650025017e02f8012825707dc00940118022004a08ec19b002504560d3801282130b6400941058292004a080c145002503d616a801281e70b4c00940df859a004a061d7cd0073004c00e8063034200e4118814901be079498240398026037c30b81a30cee15ec049818d03a600e406183ac81bf004c0d181e501be455411140e78586004a06fc0130cee007403181a10462030e0a4950e80c7009c03140ad99da184c706407784163d841074063a482004c0568063027a052c0a3805d0186056400e8173277a01dc05b40c3827a052c03187c5023902de189831a80ef01dc09e814b00c6007402e814702e64ef401681f901ce014401087c704321f1408e815712a6132c25e40518a16014203bd7cd00c704f40a58147041a01dc02e817301ea014c08280b703ce29c400780630e8e2e3c1658be680c7003c0318de8816f04f40a5814700ee01740b9820d00a6041400380f5043e073411380c3016e037c585874716d5037e1d180f312c902de06f80fd016e313c40d803a816f4d8c05b40fd81e6061c31a80b681bf0264178861302ca00ecb098b84818704f40a5814700ee01740b9820d00a6041407a802d0f8e089c06180df1f1603c40b2935701d5014e0a387c70f8a014a06fc05d01bd030e06180df825a1d1c07e40c3818604243a38114818700b40b980c301be1d1c08040c3818606943a381d88187004c113811f08321e0406180a1020a4ef4a6c80f0823f06d41b381c881eb04f40a5814700ba083403b8227057e001c07a825b2c4a047c604933717b9047e3a38b631c72)))) (q (q (ReplayFast.packedGroup 6 0x340bd8063004e007c000819721f1007e0318227003e58ec042401f83120eac2b98227003e4a8c078401f82ca007a013cc8d190a31c400082a702ca0cf49f4400d803a0eac0c4825b001a089c031802d03d207e40138c8d024200ec6428793000229cc945808f1872085453c4027800a0aa401290e521c600a408d400d84b60074004800d004e08bc8054027800a096c1d5800f0242046c02582a90f2603c401280a329710036002825b031200741d58009280e0034117800f0242046c02582a903c21e4c0788025008a5e842ee802702f10036002825b03120074004812f001a214c0f881b5007a32346348121023e21bc61c403d8012007412d812f0079003612d801d001204bc006803d85521b044719139007a07840428c8900524f0201ec25b05521b044719139007a01c408d403d800a04f412d82a907561e4c01297510fa21774089874b26ce1e52006c3ab025e0624646803b0f264d5433d868104c60974089800d02663ccc01e401d80120124106801c809720cc0c59356803b001412d8189185630b4088822f0e8e4d5c5b78c23003a29cc92080e4803b001412d867b0d02005413182a9003a0092024c197041a2dbc3a38c2a8087098c06d4039800a03446354031acf6319200bc005084a098c04080ed03921e041c682ed00ae0a0caf9801b04da0d640b7818d0b6251fc0318017030651dc286810c80531da43b380ba801307040044019800a37ac6948a2919a90046003820d022205940784009800e002400895af16e9002600880191fd2004400c8009005205ec0a38031000a16ec371807701be08c2018c01100320024014817b028e1ad4055802b800a1b8403b80bd1dc100a6002825b055208bc9c288e511da22f4445868916ee28c430a4009800a0834008801902a2046c004825b0552010c07f85dd00fe05e406380f1004e033c092402784ca01fc0309309025215ec1414009800a004408d800f041a04440c48019028e05ec07881650012097c01a801f00ee049200fc6eb000207841538fad27c23e5200cc0070032004412d8b81191a04843a48c61041a013c1e44019841a00440bd818902fe1df40028007015e0f2464680a70241004600280110056003a008c011003200a400f8027041a33b466c94210e8e122c46f8b94804f065c013801f003200441068747006100d60a3818480632e4423885e0804f007c00c8011041a337411294211939007e00280290032009c00882bf041a00146668791044a00140cf801f192500a600880310032009c0088153189e2214014820d19b900c6002820d005e334a00cc005004e00d41179395006200441068cd3193a006411a825d014100d6018817b00220834676403182f600c40088747041a07045ca4031802200be002820d005e22140a9805a805f00141178745041a1a2402c802982a603e2013c005002200a40bd8027041a335467d810319e100a600280110052083466a4029802200bc0138011005200c41068075028e508404c9377194100c6008820d19c100a6014802f841a33ea014c15311ca221407480ca804f004410680ea803b001402485dc802f00540e481c6802b09740de87c5003900460028011001e0dc40bb4011800a46ac42e888510b644e40088015002e4f040f58441057e11b40bd87651bd1005e0028011002a46ac42e888510c623a47018deb02f603a415f4015800a46ac43188c11052216c43381652f565b840c98d2901ae109c0b682be802346ac43188c12852217444288e910b644e4a4680170022051c12f84cf1c361d1400a4017a356216c89c886311d2217444288c128520dc445a84b502f6561400b401d827e2c9c006401786e201b400e80cb27821104a788016803b08bc0529384802f061c5368ad31baa19ec0258178802b1d1c1498dcb02822ff2008c0112b76061c9c2876f1c3500461d58e11052602b2002c00501ba4c92002c20d003a001435a8011002a01740b993bd004e005c031801d013e089c05b868126a9009e21e8065004d005e00880050d6a017400e8173277a15cc00a806302661444b7e80050022001c02e801d002a018c11380f1063e2d646708d2d18e647041bc87972376289c442885f053a04d44388161080d005600286b50022007403197cd00ba05cc2b981e903f24ef42888097002e0052013c063013601f4085823880235f340084023800e046200ac1a9037208ec0db82ab20c23dbc0b282a90d0633ea008c0dd0022052c09e80c90cee1df430d8133003a024c874823b2205004600880050d6a009c099801d00460054192958e804719dc00286b50266037400e80290636008c084802f022e1f2c0ee819c804f004400e80310636008c08e8109004d00c60848005003a06a433e86b5002a004480480311eaa040433b800702663a8c0c881b703564edc1e580cd01c2014491f85de8063007408e81091f4a3a8c0c780548023040433b80050d6a04cc00e861b0f0200a40848015002206a433e8ea321ea0ae4162911110b24402008d58f10b200d2002c01d0062020c337803901de024404480c100e604740088005004f06a402e802701ea039c0db81b90476290c03c8fff1f2a1b0c82940058062020c01c80ef018200740398011023a03740a5877d1552024c8168005036d03060188083007203bc06e801d0136052c0e1877d023a) (q (ReplayFast.packedGroup 5 0x1409b800f01ca486418f4015800a02c40464011800a00340c4800b001204dc0078011011a1d1c8e0822f11062224951913911d249ac05a867b0d02005418f924117cd0046002800d0016002409b800f028e05ec0b580c500220dc4061848d063e19cc22e4011800a051c007818913d20394339800125460614113818b01223e2c4368fa8801b00140058009026e003c0cf844119a608940028137001e00bc046400b8016083409c8005002200340bd825b0016083401c80370312002421a812f003a0aa436088e511da222c00b811f004a17740fc80fb2909005e45e8435006e008401c811b0d122e1400b80a905be00c200ec17b084e04bc0c481df0027056c3e281cb002607144b04013884e236c0b789ac802300340bd825b0016083401c8189001200dc213812f044e062c11781130242046c08886810f26056c3e280fb039606d47d3941111a2230a006c00b00120034106825b086a04bc01b8039007600440098c73088203c2009c18903be096c2f5801302361a0ca5585bb0552086c087401384b60624117802308a205cc9de80428023109c6168111184608bc341811f0d76106c47682f511161a245b7400d8016083411280368017007400f83ab00160894099400b801a007c0c4800b003a0eac0098573044e3e2c0b2801118e631c495180b2803f0624005801d0756004c031800904b600b40f4803b003e43a401490ea8027002c031800d031200741d58009025e05ec0ad802d02e607a4029804d2d3614e407980df008243a484d90eb2052021c823400b801a004c0ad87c70f8a05ec12d8189003a0eac004812f01f6072c43f80410066002c646811b045e402c7fd8029039e4032005c189025e0eac3e287c7039603ec12d87930016062c0228f8b0002073c7d4400b9ff64d54005813280270074004801304b600141d5803b025e007c117802318e6319c07e93670e8a0252011c22f059628a422881131875007e002800f0236012c0784013803a0eac004812f0312051c3398013030a21fa009c00d011605c40b58147001204bc33986d300ce1b6491d978a801b062400e83ab001204bc006814702f6007c0098165007a32340138673013a04f433d868b28d200d40898022807b003401e8747032e2e1201ec01d00260594006801f01720272011c1890266008c7b18f8f1f0e06441578e5710aa3e12009c00d02f6007c0c4801d001204bc6388673007a004c56a96ff0c69004e18f80f10026490402f829506aa2de201ec005075606240f0874716f210cc1cd81bf0c55007e0c4800d02f600741d5857300c6009c00f8c8918e607840b282a71f1e038c7ca401f803a) (ReplayFast.packedGroup 4 0x4e002886b110e33540078673044a067c0998d2908de3e3c035822715aa5b145f94011800a00240058137000233540018deb06e2003cbd591a91a5210d4112800d800a0624046822f08a2001400d804280070014004800b026e000466a8e03001e05ec0468003086a067c006951f10c62174474888501d100360028009026e003c1178e0304de003415486c111da222c03d868917e50036002842702f6002409b8a9d025e06240094003800a00240058137001e05ec046822f000233541b8847110bd0006002800b001204dc007800d0006334c1b880c327821e4c8e180010b4637ec00896e124320edc0c581631bd20a5c19a820702f600cc129808d04120b240384011800a00240058137001e030c9e080011bf6018c12288cd2386168c1b88a91025e21a4435885d10e2221c1c991c108de11b40468229045a0cb40bd81af1bd20a6418381131a4d000e002800d0016002409b800f026204d4008801502f6005c113818b032208a4116801f06e2030c9e087932dc2470c3ff844d0ea2168c43588a7110e11b43b483550ed6000c17b801d00de189c24f81230ef5007e002822519260014339817b199a051c0078197171e0d54899867b00561b5200ec005032e2f9a00bc0050012002c09b800f001a004400a817b254611bc443886b017e))) (q (ReplayFast.packedGroup 2 0x2600481c1209900260018001000e011c0e0820d073e11c424340038002034c0964001800e083400580090002000c008886b110e00340a3800f02d6001403b400f800a002409b8cd506e221a442e839304de37ac0b28e03025e06246ff80130b7e0782006c005026e37ac66a800f011a00648e084350019) (q (ReplayFast.packedGroup 1 0x83458e8471007d00161068005038200040058b6312da2d445b58003000e011c58e84410dc609bcb03867b06be1b8425a817902fa01a4083400b8002) (ReplayFast.packedGroup 0 0x4b805d00020024000800516d61ad400380470006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37421 : (runProg 6 (evenMask 217) (s37421,get4 s37421 0) p37421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37421 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,Z7471,(R u1 Z3 1)⟩,⟨(R u7 Z710 7),Z4362,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1443,Z5287,Z1443,Z1443⟩,⟨(R u121 Z2123 121),(R Z5786 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨(R Z164 u20 20),Z3613,(R Z7691 u28 28),(R Z164 u20 20)⟩,⟨(R u114 Z899 114),Z4555,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1641,Z5401,Z1641,Z1641⟩,⟨Z2404,(R Z6840 u28 28),Z2404,Z2404⟩⟩,⟨⟨(R u71 Z364 71),Z3830,(R (R Z7827 u44 44) u108 108),(R u71 Z364 71)⟩,⟨Z1077,Z4774,Z1077,Z1077⟩,⟨Z1796,Z5510,Z1796,Z1796⟩,⟨Z2635,Z7004,Z2635,Z2635⟩⟩,⟨⟨Z541,Z4206,Z541,Z541⟩,⟨(R u121 Z1270 121),(R Z5205 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1961,(R Z5650 u120 120),Z1961,Z1961⟩,⟨(R u121 Z2963 121),(R Z7254 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3428,(R Z7526 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),Z4414,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1530 126),Z5317,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2187 u122 122),(R Z5820 u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3653,(R Z7736 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),Z4591,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5430 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,Z6875,Z2432,Z2432⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1127 u118 118),Z4813,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1828,Z5540,Z1828,Z1828⟩,⟨Z2683,Z7034,Z2683,Z2683⟩⟩,⟨⟨Z583,Z4248,Z583,Z583⟩,⟨(R Z1336 u122 122),Z5223,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u7 Z1996 7),(R Z5677 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),Z7284,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z7595 u28 28),(R u1 Z38 1)⟩,⟨(R u78 Z796 78),(R Z4457 u120 120),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1560,Z5342,Z1560,Z1560⟩,⟨(R Z2239 u108 108),(R Z5868 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u7 Z309 7),Z3713,(R Z7757 u28 28),(R u7 Z309 7)⟩,⟨(R u84 Z1004 84),(R Z4639 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1739,Z5455,Z1739,Z1739⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6931,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z470,Z3982,Z470,Z470⟩,⟨(R u71 Z1167 71),Z4847,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1860,Z5587,Z1860,Z1860⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R Z7124 u44 44) u108 108),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z628 78),Z4283,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1374,(R Z5244 u120 120),Z1374,Z1374⟩,⟨Z2038,(R Z5716 u127 127),Z2038,Z2038⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7353 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,Z7630,(R u65 Z70 65)⟩,⟨(R u65 Z840 65),(R Z4502 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1602 u127 127),(R Z5370 u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2345 u125 125),Z6782,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z3757,(R (R Z7787 u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R u84 Z1020 84),Z4703,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1760,(R Z5480 u127 127),Z1760,Z1760⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R Z6978 u44 44) u108 108),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z497,Z4022,Z497,Z497⟩,⟨Z1210,(R Z4882 u127 127),Z1210,Z1210⟩,⟨(R u117 Z1905 117),Z5615,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u54 Z2879 54),(R Z7192 u28 28),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u78 Z687 78),Z4326,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1425 84),(R Z5265 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2079 u120 120),(R (R Z5751 u120 120) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3318,Z7420,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3378,(R (R Z7483 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u7 Z719 7),Z4371,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5295 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2131,Z5794,Z2131,Z2131⟩⟩,⟨⟨(R u84 Z181 84),Z3618,(R Z7695 u28 28),(R u84 Z181 84)⟩,⟨(R u84 Z904 84),Z4562,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1646,(R Z5411 u127 127),Z1646,Z1646⟩,⟨Z2412,(R Z6845 u28 28),Z2412,Z2412⟩⟩,⟨⟨(R u71 Z368 71),Z3841,Z7831,(R u71 Z368 71)⟩,⟨(R u54 Z1083 54),Z4782,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1805,Z5516,Z1805,Z1805⟩,⟨Z2657,Z7016,Z2657,Z2657⟩⟩,⟨⟨Z546,Z4212,Z546,Z546⟩,⟨(R u121 Z1277 121),Z5209,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1974 u118 118),Z5654,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3020 57),Z7260,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3437,(R (R Z7535 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z764,Z4426,Z764,Z764⟩,⟨(R u126 Z1539 126),Z5322,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2202,Z5830,Z2202,Z2202⟩⟩,⟨⟨(R Z269 u14 14),Z3663,(R Z7741 u28 28),(R Z269 u14 14)⟩,⟨(R u84 Z945 84),Z4603,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1689 65),Z5434,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u127 127),(R Z6907 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z3885,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),Z4829,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1837,(R Z5550 u127 127),Z1837,Z1837⟩,⟨(R u114 Z2695 114),(R Z7043 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z593,Z4258,Z593,Z593⟩,⟨(R Z1340 u122 122),Z5228,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u71 Z2010 71),(R Z5684 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R (R Z7289 u44 44) u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z7602,(R u1 Z43 1)⟩,⟨(R u78 Z800 78),Z4462,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1572,(R Z5351 u127 127),Z1572,Z1572⟩,⟨Z2310,Z6737,Z2310,Z2310⟩⟩,⟨⟨(R u71 Z318 71),Z3719,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u84 Z1008 84),(R Z4647 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u114 Z1744 114),Z5462,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2490,(R (R Z6955 u44 44) u108 108),Z2490,Z2490⟩⟩,⟨⟨(R u78 Z477 78),Z3994,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u71 Z1174 71),(R Z4856 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1867,Z5596,Z1867,Z1867⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7141 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u78 Z635 78),Z4295,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1381,Z5248,Z1381,Z1381⟩,⟨Z2045,Z5723,Z2045,Z2045⟩,⟨(R u126 Z3209 126),Z7364,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3574,(R Z7646 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R Z4510 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1606,(R Z5379 u120 120),Z1606,Z1606⟩,⟨(R u126 Z2380 126),Z6790,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z336 7),Z3762,(R (R Z7792 u44 44) u108 108),(R u7 Z336 7)⟩,⟨Z1044,(R Z4722 u120 120),Z1044,Z1044⟩,⟨Z1770,Z5486,Z1770,Z1770⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6983,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z514,(R Z4038 u120 120),Z514,Z514⟩,⟨Z1222,(R Z4901 u120 120),Z1222,Z1222⟩,⟨Z1919,Z5623,Z1919,Z1919⟩,⟨Z2885,(R Z7205 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z692 78),Z4332,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u84 Z1429 84),Z5269,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2083,(R Z5758 u120 120),Z2083,Z2083⟩,⟨Z3326,(R (R Z7440 u44 44) u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3386,(R (R Z7497 u44 44) u108 108),(R u1 Z14 1)⟩,⟨(R u7 Z725 7),Z4382,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1484,Z5305,Z1484,Z1484⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5801 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩⟩,⟨⟨(R u84 Z187 84),Z3633,(R (R Z7708 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u114 Z908 114),(R Z4577 u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1652,Z5420,Z1652,Z1652⟩,⟨Z2420,(R (R Z6852 u44 44) u108 108),Z2420,Z2420⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R (R Z7843 u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R u54 Z1095 54),(R Z4796 u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1816,(R Z5529 u120 120),Z1816,Z1816⟩,⟨(R Z2661 u113 113),Z7021,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z557,Z4219,Z557,Z557⟩,⟨Z1288,Z5213,Z1288,Z1288⟩,⟨(R u7 Z1981 7),(R Z5662 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),(R (R Z7268 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3446,(R (R Z7557 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z778,Z4434,Z778,Z778⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5328,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2210 u44 44),(R Z5837 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨Z289,Z3672,(R Z7746 u28 28),Z289⟩,⟨Z969,(R Z4618 u127 127),Z969,Z969⟩,⟨(R u65 Z1700 65),(R Z5440 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u127 127),Z6920,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z443,Z3919,Z443,Z443⟩,⟨(R u7 Z1143 7),Z4836,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1845,(R Z5569 u120 120),Z1845,Z1845⟩,⟨(R u84 Z2702 84),(R Z7072 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R Z597 u108 108),Z4264,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1355,(R Z5234 u127 127),Z1355,Z1355⟩,⟨(R u71 Z2018 71),(R Z5692 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7310 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,Z7613,(R u65 Z62 65)⟩,⟨Z811,Z4471,Z811,Z811⟩,⟨Z1581,Z5358,Z1581,Z1581⟩,⟨(R (R Z2320 u46 46) u61 61),Z6751,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z3735,(R Z7768 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z1012 84),(R Z4663 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1751,Z5468,Z1751,Z1751⟩,⟨(R Z2502 u108 108),Z6964,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z481,Z4002,Z481,Z481⟩,⟨Z1191,(R Z4865 u120 120),Z1191,Z1191⟩,⟨Z1871,Z5600,Z1871,Z1871⟩,⟨Z2834,(R (R Z7163 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z651,Z4306,Z651,Z651⟩,⟨Z1390,(R Z5255 u120 120),Z1390,Z1390⟩,⟨Z2054,Z5730,Z2054,Z2054⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7388 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3591,Z7654,(R u71 (R u65 Z115 65) 71)⟩,⟨Z881,Z4534,Z881,Z881⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5387 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),(R (R Z6802 u44 44) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3789,(R (R Z7804 u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1054,(R (R Z4727 u120 120) u127 127),Z1054,Z1054⟩,⟨Z1782,(R Z5493 u127 127),Z1782,Z1782⟩,⟨Z2620,(R Z6993 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z522,(R Z4046 u127 127),Z522,Z522⟩,⟨(R u57 Z1239 57),Z5195,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u54 Z1930 54),(R Z5629 u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2897,(R (R Z7223 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z699 78),Z4339,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1433,Z5275,Z1433,Z1433⟩,⟨(R u57 Z2093 57),(R Z5765 u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3337,(R Z7448 u28 28),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,(R (R Z7518 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),Z4394,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1496 u125 125),(R Z5312 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2180,(R Z5814 u120 120),Z2180,Z2180⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3645,(R (R Z7728 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z928,(R Z4586 u127 127),Z928,Z928⟩,⟨Z1656,Z5424,Z1656,Z1656⟩,⟨Z2427,(R (R Z6865 u44 44) u108 108),Z2427,Z2427⟩⟩,⟨⟨(R u1 Z402 1),Z3864,(R (R Z7849 u44 44) u108 108),(R u1 Z402 1)⟩,⟨Z1108,Z4803,Z1108,Z1108⟩,⟨Z1821,Z5534,Z1821,Z1821⟩,⟨Z2666,Z7028,Z2666,Z2666⟩⟩,⟨⟨Z573,(R Z4241 u120 120),Z573,Z573⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5219 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1990 7),(R Z5671 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7276,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3471,(R Z7590 u28 28),(R u65 Z34 65)⟩,⟨(R u78 Z785 78),Z4442,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1555,(R Z5337 u120 120),Z1555,Z1555⟩,⟨Z2234,(R (R Z5851 u120 120) u127 127),Z2234,Z2234⟩⟩,⟨⟨Z296,Z3696,(R Z7752 u28 28),Z296⟩,⟨(R u84 Z1000 84),Z4630,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1723,Z5445,Z1723,Z1723⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6926,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z460,Z3955,Z460,Z460⟩,⟨(R u71 Z1158 71),Z4840,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1851,(R Z5580 u127 127),Z1851,Z1851⟩,⟨(R u84 Z2712 84),(R (R Z7091 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R Z620 u14 14),Z4274,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1364 u28 28),Z5238,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u71 Z2023 71),(R (R Z5706 u120 120) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,Z7337,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z7625,(R u65 Z66 65)⟩,⟨(R u1 Z821 1),Z4486,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1590,Z5363,Z1590,Z1590⟩,⟨Z2336,Z6757,Z2336,Z2336⟩⟩,⟨⟨(R u71 Z327 71),Z3741,Z7779,(R u71 Z327 71)⟩,⟨(R u84 Z1016 84),(R Z4671 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u114 Z1755 114),Z5474,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2506 u108 108),Z6970,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u78 Z485 78),Z4014,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1203 u20 20),(R Z4875 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1899,(R Z5607 u127 127),Z1899,Z1899⟩,⟨(R Z2849 u53 53),Z7176,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4315,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1421,Z5259,Z1421,Z1421⟩,⟨Z2071,(R Z5737 u127 127),Z2071,Z2071⟩,⟨(R u126 Z3303 126),(R Z7401 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨Z141,Z3609,(R (R Z7674 u44 44) u108 108),Z141⟩,⟨(R u84 Z892 84),Z4546,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1635,(R Z5394 u120 120),Z1635,Z1635⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z6825 u44 44) u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z3821,(R (R Z7819 u44 44) u108 108),(R u7 Z344 7)⟩,⟨(R u117 Z1064 117),Z4770,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1791,(R Z5506 u120 120),Z1791,Z1791⟩,⟨Z2629,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2629,Z2629⟩⟩,⟨⟨Z531,Z4195,Z531,Z531⟩,⟨(R u57 Z1248 57),Z5199,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1946 u46 46),(R Z5637 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2947 57),(R Z7248 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4350,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u84 Z1437 84),(R Z5282 u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2115 121),(R Z5773 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z7456,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,Z7472,(R u1 Z4 1)⟩,⟨(R u7 Z713 7),(R Z4366 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1447,(R Z5289 u120 120),Z1447,Z1447⟩,⟨(R u121 Z2125 121),(R (R Z5787 u120 120) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨(R Z165 u20 20),Z3614,(R Z7692 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z901 84),Z4558,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1642,(R Z5402 u127 127),Z1642,Z1642⟩,⟨Z2407,(R Z6841 u28 28),Z2407,Z2407⟩⟩,⟨⟨(R u71 Z365 71),Z3833,(R (R Z7828 u44 44) u108 108),(R u71 Z365 71)⟩,⟨Z1079,Z4775,Z1079,Z1079⟩,⟨Z1797,Z5511,Z1797,Z1797⟩,⟨Z2644,(R (R Z7005 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨Z543,Z4207,Z543,Z543⟩,⟨(R u121 Z1271 121),Z5206,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1963,(R (R Z5651 u120 120) u127 127),Z1963,Z1963⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7255 u28 28),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3430,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),(R Z4418 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1533 126),Z5318,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5821,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3654,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z942 u20 20),Z4594,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1672 1),Z5431,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,(R (R Z6878 u44 44) u108 108),Z2434,Z2434⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1128 u118 118),Z4815,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1830,Z5544,Z1830,Z1830⟩,⟨(R (R Z2689 u20 20) u50 50),Z7035,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨Z584,(R Z4251 u127 127),Z584,Z584⟩,⟨(R Z1337 u122 122),Z5224,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u7 Z1997 7),Z5678,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z7285,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨(R u78 Z797 78),(R Z4458 u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1562,Z5345,Z1562,Z1562⟩,⟨(R Z2240 u108 108),(R (R Z5872 u120 120) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u7 Z310 7),Z3715,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u7 Z310 7)⟩,⟨(R u84 Z1005 84),Z4642,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1740,Z5456,Z1740,Z1740⟩,⟨Z2482,(R (R Z6942 u44 44) u108 108),Z2482,Z2482⟩⟩,⟨⟨(R u78 Z472 78),Z3983,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1169 71),(R Z4848 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1863,Z5588,Z1863,Z1863⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u78 Z629 78),Z4285,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1377,Z5245,Z1377,Z1377⟩,⟨Z2041,Z5717,Z2041,Z2041⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7356 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z7631,(R u65 Z71 65)⟩,⟨(R u65 Z843 65),(R Z4503 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1603 u127 127),Z5371,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2346 u125 125),(R Z6783 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z3758,Z7789,(R u71 Z332 71)⟩,⟨(R u84 Z1021 84),(R Z4706 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1765,Z5481,Z1765,Z1765⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z6979,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z499,Z4023,Z499,Z499⟩,⟨(R u84 Z1213 84),(R Z4886 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u117 Z1909 117),(R Z5616 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u54 Z2881 54),Z7193,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u78 Z689 78),Z4327,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1426,Z5266,Z1426,Z1426⟩,⟨(R Z2080 u120 120),(R Z5752 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3319,(R Z7424 u28 28),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R (R Z7484 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u7 Z720 7),Z4374,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5296,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2136,(R Z5795 u127 127),Z2136,Z2136⟩⟩,⟨⟨(R u84 Z183 84),Z3619,Z7698,(R u84 Z183 84)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4563,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1649,(R Z5415 u120 120),Z1649,Z1649⟩,⟨Z2413,(R Z6846 u28 28),Z2413,Z2413⟩⟩,⟨⟨(R u71 Z369 71),Z3854,(R (R Z7833 u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1088,(R Z4783 u127 127),Z1088,Z1088⟩,⟨Z1813,(R Z5518 u120 120),Z1813,Z1813⟩,⟨Z2658,(R (R Z7018 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z547,Z4214,Z547,Z547⟩,⟨(R u121 Z1279 121),Z5210,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1975 u118 118),Z5658,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z7261 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,(R (R Z7542 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z768,Z4427,Z768,Z768⟩,⟨(R u126 Z1541 126),(R Z5324 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2204,(R Z5831 u127 127),Z2204,Z2204⟩⟩,⟨⟨Z270,Z3665,(R Z7742 u28 28),Z270⟩,⟨(R u84 Z948 84),(R Z4610 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1692 65),Z5435,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,Z6908,Z2449,Z2449⟩⟩,⟨⟨(R u65 Z431 65),Z3886,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),Z4830,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1839 u44 44),(R Z5556 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u114 (R u84 Z2696 84) 114),(R (R Z7049 u44 44) u108 108),(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R Z594 u108 108),Z4259,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1341,Z5230,Z1341,Z1341⟩,⟨(R u71 Z2012 71),(R Z5686 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7290,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7603,(R u1 Z44 1)⟩,⟨Z801,(R Z4466 u127 127),Z801,Z801⟩,⟨Z1574,Z5352,Z1574,Z1574⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z3722,(R (R (R Z7764 u28 28) u44 44) u108 108),(R u71 Z319 71)⟩,⟨(R u84 Z1009 84),Z4654,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u114 Z1746 114),(R Z5463 u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2495,Z6959,Z2495,Z2495⟩⟩,⟨⟨(R u78 Z478 78),Z3995,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u71 Z1175 71),Z4857,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1868 u108 108),(R Z5597 u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2825,(R (R Z7148 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z638,(R Z4302 u120 120),Z638,Z638⟩,⟨Z1386,Z5249,Z1386,Z1386⟩,⟨Z2047,(R Z5724 u127 127),Z2047,Z2047⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R (R Z7366 u44 44) u108 108),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3575,(R Z7647 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),(R Z4511 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,(R Z5381 u127 127),Z1614,Z1614⟩,⟨(R u126 Z2382 126),Z6791,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z337 7),Z3763,(R (R Z7793 u44 44) u108 108),(R u7 Z337 7)⟩,⟨(R Z1046 u53 53),(R Z4723 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1771,(R Z5487 u127 127),Z1771,Z1771⟩,⟨Z2613,Z6987,Z2613,Z2613⟩⟩,⟨⟨Z515,(R Z4039 u120 120),Z515,Z515⟩,⟨(R u84 Z1225 84),(R (R Z4902 u120 120) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1924,(R Z5624 u127 127),Z1924,Z1924⟩,⟨Z2888,(R (R Z7211 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z693 78),Z4334,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1430,Z5270,Z1430,Z1430⟩,⟨(R u57 Z2086 57),(R Z5760 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3328,(R Z7444 u28 28),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R Z7502 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z733 71),Z4383,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1487,(R Z5306 u127 127),Z1487,Z1487⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5808 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩⟩,⟨⟨Z189,Z3635,(R (R Z7714 u44 44) u108 108),Z189⟩,⟨(R u114 Z909 114),(R Z4578 u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1653,Z5421,Z1653,Z1653⟩,⟨Z2423,Z6853,Z2423,Z2423⟩⟩,⟨⟨(R u1 Z392 1),Z3861,(R (R Z7844 u44 44) u108 108),(R u1 Z392 1)⟩,⟨Z1103,Z4799,Z1103,Z1103⟩,⟨Z1817,(R Z5531 u127 127),Z1817,Z1817⟩,⟨(R Z2662 u113 113),(R (R Z7023 u44 44) u108 108),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4223,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5214,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1984 7),Z5665,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z7270,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3447,(R (R Z7561 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R Z779 u14 14),Z4435,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5330,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2212 u44 44),(R Z5844 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u78 Z290 78),Z3675,(R Z7749 u28 28),(R u78 Z290 78)⟩,⟨(R u84 Z997 84),(R Z4619 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1706 u113 113),Z5441,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2453 u127 127),Z6921,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z450,Z3923,Z450,Z450⟩,⟨(R u7 Z1146 7),(R Z4837 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1847,(R Z5571 u127 127),Z1847,Z1847⟩,⟨(R u114 Z2706 114),(R (R Z7078 u44 44) u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R Z598 u108 108),Z4266,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨(R u71 Z2019 71),Z5700,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3102,Z7320,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R (R Z7614 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z4474,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1582,(R Z5360 u120 120),Z1582,Z1582⟩,⟨(R Z2321 u61 61),Z6753,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z3737,(R (R Z7772 u44 44) u108 108),(R u71 Z324 71)⟩,⟨(R u84 Z1013 84),(R Z4664 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u114 Z1752 114),(R Z5470 u120 120),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2503 u108 108),Z6965,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z482,Z4006,Z482,Z482⟩,⟨Z1196,Z4868,Z1196,Z1196⟩,⟨Z1893,Z5603,Z1893,Z1893⟩,⟨Z2842,Z7164,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z679 78),(R Z4310 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1391,Z5256,Z1391,Z1391⟩,⟨Z2058,(R Z5731 u127 127),Z2058,Z2058⟩,⟨(R (R Z3234 u61 61) u64 64),Z7389,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3593,Z7655,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),Z4535,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5389 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6808 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z3793,(R (R Z7808 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R u117 Z1056 117),(R Z4730 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1787,(R Z5500 u120 120),Z1787,Z1787⟩,⟨Z2623,(R Z6994 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z523,(R Z4047 u127 127),Z523,Z523⟩,⟨(R u57 Z1242 57),Z5196,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1931,Z5630,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z7224,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4340,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u84 Z1434 84),(R Z5276 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2095 57),(R Z5767 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3424,(R Z7522 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),Z4402,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1497 u125 125),Z5313,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5815 u120 120) u127 127),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3647,(R (R Z7729 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z932,(R Z4587 u127 127),Z932,Z932⟩,⟨Z1657,Z5426,Z1657,Z1657⟩,⟨Z2428,Z6867,Z2428,Z2428⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R (R Z7851 u44 44) u108 108),(R u65 Z415 65)⟩,⟨Z1114,Z4805,Z1114,Z1114⟩,⟨Z1822,Z5535,Z1822,Z1822⟩,⟨Z2671,(R (R Z7031 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨Z575,(R Z4243 u120 120),Z575,Z575⟩,⟨Z1317,Z5220,Z1317,Z1317⟩,⟨(R u7 Z1992 7),Z5672,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z7277,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨Z35,Z3472,(R Z7592 u28 28),Z35⟩,⟨(R u78 Z787 78),Z4443,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1557,(R Z5339 u127 127),Z1557,Z1557⟩,⟨(R Z2236 u108 108),(R Z5852 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u7 Z303 7),Z3707,(R Z7753 u28 28),(R u7 Z303 7)⟩,⟨(R u84 Z1001 84),Z4631,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1733 u50 50),(R Z5451 u120 120),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6928 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z3963 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1161 71),Z4842,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1854,(R Z5584 u120 120),Z1854,Z1854⟩,⟨(R u117 Z2761 117),Z7098,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z621 u14 14),Z4275,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2030,(R Z5707 u127 127),Z2030,Z2030⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7339 u44 44) u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7626,(R u65 Z67 65)⟩,⟨(R u1 Z823 1),Z4494,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1591,Z5364,Z1591,Z1591⟩,⟨Z2339,(R (R Z6760 u44 44) u108 108),Z2339,Z2339⟩⟩,⟨⟨(R u71 Z328 71),Z3750,Z7780,(R u71 Z328 71)⟩,⟨(R u84 Z1017 84),(R Z4698 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1756,Z5476,Z1756,Z1756⟩,⟨(R u57 Z2521 57),(R Z6972 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z490,Z4017,Z490,Z490⟩,⟨(R Z1205 u20 20),Z4876,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u117 Z1900 117),Z5610,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2863 117),Z7181,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4318,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1422 84),Z5260,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2074,(R Z5744 u120 120),Z2074,Z2074⟩,⟨(R u126 Z3306 126),(R (R Z7407 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z156,Z3610,(R (R Z7678 u44 44) u108 108),Z156⟩,⟨(R u114 (R u84 Z894 84) 114),Z4547,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1638,(R Z5396 u127 127),Z1638,Z1638⟩,⟨Z2401,(R Z6829 u28 28),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z361 71),Z3823,(R (R Z7823 u44 44) u108 108),(R u71 Z361 71)⟩,⟨(R u117 Z1067 117),Z4771,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1792,(R (R Z5507 u120 120) u127 127),Z1792,Z1792⟩,⟨Z2632,(R Z6999 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z535,Z4199,Z535,Z535⟩,⟨(R u57 Z1253 57),Z5200,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1951,(R Z5644 u120 120),Z1951,Z1951⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7250 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z704 78),Z4351,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u84 Z1438 84),Z5283,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2117 121),(R Z5780 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R (R Z7457 u44 44) u108 108),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R (R Z7479 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u7 Z714 7),(R Z4367 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1461,Z5290,Z1461,Z1461⟩,⟨(R u121 Z2126 121),Z5789,(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R Z166 u20 20),Z3615,(R (R (R Z7693 u28 28) u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z902 84),Z4559,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1643,(R Z5409 u120 120),Z1643,Z1643⟩,⟨Z2409,(R Z6843 u28 28),Z2409,Z2409⟩⟩,⟨⟨(R u71 Z366 71),Z3835,(R (R Z7829 u44 44) u108 108),(R u71 Z366 71)⟩,⟨(R u54 Z1080 54),Z4776,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1799,Z5512,Z1799,Z1799⟩,⟨Z2645,Z7006,Z2645,Z2645⟩⟩,⟨⟨Z544,Z4210,Z544,Z544⟩,⟨(R u121 Z1274 121),(R Z5207 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1971 u118 118),(R Z5652 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3018,Z7257,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3433,(R Z7529 u28 28),(R u65 Z24 65)⟩,⟨(R u71 Z751 71),(R Z4419 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1535 126),Z5319,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2189,(R Z5822 u127 127),Z2189,Z2189⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3656,(R Z7738 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,Z4595,Z943,Z943⟩,⟨(R u1 Z1674 1),Z5432,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2438,(R (R Z6879 u44 44) u108 108),Z2438,Z2438⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1129,(R Z4823 u120 120),Z1129,Z1129⟩,⟨Z1831,Z5546,Z1831,Z1831⟩,⟨(R Z2691 u20 20),Z7036,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z586,Z4254,Z586,Z586⟩,⟨(R Z1338 u122 122),Z5225,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z1998,(R Z5679 u127 127),Z1998,Z1998⟩,⟨(R u121 Z3060 121),(R (R Z7287 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,Z7598,(R u1 Z40 1)⟩,⟨(R u78 Z798 78),(R Z4459 u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1566,Z5347,Z1566,Z1566⟩,⟨Z2241,(R Z6721 u28 28),Z2241,Z2241⟩⟩,⟨⟨(R u7 Z314 7),Z3716,(R Z7760 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z1006 84),(R Z4645 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u114 Z1741 114),Z5457,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2488,(R Z6949 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u78 Z473 78),Z3986,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u71 Z1171 71),Z4851,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1865 u108 108),Z5589,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7135 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u78 Z631 78),Z4286,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1378,(R Z5246 u127 127),Z1378,Z1378⟩,⟨Z2042,Z5720,Z2042,Z2042⟩,⟨(R u126 Z3202 126),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨Z87,Z3570,(R (R Z7639 u44 44) u108 108),Z87⟩,⟨(R u65 Z845 65),(R Z4504 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1604 u127 127),(R Z5372 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2347 u125 125),Z6784,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z3759,Z7790,(R u71 Z333 71)⟩,⟨(R u84 Z1022 84),(R Z4707 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1767,Z5483,Z1767,Z1767⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6980,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,⟨(R u84 Z1219 84),(R Z4888 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u117 Z1911 117),Z5617,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u54 Z2882 54),(R (R Z7198 u44 44) u108 108),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u78 Z690 78),Z4330,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1427,(R Z5267 u127 127),Z1427,Z1427⟩,⟨(R Z2081 u120 120),Z5753,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3321,Z7425,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R (R Z7485 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u7 Z722 7),Z4375,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5297 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5799 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u84 Z184 84),Z3620,Z7699,(R u84 Z184 84)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4570,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1650,(R (R Z5416 u120 120) u127 127),Z1650,Z1650⟩,⟨Z2415,Z6849,Z2415,Z2415⟩⟩,⟨⟨(R u71 Z370 71),Z3858,(R (R Z7837 u44 44) u108 108),(R u71 Z370 71)⟩,⟨(R u54 Z1089 54),Z4788,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1814,Z5519,Z1814,Z1814⟩,⟨Z2659,Z7019,Z2659,Z2659⟩⟩,⟨⟨Z548,Z4215,Z548,Z548⟩,⟨(R u121 Z1280 121),Z5211,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1976 u118 118),(R Z5660 u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3022 57),Z7262,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3443,(R (R Z7548 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z775,Z4430,Z775,Z775⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5326 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2207,(R Z5835 u120 120),Z2207,Z2207⟩⟩,⟨⟨(R u78 Z287 78),Z3668,(R Z7743 u28 28),(R u78 Z287 78)⟩,⟨(R u84 Z950 84),(R Z4611 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1694 65),Z5436,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u127 127),(R (R Z6913 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨Z436,Z3895,Z436,Z436⟩,⟨(R u7 Z1139 7),Z4831,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1843 u44 44),(R Z5558 u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2700,Z7051,Z2700,Z2700⟩⟩,⟨⟨(R Z595 u108 108),Z4262,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1352,(R Z5232 u120 120),Z1352,Z1352⟩,⟨(R u71 Z2013 71),(R Z5690 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7292,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,Z7604,(R u1 Z45 1)⟩,⟨Z803,(R Z4467 u127 127),Z803,Z803⟩,⟨Z1579,Z5354,Z1579,Z1579⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6744 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z3724,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R u84 Z1010 84),Z4655,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1749,Z5464,Z1749,Z1749⟩,⟨Z2500,(R Z6961 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u78 Z479 78),Z3998,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1182,(R Z4858 u127 127),Z1182,Z1182⟩,⟨(R Z1869 u108 108),Z5598,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2830,(R (R Z7154 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z641,(R Z4303 u120 120),Z641,Z641⟩,⟨Z1388,Z5250,Z1388,Z1388⟩,⟨Z2048,Z5725,Z2048,Z2048⟩,⟨Z3231,(R (R Z7379 u44 44) u108 108),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3579,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z859 u113 113),Z4518,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5382,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6796 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z3764,Z7796,(R u7 Z338 7)⟩,⟨Z1051,(R Z4724 u120 120),Z1051,Z1051⟩,⟨Z1773,(R Z5491 u120 120),Z1773,Z1773⟩,⟨Z2616,(R (R Z6988 u44 44) u108 108),Z2616,Z2616⟩⟩,⟨⟨Z518,(R Z4040 u120 120),Z518,Z518⟩,⟨(R Z1232 u120 120),(R Z4903 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1925,Z5625,Z1925,Z1925⟩,⟨(R u54 Z2890 54),(R Z7217 u28 28),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u78 Z695 78),Z4335,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1431 84),Z5272,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2089 57),Z5761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,(R Z7446 u28 28),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R (R Z7508 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u71 Z736 71),Z4386,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1490,(R Z5310 u120 120),Z1490,Z1490⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5809,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩⟩,⟨⟨Z194,Z3642,(R (R Z7723 u44 44) u108 108),Z194⟩,⟨(R u114 Z910 114),(R Z4579 u120 120),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1654,Z5422,Z1654,Z1654⟩,⟨Z2425,Z6854,Z2425,Z2425⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R (R Z7845 u44 44) u108 108),(R u1 Z398 1)⟩,⟨Z1105,Z4800,Z1105,Z1105⟩,⟨Z1818,Z5532,Z1818,Z1818⟩,⟨(R Z2663 u113 113),Z7025,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4227,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5215,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1986 7),(R Z5669 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),(R (R Z7274 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,(R (R Z7562 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R Z780 u14 14),Z4438,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1553,Z5333,Z1553,Z1553⟩,⟨(R Z2213 u44 44),Z5845,(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨(R u78 Z291 78),Z3686,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u78 Z291 78)⟩,⟨(R u84 Z998 84),Z4621,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1712,(R Z5442 u127 127),Z1712,Z1712⟩,⟨Z2454,Z6923,Z2454,Z2454⟩⟩,⟨⟨Z454,Z3939,Z454,Z454⟩,⟨(R u7 Z1148 7),Z4838,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1848,(R Z5578 u120 120),Z1848,Z1848⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7080,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z599,Z4268,Z599,Z599⟩,⟨Z1361,Z5236,Z1361,Z1361⟩,⟨(R u71 Z2021 71),(R Z5701 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3104,(R Z7333 u28 28),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,Z7615,(R u65 Z64 65)⟩,⟨(R u1 Z817 1),Z4478,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1584,Z5361,Z1584,Z1584⟩,⟨Z2323,(R Z6754 u28 28),Z2323,Z2323⟩⟩,⟨⟨(R u71 Z325 71),Z3738,Z7777,(R u71 Z325 71)⟩,⟨(R u84 Z1014 84),Z4666,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1753,(R Z5472 u127 127),Z1753,Z1753⟩,⟨Z2504,Z6968,Z2504,Z2504⟩⟩,⟨⟨(R u78 Z483 78),Z4010,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1197,Z4869,Z1197,Z1197⟩,⟨(R Z1894 u53 53),(R Z5605 u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2843,(R (R Z7167 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z680 78),(R Z4311 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1392,(R Z5257 u127 127),Z1392,Z1392⟩,⟨Z2061,(R Z5735 u120 120),Z2061,Z2061⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7393 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3595,Z7657,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4542 u120 120),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1633,Z5390,Z1633,Z1633⟩,⟨(R u126 Z2391 126),(R (R Z6814 u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z342 7),Z3799,(R (R Z7812 u44 44) u108 108),(R u7 Z342 7)⟩,⟨(R u117 Z1058 117),Z4768,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨Z2625,(R Z6995 u28 28),Z2625,Z2625⟩⟩,⟨⟨Z525,Z4190,Z525,Z525⟩,⟨(R u57 Z1244 57),Z5197,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u54 Z1936 54),(R Z5631 u127 127),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z2941 57),(R (R Z7234 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4342,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u84 Z1435 84),Z5277,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2100 57),(R Z5771 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3341,(R Z7450 u28 28),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3425,(R Z7524 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z745 71),Z4403,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1498 u125 125),Z5314,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5816 u127 127),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3649,(R Z7734 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,(R Z4588 u127 127),Z935,Z935⟩,⟨Z1658,(R Z5428 u120 120),Z1658,Z1658⟩,⟨Z2429,(R (R Z6870 u44 44) u108 108),Z2429,Z2429⟩⟩,⟨⟨(R u65 Z418 65),Z3868,Z7852,(R u65 Z418 65)⟩,⟨(R Z1124 u118 118),(R Z4810 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1824,Z5537,Z1824,Z1824⟩,⟨Z2672,(R (R Z7032 u44 44) u108 108),Z2672,Z2672⟩⟩,⟨⟨Z577,Z4246,Z577,Z577⟩,⟨Z1322,(R Z5221 u127 127),Z1322,Z1322⟩,⟨(R u7 Z1993 7),Z5673,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),(R (R Z7279 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u78 Z788 78),Z4450,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1558,Z5340,Z1558,Z1558⟩,⟨(R Z2237 u108 108),(R Z5866 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3708,(R Z7754 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1002 84),(R Z4637 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1735 u50 50),(R Z5453 u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6929,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z3967,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1163 71),Z4844,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1856,(R (R Z5585 u120 120) u127 127),Z1856,Z1856⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z7103 u44 44) u108 108),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z625,Z4278,Z625,Z625⟩,⟨Z1370,Z5240,Z1370,Z1370⟩,⟨Z2035,(R Z5714 u120 120),Z2035,Z2035⟩,⟨(R Z3119 u122 122),(R Z7343 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R (R Z7627 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u1 Z825 1),Z4495,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1600,Z5365,Z1600,Z1600⟩,⟨(R Z2342 u125 125),Z6762,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z3754,Z7781,(R u71 Z329 71)⟩,⟨(R u84 Z1018 84),(R Z4699 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u114 Z1757 114),(R Z5478 u120 120),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u57 Z2522 57),Z6973,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z493,Z4018,Z493,Z493⟩,⟨(R Z1207 u20 20),Z4878,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1902,Z5612,Z1902,Z1902⟩,⟨(R u117 Z2864 117),(R (R Z7184 u44 44) u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4319,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1423,Z5261,Z1423,Z1423⟩,⟨(R Z2077 u120 120),Z5745,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7413 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3611,(R Z7689 u28 28),(R Z162 u20 20)⟩,⟨Z895,(R Z4550 u127 127),Z895,Z895⟩,⟨Z1639,Z5398,Z1639,Z1639⟩,⟨Z2402,(R (R Z6835 u44 44) u108 108),Z2402,Z2402⟩⟩,⟨⟨(R u71 Z362 71),Z3824,Z7825,(R u71 Z362 71)⟩,⟨Z1070,Z4772,Z1070,Z1070⟩,⟨Z1793,(R Z5508 u127 127),Z1793,Z1793⟩,⟨Z2633,Z7002,Z2633,Z2633⟩⟩,⟨⟨Z538,Z4203,Z538,Z538⟩,⟨(R u121 Z1265 121),Z5201,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1954,Z5645,Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R Z7252 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z705,(R Z4358 u120 120),Z705,Z705⟩,⟨Z1439,(R Z5284 u127 127),Z1439,Z1439⟩,⟨(R u121 Z2119 121),Z5781,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R (R Z7464 u44 44) u108 108),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,Z7480,(R u1 Z6 1)⟩,⟨(R u7 Z716 7),Z4370,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5291 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2128 121),(R Z5793 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u84 Z179 84),Z3616,(R Z7694 u28 28),(R u84 Z179 84)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4561,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1644,Z5410,Z1644,Z1644⟩,⟨Z2411,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2411,Z2411⟩⟩,⟨⟨(R u71 Z367 71),Z3837,Z7830,(R u71 Z367 71)⟩,⟨Z1082,(R Z4781 u120 120),Z1082,Z1082⟩,⟨Z1802,Z5514,Z1802,Z1802⟩,⟨Z2656,(R (R Z7012 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z545,Z4211,Z545,Z545⟩,⟨(R u121 Z1276 121),Z5208,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1972,Z5653,Z1972,Z1972⟩,⟨(R u57 Z3019 57),Z7258,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3434,Z7534,(R u65 Z25 65)⟩,⟨Z758,Z4422,Z758,Z758⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5320,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2200,(R Z5829 u120 120),Z2200,Z2200⟩⟩,⟨⟨(R Z268 u14 14),Z3660,(R Z7739 u28 28),(R Z268 u14 14)⟩,⟨(R u84 Z944 84),Z4602,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1675 1),Z5433,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2440,(R (R Z6897 u44 44) u108 108),Z2440,Z2440⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),(R Z4825 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1834,(R Z5548 u120 120),Z1834,Z1834⟩,⟨(R u114 Z2694 114),Z7042,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z589,Z4255,Z589,Z589⟩,⟨(R Z1339 u122 122),Z5227,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u71 Z2007 71),Z5680,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3069 u127 127),(R (R Z7288 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R (R Z7601 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u78 Z799 78),(R Z4460 u120 120),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1571,(R Z5349 u120 120),Z1571,Z1571⟩,⟨Z2295,(R (R Z6727 u44 44) u108 108),Z2295,Z2295⟩⟩,⟨⟨(R u7 Z317 7),Z3718,(R Z7761 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1007 84),(R Z4646 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1743,(R Z5461 u120 120),Z1743,Z1743⟩,⟨Z2489,Z6950,Z2489,Z2489⟩⟩,⟨⟨Z476,Z3990,Z476,Z476⟩,⟨(R u71 Z1172 71),Z4852,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1866 u108 108),(R Z5595 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7138,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u78 Z632 78),Z4294,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1379,Z5247,Z1379,Z1379⟩,⟨Z2044,(R Z5722 u120 120),Z2044,Z2044⟩,⟨(R u126 Z3203 126),(R Z7359 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z7645 u28 28),Z88⟩,⟨(R u65 Z849 65),Z4506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1605 u127 127),Z5373,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2377 126),(R (R Z6789 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z335 7),Z3760,(R (R Z7791 u44 44) u108 108),(R u7 Z335 7)⟩,⟨Z1023,(R Z4721 u120 120),Z1023,Z1023⟩,⟨Z1768,(R Z5485 u120 120),Z1768,Z1768⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z6982 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z512,Z4031,Z512,Z512⟩,⟨(R u84 Z1220 84),Z4896,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u117 Z1914 117),(R Z5622 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2884,Z7200,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z691 78),Z4331,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u84 Z1428 84),Z5268,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2082 u120 120),Z5754,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3323,Z7431,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,(R Z7491 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z723 7),Z4379,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1476,(R Z5304 u120 120),Z1476,Z1476⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5800,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u84 Z186 84),Z3632,(R (R Z7701 u44 44) u108 108),(R u84 Z186 84)⟩,⟨Z907,Z4571,Z907,Z907⟩,⟨Z1651,Z5419,Z1651,Z1651⟩,⟨Z2418,Z6851,Z2418,Z2418⟩⟩,⟨⟨Z387,Z3859,(R (R Z7838 u44 44) u108 108),Z387⟩,⟨(R u54 Z1092 54),Z4794,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1815,Z5523,Z1815,Z1815⟩,⟨(R Z2660 u113 113),Z7020,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z551,Z4218,Z551,Z551⟩,⟨Z1282,Z5212,Z1282,Z1282⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z7263,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,(R (R Z7553 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z777,Z4431,Z777,Z777⟩,⟨(R u126 Z1544 126),Z5327,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2209,(R (R Z5836 u120 120) u127 127),Z2209,Z2209⟩⟩,⟨⟨(R u78 Z288 78),Z3670,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u78 Z288 78)⟩,⟨(R u84 Z952 84),Z4614,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1698 65),Z5438,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2451 u127 127),Z6919,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z440,Z3915,Z440,Z440⟩,⟨(R u7 Z1141 7),(R Z4835 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1844 u44 44),(R Z5563 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u84 Z2701 84),Z7071,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z596 u108 108),Z4263,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1353,Z5233,Z1353,Z1353⟩,⟨(R u71 Z2016 71),Z5691,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7301,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z61,Z3521,(R (R Z7608 u44 44) u108 108),Z61⟩,⟨Z809,Z4470,Z809,Z809⟩,⟨Z1580,Z5356,Z1580,Z1580⟩,⟨(R (R Z2319 u46 46) u61 61),Z6746,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z3733,(R Z7766 u28 28),(R u71 Z321 71)⟩,⟨(R u84 Z1011 84),(R Z4662 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u114 Z1750 114),Z5465,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2501 u108 108),Z6962,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z480,Z3999,Z480,Z480⟩,⟨Z1184,Z4860,Z1184,Z1184⟩,⟨(R Z1870 u108 108),Z5599,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2833,Z7156,Z2833,Z2833⟩⟩,⟨⟨Z644,(R Z4304 u120 120),Z644,Z644⟩,⟨Z1389,Z5253,Z1389,Z1389⟩,⟨Z2053,(R Z5729 u120 120),Z2053,Z2053⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7384 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3589,(R Z7649 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z4523,Z864,Z864⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5383,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),Z6797,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z339 7),Z3787,(R (R Z7799 u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u117 Z1053 117),(R (R Z4726 u120 120) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1779,Z5492,Z1779,Z1779⟩,⟨Z2619,Z6989,Z2619,Z2619⟩⟩,⟨⟨Z519,Z4042,Z519,Z519⟩,⟨Z1235,Z5193,Z1235,Z1235⟩,⟨Z1928,Z5627,Z1928,Z1928⟩,⟨(R u54 Z2894 54),Z7220,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u78 Z696 78),Z4338,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1432,(R Z5274 u120 120),Z1432,Z1432⟩,⟨(R u57 Z2091 57),Z5763,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3334,(R Z7447 u28 28),Z3334,Z3334⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3413,Z7513,(R u1 Z17 1)⟩,⟨(R u71 Z739 71),Z4387,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1495 u125 125),(R (R Z5311 u120 120) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2171,(R Z5810 u127 127),Z2171,Z2171⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3644,(R (R Z7727 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,Z4582,Z917,Z917⟩,⟨Z1655,Z5423,Z1655,Z1655⟩,⟨Z2426,(R (R Z6859 u44 44) u108 108),Z2426,Z2426⟩⟩,⟨⟨(R u1 Z401 1),Z3863,Z7848,(R u1 Z401 1)⟩,⟨Z1107,Z4802,Z1107,Z1107⟩,⟨Z1819,Z5533,Z1819,Z1819⟩,⟨(R Z2665 u113 113),(R (R Z7027 u44 44) u108 108),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4235,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5217,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u7 Z1987 7),Z5670,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7275,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,(R Z7588 u28 28),(R u65 Z33 65)⟩,⟨Z783,Z4439,Z783,Z783⟩,⟨Z1554,Z5335,Z1554,Z1554⟩,⟨Z2228,(R Z5850 u120 120),Z2228,Z2228⟩⟩,⟨⟨(R u78 Z293 78),Z3689,(R Z7751 u28 28),(R u78 Z293 78)⟩,⟨(R u84 Z999 84),Z4623,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1714,Z5443,Z1714,Z1714⟩,⟨Z2463,Z6925,Z2463,Z2463⟩⟩,⟨⟨Z456,Z3947,Z456,Z456⟩,⟨(R u7 Z1149 7),Z4839,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1850,Z5579,Z1850,Z1850⟩,⟨(R u114 (R u84 Z2708 84) 114),(R Z7085 u28 28),(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨Z615,Z4271,Z615,Z615⟩,⟨(R Z1363 u28 28),Z5237,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u71 Z2022 71),(R Z5705 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3106,Z7334,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R (R Z7623 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u1 Z819 1),Z4482,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1585,(R Z5362 u127 127),Z1585,Z1585⟩,⟨Z2334,Z6755,Z2334,Z2334⟩⟩,⟨⟨(R u71 Z326 71),Z3739,(R (R Z7778 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u84 Z1015 84),(R Z4670 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u114 Z1754 114),Z5473,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R Z2505 u108 108),Z6969,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u78 Z484 78),Z4011,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1202,(R Z4873 u120 120),Z1202,Z1202⟩,⟨Z1898,Z5606,Z1898,Z1898⟩,⟨(R Z2848 u53 53),(R (R Z7168 u44 44) u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u78 Z681 78),Z4314,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1393,Z5258,Z1393,Z1393⟩,⟨Z2067,Z5736,Z2067,Z2067⟩,⟨(R u126 Z3302 126),Z7396,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3596,(R (R Z7669 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),(R Z4543 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1634,Z5392,Z1634,Z1634⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6815,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z3800,(R (R Z7813 u44 44) u108 108),(R u7 Z343 7)⟩,⟨(R u117 Z1062 117),Z4769,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1790,(R Z5502 u127 127),Z1790,Z1790⟩,⟨Z2626,(R Z6996 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z529,Z4191,Z529,Z529⟩,⟨(R u57 Z1245 57),Z5198,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1937,(R Z5635 u120 120),Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R (R Z7244 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4343,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1436,Z5280,Z1436,Z1436⟩,⟨(R u121 Z2112 121),Z5772,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,Z7455,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R Z7525 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),(R Z4411 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1499 u125 125),Z5316,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5818,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3651,(R Z7735 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),Z4590,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1663 1),Z5429,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2431,(R (R Z6874 u44 44) u108 108),Z2431,Z2431⟩⟩,⟨⟨(R u65 Z421 65),Z3875,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1126 u118 118),(R Z4812 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1825,(R Z5539 u120 120),Z1825,Z1825⟩,⟨Z2674,(R (R Z7033 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z578,Z4247,Z578,Z578⟩,⟨Z1328,Z5222,Z1328,Z1328⟩,⟨(R u7 Z1995 7),Z5675,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R (R Z7283 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z7594 u28 28),(R u1 Z37 1)⟩,⟨(R u78 Z795 78),Z4451,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1559,Z5341,Z1559,Z1559⟩,⟨(R Z2238 u108 108),(R (R Z5867 u120 120) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u7 Z308 7),Z3710,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u7 Z308 7)⟩,⟨(R u84 Z1003 84),(R Z4638 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1737 u50 50),Z5454,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6930,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z469,(R Z3971 u127 127),Z469,Z469⟩,⟨(R u71 Z1165 71),(R Z4846 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1857,(R Z5586 u127 127),Z1857,Z1857⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7115,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z626 78),Z4279,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1373,Z5242,Z1373,Z1373⟩,⟨Z2036,Z5715,Z2036,Z2036⟩,⟨(R (R Z3120 u108 108) u122 122),Z7350,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R (R Z7628 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u1 Z827 1),(R Z4501 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1601 u127 127),Z5368,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2344 u125 125),(R (R Z6775 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z3756,(R (R Z7783 u44 44) u108 108),(R u71 Z330 71)⟩,⟨(R u84 Z1019 84),Z4702,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u114 Z1758 114),Z5479,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2602 114),Z6975,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z496,Z4019,Z496,Z496⟩,⟨(R u84 Z1209 84),(R Z4880 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u117 Z1903 117),(R Z5614 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7191,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z686 78),Z4322,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1424,Z5263,Z1424,Z1424⟩,⟨Z2078,(R Z5750 u120 120),Z2078,Z2078⟩,⟨Z3317,(R (R Z7419 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z163,Z3612,(R Z7690 u28 28),Z163⟩,⟨(R u114 Z897 114),Z4554,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1640,(R Z5400 u120 120),Z1640,Z1640⟩,⟨Z2403,(R Z6839 u28 28),Z2403,Z2403⟩⟩,⟨⟨(R u71 Z363 71),Z3825,Z7826,(R u71 Z363 71)⟩,⟨Z1076,Z4773,Z1076,Z1076⟩,⟨Z1794,Z5509,Z1794,Z1794⟩,⟨Z2634,Z7003,Z2634,Z2634⟩⟩,⟨⟨Z540,Z4205,Z540,Z540⟩,⟨(R u121 Z1268 121),Z5203,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1957,(R Z5646 u127 127),Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4359 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1440 84),Z5285,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2121 121),(R Z5782 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3357,(R (R Z7470 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37421 ok37421)
