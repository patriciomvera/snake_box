import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s31393 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116558433779736) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 1116992771199811638) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632368042000) (lf 1130507971215212582) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958563) (lf 7674737344151785357360) (lf 958563) (lf 958563))) (node (node (lf 918828892453707908) (lf 9150638988642703196188) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638307581975) (lf 128655746220096) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 7674476113383164837896) (lf 66526426882133) (lf 66526426882133)) (lf 3449251)) (node (node (lf 13745439023113) (lf 9150548925446248644652) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886466746) (lf 14227816532) (lf 12886466746) (lf 12886466746)) (node (lf 15101321433) (lf 7969885227341442498568) (lf 15101321433) (lf 15101321433)) (lf 3211601)) (node (node (lf 1335331) (lf 8265096207105371308084) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 1130517864806744072) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 7969741122048971030554) (lf 136905372803303) (lf 136905372803303)) (lf 837764092583575559))) (node (node (node (lf 2483101701) (lf 128653061865496) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 1080966172667084858) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 1130534359763107882) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8191327254005001420868) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 98967589650476) (lf 10403111059) (lf 10403111059)) (node (lf 532535) (lf 1053959967663112264) (lf 532535) (lf 532535)) (node (lf 66526963769369) (lf 7969687068957837836296) (lf 66526963769369) (lf 66526963769369)) (lf 3227925)) (node (node (lf 14563877001) (lf 7084369478396991160372) (lf 14563877001) (lf 14563877001)) (node (lf 14161584323) (lf 123159664394326) (lf 14161584323) (lf 14161584323)) (node (lf 15638225093) (lf 7674521151578461880332) (lf 15638225093) (lf 15638225093)) (lf 3490139)) (node (node (lf 99517413499043) (lf 9150593965840568942644) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175328519691862294538) (lf 1130534357749841932) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224444023324234498218) (lf 7674737337554715590692) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 7895981166252251250712))) (node (node (node (lf 7231862348606289805445) (lf 6862999529118679597084) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583834161) (lf 8634112156672061128762) (lf 7583834161) (lf 7583834161)) (node (lf 121510330671253) (lf 1130517868430622782) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 8560289163674697580624) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 8633913990591875072044) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638710399019) (lf 15704342600) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117015867454570648) (lf 7305658325498614562824) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3457325)) (node (node (lf 12483518610) (lf 8855274923874838855732) (lf 12483518610) (lf 12483518610)) (node (lf 14295802051) (lf 16643981402) (lf 14295802051) (lf 14295802051)) (node (lf 61029808365639) (lf 7674521155976508391444) (lf 61029808365639) (lf 61029808365639)) (lf 3457387)) (node (node (lf 3288653861) (lf 8486340043499488362550) (lf 3288653861) (lf 3288653861)) (node (lf 114912724082829) (lf 1130507970141470742) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177901) (lf 8781442903887011250214) (lf 16175177901) (lf 16175177901)) (lf 819738699897421848))) (node (node (node (lf 352267) (lf 9150449837458353291292) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 9150503900445091135552) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 1130534361910591562) (lf 119311441748167) (lf 119311441748167)) (lf 2056379)) (node (node (lf 7822230220957885309060) (lf 7822338316140471222316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124077) (lf 9150593979034708475980) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034775) (lf 7969786148149640167432) (lf 53332690034775) (lf 53332690034775)) (lf 3211591)) (node (node (lf 990878240020267148) (lf 963869282075738164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126458200121538) (lf 137999850315814) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076843046387410583718) (lf 8560027923010472411158) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375481)) (node (node (lf 1400875) (lf 12214403126) (lf 1400875) (lf 1400875)) (node (lf 1827025) (lf 1130522264061280282) (lf 1827025) (lf 1827025)) (node (lf 62129856716849) (lf 8560289140584953397286) (lf 62129856716849) (lf 62129856716849)) (lf 963853888912949272)))) (node (node (node (node (lf 548883) (lf 9150548914451132366872) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651620) (lf 126456051843126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16174948557) (lf 1130522264866586662) (lf 16174948557) (lf 16174948557)) (node (lf 811091) (lf 8781650074967428808752) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 136349911810076) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 954875276826345544) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 6493920521460625080328) (lf 53332287348761) (lf 53332287348761)) (lf 3178761)) (node (node (lf 1677893641) (lf 11543461932) (lf 1677893641) (lf 1677893641)) (node (lf 4362592317) (lf 9150621005030519259220) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976714764496) (lf 7969903241739952013320) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473749)) (node (node (lf 11208532131) (lf 9150539922645040398388) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745161) (lf 1130534357481406472) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084331) (lf 6494001601647080685604) (lf 61030211084331) (lf 61030211084331)) (lf 6346382606463792283672))) (node (node (node (lf 2483200005) (lf 6641602571436743295004) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 8855355991966666555450) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623812) (lf 936845487368699952) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958517) (lf 8191291226307494019142) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 819749696221659180) (lf 14161240211) (lf 14161240211)) (node (lf 8120623129) (lf 128649974726728) (lf 8120623129) (lf 8120623129)) (node (lf 119311441764505) (lf 7231862342004387381256) (lf 119311441764505) (lf 119311441764505)) (lf 3277079)) (node (node (lf 50029725442067) (lf 7896026217641687826484) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161633475) (lf 131955757547606) (lf 14161633475) (lf 14161633475)) (node (lf 15906709701) (lf 6272640659568023879692) (lf 15906709701) (lf 15906709701)) (lf 3375457)) (node (node (lf 12148121765) (lf 126455917625396) (lf 12148121765) (lf 12148121765)) (node (lf 15772246211) (lf 1130500273425743892) (lf 15772246211) (lf 15772246211)) (node (lf 7584194667) (lf 7969930278730879074340) (lf 7584194667) (lf 7584194667)) (lf 9150359763266782461976))) (node (node (node (lf 581639) (lf 8486313007608072929308) (lf 581639) (lf 581639)) (node (lf 16107577516) (lf 9150639005135377612858) (lf 16107577516) (lf 16107577516)) (node (lf 990909030104334484) (lf 1130512371275055172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121032793) (lf 8781695136252470034526) (lf 8121032793) (lf 8121032793))) (node (node (lf 99516071190661) (lf 8265006130714777223212) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576115739) (lf 8634031101774372962380) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 8191102041038283653128) (lf 50033349713947) (lf 50033349713947)) (lf 3211577)) (node (node (lf 33537051025421) (lf 7527136372163099492404) (lf 33537051025421) (lf 33537051025421)) (node (lf 14295801989) (lf 9150666047623862812768) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798886) (lf 7674593213570546450452) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309935)) (node (node (lf 3288653833) (lf 864791188845625398) (lf 3288653833) (lf 3288653833)) (node (lf 121510062301381) (lf 1130525562327777302) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 7674728331454972461094) (lf 1957999) (lf 1957999)) (lf 9150404799263056248856))) (node (node (node (lf 80999653353768227677749252) (lf 10469572636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094074901) (lf 9150539929242110165056) (lf 4094074901) (lf 4094074901)) (node (lf 119311441649815) (lf 1130531063778312272) (lf 119311441649815) (lf 119311441649815)) (lf 2056429)) (node (node (lf 84022336846697872777953286) (lf 8633995055385167888428) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575901) (lf 8855491109851092566092) (lf 4362575901) (lf 4362575901)) (node (lf 1576312102422495262) (lf 7305766411889671651336) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 3408201)) (node (node (lf 4228112407) (lf 1080962874132201524) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1130480481410842632) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 8560081966206000955414) (lf 66528037642343) (lf 66528037642343)) (lf 3473785)) (node (node (lf 90068884478223274941366282) (lf 9150503894947532996662) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958091) (lf 1130534358689366042) (lf 1958091) (lf 1958091)) (node (lf 13577312605488510795824) (lf 8560081977201117233194) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1116976278525247512)))) (node (node (node (node (lf 1335429) (lf 10201284632) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 864793389076840506) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1130507971483648042) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7674737351848366751806) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 7527082324569524437036) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161174) (lf 13690830920) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287332425) (lf 7969660047360073564168) (lf 53332287332425) (lf 53332287332425)) (lf 3244301)) (node (node (lf 84122774184073) (lf 126455380754476) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953567408) (lf 128657088397396) (lf 12953567408) (lf 12953567408)) (node (lf 1925347) (lf 8781587002582412951560) (lf 1925347) (lf 1925347)) (lf 3408215)) (node (node (lf 11476983971) (lf 9150548929844295155764) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485861384) (lf 1130496974353940492) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 58830516477995) (lf 8560036937906308562980) (lf 58830516477995) (lf 58830516477995)) (lf 7895909108658213191704))) (node (node (node (lf 11074084997) (lf 774704902646890524) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 116560715481146) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237843) (lf 999895882152001584) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147447) (lf 8560289158177139441734) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 100067101294636) (lf 46731190542357) (lf 46731190542357)) (node (lf 434201) (lf 1053965465221333064) (lf 434201) (lf 434201)) (node (lf 136904298930389) (lf 7969732104954111623176) (lf 136904298930389) (lf 136904298930389)) (lf 3293467)) (node (node (lf 85232590831888008332066826) (lf 100067638165556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336097181763) (lf 15033172058) (lf 42336097181763) (lf 42336097181763)) (node (lf 129757943185604) (lf 8560054939110678544396) (lf 129757943185604) (lf 129757943185604)) (lf 3490145)) (node (node (lf 6912663591) (lf 9150666023434607001652) (lf 6912663591) (lf 6912663591)) (node (lf 44535388921869) (lf 1130517865612050452) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 8781623046772594769956) (lf 7584194605) (lf 7584194605)) (lf 7896017195049270280216))) (node (node (node (lf 79791760533807327459983364) (lf 6863008536317934354460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3691421747) (lf 954868679756546112) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470535) (lf 1130517868967493702) (lf 52232641470535) (lf 52232641470535)) (lf 16712122584)) (node (node (lf 117108525670533) (lf 954857684640268332) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178115550791936065562) (lf 9150548943038434689100) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305045) (lf 7231889363602151653384) (lf 15101305045) (lf 15101305045)) (lf 3277119)) (node (node (lf 10537361549) (lf 8265006135112823734324) (lf 10537361549) (lf 10537361549)) (node (lf 12027664485213765386246) (lf 131956831289446) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131407277777063) (lf 7674728321559367811092) (lf 131407277777063) (lf 131407277777063)) (lf 3457393)) (node (node (lf 3288637449) (lf 918834384642572342) (lf 3288637449) (lf 3288637449)) (node (lf 8707854109071898132676) (lf 1130494776270176282) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648378493627318318) (lf 8560181054193896308774) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 102264782405656))) (node (node (node (lf 95118293049477) (lf 116558702215196) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148162724) (lf 117660629778496) (lf 12148162724) (lf 12148162724)) (node (lf 8191327264458147414166) (lf 1130531064717836382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3187075)) (node (node (lf 118209782161559) (lf 7896161321232462676012) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 7305793433487435923464) (lf 53332690018385) (lf 53332690018385)) (lf 3195211)) (node (node (lf 15100780697) (lf 918833286070501428) (lf 15100780697) (lf 15100780697)) (node (lf 57730333745223) (lf 1130493675550572552) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032807) (lf 7674728322658879438870) (lf 8121032807) (lf 8121032807)) (lf 3375485)) (node (node (lf 129204227498147) (lf 116560447045686) (lf 129204227498147) (lf 129204227498147)) (node (lf 1071978771065159878) (lf 1130507971080994852) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507057856721) (lf 8560262121186212380714) (lf 132507057856721) (lf 132507057856721)) (lf 8486421091800106762264)))) (node (node (node (node (lf 1597603) (lf 9150620972045170425880) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 954865381221662778) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1130517867088445482) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 7969903274725300846660) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 8486313016404165951532) (lf 10134659219) (lf 10134659219)) (node (lf 4362526773) (lf 1080980466318344264) (lf 4362526773) (lf 4362526773)) (node (lf 48933972287513) (lf 7969669054559328321544) (lf 48933972287513) (lf 48933972287513)) (lf 3260687)) (node (node (lf 119307280507017) (lf 9150666019036560490540) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033746499) (lf 1117010363385856086) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 8560289124092278980616) (lf 15504007363) (lf 15504007363)) (lf 3359067)) (node (node (lf 15235113123) (lf 1080962874132348980) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1130512367516958732) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 7305703376888051138596) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 6862963498122637312024))) (node (node (node (lf 13221601413) (lf 8633850931400998748188) (lf 13221601413) (lf 13221601413)) (node (lf 3288719405) (lf 1080966172667232314) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 1130534360165761072) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 8560262138778398425162) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657363) (lf 7896044227642150830124) (lf 86321931657363) (lf 86321931657363)) (node (lf 991297) (lf 1117019159478976584) (lf 991297) (lf 991297)) (node (lf 1117015867454570708) (lf 6272640657369000624136) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227943)) (node (node (lf 102814874558611) (lf 837768492777685044) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734143692805) (lf 1117021358502264922) (lf 46734143692805) (lf 46734143692805)) (node (lf 129757942939812) (lf 7969885229540465754124) (lf 129757942939812) (lf 129757942939812)) (lf 3457383)) (node (node (lf 15436406946) (lf 7527109351664846848054) (lf 15436406946) (lf 15436406946)) (node (lf 12249124497688531386380) (lf 1130493676490096662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906726093) (lf 7453277330577507614758) (lf 15906726093) (lf 15906726093)) (lf 9150395792063801491480))) (node (node (node (lf 10201669764) (lf 7084387479601361141788) (lf 10201669764) (lf 10201669764)) (node (lf 12148170915) (lf 1116998268757803072) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907479) (lf 1130517869235929162) (lf 65427317907479) (lf 65427317907479)) (lf 1007723)) (node (node (lf 7822122132367603810436) (lf 1053936877918814252) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004372998013082) (lf 1080976068271882316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832803997) (lf 7231916385199915925512) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 10537312397) (lf 9150449850652492824628) (lf 10537312397) (lf 10537312397)) (node (lf 14430036163) (lf 136355146301546) (lf 14430036163) (lf 14430036163)) (node (lf 131407143297191) (lf 8191291198819703324692) (lf 131407143297191) (lf 131407143297191)) (lf 3391859)) (node (node (lf 401417) (lf 1035927976699035702) (lf 401417) (lf 401417)) (node (lf 8707854107422429315212) (lf 1130511268944838682) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943847) (lf 8781587019075087368230) (lf 16040943847) (lf 16040943847)) (lf 9150449835259330035736))) (node (node (node (lf 94568470126724) (lf 1080949679992815644) (lf 94568470126724) (lf 94568470126724)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 6272523563778688778248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3285391)) (node (node (lf 963870386017198226) (lf 9150539918246993887276) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11732417495893667069982) (lf 9150548947436481200212) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315920) (lf 8560172030501967134728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440973)) (node (node (lf 15033663640) (lf 9150503893848021368884) (lf 15033663640) (lf 15033663640)) (node (lf 57729796874309) (lf 1130507969201946632) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 7969930271034297679894) (lf 7584161865) (lf 7584161865)) (lf 3473789)) (node (node (lf 128655344107691) (lf 117659958689846) (lf 128655344107691) (lf 128655344107691)) (node (lf 44535388905489) (lf 1130525563267301412) (lf 44535388905489) (lf 44535388905489)) (node (lf 1085498367919587504) (lf 8560145030894435418160) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 7896161310237346398232))))) (node (node (node (node (node (lf 548869) (lf 8265105198911463276568) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 12214550582) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226405969936) (lf 1130512369261789222) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958547) (lf 7969885249331675054128) (lf 958547) (lf 958547))) (node (node (lf 385035) (lf 128653330300956) (lf 385035) (lf 385035)) (node (lf 105015642841255) (lf 9150666030031676768320) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603545) (lf 7969624018563054534664) (lf 48934106603545) (lf 48934106603545)) (lf 3482023)) (node (node (lf 1677910037) (lf 117659287601196) (lf 1677910037) (lf 1677910037)) (node (lf 12886466742) (lf 8634085149367948017748) (lf 12886466742) (lf 12886466742)) (node (lf 15101305049) (lf 8191246156226359771144) (lf 15101305049) (lf 15101305049)) (lf 3375445)) (node (node (lf 2886000675) (lf 8486457135990288580660) (lf 2886000675) (lf 2886000675)) (node (lf 57730333810761) (lf 1130522262853320712) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712081641) (lf 8560036932408750424090) (lf 16712081641) (lf 16712081641)) (lf 15033171975))) (node (node (node (lf 1409392645) (lf 9150666008041444212760) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 1116994970222919738) (lf 3288719403) (lf 3288719403)) (node (lf 963886882651390098) (lf 1130507971886301232) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1126035161941164210) (lf 8560262135479863541828) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013723795) (lf 6863008545114027376684) (lf 12013723795) (lf 12013723795)) (node (lf 8120705079) (lf 1080981565829988424) (lf 8120705079) (lf 8120705079)) (node (lf 66526426767385) (lf 6125057697579801018376) (lf 66526426767385) (lf 66526426767385)) (lf 3162391)) (node (node (lf 972861642219094152) (lf 819754093060210740) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235326147) (lf 126458199326806) (lf 15235326147) (lf 15235326147)) (node (lf 15638225061) (lf 7674584201973245181964) (lf 15638225061) (lf 15638225061)) (lf 3211615)) (node (node (lf 11611185315) (lf 123157382692916) (lf 11611185315) (lf 11611185315)) (node (lf 13758980291) (lf 1130488178797658132) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023324234301610) (lf 7969885242734605287460) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 774702704831594520))) (node (node (node (lf 73735) (lf 810733699665920028) (lf 73735) (lf 73735)) (node (lf 91882494649641645491191824) (lf 8855473085556978401338) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990910679573217476) (lf 1130525565012131902) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577650871) (lf 8560289168072744091736) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283283) (lf 8855274919476792344620) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638710399003) (lf 1117024657037197384) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454554264) (lf 7453232278088559411208) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3309873)) (node (node (lf 1286173) (lf 9150422829054728552500) (lf 1286173) (lf 1286173)) (node (lf 14295867589) (lf 126458870415456) (lf 14295867589) (lf 14295867589)) (node (lf 65428391780423) (lf 7969669061156398088212) (lf 65428391780423) (lf 65428391780423)) (lf 3506539)) (node (node (lf 319525) (lf 8633913996089433210934) (lf 319525) (lf 319525)) (node (lf 121509793849541) (lf 1130512368188047382) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941709) (lf 7969849215037097885734) (lf 1941709) (lf 1941709)) (lf 7527091320773662916632))) (node (node (node (lf 614411) (lf 963856087936204828) (lf 614411) (lf 614411)) (node (lf 12550824099) (lf 112163071557696) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1130522267685158992) (lf 119311441748119) (lf 119311441748119)) (lf 1007677)) (node (node (lf 1237015) (lf 918828888023990316) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 123158993305676) (lf 4094124061) (lf 4094124061)) (node (lf 52232909938719) (lf 8560081958509419560968) (lf 52232909938719) (lf 52232909938719)) (lf 3227975)) (node (node (lf 2080595991) (lf 98962086887476) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 138000118751274) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 6494001593950499291158) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408249)) (node (node (lf 58827026571307) (lf 7896125297933001785398) (lf 58827026571307) (lf 58827026571307)) (node (lf 1958097) (lf 999883787524096026) (lf 1958097) (lf 1958097)) (node (lf 62129454063665) (lf 8781650069469870669862) (lf 62129454063665) (lf 62129454063665)) (lf 1008889885857742872)))) (node (node (node (node (lf 548899) (lf 117657945423896) (lf 548899) (lf 548899)) (node (lf 90673421238059478307651596) (lf 128655075131446) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16175079633) (lf 1130525563401519142) (lf 16175079633) (lf 16175079633)) (node (lf 811059) (lf 8781695110963702595632) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 6715425585324827770924) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 963882476215304264) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 7231790284410349322248) (lf 66526426882121) (lf 66526426882121)) (lf 3227913)) (node (node (lf 5972893717) (lf 8634085127377715462188) (lf 5972893717) (lf 5972893717)) (node (lf 4362592305) (lf 126458065109076) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 7969930263337716285448) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485877828) (lf 1130488178260787212) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61030076801099) (lf 7674593222366639472676) (lf 61030076801099) (lf 61030076801099)) (lf 6641530511643681980440))) (node (node (node (lf 4630683653) (lf 6715389547731715719196) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 9150503897146556252218) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623764) (lf 936845487771353136) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 8560226107782356140102) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 8264961094718503436332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532533) (lf 131948912263240) (lf 532533) (lf 532533)) (node (lf 136904298930391) (lf 7305649318299359805448) (lf 136904298930391) (lf 136904298930391)) (lf 3326231)) (node (node (lf 50031738724379) (lf 819754094268170292) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 136353804124246) (lf 15235375299) (lf 15235375299)) (node (lf 15906709669) (lf 7674593209172499939340) (lf 15906709669) (lf 15906709669)) (lf 3408225)) (node (node (lf 11611185285) (lf 8855491096656953032756) (lf 11611185285) (lf 11611185285)) (node (lf 128656552321218) (lf 1130507970007253012) (lf 128656552321218) (lf 128656552321218)) (node (lf 7315742797) (lf 8191291207615796346916) (lf 7315742797) (lf 7315742797)) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 8855247889082935050268) (lf 1122313) (lf 1122313)) (node (lf 16107700401) (lf 128655343566906) (lf 16107700401) (lf 16107700401)) (node (lf 990910679573102740) (lf 1130525565414785092) (lf 990910679573102740) (lf 990910679573102740)) (lf 13872496543863466164312)) (node (node (lf 117108257235077) (lf 8633941012189639344172) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 9150539935839179931724) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 8560036922513145774088) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3359035)) (node (node (lf 1279055281468424212) (lf 7822284277342989189172) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 954875284410613892) (lf 131956428636256) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214755541699262988326) (lf 8560036929110215540756) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375473)) (node (node (lf 319497) (lf 8855301946572114755638) (lf 319497) (lf 319497)) (node (lf 114912724033677) (lf 1130531059885998102) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 7969876236634862157862) (lf 62129856929895) (lf 62129856929895)) (lf 100065759117336))) (node (node (node (lf 81000833945388945089052676) (lf 9150503880653881835548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557072917) (lf 116561118134336) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631447) (lf 1130534362313244752) (lf 122609976631447) (lf 122609976631447)) (lf 2056413)) (node (node (lf 84023517438318590189256710) (lf 8855355984270085161004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074925) (lf 9150639015030982262860) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 7674701293364533772296) (lf 15101321431) (lf 15101321431)) (lf 3424585)) (node (node (lf 6375596055) (lf 1116991671688036404) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 1130484879457419272) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243913) (lf 7969849206241004863510) (lf 62129454243913) (lf 62129454243913)) (lf 3506553)) (node (node (lf 90068884532267570048622602) (lf 112162400469046) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1827015) (lf 1130494776941264932) (lf 1827015) (lf 1827015)) (node (lf 13577312604388730732592) (lf 7674728333653995716650) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 10201137176)))) (node (node (node (node (lf 1597573) (lf 8855446045267516456984) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 8633941019886220738618) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1130511270018580522) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 7674737355146901635140) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 7822230229749414133804) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 963886874261880904) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769429) (lf 6124994647185017716744) (lf 66526963769429) (lf 66526963769429)) (lf 3162383)) (node (node (lf 119307280507029) (lf 8855491092258906521644) (lf 119307280507029) (lf 119307280507029)) (node (lf 1597507) (lf 131955623329876) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 8191327221019652587528) (lf 1859779) (lf 1859779)) (lf 3424599)) (node (node (lf 12013854883) (lf 117659824472116) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1130500272888872972) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 7674611236765148987428) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 9150287705672744402968))) (node (node (node (lf 13221568645) (lf 7822194192156302082076) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 117660227125306) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 1130525564072607792) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 7969930299621600002122) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801155093) (lf 7084387488397454164012) (lf 46732801155093) (lf 46732801155093)) (node (lf 991285) (lf 1117015860944044104) (lf 991285) (lf 991285)) (node (lf 123709622493337) (lf 8191093033839028895752) (lf 123709622493337) (lf 123709622493337)) (lf 3391773)) (node (node (lf 85232590957989897477251082) (lf 837768491569725492) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734143692867) (lf 1053968763756265562) (lf 46734143692867) (lf 46734143692867)) (node (lf 129757943185572) (lf 7969786150348663422988) (lf 129757943185572) (lf 129757943185572)) (lf 3514795)) (node (node (lf 88859811120685952352403462) (lf 131953475846196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 1130525562193559572) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 8560289139485441769508) (lf 7315497005) (lf 7315497005)) (lf 8264952076524132401176))) (node (node (node (lf 10201669764) (lf 819740898920677404) (lf 10201669764) (lf 10201669764)) (node (lf 3959857203) (lf 963875879145504832) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 1130525565549002822) (lf 52232641470487) (lf 52232641470487)) (lf 136905708339416)) (node (node (lf 117110136348821) (lf 963864884029227052) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911211163) (lf 117661435084876) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 7674611221371986198536) (lf 15101305037) (lf 15101305037)) (lf 3309887)) (node (node (lf 14832345243) (lf 8486367063997741006900) (lf 14832345243) (lf 14832345243)) (node (lf 12027736542807803314182) (lf 136354877866086) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805324288199) (lf 7969885233938512265236) (lf 135805324288199) (lf 135805324288199)) (lf 3482023)) (node (node (lf 303113) (lf 954863182198407222) (lf 303113) (lf 303113)) (node (lf 8117504253868195217548) (lf 1130496975293464602) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090855) (lf 7674755353052736733222) (lf 132507192090855) (lf 132507192090855)) (lf 864774696171208728))) (node (node (node (lf 112710479093893) (lf 9150548916650155622428) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148162708) (lf 1053947873035239488) (lf 12148162708) (lf 12148162708)) (node (lf 9076798002144061571222) (lf 1130534363252768862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195139)) (node (node (lf 118209782145171) (lf 8265096202707324796972) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244535) (lf 136353133035596) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315920) (lf 7453367386077380771848) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244363)) (node (node (lf 15101075613) (lf 8265060178308352278580) (lf 15101075613) (lf 15101075613)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274569) (lf 7969876227838769135638) (lf 7047274569) (lf 7047274569)) (lf 3391869)) (node (node (lf 129205167038635) (lf 963870381855916086) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 1130512369127571492) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 8560289142783976652842) (lf 132507057856689) (lf 132507057856689)) (lf 8855355973274968883224)))) (node (node (node (node (lf 106663500726404) (lf 126454038577176) (lf 106663500726404) (lf 106663500726404)) (node (lf 1062946280693907620) (lf 102260621770810) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 1130522265135022122) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 7969930296323065118788) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 8633886968994110799916) (lf 10403094675) (lf 10403094675)) (node (lf 450613) (lf 1117009263874179144) (lf 450613) (lf 450613)) (node (lf 66526426865689) (lf 8781325793804024987656) (lf 66526426865689) (lf 66526426865689)) (lf 3293455)) (node (node (lf 10268876937) (lf 131952938975276) (lf 10268876937) (lf 10268876937)) (node (lf 6644359235) (lf 14362034262) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 8781695088973470040072) (lf 15504007331) (lf 15504007331)) (lf 3391835)) (node (node (lf 8338730055520019054755) (lf 1116991671688183860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175256454401242972170) (lf 1130514566540247052) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 131407411765419) (lf 7674638258362913259556) (lf 131407411765419) (lf 131407411765419)) (lf 774702703623634968))) (node (node (node (lf 11074183301) (lf 8855211860285916020764) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 1116994970223067194) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237829) (lf 1130511271360757822) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130775) (lf 8560289160376162697290) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516071190675) (lf 837764094731173932) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120705049) (lf 15435874376) (lf 8120705049) (lf 8120705049)) (node (lf 1008925627905638552) (lf 6494001586253917896712) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3309863)) (node (node (lf 10470252690) (lf 8264979113515059462196) (lf 10470252690) (lf 10470252690)) (node (lf 11953832472922519257092) (lf 15704342618) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 8781587004781436207116) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 126456052375714) (lf 7822257256844736544822) (lf 126456052375714) (lf 126456052375714)) (node (lf 12249124497688531337228) (lf 1130494776001740822) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906726061) (lf 7674638259462424887334) (lf 15906726061) (lf 15906726061)) (lf 98966247473176))) (node (node (node (lf 1245321) (lf 8633913981795782049820) (lf 1245321) (lf 1245321)) (node (lf 12148170899) (lf 12885491776) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1130522267282505802) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007707)) (node (node (lf 7822230220957885309074) (lf 1080958476085690412) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126002723126591642) (lf 1117004865827717196) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832738461) (lf 7305703361494888349704) (lf 14832738461) (lf 14832738461)) (lf 3178821)) (node (node (lf 14832345237) (lf 105565196386356) (lf 14832345237) (lf 14832345237)) (node (lf 15503777987) (lf 136355548954736) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394310) (lf 8781587009179482718228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473779)) (node (node (lf 860209) (lf 1053942375476953142) (lf 860209) (lf 860209)) (node (lf 8707854109071898083468) (lf 1130512368456482842) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436268774) (lf 8191327237512327004198) (lf 131957436268774) (lf 131957436268774)) (lf 105563317338136))) (node (node (node (lf 112160656171140) (lf 10469720092) (lf 112160656171140) (lf 112160656171140)) (node (lf 4228309031) (lf 9150620994035402981440) (lf 4228309031) (lf 4228309031)) (node (lf 1777753) (lf 6493884492663606050824) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 117659959230615) (lf 116559775957036) (lf 117659959230615) (lf 117659959230615)) (node (lf 11732412989545260630046) (lf 117661971955796) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 193520556769360) (lf 8781532959386884407304) (lf 193520556769360) (lf 193520556769360)) (lf 3457357)) (node (node (lf 15033958556) (lf 112162266251316) (lf 15033958556) (lf 15033958556)) (node (lf 44535120437257) (lf 1130511267736879112) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 8191291199919214952470) (lf 8121032777) (lf 8121032777)) (lf 3506557)) (node (node (lf 1053944578930204834) (lf 1008906378532306998) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192781) (lf 1130534359360454692) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919390896) (lf 7305793455477668479024) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 8265096191712208519192))))) (node (node (node (node (node (lf 548871) (lf 8634040080386325397528) (lf 548871) (lf 548871)) (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078755344) (lf 1130514568285077542) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974947) (lf 8191327243009885143088) (lf 974947) (lf 974947))) (node (node (lf 9961448981879765155846) (lf 9150666010240467468316) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 105015642841239) (lf 131954281152576) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 5534689829625983565832) (lf 53332287348809) (lf 53332287348809)) (lf 3514795)) (node (node (lf 1677910025) (lf 1053936877918961708) (lf 1677910025) (lf 1677910025)) (node (lf 12819316918) (lf 9150593983432754987092) (lf 12819316918) (lf 12819316918)) (node (lf 15101305041) (lf 8560181037701221892104) (lf 15101305041) (lf 15101305041)) (lf 3391829)) (node (node (lf 3422904355) (lf 8634031088580233429044) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852041) (lf 1130525561388253192) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355549880550) (lf 7674728324857902694426) (lf 136355549880550) (lf 136355549880550)) (lf 15033171979))) (node (node (node (lf 2483134469) (lf 131951596797976) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 12482838586) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1130512369932877872) (lf 1744981) (lf 1744981)) (node (lf 991349) (lf 8560289157077627813956) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 819749695013699628) (lf 14161207443) (lf 14161207443)) (node (lf 450585) (lf 1117010363385823304) (lf 450585) (lf 450585)) (node (lf 123709622509781) (lf 6272631650169745866760) (lf 123709622509781) (lf 123709622509781)) (lf 3211543)) (node (node (lf 1269787) (lf 7527091336166825705524) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 9150639020528540401750) (lf 14161600707) (lf 14161600707)) (node (lf 15906660549) (lf 7969732107153134878732) (lf 15906660549) (lf 15906660549)) (lf 3277151)) (node (node (lf 12148056227) (lf 8855473082258443518004) (lf 12148056227) (lf 12148056227)) (node (lf 15772262603) (lf 1130493676355878932) (lf 15772262603) (lf 15772262603)) (node (lf 9224435015574619766954) (lf 7674755351953225105444) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 8633850929201975492632))) (node (node (node (lf 188423) (lf 7527082315773431414812) (lf 188423) (lf 188423)) (node (lf 132504104607917) (lf 126456320278586) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573217428) (lf 1130531062570352702) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1117028512710705334) (lf 8781650096957661364312) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 99516339658901) (lf 9150422824656682041388) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064422427) (lf 16107044936) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909905947) (lf 7674593206973476683784) (lf 52232909905947) (lf 52232909905947)) (lf 3424565)) (node (node (lf 15944730714125) (lf 102266661453876) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 9150639026026098540640) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 6493992585651732906004) (lf 61029808136231) (lf 61029808136231)) (lf 3244399)) (node (node (lf 2617548809) (lf 9150422830154240180278) (lf 2617548809) (lf 2617548809)) (node (lf 112713566560397) (lf 1130514567211335702) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 8560145025396877279270) (lf 1941677) (lf 1941677)) (lf 819738701105381400))) (node (node (node (lf 1155085) (lf 1053928081825792028) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 7896161332227578953792) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 1130525566220091472) (lf 122610110881943) (lf 122610110881943)) (lf 892989)) (node (node (lf 47830433718291) (lf 8265060173910305767468) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362575925) (lf 9150621000632472748108) (lf 4362575925) (lf 4362575925)) (node (lf 12913153249393756520478) (lf 8781442887394336833544) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3260743)) (node (node (lf 4228112411) (lf 1008905279020531764) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 138000521404464) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 7969741119849947774998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 58827831877675) (lf 8265060179407863906358) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663175) (lf 1130525562596212762) (lf 1663175) (lf 1663175)) (node (lf 13577312605488510992464) (lf 8781695105466144456742) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1053925882802536472)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053925882802683928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307602444) (lf 131953610063926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132506252353741) (lf 1130534359494672422) (lf 132506252353741) (lf 132506252353741)) (node (lf 111830139851395718072385586) (lf 7305793463174249873470) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473609) (lf 6862999537914772619308) (lf 3288473609) (lf 3288473609)) (node (lf 855784546461073558) (lf 112156226453576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106505241) (lf 7305577260705321746440) (lf 48934106505241) (lf 48934106505241)) (lf 3178765)) (node (node (lf 5972893705) (lf 9150593961442522431532) (lf 5972893705) (lf 5972893705)) (node (lf 1441187619047702576) (lf 8855491114249139077204) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7181492323) (lf 8191291192222633558024) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 12013838499) (lf 8265105214304626065460) (lf 12013838499) (lf 12013838499)) (node (lf 99135754527523827993837576) (lf 1130493675819008012) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61030076801067) (lf 7969741127546529169444) (lf 61030076801067) (lf 61030076801067)) (lf 6862891440528599253016))) (node (node (node (lf 9463472261) (lf 6862963500321660567580) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 112162668904506) (lf 4228243499) (lf 4228243499)) (node (lf 12544308434414017740820) (lf 1130517867491098672) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147495) (lf 8191327255104513048646) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 8633895976193365557292) (lf 1220629) (lf 1220629)) (node (lf 4362510361) (lf 136347495645256) (lf 4362510361) (lf 4362510361)) (node (lf 123709622509721) (lf 7453223270889304653832) (lf 123709622509721) (lf 123709622509721)) (lf 3195163)) (node (node (lf 50031738740763) (lf 8264961099116549947444) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 1053965465221333082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15637979301) (lf 8560036924712169029644) (lf 15637979301) (lf 15637979301)) (lf 3440993)) (node (node (lf 12148056197) (lf 9150639001836842729524) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 1130512368053829652) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 8191327236412815376420) (lf 7315742765) (lf 7315742765)) (lf 810731500642664472))) (node (node (node (lf 4899086345) (lf 9150395794262824747036) (lf 4899086345) (lf 4899086345)) (node (lf 131954281685164) (lf 131953878499386) (lf 131954281685164) (lf 131954281685164)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (lf 136905775456473)) (node (node (lf 117110136316053) (lf 9150449846254446313516) (lf 117110136316053) (lf 117110136316053)) (node (lf 32439015923739) (lf 116561923440716) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002650) (lf 8781397851398063046664) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3506491)) (node (node (lf 1279055281468375052) (lf 7896071253637961613364) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1630279) (lf 136354475212896) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 7010555462912068419604) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3408241)) (node (node (lf 860199) (lf 9150449851752004452406) (lf 860199) (lf 860199)) (node (lf 121509793800333) (lf 1130534358420930582) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648379043718709294) (lf 7674737338654227218470) (lf 1648379043718709294) (lf 1648379043718709294)) (lf 837753099614896152))) (node (node (node (lf 81000834017446539126980612) (lf 112160655638556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025196665124454420) (lf 963875879414054976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 1130525566756962392) (lf 122609976533143) (lf 122609976533143)) (lf 1941725)) (node (node (lf 84023517546408279781031942) (lf 9150503889449974857772) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074909) (lf 128656551526476) (lf 4094074909) (lf 4094074909)) (node (lf 15034212566) (lf 7969849198544423469064) (lf 15034212566) (lf 15034212566)) (lf 3457353)) (node (node (lf 6375858207) (lf 12080185396) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 1130485978969063432) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161895) (lf 8560145016600784257046) (lf 7584161895) (lf 7584161895)) (lf 3187075)) (node (node (lf 90068884532267569981440010) (lf 7896161326730020814902) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958087) (lf 1130496975964553252) (lf 1958087) (lf 1958087)) (node (lf 132507192074449) (lf 7674737340853250474026) (lf 132507192074449) (lf 132507192074449)) (lf 7896125281440327368728)))) (node (node (node (node (lf 1335443) (lf 9150593950447406153752) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 105565599039546) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1130512369530224682) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 7969885260326791331908) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 810742496966901804) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220062870) (lf 1008922871206674504) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287332377) (lf 6493929528659879837704) (lf 53332287332377) (lf 53332287332377)) (lf 3211535)) (node (node (lf 10268893321) (lf 9150638997438796218412) (lf 10268893321) (lf 10268893321)) (node (lf 4765294659) (lf 136353669906516) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 8560262102494514708488) (lf 1859747) (lf 1859747)) (lf 3473751)) (node (node (lf 15235080355) (lf 1035926877187555380) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 1130507969470382092) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261609002) (lf 7969759141945038684196) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 85772107743256))) (node (node (node (lf 10000375941) (lf 7895981168451274506268) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 1035930175722438714) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 1130531061630828592) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 8191291228506517274698) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 837764093523214380) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120606745) (lf 15033172040) (lf 8120606745) (lf 8120606745)) (node (lf 136903762026649) (lf 8560027915313891016712) (lf 136903762026649) (lf 136903762026649)) (lf 3440925)) (node (node (lf 85232590957988797898440714) (lf 7527109350565335220276) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 46734412161093) (lf 15435874394) (lf 46734412161093) (lf 46734412161093)) (node (lf 127558517031076) (lf 8560081960708442816524) (lf 127558517031076) (lf 127558517031076)) (lf 3359079)) (node (node (lf 127005875298467) (lf 136351522422836) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 1130534358286712852) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177963) (lf 6494019617145101828134) (lf 16175177963) (lf 16175177963)) (lf 8633886957998994522136))) (node (node (node (lf 10201669764) (lf 8633895967397272535068) (lf 10201669764) (lf 10201669764)) (node (lf 12282405043) (lf 1008911876090298432) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 1130531063107223622) (lf 65427317907527) (lf 65427317907527)) (lf 16712007896)) (node (node (lf 117110136283269) (lf 94564040376364) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998078634) (lf 1008918473160212556) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304989) (lf 7969759126551875895304) (lf 15101304989) (lf 15101304989)) (lf 3350935)) (node (node (lf 86322065875085) (lf 8633941016587685855284) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504451858438) (lf 9150666053121420951658) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 128108608413863) (lf 7674755343157132083220) (lf 128108608413863) (lf 128108608413863)) (lf 3506545)) (node (node (lf 860197) (lf 963870381587365942) (lf 860197) (lf 860197)) (node (lf 8707800064226900869260) (lf 1130500273828397082) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194347) (lf 7969930279830390702118) (lf 16175194347) (lf 16175194347)) (lf 7896071238244798824472))) (node (node (node (lf 112711552835717) (lf 117658213859356) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517749035156) (lf 12885639232) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076770979996205891734) (lf 1130534363923857512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3219847)) (node (node (lf 100065759912082) (lf 8634031084182186917932) (lf 100065759912082) (lf 100065759912082)) (node (lf 96111964126363120197550110) (lf 8265105231896812109908) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818520) (lf 7674728314962298044424) (lf 193520556818520) (lf 193520556818520)) (lf 3260747)) (node (node (lf 15101075609) (lf 8633995059783214399540) (lf 15101075609) (lf 15101075609)) (node (lf 57729259986953) (lf 1130496974085505032) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 7969885235038023893014) (lf 66528037642313) (lf 66528037642313)) (lf 3416479)) (node (node (lf 102266125508770) (lf 8265105215404137693238) (lf 102266125508770) (lf 102266125508770)) (node (lf 53331750395977) (lf 1130514568150859812) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 8781650071668893925418) (lf 132506789224625) (lf 132506789224625)) (lf 9150503878454858579992)))) (node (node (node (node (lf 872488965) (lf 8855491081263790243864) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907596) (lf 1008908577555415098) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 1130525563669954602) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 8191291225207982391364) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 8855247897879028072492) (lf 12013707411) (lf 12013707411)) (node (lf 3691421721) (lf 14227767368) (lf 3691421721) (lf 3691421721)) (node (lf 66526963769417) (lf 7305604282303086018568) (lf 66526963769417) (lf 66526963769417)) (lf 3326223)) (node (node (lf 14563877013) (lf 136350985551916) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 8634085150467459645526) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 7231799293808627335180) (lf 15772442819) (lf 15772442819)) (lf 3440987)) (node (node (lf 1351717) (lf 12080332852) (lf 1351717) (lf 1351717)) (node (lf 12175328511995280900106) (lf 1130517865075179532) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 129207851638955) (lf 7969786163542802956324) (lf 129207851638955) (lf 129207851638955)) (lf 7527046284777389129752))) (node (node (node (lf 13221666949) (lf 9150359765465805717532) (lf 13221666949) (lf 13221666949)) (node (lf 7583703085) (lf 12482986042) (lf 7583703085) (lf 7583703085)) (node (lf 121510599237781) (lf 1130512370872401982) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 8191327260602071187536) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235091) (lf 8264979109117012951084) (lf 117108257235091) (lf 117108257235091)) (node (lf 991257) (lf 1080992560946430024) (lf 991257) (lf 991257)) (node (lf 9150593986187843240088) (lf 7010510420318724866056) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3195179)) (node (node (lf 12483526811) (lf 8486340042399976734772) (lf 12483526811) (lf 12483526811)) (node (lf 117111747289283) (lf 1117024657037197402) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 8560262104693537964044) (lf 61029942616135) (lf 61029942616135)) (lf 3391851)) (node (node (lf 15436529831) (lf 7896044233139708969014) (lf 15436529831) (lf 15436529831)) (node (lf 114912724082885) (lf 1130496975025029142) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974509) (lf 7969786164642314584102) (lf 1974509) (lf 1974509)) (lf 6863008534118911098904))) (node (node (node (lf 106507) (lf 9150422815860589019164) (lf 106507) (lf 106507)) (node (lf 12550856883) (lf 8633995066380284166208) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 1130525565817438282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007675)) (node (node (lf 7822230218758660702340) (lf 1116987273641525292) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575931) (lf 13690945612) (lf 4362575931) (lf 4362575931)) (node (lf 1008927826794610844) (lf 7453277314084833198088) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3227973)) (node (node (lf 14832345229) (lf 918833285130944564) (lf 14832345229) (lf 14832345229)) (node (lf 127008023044291) (lf 137997837049864) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 8191327227616722354196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506547)) (node (node (lf 7046832137) (lf 1080963973643829302) (lf 7046832137) (lf 7046832137)) (node (lf 1712331) (lf 1130514567479771162) (lf 1712331) (lf 1712331)) (node (lf 1974385) (lf 8560262118987189125158) (lf 1974385) (lf 1974385)) (lf 918817891968155672))) (node (node (node (lf 112161729912964) (lf 123155772080156) (lf 112161729912964) (lf 112161729912964)) (node (lf 4228309015) (lf 126456722931776) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348821) (lf 7231754255613330292744) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 117659959222418) (lf 963864884297777196) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115691405495) (lf 1080980466318393428) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025212121) (lf 7453376393276635529224) (lf 123710025212121) (lf 123710025212121)) (lf 3490125)) (node (node (lf 15033958552) (lf 7896161325630509187124) (lf 15033958552) (lf 15033958552)) (node (lf 57730333745221) (lf 1130512367248523272) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145191) (lf 8560262110191096102934) (lf 16175145191) (lf 16175145191)) (lf 3539325)) (node (node (lf 128655344099490) (lf 1053942375477100598) (lf 128655344099490) (lf 128655344099490)) (node (lf 62128917192777) (lf 1130496976098770982) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367650955440) (lf 7674728336952530599984) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 8634031073187070640152))))) (node (node (node (node (node (lf 286739) (lf 8855401009271242670104) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 8634112154473037873206) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078722576) (lf 1130517866820010022) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974931) (lf 8560262124484747264048) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 131951865233436) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 136352327729216) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 6051198663690790535176) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 5972893719) (lf 1116987273641672748) (lf 5972893719) (lf 5972893719)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 7674755336560062316552) (lf 15101272273) (lf 15101272273)) (lf 3424597)) (node (node (lf 6644129827) (lf 8855392017465150701620) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874249) (lf 1130531058946473992) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030211084363) (lf 7674737332057157451802) (lf 61030211084363) (lf 61030211084363)) (lf 15435874315))) (node (node (node (lf 4630618117) (lf 136349643374616) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 918836584605384762) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1130514568956166192) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 7969930297422576746566) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 7527091331768779194412) (lf 12013756563) (lf 12013756563)) (node (lf 991287) (lf 14362001480) (lf 991287) (lf 991287)) (node (lf 136903762043093) (lf 6493992579054663139336) (lf 136903762043093) (lf 136903762043093)) (lf 3227927)) (node (node (lf 32437673631771) (lf 7822239241346715402292) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235342531) (lf 128657222615126) (lf 15235342531) (lf 15235342531)) (node (lf 15235326117) (lf 8560027917512914272268) (lf 15235326117) (lf 15235326117)) (lf 3318163)) (node (node (lf 99517413499013) (lf 9150620987438333214772) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206375243971) (lf 1130496974890811412) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444022773874507946) (lf 7969903257133114802212) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 8855211858086892765208))) (node (node (node (lf 319495) (lf 7822230220953321111580) (lf 319495) (lf 319495)) (node (lf 12886352044) (lf 8855491099955487916090) (lf 12886352044) (lf 12886352044)) (node (lf 972894631594852500) (lf 1130534361105285182) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2039929) (lf 8781695132953935151192) (lf 2039929) (lf 2039929))) (node (node (lf 117108525703317) (lf 102266124582956) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638576115755) (lf 16643981384) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909840411) (lf 7969741112153366380552) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)) (node (node (lf 33537051025429) (lf 864790089333997620) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758931077) (lf 128657893703776) (lf 13758931077) (lf 13758931077)) (node (lf 108203214782563847118798918) (lf 7969732111551181389844) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3285391)) (node (node (lf 401447) (lf 102266795671606) (lf 401447) (lf 401447)) (node (lf 121509793849485) (lf 1130517865746268182) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 7305793449980110340134) (lf 15906480301) (lf 15906480301)) (lf 8633895965198249279512))) (node (node (node (lf 42334217805837) (lf 1116978477548503068) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 8265096213702441074752) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1044949470611832912) (lf 135804250415303) (lf 135804250415303)) (lf 1711434936395595836)) (node (node (lf 47832447000599) (lf 8486421102795223040044) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575917) (lf 126457528238156) (lf 4362575917) (lf 4362575917)) (node (lf 1576312652513886238) (lf 7231979435594699227144) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3342663)) (node (node (lf 6375596059) (lf 1053941275965325364) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 138001460928574) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8560036930209727168534) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 90067113590792198824411146) (lf 8633995060882726027318) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1827019) (lf 1130531060154433562) (lf 1827019) (lf 1827019)) (node (lf 13577312605488510992432) (lf 7969786166841337839658) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1080947480969412632)))) (node (node (node (node (lf 1204357) (lf 1116976278525394968) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 136351656640566) (lf 97318390292645) (lf 97318390292645)) (node (lf 131956429430988) (lf 1130500274902138922) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056439) (lf 7674728344649111994430) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 810742495758942252) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161190) (lf 1117004865827602504) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882073) (lf 7674512142180183867400) (lf 66526426882073) (lf 66526426882073)) (lf 3195149)) (node (node (lf 10268893333) (lf 123156845821996) (lf 10268893333) (lf 10268893333)) (node (lf 12953575601) (lf 9150639019429028773972) (lf 12953575601) (lf 12953575601)) (node (lf 1892579) (lf 8560226073697495678984) (lf 1892579) (lf 1892579)) (lf 3359063)) (node (node (lf 15235063971) (lf 8634040095779488186420) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485877768) (lf 1130494775330652172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 61030076604459) (lf 8191102056431446442020) (lf 61030076604459) (lf 61030076604459)) (lf 702645109585575960))) (node (node (node (lf 10000343173) (lf 7084324429206577840156) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 8265096210403906191418) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486509076) (lf 1130522265537675312) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147479) (lf 8560262136579375169606) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 9150404810258172526636) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120705077) (lf 737352) (lf 8120705077) (lf 8120705077)) (node (lf 136903762043033) (lf 7674584199774221926408) (lf 136903762043033) (lf 136903762043033)) (lf 3277083)) (node (node (lf 85231410240267290920763402) (lf 8486322028001467220020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1117015860944044122) (lf 1613893) (lf 1613893)) (node (lf 15906414757) (lf 7969759128750899150860) (lf 15906414757) (lf 15906414757)) (lf 3473761)) (node (node (lf 810742502000967812) (lf 128654940913716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 1130514567077117972) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 8560262117887677497380) (lf 7584194637) (lf 7584194637)) (lf 7822230218754297856024))) (node (node (node (lf 4899151881) (lf 98966515908636) (lf 4899151881) (lf 4899151881)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1130514570432561222) (lf 48934106488855) (lf 48934106488855)) (lf 16712122600)) (node (node (lf 99516339626117) (lf 105564659515436) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550665770) (lf 963882476483821644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 6494019600652427411464) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211583)) (node (node (lf 10537361557) (lf 864790090541957172) (lf 10537361557) (lf 10537361557)) (node (lf 56630687899719) (lf 128658296356966) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643239) (lf 7969786154746709934100) (lf 128108608643239) (lf 128108608643239)) (lf 3441009)) (node (node (lf 401445) (lf 105565330604086) (lf 401445) (lf 401445)) (node (lf 130305886822541) (lf 1130493676758532122) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648379043718676526) (lf 7969885243834116915238) (lf 1648379043718676526) (lf 1648379043718676526)) (lf 9150422813661565763608))) (node (node (node (lf 81000834017453136398098442) (lf 9150539909450900865052) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 99517816152213) (lf 9150548936441364922432) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1130534362850115672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16779149532)) (node (node (lf 100615582834835) (lf 112161729380396) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 9150666036628746534988) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 8560145008904202862600) (lf 1843297) (lf 1843297)) (lf 3490121)) (node (node (lf 12953297049) (lf 7896125296833490157620) (lf 12953297049) (lf 12953297049)) (node (lf 44535120453641) (lf 1130488177992351752) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 7453367393773962166294) (lf 66527500755017) (lf 66527500755017)) (lf 3219847)) (node (node (lf 102815948431523) (lf 8265096208204882935862) (lf 102815948431523) (lf 102815948431523)) (node (lf 1958111) (lf 1130500274499485732) (lf 1958111) (lf 1958111)) (node (lf 132507192074417) (lf 8191327239711350259754) (lf 132507192074417) (lf 132507192074417)) (lf 8265060162915189489688)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 918836583665827898) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 1130514568553513002) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 8560181070686570725444) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 8264952087519248678956) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1053958868151468104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 7674521149379438624776) (lf 66526426865737) (lf 66526426865737)) (lf 3244303)) (node (node (lf 14563877015) (lf 128654404042796) (lf 14563877015) (lf 14563877015)) (node (lf 5033730115) (lf 1053959967663145046) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 8781623031379431981064) (lf 15772475619) (lf 15772475619)) (lf 3490135)) (node (node (lf 12013887651) (lf 1053941275965472820) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 891789699885613068) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261412394) (lf 8560054952304818077732) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 6641602569237720039448))) (node (node (node (lf 11074117765) (lf 8486276978811053899804) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1053944574500356154) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 1071953476190060592) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 8191327257303536304202) (lf 7986667575) (lf 7986667575))) (node (node (lf 83417800140907063963435012) (lf 7527109346167288709164) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532505) (lf 1080990361923141704) (lf 532505) (lf 532505)) (node (lf 136904298930329) (lf 8781388844198808289288) (lf 136904298930329) (lf 136904298930329)) (lf 3522845)) (node (node (lf 85232590957989897410068490) (lf 7822257255745224917044) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 42336097181701) (lf 1080992560946430042) (lf 42336097181701) (lf 42336097181701)) (node (lf 129757540286628) (lf 7969876222341210996748) (lf 129757540286628) (lf 129757540286628)) (lf 3424615)) (node (node (lf 12215181474) (lf 7084387493895012302902) (lf 12215181474) (lf 12215181474)) (node (lf 12249124497688531386436) (lf 1130488178931875862) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941739) (lf 7010555472807673069606) (lf 1941739) (lf 1941739)) (lf 8855247886883911794712))) (node (node (node (lf 1122436) (lf 100066027552796) (lf 1122436) (lf 1122436)) (node (lf 12550840499) (lf 1080969471201968192) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130534361642156102) (lf 52232641372183) (lf 52232641372183)) (lf 2056315)) (node (node (lf 6641530511650192507012) (lf 1008900880974020652) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004372998078618) (lf 1053954470105006156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 7010555456314998652936) (lf 14832804045) (lf 14832804045)) (lf 3408193)) (node (node (lf 121506572230805) (lf 8855301945472603127860) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 131957099724906) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 127008828350631) (lf 7969930269934786052116) (lf 127008828350631) (lf 127008828350631)) (lf 3359091)) (node (node (lf 7046733833) (lf 1008906378532159542) (lf 7046733833) (lf 7046733833)) (node (lf 8707854109071898132620) (lf 1130507970409906202) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 8191291208715307974694) (lf 16175194343) (lf 16175194343)) (lf 8265006119719660945432))) (node (node (node (lf 112711552966797) (lf 1053928081825939484) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148048020) (lf 9150593972437638709312) (lf 12148048020) (lf 12148048020)) (node (lf 9076798002144061472918) (lf 6051162634893771505672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3252619)) (node (node (lf 117657945956498) (lf 8855392013067104190508) (lf 117657945956498) (lf 117657945956498)) (node (lf 11732417495893935505438) (lf 8634040113371674230868) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 193520556818512) (lf 7969876220142187741192) (lf 193520556818512) (lf 193520556818512)) (lf 3293515)) (node (node (lf 12886179992) (lf 8855355988668131672116) (lf 12886179992) (lf 12886179992)) (node (lf 48933703852101) (lf 1130500272620437512) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121098345) (lf 7674755344256643710998) (lf 8121098345) (lf 8121098345)) (lf 3441021)) (node (node (lf 128654404575394) (lf 9150548930943806783542) (lf 128654404575394) (lf 128654404575394)) (node (lf 62127843418185) (lf 1130517866685792292) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587536) (lf 7231979457584931782704) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 112160387203096)))) (node (node (node (node (lf 1409359877) (lf 9150638986443679940632) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 1053944574500208698) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 1130531061228175402) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 8560226106682844512324) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 9150395803058917769260) (lf 14161191059) (lf 14161191059)) (node (lf 8120623157) (lf 1008923970718318664) (lf 8120623157) (lf 8120623157)) (node (lf 53332287234073) (lf 7674539163777948139528) (lf 53332287234073) (lf 53332287234073)) (lf 3178773)) (node (node (lf 119307280490633) (lf 6863008549512073887796) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624713411) (lf 9150593984532266614870) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 7453160222693544607756) (lf 15772442787) (lf 15772442787)) (lf 3473755)) (node (node (lf 3557138469) (lf 8855446060660679245876) (lf 3557138469) (lf 3557138469)) (node (lf 12175328519691929477130) (lf 1130525561656688652) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 9224444023324234498250) (lf 8560081973902582349860) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 7822194189957278826520))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446957) (lf 123157785346106) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 1130514569895690302) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 8560262142076933308496) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 8486340038001930223660) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511308769138041061400) (lf 1117021358502264904) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 1117012018962530456) (lf 7231871349203642138632) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3309867)) (node (node (lf 102265051635858) (lf 8633913994989921583156) (lf 102265051635858) (lf 102265051635858)) (node (lf 13758931139) (lf 16107044954) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 8781695091172493295628) (lf 57731273252903) (lf 57731273252903)) (lf 3441003)) (node (node (lf 126456052375714) (lf 837769592289312822) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301387) (lf 1130500273559961622) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177933) (lf 8560081975002093977638) (lf 16175177933) (lf 16175177933)) (lf 7084369463003828371480))) (node (node (node (lf 221195) (lf 102265050841116) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 8855355995265201438784) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 1130531063375659082) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2056427)) (node (node (lf 7822230220957683957892) (lf 11543314476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124085) (lf 8634085144969901506636) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 7674638242969750470664) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 121506572181645) (lf 954862082686779444) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 137999045009434) (lf 15503909063) (lf 15503909063)) (node (lf 8781695141208057757862) (lf 8560262109091584475156) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3252619)) (node (node (lf 860169) (lf 1116992771199664182) (lf 860169) (lf 860169)) (node (lf 1712327) (lf 1130517866014703642) (lf 1712327) (lf 1712327)) (node (lf 62129856913489) (lf 8781623047872106397734) (lf 62129856913489) (lf 62129856913489)) (lf 954846689523990552))) (node (node (node (lf 112161730035853) (lf 126454307012636) (lf 112161730035853) (lf 112161730035853)) (node (lf 3691307031) (lf 9150639008433912496192) (lf 3691307031) (lf 3691307031)) (node (lf 48934106603593) (lf 7453115184498247565320) (lf 48934106603593) (lf 48934106603593)) (lf 3350935)) (node (node (lf 1253401) (lf 8634040091381441675308) (lf 1253401) (lf 1253401)) (node (lf 105565935583414) (lf 1117009263874228308) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101321437) (lf 7674737322161552801800) (lf 15101321437) (lf 15101321437)) (lf 3178833)) (node (node (lf 123158188490904) (lf 954862083089530932) (lf 123158188490904) (lf 123158188490904)) (node (lf 48933166948361) (lf 1130514566271811592) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016103) (lf 7674593216869081333786) (lf 16712016103) (lf 16712016103)) (lf 3383707)) (node (node (lf 1417261) (lf 1080963973643976758) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078755400) (lf 1130500274633703462) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1085497268139327664) (lf 7969876242132420296752) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 9150539907251877609496))))))
set_option maxRecDepth 524288 in
private def p31393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eda787c16302ce2f22786c05f00c22f4a785c091011a2e02784c189006e186c77f8f0784e606ba782cbd502c62efa781cbd302c62ef277fc1590f393bf677f802d1df93c060e78bd4917322e43444eff8cd23bd410d8661060201e40b780531dfb3be45f78efb83b22dc277cc1cf03a62dda77ac6610cbe3bb60c881fc9dd70cbc29b4005800a2fec77681d31dd529ce0028a729de303bc00d40059dda001410a8c391de207645c44ef382c603a20a8c1511dcd3bc67798eed800a3aee77b880c94e730340e18bfa901b19a4330865f043a1abe1108391831607f2002cee318423bdc61c839104062e841008bfb006e01e40ac8bb502a22fa4357814300091abe01b80ff021201545c4400587223b8c6108ef71872080c5d0820117f600dc03c8159176a088c03080951dea00145e6804502c63bc4338c0e90d4e19dc236c6970109001677a83911dc6308477b8c3904062e841008bfb006e01e403e83ad0446018400283c118c2131c63983e118d61abc226846518de19c42368c568ce30c641b5804906a21b7c33886ff047a100a357c66109da05cc18043c1875a0f941e283c118ae3134635831506c61abc1f38c728deb1db436f46af8092059c04286930d2e19c433b86ff0dc610042708350800b30e41018ba102b22ed404a822300c2001463083e518ae01241f38c7302ce04c404286ad026b1dbc34a40059872080c5d08159176a02541d6822300c219a432f8eed0bf6001475d8c731df21bd433c86af026a07944068b3702de08fc5394ef980c20e6c18c83eb18ad001609886ad0d5e19d433c86950dea0214002839a9ddb0eb41f083cb18e631340b38eec9deb3bdc1c88ee31dea308277bc661061e0c0277acc390402080c0468bfb17422e24779c03700ad3bc63308eef84f20c12776c31702620e6c35787470de93bae5c48ee9805a015a773c66102793b9604c80f49dc7198432f81f89dbf045402a473d8eea1cf276ec66111e13aee330816b02ce2f345f488f18142050245cc76d0d251e7601a80788ea3315c1f28c608ddb30340e38c3887230e443a786ed17111d3e34080568ddb074c0e58bfb181a1a1e0c481b687231e7434383910c1e193c1c8857f0396074c6068bfb0d0706240dc44ad8d061d421c8c8b9123a1e741c8862d0c5e2444481857d095a1a1e5c486811d0512b648d88df0c32183c02787ab095a03c448783fd18d60f8423c855503963032340c6690c2e00c4019853687231e7423d856711be197c48b864b0ec21da434386830e6a1bb4340891b0afa244428685470a921d3c5c4839106c61e8c6264391971219a430b8391065e015c01885368e9f0dbc0e48c6b0bea30e2340c5670f3a11ec32587650d021d3c3b0868711be197c48b85a90bce17941fb83fd11de243c47889111d762e241b781c918ae15546064ebb87e63aec1f28c5706c631341a38e829d7719ac33488fd87a20d1c02b48f18e6a237c32f89170a1a151c1a7836f06c6240c5c48c4d095a235601980549173185c33485330a6200fc63a805703be2e223cecedd0f3920d60098019035d1e763ce891c8f4700cc02b479d9dbe1e74637866b0cc2186415e87a301de3b845f4883511a6235445a84810256234475d8830906b19ac33086190916125c47e88b911e204ac22280c710691e8e3d0848b0f351e7630c860f01e203cc7718c5708de1e741f38c608f3b31bc3d1865f057a1e943cd8397092e0d943ce879f06863132771cee117d231bc1f2846d18c231cc26387a391aa128c3d14ee18cc2050276fcedf18de18643078289179a192463a8ee108ea315c22789029dc31554770801903713b8630c860f06c20fac2394edf8c36183c1494edd8c1e194276dc66106013b6624e83fd0aea3aa276bc4d708853b562538650832b064c0ca86228d0b1a143b54ed381e20a4a768c62d0ade192a0a5c12b02953b3e0628ebe9d9b18cc1a7845a9d7f095413944f78cce13dc75f87729d9718f43284ec9831e006a763c63b095e1942762c0c51d87095c1394ec189e61c1475fc7750e553af620c84a909b23aee06384449d73095c75bc0cd04e51ad635a87078ece1c1a75ac04f091a32622c0c5811d6718e43274eb18e061c663bf87188e1f1dfc38746c58ece1b12757c6370912039c22e4ead8c2e3992755c4d70b860d0c1e84ea98c9613cc753c7650ece1cb2752c5311d4719b42214ea18c4e11fc20984289d3f003c00b834a9d3b0b6c74dc18b03ed3a6674c8d0b06da340274cce971a1e0dc467f42db8cc20b6a74bc38306d6341274ac25704e1063e0c6818f0c4511c61f284709d270f9c5c24e918c7613b2747c11502ed3a3604f84229d17184430e84729d1318e43294e87802e0c8419180df04de188a742c11502f13a0e09080549d030f847374e7f823a130a73ec10f1cf7026406c4e7989a60f6a73bc5c70cdd39d632f8661149539ce36f876d0dfd11de23b861308e139c6282866e9cdf2dfc2638b849cdb05e427f866e9cd70f7c2384e69883e108431082711ccf06b40d2801a9ccb136c3374e638cb60e5c2d584cb1cc3199c38c8e5f8efe1dc272ec19103e908261048e5b8cce1b043a987789cb3134c3374e578cb60e5c2674e55815204ea729c41b083a006a728c5b1047e17aa727c65b09c2105c2654e4d8b5e0eda325c6250c95392e1fb83fd15c1) (ReplayFast.packedGroup 6 0x113427784ec97d7074c5f54f8d98423dbc5fd4f619ec22f527c5c22d0446308a7c4c23518413e1e13e8c3e9f0b115c5194f8384fa30427c0c53b03713dfe34c87470da13df62fa8248942739d45094135801a021409a86729ef71a6c0f386bf8e4e1afa7bcc5ef0bb52fbe32f866117de0e4460746e78dce2fa27b7c18b1edd1b9e1658c208d63059402f86b08dbb1d7c36e46d58daa1b9a369c65f0cc208440fc46b185ea04bc36987270d613dde78f80849eeb062c0d74f738d2a02127b8cc0f0596308a7b7c65f0cc2083c0fd4f6d807606240d74f6b8086021c03480511e673ccc3484f4b812e03a2266c41709c2133278acf4d0e8a3c5476e861b0c1e054475d82909747175c30b860f0cd22e8a78acf1503a61d1476e8f4d0c36183c1488ef703b22fba78ac7450c36198478a8f671e9606ba7b3c0151dc13c56330800f02812e8e2ad83df0bed29fe2bf864e8e8b1d145ea8f151ece29fc3528ba29ecf1d145ea8a7f1746046c78a4be183b22f523a2ca7f17463c745b78ef71e9a186c307829114fe2e8c087865f10423d3430d860f051e013c53f8ba3021e02645eb804303a6077c0868bcf17ce2f8407b8189089a11a40dc8bdb0a7615441aa8be90dc608d43af87450ba13d8e30d860f051d3d865e78215048d29fe7b08f4d1ec60aac1598f6714fd3da610a8f209ecf186c3078121022e2dbc14881d91ecb3bdc5ea4a7f815a19ac307865f0c3211143288b0f14fe02d40b788809ec702b430d82730cbe26ba7b0c0ad1ebe183c32f8f6105620acc135881f179e193c7a18b6f03962f440c4857f03713d8632f87b50212016c5b74f5f8c3609ca33dc7270cf53d7633387630eea1dca7adc60f0c323d6623c811708dd3d4e1b788b9810a22e402846858d0a1c2a7a6cf531e99315662a8bd49eaf3bdc30d8f451dc205441398015001e20340d74f558aaa06f238dc7750e353d4e32f8f53054e2d627a9c65f1676186c3078661054a0a6c3288821135e12bc25b8273164e13b45a380bb018a138409f8be48ecb1d9c3b24f5197ae3b745e047058eea1c127a7c0c504e539d61838f4f1ce9291e2f08a469e9f197c7a682f315013d3632f8a0a9e9709cc04d81409dfb198400e801f172a2eac04d8155027d1dc63b886669cdf2f4c2c78bdc8ab308dc2ac8163038e073c0ec8beb0cfa2dca2acc61b0c1e198418285590526071c0e781d917d62dcc0188ede98ab071c5e846c39cde2dba2acc661060a3b8c32f82890ab2176c0dc85dd07c60fbc00a81891dc23c347888661060a0a2411b8301060e1b0c77e8045039e2fb45c68bf70446022c12145598c1e18642ac855107de11e43618f491206115c0ed8c549e93076c6384f4783a22faa7a2c09b1dc13cd632f85db0bba090a795cf351e562e427a1c03100b13d0660b83e518293cfe0c1854503653cf65de8ba716ea3cee08080e89e7302340448b689e6f07040e48b709e6b081c1018bec9e671d7c3454f3196fe0f945be4f2f8b1e3012076c045010a2c5c07646cb8efe1b2a796c3dd1e15281e13f8a068263050c0984f2b84022e32794c6610c36183c14983049e4f30142a28c4e9e4b1dbc3474f239e063a1272fc60d0cce397c3ab47778eee199a790c03700f1290e0968a429e3f1a4c3b6868c9e3700e403e4f17805a01e2782c66114893c0e76f869d8cd600b401781608cff1b9c042867f0d393c0660f864918353bee0238049180530be08280e8974b0c6422b83568cf300540fe4677984e0f94612467587ca314a0b1c679101a3b8c002866102c6303c5c8822900ba0224180830504f20a245de8ba50cea30bc7814675808a07640428b750d2e19dc33a8bb98d4e03a25d2c093012e3b845e9467581fe040c029802f174d058e33a80050cf22034771866106020c1413c828902c607645b481cf0cfa2e32121c2430109058e0b186c39e26073c5dc867d8062015a0b1cefb03b2073c0448203060e08bc030809702c6011404286970cee1a9c07480ff02062e9436183df0cf92e96029802f00622e9277dcc2f03b23c045b78bcf00623c6a617c61b1dc23b9c0a7800f002a05bc1398053035e3be477d4675800a19e4406866117260c041828279051219d45df8045045e01841f08c2d01163c5c5ea8f05012e021434b86770d4e03b4074844d020e13b42808c2e9e2f186c78b4675977e08bc030861b186619d45ea8f179dc23b9c0a7800f002a05bc1398053035e2ddc0e98bee8ceb05ac02280971e2e1a9c33a8677028a1a5c5d48085010e2ddc78ec11b0d493c5e0b5804501d203fc081810517522ddc352c02f00b119d635286a70cea19dc356869702620214263808b184e3c261ee8c2c986b1d7c3534b178d4e1d7c34b46799dfa062401b8ef5000a19841808305060e09e414481511e1207fc78681b90a763c5c78d8b17181e2efc1178045012e30d42aa8057184a2ddc08280e90d4e1aa433b86790d2e1b94042808f009a30b41a983dd0632309a61acc3503be3a0602b8b76962f185c3078b170ab60f7c02b8f13008a076433e4b178aaa015c78981d90d87011432f86190c1e2df45ba867d07ba0f847408b7f08f22e142c78457162d19f61148f0b170202142f082438d36090c33e86c29e372f540ec8f1980ae2dba78bcf0500ae3c4c0b18f1583b22dba789c1d916d93c467878be502d6)) (q (ReplayFast.packedGroup 6 0xbdc18386610c1e0f9430b8565148a0f747aa85451466301a7aac27b180528ce32f86611496172c1b7840709de13840be8f5b14652fae5f5808f1fa92fae606822d0086021434c87470da23d521e0cc4b07822fac77a8f9918212fee0e48c2297d7401462583c1188e14f432f866117f607f40c58f9f04662faa7cfc65f0cc207f400c83ab075a0f740c581f903fe183c1f286170aca059c02f8043010a1a4c3b6868d20063e7c1e286d31f79401e603854518a1311e0028c46a00b072c5fe46db8eda1b6c19d4fbd8cd619a432f866107b617ec03b8fbd0256292c52285cb14993ef632f8fbc9fc3072461c43c18a7a312c5fd83c11dea3f1c1ee84c5098e150677a8c1906de3fb477a8c1906de017c0b380431f12021434d87270e921a643a386d10d2e1d7c37186930eda1bfc6108b630cae19a432f82c905863f4c29d85410a8618343ad87530e823f842fd8c0f0bc22d5c20185ab0b313f8632f81bd037209e400c82f907560c1c1d6824b0bba100a7e9c5d10b9e16a418d4bfb811a021c0478fd307ba30b43698b9c8783312c1788fa50c1e197c29e83e50c2e15940b3805f008619a433080850d261db434683c117f607e40fe81ff0032062c1d583dd075a3f840958a4b148a172c52685fb0da63e7c801c01d00d93f861d681ff00860214349876d0d1a183c30b85650cd2197c0378f9f0da601dc2fd8fbd910e220c2e5887e9f3f3e7c5c74bfb9896017c0b382f11f4a010c042869b0e4e1d2434b875f0dc6183c32f853d07ca185c2b284c50cae19847e38b6317fa15145a78a450b9e0b2416185a91fa60c6e021836f1fce0d5418d8fbc8783017c32f8661184207e40fe81ff0032062c1d58bfb075a0f04010806d17413f3e18582f69eab09ec17d453d9896131c6308fe1182e08bc7aa816700be010c8018085011a021c6138b9b1dee30fc165853d049208547e7453d87be313c33085f51746317c29e8a44a007312c2638fe1182e3d548018c3f03963e6460250038d361c9c3a486990e8e1b44630822f02ce0b2c17b830720060c2c613500387be313c630824b0bba17d42e7853d18bd3e6677b81629eab131c62c808f189631840b3805f008619841f8834d1fc2305c11780850d2e1a643af87470d4e1b447aa8fc9060a09e40e58c0505123e647e64f55898e31841178c5902ce19a416582f705f60c1c13c9003200a3d542fb50058cc229342f0824b184d400e1658167045e0bec2638fef84f630127f0c4c70cbe19847f04c4b87d20f8c6254fe580860c647f24fe780863f961b7835298973f9462e8c650cc20fb4629900318860c145fc8c1d18963fbc7874c4b86de3f9462e8319011e3f9c02f80430cbe40141a9853b0bb617746258223186617bc0ef8c709897021434986950eda1dbc37f86bd18954016047805f00861b8c3af8697010a088c77b8c32a0073f941f68c5306de0c640478fe700be010c32f816517f2307411680850d261a5434b876d0ede1d7c37f86bd0dc60d4c29d85db0bba312e20183ad072e0ebc1d881eb18962e7c0ff8f1a97f3197c3308bf8a00302340438b929fff303c0e48bfc9ffb1bfc2014ffb980e3fe60e48c2c9fef300c7f9c1c918493fae7f58c269fcb0f8c7f24fed8cc228927f5c1c918093f967f68fe5098e059c02f866107da0fa46278c3f1fd631641828fcd011e09e404b845701da088c77b8c269fdb0f8c1f48fe5045a3fcc26381671fce017c0218fcd18b2025c04780850d2a1a5c3b7875f0d5a1af4371812f18b20fb4627836f00163fb40f34ff387c63f9c7f2822d07d23fca7fac08f00860dbc20384e106a93fce02f84c718b2023c0b38043010a1a5c3af86e30d2a1dbc35e86ad0d261db434483ed189e0dbc00581e71fda04bc049800900020d440288f81889a03fc07b400b80860604005818306a63e046024fed828619ac33481ff1fda01e403f803907a13fb633586690cc20f5c5cd806714593f9e7f38fed18863bdc0ec8c329fcf0fa47f34ff1840215627f3cfe7098e30fc77b81d9184d3fbe14481cb18153fb632f8661059630745fccef503fa2fe46054feb8cc230fc18282891fd3072c6024fe785963f9626383e91fc7197c3308c171fc33bd40fe8c0503163f7e0e28bf49fbb0b2c51e4fdb98e6115c5e64fd98c32183c1a68479177a30747ebc45716353e163308f849fab0f746354fa9988631042638fa89fa7307460c84c707ba305a7e8cf9b187d3f3e0e98bf49f630b2c32f86611f613f365e484c717893f167c48fc49f973e0c7a54fc9987a310c1f284c7187d3f1e7a084c718393f16608822f188d3f0e1b7810100a13f061d684009f7f04040754fbd88aa397a7ddc53b1f7306f41238279060e0bd27dbc01103713ed678a8fb39cde2fa21d0c58f07413e261168f889f63163c5254faf85de397a22cc22d059600240058137073207b2229c097098e162c2c3813709d20b2422c84531cbd3eb622b80ec97731d7c5dc4fab8d2602127d4c3dd187d3e9e7c5822718213e967d28233046a30027d2cc0d0462311a33ac67518b92fe60c581c517f12fbe0e28bee9f472f440e48bd49f433dbc0e28bce9f3f07145c64f9d88aa114472f4f9b8b1e2cea7bfcf7f01091d663ba87590c193e660828f4a9f2f060c16581ff03cd3e562fa824a9f27198450182f314793e4616582f49f1f) (ReplayFast.packedGroup 6 0x4a600581b300be04b4095868f0a8604a45fac6d30e033bdc6084129801606cc1f78c4707ce2e440948b8e8d1f002c0d983ef188e0f9c60b8c05025308cc0944543803a0c641d8806b0d221a3c3af876f0dc61c042e644c98502163c4e144c587c20fac628400b83660f9c00542c587c230b20f6cb9d0da63062005c00b011e021c04681b30cbe19841f08b8d18b230b45ce86d318320b2c2c784c4801706cc1f3800a83d70a044e3400b858a06cc00581eb1f620fac62741eb801606cc0c2c3eb07de315a005c2c5045a017c0b28043010a1a543b786bd17ea3ec40c285c90d2e1d7c37182cb03660f8462c836f0016079c0ff81eb1466309a0f5c36f00be059402180850d321d1c36886970ebe1b8c34a876f0d5a1a4c3b686ff0d1207ac7dd8fe683d7017c02180030012014409780ff028609242ee8179030f13bc203418597ea0b14116805f02ca010c04286950ede1bc435e86ad1fd21724307834d0c2e1594165822d02ca017c32b865f0cc2132422c858f073a07b452081eb0b66001c0c18187030a150c0978b611f5d2fd60d98bf518960b14116805f02ca010c04286970ebe1b8c34a876f0d7a1ab4349876d0dfe0b2c0d98459171a3f942e6853b075a0e5c1d88fb703d607fc1f7807d17412fd60d98bf518970fbc6304bf5858a08b402f81650086021434b875f0dc61a543b786bd0d5a1a4c3b686ff059606cc22c8b8d0b9a0e5c0f6818307de30325c6c3e107de31aa2e6c04306de0d447c78400858b06cc1f385cd046a05940d9805f0086021434986970d321db43af87470dfe1b8c36882c51dea305c5fc82f99dea010c18c83e105f2306460785e106de101c7c7835085f30c6477a823500860f8460c836f1fca0d4429d844d09da13bc0de840704f21774125830705f10b162e6823502ca06cc5b38129058a06cc5c683eb18052e361f58ff2858b08d40b281819fd6017c0c08bff0cbe19840fe818b1e8d060602180850d2e1d7c37185451fca0f847fc412980be010c04281b30cbe19847b786d303f207f40ff818102520fac62786950ede19cc349876d0d1a017c0218bf317320084162412980be010c04286950ede19cc349876d0d1a2e3401081c5180a2e3c18c8128971b1a543b786730d261db4346805f00862fd45c68319003a04a6094806896cf08d402f81650086021434b875f0dc6305c5fe8b6717f30fac60a4b678a8a3f941f08c188b9b06cc1f78c211dea30347f0839598423bd460681c51f190bde113823117fd03b614080ec8367312c0d982f70b9a0e5429ec2cb0a7928ce334866107e617842fd8a4c8a7b14f47f645cd83662fe460e453d87ca314c1b783dd18c90bde62581b318e6317417b808d010e30cc5cf8ef718861b4c60e858f0596197c33084c5809a287a1e0c54514810bde62581b318ba0bdc1cacc4303963e6460542f7989606cc63982f71dea3ec460e42f7989606cc639805f02ca010c11a80850d2a1dbc35e8c0b05ee30742c782cb030607b217bc1b31816312c639805f02ca010c11a808505ee072461942f78d2a1dbc33986930eda1a340d9805f0086197c33086d303f207f45cf81ff03020074162d00300d20e54094c129001906ce625853d078206cc17b82c5011e3e647d442c58782312c29e81b305ee311c117816700be010c04286930d2e1a6c3b6875f0e4e1bfc3718749058a058c6118fc91f520d562f0831b0b990b16625805f02ce0f0429e81b305ee311c1178043010a1a5c3af86e30d261db437f83dd058a0bec32f83e50cc2292c5f5831b8086197c1b782cd0b9628ca166c36f0086197c1aa42c587ba017c0b3822f098a0b3416282fb07ca2fac02180850d261db437f86970ebe1b8c32f836f06361ae4519c407080613841d6835106260eaa35cc65f0ba3172c560431b8086021434b875f0dc61a6c39387490cae3f4c77b8b6685f73bdc62042f782ce017c16582f70cc2013451242f7845a010c04286930d2e1a643b6875f0e8e1bfc37186d105f60c6c17b85d107ba0c2c61645d18cbe198452583e5008619a41f985fb149a172c2f08c2506de0d567f38355062613847e083aa863708b402180850d321d1c3688fcf18710bee02180850d361c9c3a486990e8e1b442e882fb05ee09e418386b90636173a2e8c3dd0086021434c87470da20f9462b8c6b05f60bdc13c83070ba21ae629d81bc8ba3010c04286970ebe1b8c349876d0dfe3fd418dc5dd049506ce29e8a33036602340478fa91dee3c220d9c3c1189628cc623822f0c1e14f41f286170aca059c02f8043010a1a5c3af86b903663fdc18d83dd1ea90c6e02f8167188e08bc02180850d361c9c3a486970ebe1b8c349876d0dfe131432b86611dde15147fa8a450ba207242d482cd058a2d9418d4eef83b22ffa0d9cc4b00be059c1e08a33188e08bc02180850d2e1d7c35c860f0a7a0f9430b85650cc20f747ad81b3148a2fac2a28eee8367017c0b3822f0086021426282cd058a06cc7774f5b9eaa31420d9c1b317d53bbe77b8c0083671a6c39387490d2e1d7c35c86e3045e010c32b8661030615147e981b31dde2d9a7aac22f008619846038c4103061514182827903652fae77b8c3c9467312c307853d07ca185c2b283c102ce017c33082cb045a2fac52283dd1466023c8034a338086021434986990eda1d1c37f86d105f6))) (q (q (ReplayFast.packedGroup 6 0xc641d040098cc228f2001c0030012059409483eb1879002600180011dea03ec005865f0012304461e8c4707ca3f42004c0011dea03ec7e2805f0086021434c87470e4a1a543b786ad0006002c330813300123f745fc8c1c80133bd402f86570cbe19842748a3d1676139c22682cb058613bc2788f4116c6114c60d8bbd022e03dc0bc80930261000e07d80011dea002c02f80430cbe19841b7800302ca04a46088c4707ce30fc18c858f16c228dc37981270ebe150c43b868b172a05645d5801f02120142001c0011dea03ec7e2800b00be010c04280030d2a1dbc37880091886311c1f38c3f06322d82004c0011dea03ec7e2805f0086021434c87470da21a5c3af86e30d2a1dbc35e86ad0006002c17c82cb026e00240038fe703ce14ec0ff8fb885f33bd460e83e70d321d1c36886970ebe1b8c349876d0dfe3bd41ca82f9182d000e07d80010016017c26284df000614ec0dc818903a62fc2001c043010a1a5c3af86e30d261db4344836f1fce074c1898003062a2fc40288c3b031200fc084801b01322eaa26fc4df069a183c30c84791fae2f02262c05f008602141f9834d09be0fc41b7800b0cc2286c34c87470e4a0e4c1f98001001613a4228854081f7000477a800b0cc20fbc1f6812901f630f47ee8c14825305940b38c4281f7017c02180fb010a000432f8129045a13142ed85ef171d13161168551171d04a60008ef50cbe131477a8551025103ee0008ef50cbe0fa407d853b0bb617bc3708b67171f077c6224b67801628d63308fdc8dc3197c1f480fb0a7613162ed85ef0253077c60f40fb8d2e1d7c37186950ede1ab47f28fe7025230fa000cef7000203ec6208c010016185c30783df07c62fd461e40fb800203ec00586170c1e0f841f583ef171a13145f58c0681f70004005866101f63e943708bf307be301c51e82cb18323dbc0e28bf68dc3059402f8043010a1a643a387250016185c307834d0aca1b8460584e9166a0d3c55746e180162f2c00586611fba0e5207dc1650002017c021861b0c1e0fa41f183ed18b231946038c51063208c404286970ebe1b8c22c8ba506a60d5c5e38373089a318c08b80fa88b3197c29d853f0bb617bc63440018002300422c800b00be0fac1f783e7187a311c61f854506323f945b086e10b9b1dbc378400182ca1164005805f00860fac1f783e71f4a021434986950d2e1db43b7875f0dfe1bc43718001180630146068319171e1732000c05f02ca010c04286950ede1bc435e86930eda1a341f383eb0016197c330800106de06146278c49073e0e6c2c780031731000602f81650086021434a876f0de21af4356860f07de185c1f5856507ce002c0008c4f1892312c1cd400180be059402180850d2e1d7c37186950ede1ab4349876d0d12002c3308b67059604dc51a80930012000404b854506a201447c08bcc96cf017c0b28043010a1a5c3af86e3072a2d9c2a28f6f1fca3f7a22cc4070016017c021865f08b2310c61e816707ca0fb461f8fa5188e021434986950eda1dbc34686f116c2000c6048f9b1821302632f86610da607e45ca81ff076201b25b0c3a1073630441d886d3172911662038043001631c402f81651f4a02145f986950ede1ab434c87470e4a0f940e58b6082671a543b786bd0d5a059402f8751072a11640994b6182ca017c32b865f0cc22d846058c05181a13a451e8b3b09ce113416184f108a630245dd8117058904ce34a876f0de21ab40b2800b00be1d441ca839b05960eb41d783b1026631345d081431ddf00e403d4bf3801619846018a3d05962fca638c16500be197c33083e907da313c6018231010a1a4c34a876d0ede1a3435686bd0de231241cd800308b22e6660a86d303f22e640ff806c989308c402f83ad075e0ec46248b990da600e460a8f9700f9312e0b2805f08b22fce60a81c51ede2fca5c7c3a107622ff43698b8e94370b2c50d4bf5988e2fae2b28bcb8a8a2cd2380cb950da63042203c36f00162aba162c61b0c1e03ee14780fa836706cc29f8c0b08ae2eea0d9cc7108ae2f2a094c1650016017c0048319026e0b2c7f1400b8366002c094808d011e101c77b82c48d73021458b80ea880f0f8462042fb85120c120c0c3e105f504a600581b307d60fbc0948c3d030230940b181878392300a0c0c00b03660fac5f58129801606cc1f783e1025231040c08c2d02c607246034181801606cc1f082fb0253002c0d983ef188e0f9c1f086690cbe04a40c085fb030e058c61f8c230b1e17845ab418783660fbc0c0800b188e04a411783e700be010c32f86611fd6163c0c38085025a292a0c3c6970ebe1b8c349876d0dfe0dbc02183191fca0d442a2844d17fe13b42f081868303002c0d983e70d72101c00581b307de311c094836f0301101e0d983e70016101c35ccef7187d101e02f800b03660fbc6238129045e010c09680850d2e1d7c37186930eda1bfc1b783191fca0d4422684ed09de1ae420341818cbe19842c78a1e825306cc1f7800b0252060477a8163182106060d983ef0252002c62383e707d6185c30785651ffe06040968f050a8a28cc5ff418183021a3e114823317fd04a600581291dea1c02094c00b03660fbc62383e707d60f8430b860f0aca04a4625868f17ea002c77b8b948d1f19ac334806507620f5c3474c4b9e4e3c12347c6611459) (ReplayFast.packedGroup 6 0x186c307829700de0f9c00181ed82d22f345e280ed8b1e2ef2001cf89011e000478a804301da0b1c03080850d2e1d7c3538003008615145e68bb503670a0479d40ed869a183c30b8565011e013460281ed178901be76e861b0c1e0a5c1a686170aca198432f8141002a07f47c48093002e3b9c0a1836f011e0fcc0008f15008605b41f883ab075a06cc0768fd900c20214349876d0d1a1bfc201800903ca01bc59a85cb059b05445d041b3869a183c30b856518e6302c5e4854503d903b67c4836f011e000478a804303660b1c03080850d261a5c3b6875f0dfe1b8c200831b09c22f340768c0c858f30842a28bfc83670d3430786170aca3e240478043058201840d942c197fa2ef40f6c2811411075e1b7808f00023c54021865716be2fa411a81d71dea3c345e98e6f0b1a16241f3816d17ca021434986970d321db43af87470dfe1b8c392831b1fda13a416082c71f39075e0008be9069a3c5430b860f0aca2f442a281ed1cde0f9c0eb8b3483db00047d041d780022fa45e88545069a183c30b8565046a023c1f9804302da0fc45f287870367021434986970eda1d7c37f86e3059904ce1f18399026631040008f5117ae19840a0809b1756040477e804307d20fbc1f68c3f188630f418c84c4826707b41f180010c1e18641f783ed0a7a06cc5ef81331dba075c5e3453d80020fbc0b683ed07c60e64021866108aa2f6c030822d1dba05040428bc30126026c34b8bad0ebe040435380e90a7a0a0460141b380020fbc1f683e903da183c30c81b317ba317476e8bc503af11e47eb41b383663bd400083ef02da0f8c1cc80430cc2075c76e8141002a024c04d83a10a763f9402686e5045a1d1c60e8bbd174e1aa4228c4571f7d0e8630d860f052206fa0ebc1b31dea00041f7816d07c60e6411b865f17a608b41cf804d075a0ebc1d8853b17b22e2c2ed803900fa17bc1228be703ae3d820d9c00107de05b41f483e3073219840d98c051fc62f7462e823100c211420d9c00107de05b432f866107423b740a0801503fa06cc11684df84622ff20d9c31900c60dbc1f183990086197c02680850a761a5c2ed875f0bde1b8c0d98350874300041f7816d07c60e6432f8bd10462013429d853f0bb617bc5f341ed87c60e640f68c4100023d445eb86610282026c5d581011dfa3c5402183e907de0fb461f8c4309be30f20f6c3e303da0e660008087011e2e740a88bde83db00041f7816d07da0fa40f6822d00c20f8c0218661010a1a5c3af86a7073214f41d08bdf02663b740a08bc70126026c2a0c4571f7e2ec229ec001008619845ed8edd02822f0c00a809301362eb408080e908b309e40db43a18002010c33083a117ba317476e8141178a024c04d84571f7e2eba1ccc1ed00c208b400083ef02da010c04286950ede19cc1f683e907c60e642738c0708b231621ccc06100023c54021866117b6300c627814103060e64049809b001a007c5d644e780020fbc0b683e90cc20e845ee8c5d180a114676e8141178a024c1408fac83db0f8c0f684511dea30640008bd31dba2ef4330814101362e9c080801f1e2a010c1f483ef07da3f8c60e845509bf0e64262c36f08ae01441a886f50d11101e000865f0cc22f5c2038c1088a307b400083e907de0fb422884551fc605b4118845883db021c04781ec88b3018c0008043010a1a5c3af86e307422f7c09984591dba2e945e344558002197c3308bdb080e3052228c0010cbe19845e88bfd080f19e40a043a180023c541cb839e82db05a40b68bc91dba2f921cfc06306de010c32f804d010a14ec34985db0eda17747fe404d8086018c33f8fe48017300462386170c1e197c2b28c3d0a8a2cca000c0010016013455743959ec60c440c0cf9314e900060ec800080073cbc606400180020e540c0816300050606000818107c630b2161c2cb050226fa0c0c1d9080e000422a818102c629cc7fb82c307e619a42fd805f00862ffc1cf808502ce0fac619439f8d2a1dbc3788bef0cbe0f94613800b00be163c1cf8b3707ee2aa20c0c3f3000219a422a85fb00160e5417c845503023bd47e2805f0086002c20383f3000219a42fd839508a2059404286950ede1af435681250741114632f8c47187a30442f083e508a10e8661086e7074106061ca800b08aa0fcc00086690bf606021cac00100160e540008ef517fe07845f74455880e00040ec845387da30920c0c2f90301114661f858f166d0e86005805f0cc204dc51c8007047a079a1cac6611ee228f217cc5e1167d0b266198457177d0b0e7d2868f14e506060e48c0c81f73cd40f280088007072c5ff4001800600040b28ef7030204a2000cef701f6000c0008ef5001604c451a8c4107be30f2093c12718d60f7c62b413198320f7c60a412787c60fb462840fb9dee000c0008ef500be010c09881331f8a021407d8c4107c2310a07dc6950ede1bc4001813300023bd4005805f05f2049c1f083e7171a03ec62c413387de0f8c63241318006000477a800b00be010c0988fc5010a1a543b786f1026630446208c4707ba03ec61f413380be010c042800b0cc23f7434c87470e4a000c0008ef50016195c32f8661072a30645b184e907ba28f459d845508a2305c16482c30b16161c72f41318cc20f8c6208fdd1831049e005805f18e6307429e80fb18b9000e77b800281f7)) (q (ReplayFast.packedGroup 6 0x3a60008be1011b3bdc001404d811a000c0008f648043000c000861b0c1e198418282931dba072c5e840038002010c32f86610042000c5eb8c231ea23b740a080fb002a005c049809b009a30fc1f283ab187a0fa41ee83e7075a101c0fe8fc5188e310c030816b03da0212026c00100063d445eb86610282026c5d581010126005401080fb1e2a018c0268c011dea30441cf858f188e03a40b583ef188503a60218132809b00845fd80038042000402680031dea0e7c1f480e907ce05b2074c65f07ca0e4c00080430c1e19a4330861901d21d4433b8bdb1e82023476e814100c2005c1d583dd07ce0eb40428c510bf619d423c86930bc20be43b68b290dfe138420240e98cbe0f94021860f0cc218640c380e91dce050407d80170126026c1d583dd07ce0eb423c81b303ba07b4042806100ba11520f6c0430d261a5c3b6875f0dfe1a9c0f68bc70a8231920f6c36f0bc2100a0eec04318422f345da8c6b00c2007c0808f528367050c0008f1518662efc1648ba9181e30b47c2801f020201841b781e51ed6240c03b8b9281d3000402180e8830f00040218edd01d32f54786808d010a1a4c34b869b0eda1d7c39386ff0dc61d240008be917aa023433483dd07ce2f7c2fd8be506aa0be2001c021009a0f941c98003030e19da001c021009a0fa41f2861b0c1e18640748edd052e000c1ee83e7178e301c6328479050203ae22b89f8809b000478a804d03663bd40938edd03da01340d98ef5024e19840a0809b0126005401080fb1dba3e2402180eb178a2ebc29f8c1682670214021853c81d701340d98ef5024e19840a0809b0126005c00a802101f63b740008f1507323e24099804300c602140008f151dea03b4021804b0d2e1d7c35380eb0b1e116479e40eb8d2e1d7c3538043176a315c08080eb03ba113463a855506c106ce0998021000203a476e81b302d205b41f58bc28267013401080011e2a0c6c77a81271dba03ec0f681270cc2050404d8edd1f12010c1d08133182e2f145d78061003e040404286930eda1a24028836f058104ce7c4804300c60214349876d0d12000478a8edd0cc2050404d8ee702860f8416081330a86163c16643a1824e19840a0809b01263b740008f1500860e8403180850d2e1d7c35380ed0802163c7ed8fbf176910060218ba708a23072076c0ed17990e860218c17178a2ebc62e80610202115c35c4399984e303c2c78c3886370134010800101d206cc0b68003058106ce010804d1f4a03a433081410136024c00a8edd01f6197c33081fd036503ee0a8900081d300047d1404d80420004021865f0cc20f8c1f783ed073205b40268edd02820054049809b03fa0e7c07d8c25189e2f0c5d680630202021434b875f0d4e07240748459180503ee01086610cbe01340a0801503fa0e7c04d8edd00020fbc0b683e301f60e8429d855106350e7e7c58fa7181d0c6e18d8c6903ba30b2099c39900862e9c5de8c19003e3f0a07dc02107c63fec7f5831900420bdc00083ef02da0f8c1cc80430cc2197c0268141002a07f476e80930136100403080850d2e1d7c371861b0c1e0a5c78a836f0636139c1a8853b1f2603ec164404d80020fbc0b683e307320fb40218bd517ba2f7c5ed822700c60e7c02683ad075e0ec429d8bd9171600e403e81ff06163cd2010c0011e2a010c330813300422f5c7a88c4702823bf404d8bab02021314030822f0b1e30fc1f28c3d07ba0f9c1cc8c4118860dbc0b588b8898b0084203445582a22e420ebc6db0dbd04c62808474824f00047da40218042049c0998ef5026201be76e86610282005430d860f00dd04c60008f1517be2fa41ee8e6e824f000401082c102da04cc78a865f0cc23e940eb812708aa3b740a080150126026c0fe81310b1e13141f283dd18a113160d9839907be313a22acbdf07be2f6a160c0011e2a197c33083e1171a0f9c5ef8c590282163c00a81fd1831075e30781330c2e0d342b28021000218640eb83dd18d62f7c6038c650a8a3b745e3847908ae2c8a0ebc00102da04cc7d28f150c36183c32f866103ae3b740a08297002a024c04d81fd0366021c16082cd0b1e05445cd42c18c1e185c1a68565058e0b020ebc0011e2a2fa45e88fa11cdd008609980010086198404781d708aa05b42628ef51f12008476e8141002a024c04d83a109d20e4c1f28f4117862eb429fc0610202021429ec1b70d2e09e45dc44e98a763bd47c4800102da023c1f98f1500860fc42aa84e900c20214349869b0eda1c9c34487490a7a163c62f85df0b9d14f60478043179a2ed463a801f02020e1c02844e98cd20fcc2fb8c21183e177c1c38ac4898b00040eb845502da04cc7d284c488ab000478a818507d60f9c22a858f189d131604780430cbe19840108edd02820054049809b03fa06cc1c983e51e82300c5e18bad00c20a0408086708367000478a80430802018404286970ebe1a9c262858f180a2f140d98bae898b010c5e68bb503663032200c04300963f8c5fe8bbd00c60a040428b171e79008604780011e2a010c32f866117b62fa41f28e6f17ba3dbc36981f900c62f3c5c581ff010a00841d88f1f00d90c6e1b7808f008601347f18bc5175e018400f81011171075e30d860f0266075c76e80030cc2050400a806f852206da001c6610cbe050400a81fd0136024c76e80011e2a) (ReplayFast.packedGroup 6 0x4040368c27051e3fbc18589ce80db0404003861b0c1e01b40748c0b051e04a6185812784f6273a08cc00116ea1b0c51a4101800e0c4207dc1810256215c03b89ea81db197c33083991ee2284a075c6690cbe198435781f88107197c33083991ee2292a001c669000e197c001866103f207f40c5822101d63ba404140eb80220004740408380023cdc5b94003800e186c30786610006309c60b82cb051e0c447f7801f861626da001c007003e0f84041810101da04641ca802d02020b2c1f082f702ca131c001876f0d9e0c2c1f081651f223b7c075400380be1ab435e80fb000504661f0800700021b0c1ca40ed8596001c17b816500be19a4330821d01da080c04488bb0f02131c605808503063dea080c3e100d9020e1f0808280db03a4619401f800e007c1f780e91815007e003801f07de011c17b816500da020c165818301d2319402f8c330122021434a876f0d5a1af40f380fb83fe3c5c77f814317660254097408381d23072036c66b0cd2198410e83d700da0b2c0768083185a319410184c7117503b65cf80e9898e0e52041c661076222dc5138203098e30ca036cb91183a306426380e8803f0bdc0b2805f00022dcc5c08b7516ee011c04882cb0306021434a876f0d5a1af40f381ff040608045b48b71006e3bfc5b58079012a050c09740098b1e284a003c0010cbe198400381fd00223c6433080070cbe07f400880010012015c5bc400980be1984003865f03fa07e40ff86d31ede059400483df01da00045bf800116e6011c00f40098cc2001c32f81fd1ede1b4c0fc81ff0012017c0b280ed1df600045bf801f07c2183c30b856500022dcc5c48b7d0d862f2a004c661000e197c0fe86d3000219ac30d860f0cd218641f183d707de0fb40048be517b62f5c5ee8b6f17a22f7c5c5806d07620a5c5db84790502115c4f14009800e0fb41f786690cd61b4c1f183d70cc2197c0fe81e10002183c30c800916f230fc6208701188630f403683b1098e2f0423c8457159d002602f800907c6197c003866103f207fc3698f6f1df6020c330865f03fa03b6008805681d30ec456e40838002007c5bf406d802a186c3078619051e03d407e811908dd007e0008b7317022dc45b48231004a0ec4045800b9eee01b2003c6170c1e197c33080070012024c0b28129187e30046088c4707d6163c2b28c3d001615140968a40801300245eb83ef02d900261f78128800f186c3078007052e0024049801f010603a461f8c01188e2f042c7827f00022de432f8661138627f409588550d3a015a074c61b0c1e0a5c33082cb01d230140f58bc481d3186c3078297069a03a413d80fa81d7131c7e68281181503a6165865f0cc226fc4e184c70b1e06146394083803e002430d860f000e0a5c30b865f0aca020c61f8c01187a311c5e085450b1e281a041c60f0012185c2b2801f0126186c00382970cc20b2c0418c05178a318479382811381020e00f80090126186c3078007052e020c1f082cb01d2198407680eb137d03b630786170aca03b407dc27d177503b632f866105022f0c5e680ed078103ae33586690cbe19844e1839711fa26e2074c0010cbe19845b98b6d09922e22041c74f0105007e00480930c36183c003829718222ff45de8281003e0d341f58fc71405007e30b860f182a15941638a088013186c3078007052e00245eb83ed17a22edc140860f0c320fbc5ed847901d62f92004c007003e0fb430d860f052e18641f784790106002461f8c01187a310c5e08457098e09fc4f940098c32183c1f7847907c6198416580091f9a03a46028c4f18ba0a0422b89bc81d3186430784790cd619a432f86611f9a131c6058c530502270c4de8397089e26e463683d7005a3a0a041c61b0c1e0a5c000866116e62db45bc86c30585007e30d860f052e304460b8bfd177a0a041f68bbd0c1e18641f78c1508f2307422b84c713e5001e041800701261d3c00f40939f661d1200fc0010c2e183c32f866116e62de45bf8b890596163c51b86c307d615941e08b7c800f000430d860f000e03a45b7400787de020c00380010c36183c33080fb003e310c6058b85059604540108307051e03d413d809301321ef43588bb304e602bc48f40fb8002186c3078b7f01d30454147808d81ea003c76f40219e063a3a00fc0831e1a131c00f876f0e460234074844d00421392074c1150589007e26383ed07c61bc4046811501d2310461e831907360ec400f8b9481d3131c51a408d898e00043308fdd16f1020e0008b75009b045402d402189de3c8a00fc02d00a9001e003822d04563002003c4df1821000e0f38007030604dc60284c7181500060018ef70002008400f80028003000c0108ef5009a02340a8880d000215647ab8f2a80030084001808d02c6198418283ef051200045df816b1865013600180210cc20c141448ef500023c441f781268003000c0008021011a007e1f481628003000c000804d1dee03ea000c0030042198418282891dea03a40998ee71e8a050c046816302a220341f18187000208e42ac40018106000478a8ba9181e2e4c2298c2d003e04040f1836f1ed5061e5df8223177904ce001800117a6088c7b240e98042198402180e90282024c0468133010a01840318fe28267000c330830504f2010c34b875f0d4e30bc0018661060a0a240258f13177d)))) (q (q (q (ReplayFast.packedGroup 6 0x3a1a29ec237146513a60248f3e89cf01747b544e58ace3a6226fc05d2005133e00086c2899b0e1474b405180860142265c6590b2d132632c8598898b19642ca44598cb2164a22bc65b099507a603081e886a701241a9406980ba01a21cec06307390d46024835086af01241ab439b80c60e6a035c05d00d511561fd8e4c84db18a4136442f8c4e10ba216c627085910ae313842a859f197416744538cb6133a168c65d05a110a6313842888a31d9c39b444f8ece1c4a203c7670dd50b1e3ba82c6880b1dd435944038ebe1a82200c76d1f550f0636c86c687431b6435b439f8e661cc21ccc7330e410e56399871686ab1ccc385431b8e661bf2184c7330ddd0bde3a9874085eb1d4c39c42d98ea61bea140c77f05010b5e3bf873a85ab1dfc39a400d8ede0032166c77d0ccd0b263bd8666858f1dcc33342c58ef2199a161c75d0c190b063ad860c85031d5c306400d8ce6003211cc2cb02ca08b417a4227812e0114779420b8cb613320f6c63b1da907ae32f85a083cf198416b41e38cbe16920eec65f0b4506fe32f85a68367197c2cf41878cc20b620c2c66105a906061c9800882db05940b6416b80023cc20b4c001171105460008b84826f00045c1413380022e02097c00116fd04b60008b7c825300045bd412780022dda08cc00116e904060008b7281f700045b840ed80022db2074c00116d5024e0008b68811b00045b7408580022de2041c001170d01be0008b5c80db170c3374055821e3b92026c51d003500c62dc866e805f171c10d402d822a0232010c1c703963372004cef70007000430d860f0cd2198400181251dba002418882911e9a00845bf8c3f184e2f147c3830b136e00b477a8c1703ca22c4774821c805b00240108c27038e3012010c003024a186c3078edd05223d34004866100c6054477381410286053c00a80211ea2308c5ca8bab008a0224011802d1dea30442c78203188e01a41f68691037e30f43af83ef0a761b8c5d28c42805b0084600802100120152010c003001200843308141001e015a014c00d0cf61aea010c0631dce053c0a181511dba00045bb8b6d1e722da45b58227008a05a401180211eee01a2010c00103fe080c7718b748013002403780028013000c3308141002a002400fc65f0cc207f2004c661000605040078ee7024a3b7430d860f052e3d34000800916f230fc6008c1100a6163c0b78c47049617bc0e68c44801319840a0800f1dce053c0a881251e9a3b7402b80010cd619a45b98b7f16da2dac5ba80090502163c0b7810317121f141f1839707ae1f0a004c181000219ac3348b7316fe2db45ba8281072e163c4f58b8907c60f5a003c045008e2eea001c003000e00245ea800116de186c307831100420a440db8189039e2f3a004c00700063bd4049800116de04045f3803103aa2f3a003c007000600040268b78800f001c165802900063bd430d860f0cc200b40178021052201b407680830012007c5e240838cc22f34185827d136d01b630d860f0cc20a440c081bd0aa20fbc7e6806d184e007e7c3801e80db131c7a48c32805f00a4188402d800e0b2c01480031dea00043308b77005a0c44017830b142100be0008082805b00045bb8b7f0cd22e2408c83e10bf603a2003c00100063bd45ba8029181e186c30783110616001c0168edf00a62ef4148812102363e0c3288273139a0acc490400780063bd40148c0f06160c4460b866b0cd22e44044802f1842001c60e83e10bf630641eb85e10762297a017c02900063bd4188800116ea0e7c0b28f0d0c36183c1f68c150092021434b875f0d4e00bc008869d036e3a3c148402f80023bd45ba8edf00a62ef407f8fca8053000c0368165005200bc026c61b0c1e015c00881b7009a0a42017c00116fe3ec45c4402980063bd4000861b0c1e19845ba803117da00bc0168edf00a62ef407f811b008a025c7c18f4b04e20a445d386a3005209ac3b6891f12561a7c09580b6805f000c77a8b9100022dd460b866b0c3619a40188bed04e2015c017869d00662e9c60983d9028a09ac1d9884480db000c77a80010c36183c330810100da317c5bf8c17024e0b2c0168edf00a62f140908c5b0ca23e1c1488649138901b6001806d01f63ba4093c1011dea19a4018821f0492015c0088ba3037100c630d860f00621a1c76f829081f70b2c07d82cb020200045c3860f0cc2193c1f786c31476075415982bd16e224e43e68f69018a3d7a080c65f0aa23de207dc00107c62e0433586690cc22da41eb83b1144e020e1f786c280db000c77a800116ea1a040008ef516ea0fb460a861b0c1e186476f8053177a04847c18c1b0ca211d4148844f037a27dc2a88f0080cb03bc0554007898e29d2001c00718aa000c600800700ab071c611400380be001c000816505ee01b41f0800316fe30146138c59008e024404286970ebe1a9c188805501fe04545e28fef1e9501560bb869d00a9000e00180070cd201b41f085fb0c36183c18886ed01060194147830b150a17840938c0680cb0784188866907c219ac30d860f0cae2ffc5b2828f072a09ec4e78e750612161c1cb86670ef21d4c36089eb07ae01941058661138e03ec4584083800e000c18886ed0c36183c041828f001204a45fe40098cbe1984165800881d3000432f866116ea2e04165858f148d01b6003861b0c1e) (ReplayFast.packedGroup 6 0x25aa5d3c659135d2dee49182a312d5284e3308a1296f30fcc5d3414b85c6052a5b5c37516d514f65bc8b7a80d7022c03544e98b9214f2273c22f09d1007600e84e69783048402d4b6389b62d8a45dc5a911751a762de869c8f0f0004749406380be018c5ee83e517b601845e98ef517a20fa45f486170c1e1e1a35cc5b70d712e762a78b9c977f37b46f5836919a52ef630484528f0f15142b28786977709741474bb98c5e192a5dbc18903752ed628885b70a652ece31082929763095c0f34baf8076037a586c8f50b622c325d6c2ed05de227a5d5c4d108892ea6319862f16a5042e0858c84974f0dbc5c545d18ba22aea5b6c6410a1e156a55cc5770ada2ae2272cb6d09c92dde16d820f1d3913365b68d0f099a34525b6cb7716d92e9602788268017022c0054ba18a36006a5cfc7cb0f760a7c4134b7385b60c122dcc19103ed14762dc851d074e06ca0bbc17702fa091c12584d516e52e7630886170c3a06560ca81b8973732440828d429733120c244848f16092e5626b8448972710542144b918e0a1cac27d46eb8ec6105437547478e8e13ea5c7c1af0a6d00360068f72971b108c3114b8b97160dec1c08e2a9717384c1c38e16801b01840c1800c9713190c14b4b8789b21b0a5c2c531170718742244b6b86da2daa5c0c63f08f12dfe287853086130c241c54b7d866a1a16342842886e30dc41be8cf096f72dec70a83891c2d2dee1bf83811c5d2de61b4837506e6388a5bbc37306de0dd471f4b759a0a0d9467c4b738b8219ba5b8cff102312dbe0c0812e8767341c1d98c8096db2db41c283871c5d2db671383891c552dae1b38cf496d3143c2994b678c3a184423a430986121daa2b1c5850a1e14da2afc5630c22157a5b2c41909ae1b7a5b1c5c700ee0f6a5b0c5ad1eb92d7e2de853096bb32341b18c8a966718ec3274b17838207146704acf8396375a539c63d0c9d297e1078246948f17140d48a418de209c251dc50f0ac128de2098ecd09e61c3c3944a3581661c922cec59b0b3a156a519c1fd04ba079a379c0130032394c22346dd8dba1bca513c11702f9286e0ca81b6942701e4732807c9423107c503c32b0c4527f604e801104b2035a4fbc10f01ed278e1a4803b0a6d271617b871e938318b432549bf8b660eda4dec4191373190c31149b78cbe176c00243bb85de0eea37dc5330a6200fc37d43bb8b66019c16282d9077523f6321846e88ab096c061827486370c6c22a48bb8b96143422c48b98b8e01dc10e487780720202422c4b50ca11f362c78dc088bb1c3c22e47c589ae01b231ac6350a1a397a160c63503620b023dec24906211e063c08d21075e34723c0c3b1076635c23bfc74709e912ae25586ec8efb0e5c72743d789b60f5a3bdc61f04e11de626884a50d851dd61cb84568e1b1254354c4150855137e1e0870c898b1aa426242cf8cba0b841674051803a014479984de8ee71a1421546af8d5e1dda3b7c6ef08511db60c881b88ecf1a0c0c481b70c82091c12481af0b7a15f42878531061e0954337862304e60a4421b815b1cf90b3e2d681e5059d1d7e0cb81990c451d760fb82490b6a06ca3adc20f0eaf062c0fa4753802e1d0472980d88ea31d4467181cb1b7d1d460ed81c703b2332a1cdc4c707351d3e1c2837b1ae51d2601d80dc8e8f0e7c1644745807e006a3a0c5190e77190431147398a6e170c2e280808e6f056c337473585fa09740c24733928a0bac463473189aa1c2a393c27d1ac91c96209847d08551c8e30a82728e431344337469f89a2110a070c63d0d3d036e070800f01b51c5e04d813a8e271874298470b8b8a19ba380c5bd0bfd1bfe16284ad0bd51bf601c83c50df70c7c1a5469d8b061a7237ac5830ca91bc630f85368ddf0d5416446ed8c761942375c70508511b9e0d482748dcb197c33746e384ae09d2370c1a904ed1b7e1a1844889971dc416b84ca8db703c436cc64308f11b4e12a86bc8da3190c14846cf8a66185c33746cb858a0bdc26446c78c3a14cc298803f06420d2a361c41908891b061a185368d7b190c07882908d77198433746b98a2206ca35bc72b09e51ace28a801a8d271c6c34946af8e0e10aa356c0d1089119fe28a867e8d530b5c3b846a7892610a419783db07e613ea351c4d300611a862de866e8d3f160c327469d8a2214ca34dcf5d0c951a6616c871e8d2f095c0c24695848a17ea168c25305a11a4e39584f48d23192c21485670d1f0cbc298468d882a114a2a4c00f035d0b062a482f505811a2e28b81b28d131a24701837f1bf51a261b483731bfd1a062e383d88cff144c00d45938b6e164a28fc51f009919ee26c866e864f0c9c19286228cef134c1e8467586460d2a339c4190885199e308864e8caf0954138460d89b601b22f8c15d0cdd177e2dc81e28b9f144429845a78bde09220afc15f0cdd1696181825d05b5168e06c80e1013a09c22d0c5bf0cdd165e04c80fc880700fc1a542cf8b2e0b3a05bc28b050a188a034c069016e100c348406b876a01aa2cfc4d7088916662f8866e8b2f1b2c3b84595863a0d2a200c4011ff9164e28881e28b1b005400780a31e0d0d4e18a83528b130f2c03e432386460c843114219843219ba2c3c2c9073e13ca2a1c52b0cdd0c6e18d82c88a83105419a8428852b03dc321828e851b0a3430a829480170174005453f807a)) (q (ReplayFast.packedGroup 6 0x47423b817102de0e4430282b300ee136c33c814102c202b41f483e503c20e4c31386b7082a0a042d489c70cb2189c3bb86cb0d8a1c1c28587428503189c5428b5b16962ca41728b7f05021c9235bcb41167e2dfc2d486b6927f037400881fc8d6f2cd451e850d05be1b2a302c2b307d23bb41f2860516fe2d62348c71b0d6d181626d866f1d5a2f7402b8169020204b42a28b4e89970aac541439183c20e4c49f84cb130a0e444ce841502e6189c4d98bf30b522f4416387770d96143c3b187070c0a1a4424b896c872305cc1c88954930b0fa4265893f0c4e0f941c989af02e626d44d98bf316fe2f42265c93f0c4e0fa4776807709b60f940f08393130a115c2b389af148a256c337860f0c2e15944ce84151366132c5e882dd127529160b78a33857a1eea265c6270926132c32589c10c0a24f44d282dd0b521b2a4c2c3e907ca0e4c4d789b516fe1a9e4d989a3135225b42d485cb11761a9c423460b8d9a2614159860a938f0b9416f8a148c1726141558bfb0c162a1a4c2cbfb130a271615c895a930b182c4da497f8e9224de0a08160910f0ad415787da90970abc53a42ad950e0ab4413484787fa15e42f247b5883e006a366c2d1028d1a9e16b874a8997136c3b1876b0e0a0e7c353439182e20aec3da42d189b61aea0a3c14705a20e4416f82ed10bd0e4642782e312890b460a383e91dda0f940f08393072218a460f88470cb2212c22b856705a2221c2d482c709961b2c43887630b96181443f8b7f111221a424b864a85a3196431482d10b52180426586cb0256172c2858a450aca2dfc3208a4f053e271a168ca4d02560b4436683990d1a2c4a425c3e907ca07841c984570ace212c49b86590c5216a416386cb16822c043b186050c96125c557493785662cf2425cb7f167e16a45f64847828e0e4459d888303c20e4c525812b05a21b341cc868d1621180e31d846e8723051c0f08393127e307c1c8893712fe211c4c28987025616a4300c84b0c02180c26489c508a5212e3b886cb0e322ef21c8c147183e24fc1c98bd5135e2674519884b0a1e0e4429b4c018c1e19ba425c4150c4e0cbc600884b109a210c2d484970edd300620a8627184e30042d487770ee21c1c38c84290d1a125c0958932980310544a089690256125c6004c278c4e250c4d8812b0b5239843464c1f9dda0f941d681ff03fa004400a81990316037c29b840907d20f0c1e280570bf60914337830101d204cc77d8fa5010a024c0b680230015302e1e1866e97ab24fc77683e5072626bc3058a330c7215fc51d4a338c4e2f444d9460b8b06115e0fe8199031614ca0a3c1e10726302c22b860b028e262c1768870828f28cc60f82b30cc2307c4d78e590cca267442789a3082a124c0a384c90c0a25b42ba8bd4983f26d41768888946726cc17688868c17302c22b81ef03c20e4c60f86290c162c4c58a8b110cb216a43b886cb16021c643048453024a0abc14f8a6b146627c2305cc1f1816115c159860a984b0abc52d4c238926125c55a4c218926125c558473f855e2a022b4c5691381182e31481e107262d6c5ac86590b521ddc36588890d8a1c1c28586090c1602d439f4c1f93160e4c0f08c0b08ae2f5c4da8ba70cc226bc72c89b30b522f4416387770d96268c28787630e0e181430484930d2130761488c1b814204ea3a1c60b0e7f09b4216819d1dd5051e20a873f0e861c1c1cc8146982f0e7c27d4c15909a0ba44ac4c11981e10aa519c2fd14652f5632587630e0a1c6c0a34b918e0e09a421541478d1a051c2154b7f8afe143c60a46678afe2dfa278c3fd0e8d115e330866f0786134c60581e1072630645c884570c5230445ea866709e12f563148b43169621f428685a917a9199e2b386670b522fb420a8c1710fe21a42e588bb07fa1cf43a685e4982f16a4314865905da02d426582c90ba20d5460b4bed8c5221ec59a82ed0e07143436546678c522b1459f88870922105417680b508561c0c38c8e4f17da3b1c158882489e3199c29844578cb226cc4ce884f1346262c4d485a9082a189c2e588bb0ada2f4439f87430e7a1c1c1cc874d08a6115c2f2814709e210aa5c8c9af1676220c5a38b11016a10545608be509222e442154c198afe3aca60bc4910855305631c855a94231bb42578a1093970aac14d89ca98272c8455a8a05102e039c75a4c11962621c41768bf0981f02d40598794981b07246ed4bc7892a2f1a508c329002e198431d84791422097407a4c0b97f6302635d84d302f5301e243849d152530161558a8089cb108431144cd89ca1332601c41518031a34758842888032d045a98ac708022caa5ffc099052510061a784e11c590246048840097fb083c29b47298e321ca25fdc24517f310245fbc3e90bf52fd6128863497e7256c16e894497e316a42658bef8b962c2a2a3c34f0a8d0a0632c870306aa0b242d48a4d16a2094c286863305012fb65948b230b52172c2654beb831614da5f4c64b17cf18bc4c94be596ae0ff45604be188fe2afa5efc49108fa2a825eec34717b706ac29b4bd992aa0ae44d64bd78c4a189c4c44bd585da1b2e32c86ca97a711ec3294bd18b520b1417b88bb13512f3e2488493157d2f362428af6979709141884bc98922124c23e8aa4978f124423e87e0927f197432c893e978b0a8c49844cb8cb2132a5e1c4910926) (ReplayFast.packedGroup 6 0x28120c7c18f035d1b5e39a86d717fa0eaa61ec61d18b51b5e1a185c316c21cd2178c90f14f22d2c14c86d705e2281236bc2af16990c3625a8c6885e318f412e82eb187a08fc1f2839305e20fa45bf830d0dae1cf4608c8bb1685284632d8b3a80db01b418f83ab00da170c1e186ba8bd3196c5c843db87ea2af20a3c23f0bd101b6087806d07b61cfc5a38c5f14222c445ac8b3b0c520e4c32d84150eee31c438381471d8e11ec6084a1187ca317c1c98c851caa310a036c10f0c520e4c1f28b4700da0b441d589131676245c5ac82eb142231c2619cb550b62245239fcc8d16ad01b60878b4716ae1cfc61984db00da3372619c3ab003207dc39a8c3299bb0e4c66e83e5190a32362d88916990b18a414f82b51676282c41086db18e101b6330832900da0eaa621c61d0c420ca474e83ab0b8614da574c6411885244e6468ae90b66244a1edc10f05660f6c1a185a5863e0eaa1edc3e507262d1c1ed83ab06522cec31485a5191a321466ec2eb122d32362d785b111d1321632d8c848b4b18a4574891316aa0bac2d985a518e10f6e5a383db1675322e20c85a487b70f6c5ab89170b620bac32d83e50c520e4c642c7710e32393c5ac85a5164d31d622d8a13889e1c721edc4d70b86187429b83dd07b600dc50942d18b860b42639c631141531c632d82c90732393c5934c5b89ae0d0c22485c30c3e145462c809b07ba316c09d4c6b8c5a1a6a634c0c70895317e17682eb10713176243849d154131563308c549193281427089f88c070bac46445a5894e180a087c10f18ba16942e086c589b21aea2d2c6c507d20f7462e86950756005c2d285c1063e0cac62f4c6585d620f261ecc3d0309318e17282eb11993186320851b0c45317e29b820f0bf531763628b8f0755316e26b839100360c7c1ed815582aa112262cc1f705b52f165e2895a98af0fd42794c5584ba26f234dc6250d351b1608785bf0d8930be2de850f0afa14c2616c62d15cd30262de86ba980b18fc3114b8f8b7a2e3a087c10f07ba0fa45f5c5bd185d2f66330825d0c7a188a087c10f13160acc58a4b6196c207da5bec5bd18111a562e0869496ef105459ec4131631043e2de810e8d9b27ac5fa8ae6821f1b3408743bf816610aa087c10f077e2cf45c783ab05a2220a5b0c51517d52cf608783dd07d21a546028bd890ff2cec5ac8aed169e2b0420a8c2116fa2702087c10f0d9b0f741f48c2e821f043c43f8b8f0d9a0eaa43fc3dd0d7613542698b768d0b256c15d87ba821f0efc1f2810f171e0eac20483e9185a1aec2fb84db0ace1964313883f109e222443f82eb16c1043e08782451489043e32c8685021e2cf45798ac7150e2d045a685ab066a12441728b91882a1dba59ec10f0cb22cf453c8ae316622ad417285ab082a125c62a4b3d821e2cf4425410f85a2043a59ec415092619641c98b3d0b5631541728a5b066a0fd437ccb910df20eda62ac76f066a3092342c3bf07ca213c4ce89b51346105424982d112f60fa461689a912da0cd43428ed091570a7c4554c53853e22a25e8c29f11610efe1df8bd1171e0eac20483e9185e26bc1598b5897fb00640fb4bd18286043c5e847039162240c07387aa877f1c0c17680b502862ff408786cd05661aec1df83e9185e305632c8627168224745a68ac7082a16b424886ae97fb0eac5c7814317a30f745bbc3e90d2a0eac00b85a5063e0cac5fe8a44924302c43dd470392421c0c35d83bf07d230bc4da470387560f741f48b770286189c1f483dd0e0630bc60a470387562e3c4bd83ab002e00641f483dd072616940f08703185e2f444d34c4189a63102490c143124230240878c5305de2282629c9211812050c0878c530cb2189c1f287770eca1aec1df83e90bee30b42b389a912da125c4e04c538b5a2282604c3ab07ba0fa45bbc695171d169609d85a49243050c490810f181124860a183ab002e04ec1d5831f0656191c29b8b77178a24825bbc25d16ee29122d2c5a5030d2fde3838bf7085d314612e873505fa18f42dc828e989f18f41474c4d8a7214cc1a386b2989712744af4c498c820a4a623c4af0c76194a622c58316651dbe313876e98871cd417e8c3c988310342844c3f881a17da61ec5b9177530ee01b808090ff21fc43e8493138130e630a864e98670a7c5054a078652281a617c5830bed30b62be8a4d0abe2db43434c27853e229a60fc2af119d2e3e00c8013171d30261238a4497f716b42d5889097ef11ec32a43a184ba0bf40f3414d874205325c7c32b063e2e3a5f9c34b0a6d2fc601b807a924324844ac4bed856629da490c2a712411b6636c88fd01e2130a5eac6110a612f46287857d0a6614c40d58bbd863e006a59ec2af14c52936287857d0a6529161ee8bf6938f0bf4188498585e20c42381c5ab0e0524fe240849715411d0e377842e8e4b18fc2ad42198cc209743a0410f821e086460445a5827616921e3ca751c9e29c210cc661048a086c10e83c704311b3626986ba8d9718bc59346c589ae1aea35bce530886111418f86ad8182006a305c7bb055224c2302c3dd07b5142e27a8ea70c950e4626b83450d590a0604d80d6828f18ec76383e51d9611bc23b842101e9043e1f281e10726051c36683e90c16043c588898b056618a45898a3105be2fc45bf8b14821f0f9403b84db0cf205040b0893f021e))) (q (q (ReplayFast.packedGroup 6 0x1cfc20c8ebd0892034c4da860b18aa136420c844901a2165a3bec95b05ce228239fc4d90e7e031c4b7873f018e136459c806d0e7e031c06982d1136a25543db85670ef925be3108b388f6f18743db8535024a3a724aac96f0f66123c4c6477d936a268c5f487630e3626bc4ce897b0efa264a3dbc73f082201b40c780d3018e0b444d189b512de25545f48577057a1eda4aac955134525be25084870f611cfe26c844b098205bc39f49558ec61c6c4d7899d0416395c4b7473f89b2063c16884490c421cfc092844b08f601b475c89b5174e1044489862512aa1d8c5f48bd18aee15ec4b44b9f935615d44b34b8192ca15d44cf4b398982110a574c5b312e9255638d82c715d20b9c4aa89491cae253a574c89b1122395c44a49bf8942121c24e87e0922b212c00d813918b1221e443848f09462a7a443c7e30916200a425c26304ca006a3dfc51503351eae158829b0f7d1dfe1fd86908e7f031c26c816118b2004403e46ad8cb6196459c4691872e15a2301c2ab13990f1e30283d885cb0b94301426989da13641c88349068213b420c84d91d22129c22280c10036055633082630a2a188a036c06d04d20c6c1e0834302a90f061e085ab0b5a23ba1e0c9170b662bb218dc73f0b5a16a448d42698d5a18a4134869106860c6c59d890915ba2d0455783c70cb20bac1fa8b1b090a1d1a18dc62907821dfc18d82eb123a237c1e3848512050c6e32d8343065e136433082c505b21eac350831b09c2105c2428e6315211dfe5ac8ac1078e121459343c1868618a41e082eb122e247447788df072e0f1c1fa884a8783196c1a1832f09b2198416282c905b20e7c1e0877f0f561a8418dc31b06860f1c56947ab95e62474563839707ea26fa1e0c34309b219845ac8aed0d420f1c1ed83c08d2309a426c866105a21a4456e8b4107221a8458d8b3f07f60c34408848916761964314890905d61d1a186c4d906191a4631484d90d2211ec221844b0832031c443891505d6240c24487aa922b11ec221841908222454405849f154d245627084891cc61fda443cb2709122082348c4d9031e1a441758917123a246c477839107f60e5c425c56912051a460c7865b0c52136416282c905ee0e7c34888870efe212c1cb891507222ca445d8c19164524565ad8b2b11763af45a9882715d20a7450748878cb618a416282f709b21dfc4258397110e0e445388903165208fc1fd88bb0dfe2c8c2b38eb2910f29745ad484b95e60e44569477f8cb613843bf469196b22d5c576839107f60f0659384e109e509a6036891507820d0c425818f081e1a44175891b121223bc1fd83971c6610fc1348d548d230d0c32c86290d22242456e8b3f155e2aac2ba8825847a1bfa348c6290cb20b1416c8343065e1a445e88c1106370e5c18d83b707ea2b12348c343065e136433086910cde20942928a6315a6315415189ea9097121c250849d0fd63af455348258cb218a416282d9072e0edc1fa8c248d23105c5cf43c1922a2e040c782d107820bac48d890911de0fec1cb856912063af415a87aa8ad313843488e4e87832e0432c86290eee1d941e08b3f0ad22cd44258ae917f90f065c08659110e2f446088397078218a43238a5d104930465698ebd18130ad43fb4bd18cb218a43b8871909c2082c20b8e63024a0a7c1d089ea910f13644438449082210645cf82af14e12e7e31484e1055e398c5314b8189b211ec24384a10886112c20c80c710152dfe17282eb119d221e0638886922b2cec5088629122e0bac164839f0eee1d941688aed031e2d5c1fd8915158215a42798575169e1384325850f164e31546394913922616ac2d685a911d52aae1fd83f515552b5e24f874687b70fec1ed4a5d87f61d1a48ac4a1093a317475e87e4920b30cc2d685a91231232e46585ab0b5a23b2465c9150b662baa381c57f1d11194e2bf86528daf0fd471a46b7920a16cc56b46b3919616cc52e41558b7a13643308eab07b2166429885390c3a187c0aa8e9c8d5b2d1c48785ad05d61964598862909b219841598b4d0d422d2c1688ae3058a0e5c17b88bb18322d0a300c2fd1775165e26c861d0a2a144c3568448878f0d241a084d90cc2106425386c301821acc31d801b04c6188a1e0c3a10e6a04940f0860087231064253844285e315841f6855c831f1364604406d87ce099c08784d907ca0bc4036818f19160b441d583dd0032004c194832b063e1adc2248bd9096a165c48d890912061c0c47784e107f635ea0c7c06d123a063c36b8bd0831f307c48e406d85e20f9403686590c52043c1c982eb0b5a2dfc087806d05e20f1c2d682eb0cb218a41c982c5059a1dc417b83c10e32063c7278c10831f0f9426c810f0726209445d818f0756005c194831f0892031c07a8391053a2e7a1c8c9f9170228220c7c6610b860d0c61e8537033a063c128826d053e02b45b28b2a831f27e450484190c7e0e440c74825941a2d6c59482a91d7a2092608cb4117fb0a7c50143c78b5a0bac1f286590c520e4c1e38b7f99160fa45bf82c50ee20bdc38c8bfd11762cd47278b2297fb2cfc7278b28878f1b5c2d682eb09b219643148661072619bc2e183ab06520cac10c8c55058a1dc417b8719078e0abc5ad88bb16a50bc6487810f00da0bc436b86590c520e4c17585ad058a0bdc5fe8c1918222d2a5fecb4d053e) (ReplayFast.packedGroup 6 0x258c2f449ad80e6170c48a853092c718f45e9492d96162c4c54e856b12c522b631e853117b20cbc2088bd30edd1d2e42382d31d66198416986a109b61acc03680e1078224b4092874b14ea0a64501474b8c52284416483990e9610545fe86cc8e9727c414c8a6a8d67211c17282d30d661cfe75982d28d671acc314831b14220b1c3a68b5715822d3c2b5874a8bcf15ac2f346b380da198435084db01c222b435982990e7d22b65088b1115da2b0459d833509222e42423cb7f05a6160c1688913115a19642bf856705ca18a4163874d135a272c4f285e7108d2b7e5668b0116162c4c45dc397117526b603682d1115a0b4c2bf85830ace0b943148adf024a26b256fc65912260b241cc82c70e9a258c4fd8ac90bce301a564ca6317fa29d24fdcaf117fa2cfa4b1c96311f5211e46f88471221279652d8a7d108f172c42345e7847e39442f383fd0ba1258e32c82c70e9a2c2c5358b130b96258a456c2d30b060b44489856705ca18a445649ad92ea0b4c036863d04ba0b6c62c8bd90b72005400c829302fa03c421148ad94220b1c3a6874b922e2f945408e5116ad0b9616982e518a20a6c50242d585aa1d2a172c8ad0c520b4c03682e505a2239453c8ae3168e243c32c82c7125a1d345a589ad0532265450249ad8ace39441fb8ab4932b25d412e89719d3a31645f4853492c708ec2f3492d8b7a160c61c8ade92570aac53c48ad80da2cb416888e5168e2c1c45682eb121d22b6092862905920e645718bfd16611c36059870c8d1b143c29a45418b7a2932169c2d10a82226c036896f05a622b4495897912d626244cd89ad082a1a32495c54105a201b416988ad12de24b44b182a71255258e44d896312da165e20a8b890b2d258e1538924925b15045b048f5807e06ba456c92d054e26822a0c2d305a21502384c415072e1be62488597866a0fd42cb468d866a0fd41cb859788520edc16c87088a8301b42cb85410d1a0bac48e82eb18a6124c1758665082a22b446f8917066a0fd41cb86f8915b0bac613468d8d1a232c456829b140122b65798ac71157124419a85e88d1b1a3414f873f8e7e16cc2d588ac8e7f279c2d688a68d1b0a7c5018493053e17a44f5833513c11506036859711ca150417588ab121915065a68a110e7e18a41648355053e27944eb854113f5165e58a829f13e10e461c885b30b5623d21c8cac90b5a2382169c06d05a625bc1688b6117ae258c2cb8c110721165e5eb89630b2e1c74346812507421df22cbcbd712c61c1c5c98c110b2e0cd44b6496391362e9c12e866105920b1c1aa83990ec625c44b1899a92e3226c20a868d0bd210ac092832f015a25d474e8c590a6e00443368aac92c725c44b183351da21dbc5e1899491372fec574889a8d1b1a344bd8b89872e26ba5b0c06d13150b4e16882b3182201b458a86ad119618a412e8c6305920d545a68c250b720b4c62c801100320d2c5b0866d1682105455680ad085630545e74aad80fa0582169c6ad05920e641aa825d024a0b4c60f8adb155a0fd419a8ad71d42203c58c80f11711309646586290d5a0b241cc825d05b604945a08c1f8d1a2bcc1cb8b5898231cd42dc83a102720bf45dd828d0c8605bc07b4c0791de24245fec4151cad2fa6008801906952cb632d865916592f2623586229787104439d4b9f8c0e1dba56fc9751d3a14ca39dc50f0e75284632c8a1092172ad45988b9f092e17a235bc6b70b5616b447148e5921616ac2d688e492172b7c2d9890a973f2b8c19a8ab4922b1454289891497330cfc29b4b3998c62564173889e892b125436b4b0d8926125c24d87e291ef2c342d485ad11ed01ce26d85c300e60d1c1e34495892a126455949ab87fa0bac4124997960e127454e473f853e124c39f498f80aa39aa4bac61f0a2a31624a7c94f14cd25be4b7896b134212444c4496f92de2f0c625496f92ca125c4c0494f893a294239fc9ef092e275a301c29b0c051b5e40a87e909221ffa353cb590b5a2472186c4130edd09a61868bc9180e09a2305c84b030914961868bc9137e1ffc5cc8af8861b182c292830c8c172bd4582848b152914962408497153d0c36559847f163d09a657c84851535063e318862d1411055607b828c80db0c34134818f06820d2403684190c76055448a406d84d20d0c33084d9031e1a842078349068201b427689a3136625544b385250d4e38f4219843f1ab2245400a851517b203e46bd81030f75149626c80c7096a11143098844831f0c3403682690686063c4da834107561b5c75e84d90cc219bc2928c550c151b5e4da840f09da268c4aa894f0dae259c279872d0eca2fa45cf85750e7d259e1fd83fd12b9253e4a7849d090a26424a7c96b112b121c4b047b787ea15a22cbc89105ce25221c8c89505ce253a134c269061b095c069827284d3165c18684d9072201b44d182690d4f1a9c3d6848912c11a9e24f84850f6109a6353859700da13641c886610d420b444d18955061a09a420787b7089203444d989af0e7e0ff470e838100a634323dbc95508360eac36b85790e7e259a36bc977133226ac4b483970dad1a9e03684d90b2e0e4433086a105a2268c4aa8269081e1a9c4d987b71c820ff439f4955933a13844c947b792ea265c4c783db09c23902353c57f135e26744bd83970d4d1cfe4ae89610efe258a2cbc06d09b2)) (q (ReplayFast.packedGroup 6 0x2652496c3f5125927964d1896d12f6256c4d9898b12ce090419a8dfc9397268c4b6897b1316255416049ad98521bfa4cac5af0dfd26363168b228e7f15e44b546038e7e180a4bac3e903c525c61fe8aab151924b619a84911c351b962dd86e48e1b1c34535491583e614442dd890b83c60fa40f5414f829e09c247ac92d1229126648588f50932120c552479b92e2125c24d879a92e32344251879e91a7234c24b849b0fc9234e54b84a30ff91fe624b84a30ff11e864b888d309461e824b8c48b091e1e6a49fc93f152e122c57b496394a2122c532492d925a201423f87e4925b12642418aa0922b2bdc3fe848d152d242e57c87ff091a2a6a47ac7e908fe2022475c0f508e923a63178b2891cf135433742ad855a26d2472c6150ca1238e6ca8da70b1e36c2470c31d06c122ee1cb8ad08a8f172c2a348ad896e1942455c415082e2be2454c4d908891ac604a86b0914f0aa43d6487f8c7e188c423c5191741200e630801a8f57263424589648ec30cf4224445d88ba1d823bec62f0c6227ca0a7ce9d029e09ca3a5c2b311411cfe5e2829f055e273a387cb7f0ef91c36157898a8c07180c4da47078c863b4a37cc41f0e811a663878760876f1a641db46cd8d9a1384405870d15f51b3658d8b01146a2042349c4890d26393a35bc3f5155d1ace15587aa8d4f0064211468f88e60fac23a46658fee1c243f5463591ea14c22f4c6cd152612243ef42e58e7e2a7c24187e285a7127c54d42d1883e399a0abc63509e501ce5098e4e80db055c59d85e902ae01cc16982570cc601b43308b4716222b0416889150af62bb443f82c109c20b9459345e982ae01cc5ac415780e60b4c12b81570bd20af47a788108bd3055c0398b4082af0b440ab45e7883e188a0abc07302ae179c03685e915c62ad45838397066a125c6018125074218ae1538a048bd30f04036807305a6179c12b85e90c561c2415e8f4f100118ae15e8f4f0fed17a612b82bd1e9e1faa2f3c06d169a2b1c58a86a70e120b4457944c7854e274a172c63f1cd2188a151c4f307fa2bba0abc2d102ad08fe38382e482af01b40ab8b0702ae23940398b4d121e29e4173890a82af01b403982d314220a8c5088157167610541e08aed1582199437c84c70581055e11f856700e628440ab86b715ba2d0453a8aaf12120cd424e82e7173e1a6a1edcc170ed5055e11f856700e60b4c12b8663142219841e0815709221c245318af311de0b9c48a869b0c5618bc3118e6915a5055e1e082571422055c092874a847f01b403982d3142208fc151c391159a2c5447d8a9d14d60fd431282e715ae0a8c4008ecf13e10b962f3842a847f189c03982d3142208fc35b8add168229d4557890907ea0b9c1518ad714063b3c408423f80da01cc16982570cc622b411f85bd024a28441e081570922199453188ef05ce245434785e8847f244c3138257115a049450882e515ba2d0453a8aaf12122cfc1fa8575047d0b96489862702ae19945318af315e223bc2ba83fd047f08fc17386fe82af189c35983db152101ce039806d05ca160c16881571316268c4898755933a25b42cb897a82af198412b827104e63a7429581570cdd1d360568ebe8e973a7474a473f88fe126440146cd890a127c3fc46b394b60b9c46f43db87b61dc438c8bfc8ccb105431383ad066a12442148c0306aa0f041cb82c915020b9c48b4663819e06b413a45e7815a09ca172c07300da0b4417289a312f6226c4ce896d1316165e248859685cb3b14128c64f0caa18ec25d407380e60bac128891685830cd41fa84911d822e4a128c07304a201b413382e505d623ec175866505820bac484407384a201b413382e500e60b445888b3b07820f6e4558ac080e701b413382d305a201cc1ed8a1100da099c169825100e629cc09285e7053627c22f3c6290b561dc438c877717fa1c1c557833517ee3a840598b1b1d8e2042128c06d04ce0b4c03982d115da3acc168825087b730e44564251942229cc1e0825105d623ba128cacd15ba18a420a86cc80e70b4c03982e50b060b442bf856718a201b41ed866305d6179c1284635873e1d522f3c913122e23ec160829b11510b061cb84150df2237a128c62911c223a445388eb11c6239c20a82510a1a172c16043db80da0b442c1857f0ace244c628862914220b1c3a685e707b618d41fd85eb0bca172c11e89108c6b2c4c562849116260cd42f4829b13fd0f6e3148a11058e1d3458883db0c6a17942e884910e8d18d655e88ab166d179e5768af115220ff42f285cb15cd0b5e1fd83f51531051e556803902c101ce5bf88470e7e1d2c3598a11108e0b94314806d00e6244c16387710e9a0b5c2f38adf028e244c20a863514fa0a6450446358c521dc416b863504a222ea31ac77105ae18d445dca0d117627aa456c97512e1179e0368995024a179a0a3cadd167e2cd44848a7507f6172c0a345e79422244c163874d115a2abc59f8b351212179c53a48ad9422244c1648399058e1d3449689fb15922ff457388ef0bce2a42039c74b0d66211c172807300da0c6c5088629135a0cbc4568aaf167e2cd44848a7507fa08fc2b586fe915b18a4163874d115a10542f4849113c22fd455d48ad961629ac47d8b130bce2a72039c74b0d66211c169831b135a0cbc03985c3142218a40368963160224544564963925a) (q (ReplayFast.packedGroup 6 0xab406384490c4200dc301815f09b2029c224844b0c26106472984c103120d4608b829282bf16f41a886610d3a095c0af827285a3253c57482d086a3029c77485bd0bba22ac2358b3d11ce197c30b861b0a6e198c0d28b3703f604640ac81330252197c0748351026e0ddc2138a19152e07944684351826604a426a84ef02e212fc03e844d075a0f441c9816b062a0d8c1a88e7307fd2cf623581710559269e15589a68d6318a45eb422d845a1ac259bc40d00f911ae23580a70b7a1a7452080370b112a060dc8706942b130c09b46b185961ac2179ca4f05e6283a4dfc47b08ee09a24dcc5110b7a078c0c58ade929f09544dc446b803222ac00985bd014e144c29b81af0a6230bc4df846b00fa253c54082b9142a1d42540cecf05720b4a235c019002606bc774846b00f928567a7861b1cc916666898c0d1c0911ae5088567142a2cdc2cc8ecf04aa13b4261813708d5285654088cf150e285453e85ad05c231aa2ccc4db166e3b3c26181370b320f441f2832911fa0ae42004295852a0a324dfc8ab002626fc03e4b3785721aca4dfc51300320e9c4df85de95ff337c6fe83691c0122ae0538a470d390d9e1b38d008dfb22ac59e8afe880313b420040a78b7a029c330867b0df92b362e986b88dfb16f437e815d15992bde2ff83e30bf116267338ad715ed029e59b8589014e15f412385d70bf92cde05385bd149a068c10a85d7166d2dfe3208b6194c6188a59bc57d0bfa0f7c2af8b6d036d2aee2b88aba965b0c7456b4b0b942a079454049bf8b7a2b7c0fd4887937e221a4c8c991055629ba583c2b905662532582c49d14312c061498afb814a188a57bc0bf04e52ba632184e48ef71dec2994adf83ea078a564c8d709262342053c0a715920f1478d4ad784b2096c00d4ac98b7a2b2426d8acc88d7190c311846b06021b42531c25f14c52b36528866e9593029c78d45898072162255bc8dd121a124447c4a9d88c6188a3cdc79b05a5240e487890909c2240a053c0a7042a14b40d18ee90372076a531c2610035294676d8002894329443ef84a11529294624d84930fc5029e03b80a70b4a29424e2c2b31389295609b866e8daf0fd427d449596de19ba169c4950dae0b4c5824a518b7a294410d8ee916de17c2528c0a7007201dc2de8a5103f928d622a827504b2006a4fdcb4713e72b8c1cb8b308e1327ec4f941f18b561c22053c03900ee029c2de865f0a221ae40f588e70dfa0c7c3b681f100360c040be84550c0603bc14640a78b7a029c52a821b0bde14cc30b8513146929562de81fd07d2294600c8301000628d633d834a8d3b294415982ab150d15b6321842104c2188a053c5bb014e174c51a81f1122a14442b6869d0b061d6c298880b8372202a2b6c65f0b7619ec2b6499789b2394c00d80c1088915b62dd80a70ba628d40f889150a2215b4298853303721d6c405c7a303b515b605385d3146a166c2dd865f0bda17bc33784d514aa057411081a90a5a15b44b782ab129d1bae4058c23132d15b62b68d371c36386437583b1153910062008b4c94ab197c2dd80a70cde135451a81f10ba617bc48a84b90986295411081a90372180c18089e485830b04534456d94c62a742b68ac7066a2c52531ca5b14c60cd45354a9d92f60abc5794a558cbe16ec2f846b78ec61dac382839f0d6e2e4c54e8acd18ae2c1a35bcb3115ba1adc2794a2780ee0f5a4f2c0f10519265647e86430d0b188414742ad932a1a1415649958fb62a1c15a895a8d0b0abc342494f929e2964534849114ed253e4a7849709262952405cac7162a12445a6418f831e192a375ca8714fa296c5358a750dd63b423e8c2f30fa117a65e385e88f932044270880a8ea31d4415082b70f911d464e682a50fb10aee35982a7139e0aec3e546b3950e0a8450742c185562622053c5bb014e197c2f882c08adb0acc52842c18b76084e1258220814f28d40f889150352084c2b689951832197c2dd8915146a07c40d482130ada2654473875b035606e41f183010152029c06080b90d6619bc02984db13ca076e3a881df03b6073465d40a98c7a2b22053ca35122a0fb41f783e303e2197c2dd81a9042615b44ca88e70eb606ac2888ab702c2136c05386130c9e14b405440a782c2136c26c80a70c2a18ec0558a270caa159c16040a78c9e14b40534ab782a61b924f2c52d13c926563018ab703720c0414680ef0132265426a817c813b027404f8622956f197c3208ab6932b0584050828c815302a4210809f1ca626540b040a78c46027405180a708f2058426c899589aa2652564c261051d2ade130873b014a0c041484a9f8af2296253cc2ab05621f6a160c2c11397272c4ce456d8bb215b2528c9c5136927fe26d86808adb28d410989150eb606ac0d4859b03e2050c28885bb03fe06e41f183ef00360fb453c853106420d0402b8a5102fa03fc2b686db14e612e44ff84cd15332ae455b8571158527fe25c8269099a345400e8d3c8adb06ac02b81a90ea227fc2b6829913c215cc504456d8ada2a12546c2a7126129e60d4852d065a2d8c20d841f14a226564f28567058326541558a7114b6298c53a8a6b09c20b02528c14109aa05840b88748946b14442dd89748adb15b453e49ff935215b44d949fb85562fb24f9c9a1057225424cacb4b0c5228fc53c8ae3156a197416f824107ee) (ReplayFast.packedGroup 6 0x1a12614c627058d309e00b80fc984b1d7c0fa4c239dce0232610c6310c5e275260fc3410035305e0c881b6982b028407b4c1384aa00ec1394c11973a1a0c29b4bed8b6e2fb2606c5c10435301e04c80f889eb138427a4c03836a06ba5fecad7003602ec1394bfb8a320d742b048d184aa23445404bf781a63afa239c6210c2a11ca018c65f00612fd652285d503650c26184864a97e700fc5de419983f207d40cc81b297db14440f5454d83621532374c7050dd12f960e58dda841704ac1054bdd86d2387a217c0b5085d2f6630f861105251dce3b9864a8bf3170412285f897af17145c1853689cb16d427249ff80ee27fa536c5c717b91b062e186c093ef17145364753813227da338c63d11590f5600c8752808b011433843d387aa19b41e94bd3807a3a7c06c4bcf869e013c6804bc7835208825e2c03d06952f0e12d8272975312cc5d54ba785c60b1a35ac415016210ac35a814a9743308454b849d16052e7e5cf8b550b5e2baa5cfc5a90b562bba3d7c2bd05661eba5cdc1eb1cba15921b3c53d19ee0d9c68a4b9387ca0f7c1e84b9181e61a3a5c7c0f305252ba65318ae897132c9c5a384e116752df607782928e4b0d7c2eb872496e3144c1a0853092c7258c5344b198a7214cc289834a84cb16f428886fb04c92c161d5800294db14540d18532949b3aec0014a33807a0372517c6d90c422a02179c2f3150d063e28a818e93f7107c19645e78c86179a4c6cba91319272e6d78d15038a37724d0c1fd043d234e02c813680bb017446989a113961acc76782b7104d272e4d0805d150d16260d6858893430ae402e88d3057a0a9c3ed8ecf139d25fe30d866e92c7296423f8a6e92930aac4bc491585662522469c05d0d3923460c4870691570ae4536480f84aa1d023cdc9630902125c529406b824e01ac04946b78cba196452546658cb6197451e45598682106c22444e58ba607aa237c63f09c909964dc89fa831f16f4468416d82da379c69982051b3905b60b68201040e34ba0b6cd25040636520aec1270006057c07d40c78cbe1a82053c6fb0d7101760b980a70b7a031c26c86bb0cde197c02e824502ba08740adc1a303f901762de84d90cde1aec0a1816f00b6024c0ad805d024e01ac522800280d73b8c2ac82030231017602e85bd0eb63bdc001808507260fa41ee8f8902d60f9c09985f7009205b4045852d1ee604a4792802700d5056e30b865f01f61b0459e8003061e057c09340c7814e16f40c780c70d7619bc32f815b0352091410e867902de25fa0adc65f02de130c0ad8f43026e049c049879b04060464104c18b03f5056e30786190cfa3bdc001813707ca09a41f3846e818f063c05385bd04ca031c12281a3043a22ec0fe40c784ca063c0b78f4302b6136c10480c70622165e75f8304818f16f445d86eb148a130c0638470841309940b784c3031e3d0c0ad84db11562844104859704e63afc310861504b603d4407868f0782199460942098f360b4c58682091395165e455840111961adc2cb82b11341165e1588596901f03d41c846b7901e205231ac61f031a18d2132c16f02b6136c7618265122a1ada407c81f101e1ffc3f481f10fe909960ad816f02a6063c26d806d0a22099445dc5bd0baa291435c42658742130c7a185bd061e061c0f38bb11eea188430a8265007e03d4298868f0bea09a420088bb07232e6c0848103193108261708625033a08dc45588d30722079410449cb960a28ba4dfc1cb1bb922ee26188150ffe1fa449687f491571d6c2de8511137207ac2f786fa8ccb208440086651021152600a85488d9b2c6445d8b24831f029c2de815d031e1aec337865f02de130c02d8137012603ec3cd820503f204620c7c15b04ee05bc26d80a7031e16f40ae88ab13f61ade2388401856628ca0c7c0a70b7a057426d816f02a6016c03683a10a2214dc74f80f50baa1ae41f283e7137e130c35c83e507ce11dc2de85110a66159c29b832f149a304c200818f13961d8c35b87050d9928765828a1d092e28ba582c49316092cf61d58513063e14da59bc2b3134522f617582df1179286617082df114111c658a84711699165e4c489791336165c4b549fb8b7a144456f88d1802200645f948ab8b7a2df45c785110eaa2fcc00881f48eab14442de86df8baa07aa0aec2450441029e05385bd02b205747af866e88e32d645638af303e22d02053c0a70b7a11c426c866f0cbe185c36f86c116fa000c77480fb061e3be236fc0a70b7a11c426c866f0c321b7c1878159089214b457b46df8b7a1364337865f0c32000c0ac86df16f911c60ae8470818f0f0406382b30eaa262a238c5bd08e2029c774866f01f605cc77488d1026e25bc135815901d111c60ae80a702e6029c2de866f006e3ba4238807d048a2bdc093857d0d06071c0804471814e16f433780371dd201dc0d780150312234409b826908e20c3c30786191156253e20485fa88e3186c3078619051e000c0b780f507ce11c2468c16f098522ae1f783ed08dd057e32f81f916e1031e55a89fb102e013c68440a7814e057c26c80c701a6198e22484ef8c4209ca1ffce530891031e0af84d9014e16f41ff8603018e112430e8537006e11243bc844b0c26188420e8e5309660624235c0f705250ffe0af84d9014e16f41ff85370c3a1124063c0c705590ffe0af84d9014e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20623d84d10ad2052c154814900e6003421e8a03024a039451e8a03166a135c37883db034a06b448481fb01022edc03381e5036234a2092ca03087a0a74761899c81cb0a744ce400d81fe16ac5088397082e0e6427084e3168614341a78633001a114c092812b147e039450280e708be1c441ca873d0992078416d824f04ae0b0c31489a281cb0e840bf404f864e0d82006c633069e14343c287830b561c7438f8407089e114417b845f08b21324072822f009e15cc1c6838f0a960cc419b83f900190e6620b87750e3a1c6c227872b1d9a315c5a1407388f60b641cc84b516822d4c1cb84e1082e01cc7664399889a20443e4881b082e1dd45098ecc8553052c0a4843b09a219b423d82a905b2199c1fa869116810b665a684b5102d0aa622680ff0cce13020a5c1490876135c268866d08f62d1c5768b3b16b2129c5608b2707ea138420b84f90e5a113c7668667169d05262b48a11086210f426b84d10cd611ec3128149168e2bb459d839f10420b64395872d080a1d9456082a91da2282c5a7839914962e9c0a583c1015e0f6c4d7439f9676135c57684d1168e10ec23d84a915822c9c1fa862f09c2135476c856f16ae30bc5a7439984ba1cea16cc47b0dae2b020a4c5690292135c50883990cda134421e843b13e60b643fb82a9056a18ac4f542d995ba11ec2548a9115a618bc16c864b0ed60e7c27a439988f616ac1cb8399102212a45578b1b0c5e1ca42bd869a8e530bb4171899d1d7228f21ccc397087a0e620a4c4d10ad2052455a84d70ad2052454886250e522abc3f584a9154e138420b8e6305da0b8c4b68eb914491ca615a843d12da0aa475f89e087330ad44ce82a91d7e280a0a4ca11087610f426b84d10cda11ec0a48add15c60e642d483c115e20f6c61782d912f630b432587630e36393c56984a918110e6621d843d08f60e62315cebf12f50e6626b8add0c4a19b416c862b05921a6c1cc86070c6218bc616845313d62b4c287812b18aa28b2315c4d705da0bbc4bd83db11dd0b662b3856f0a62143c57341498c4a284421d843d08f616ac16c83f502921d1c1dcc2ed05de26741ed890885b3134416c83f7169616ac6178b430c5a15bc1dc890f07b6268c176869a877318b4177869a85b316ac26882d90772019c4878b3707b706a437842d98c4a0b6416282ed13463afc3154149942211ec1fa857b0b56189439783b90292181c1ed864a829316ac3a3814909f61ca472b472f85b21cbc27d4569910621a43db888909a2135c436887b072e21f423d83f50ad221d425482bd0f291ede26b886d10f60e5c268887d08f6129c43487b710e91bc63368de90de209d24b8c97115562b6271ac1cd124138ce52c89df053225aa65ac9210396070c65a4e2f803207d270cc67f0a6930ce1fd85e486570cac1d5459d8b7e3962050c2fd0742028414844e58b6a30cc27283e50b39385e2e082450bfd380656b82749bff14d430f8274972b0d145ca4c139826195a28cc51906ba156a6a0c2550e0d34c62e3822098d716e46354d2781621aba102c0170026035a100c2051a6a349c1008d308207040c6a08109192d040e0818105191d37f62708b289bf7184c3108290973b12841bd8d00953b18f45398ecb189e0a445ce8a9d18290ede2d58397076e1dd26f6c41918a537ae25486c29bd30d041a484411469379e2e285369b3f07946f8493b85c224ea6cbc29f1345289e0d380d504e90f162e38a268723187c308828e82170e44083810d0215081e1e285a4840b081c6f482051b3d081e10382031b2d370634381890d060924617803f1d7e06ba4bac9750bb536fe08b80f69b63305c343821e9b4f15f43414da18bde092a1a9c36306a53656288853688db0c3c1234235846a11b2029c01300a536463af81fc9af7083c1244423850e188c19180a51ca6108a048c5e101212bee0518afa8e8b0c8c3a24131826211e2586c5c50ac512862508cf706de386a250c36306d2342a169c2d309422c34251849d0ff5119e1388ebf00760362230c46708c2188a3e8c7cb0fa21f6a6b9ca6910c202d44ac4893909e2002419ca630da11e7e3cf8893106602cc4144893815e02c4449479f8f3e1e2405a879680a3021c0284d71807a037a607c76d0d06087a490c9211b22077c651492183a60754665484f981e24844274d5986de0d8c67c4d55896e12bc2764c0588323012666c3f30e0131ee2098481085531e62de87209717159c1ba8b8a98ef31e46668c77040231ea666c203040a329a65cccb90b1e333263ccc79194a081c6674c4d8b8631326a1c5c30a612e0e26b834317061b025edc5c506922f6a69bc07b043d34ce28a81a30d8134be3b68b9d03d5349617782c69a4315941f281b29a3b12fc671c1750971337608b8290991b125c24d87ac83e707cc39a4c8b90de02cc4264c8587de17da3e4c7c9102d31c61af847698d7190414b4c698aca286c141862298c71a1c0db819304e1318665783731b41317e12c827098bb17140d48b6898b717142994c5389ae0d0c2214ae995d2006a2a3c56b0a8d0f3e2f883cf0b8a3c6a36ec4190c8603c423a44d58c5e1384754439d89aa04ea19dc317073a1b7419d4c518ef213442528c4b807a110a3bac4170ee9310e078812289cb145c2724c3d8b8614e261cc4d9089119de20686769867174c34546858c26) (ReplayFast.packedGroup 6 0x205e2e1834309ae2e12217c2ed085d204626c844a901f14540c48532901b09ac4014807853e2772401c95513451ffe0d989a08ff3058c001442f885e02d40cb47f78fee251c1598a588fef0aac15c896a86a703c421141d7876a009c1b1831503ae0d4a3f0c64308ea2d9c30c86210bcd1f7e11d824112310a8e31782a28bcf179c57444538c82114a3c0c777088d114e12a829081130ca422940698112008e011806886530ca4407422f8f0208bc68f83b51aed1ee64a48a60822304443dbc09901ed1ed621c8e8c8f2b2ebc6b885368f0b18f44224783879a3bba3bfc2e305be21323bec4a30916201a3bac65d149d07a60c1822b03d11d666c98d230406366a3a2c4e1154d137e26f8e8a892f125c24988d68e2309fc6b641459d863afc17f4069812a051403446e98c4609cc04f8744891311344438ab309121fa236ec88710122a9424f8b1e8d9b01dc2e383c6871711fc75086e907151a6613080648bfb196c32e89388b570fec2f54591883237ac25486dd0eee0c74221458b8b5216ac4bb40af909e224c43880af131515d600b801301bd02ae07980aa89bf0fac5b344cb854e273a22dc91f10a202d44dd43b7928a217c05a8a3087633a7c6b8439788321a7a058c397191602c40578988872f1ffc3c980b50f710c26614872b07ea124427d42d98c4e18a44a5426d899626c2131c2b9122906fe20685fe832f137c13641938c2a186c3108d90831b028c07e405187620142040c4b30952020412c819304be06340cb8a05096612a4040825904be064c0c68d97032f187c30a836105e2159c23d834d032e27e414f8992832f065c501829f1339065e317841709c2192c34c845a831b12a41f283eb0c3e0fb40408197037e098c1b0819304be063412c801107be12d423d83091d56150402b82d914020a6c4cd42d985b22afc5528ac30efe2a3a16ccb9f0d6e0b645688aef12f228ac1fe862905be0bda16cc3f5072e138436682d8872f0fd46d58d0d038a375a184c4b509662cbc5a28ab31d5615045708b4900ae0e5c72582d99ba636940e28d0681030f941f686b901010a8e31889f8849f259414f89d681031df4254877707d60fb425a84b308f603fc151862501020b643178309156a187c127834d076d0c263be84b3095212d43bb80ff05460b64317847b010218941f583ed0c3e093c1a68309076f1e142c543098efa12cc25484b50eee03fc15182d90c5e0d841f683df07ca18841a68eab0bfa2b8c1848b4a85b30b6459043098aea0fdc3c142d98c420b6431889f9001a298c1a4844885b30d841f683df07ca11ec310834d001a2a9c224832f061217f45944081964e0d345a384170c5e1384040845a85472d6416c83e507be2cac20b836107da11ec1a684e1076e1dd422d844f0e5a3aac2fe82a3151d0ede3108591001a2b1c5318449172a0cbc1db8af28b2318dc507458b882e196c270845b0e221c6c3ac8e4f0b1616446fa4775882e31d43ba43b789c20fd41db45fd8c3e18547558c2f0a8201742be85bd069201ec2ae85fd14c636c46e043098aea0ff4184478583fa07dc5ed884a8efb12a43bb83e506c20fb41ef84b5096611ec1a68eab155e2d043be857b16822abc310878515ba0fd459847858f0618bc58d478388f60c24197800d08911df630f86150c3618840d98acd0b7606fc3368b3f184a112412e832f0f061df42ba83088f070ff41fb8ad48eef02f4065801a801b136400640a184c202823b2c36d1ab11d862da8bf48a13134428445198c7e14623a1c4d70ec101ae406806a8cef16fc33b473d848a3032397c1111dc91b7625486dc8e5318fc5fd471f8c8e26322e7c5b70b9d1c7620c8c508de3098458046d78b6a2b7a24cc5c11341053e12b814e82bb19840ae415f8cc2057a228c45109311b162df8bf8864b0c7419284488d5f0fb40d946938c4a18a44cd469180763b222cdc59b1d3513263098bb289431324250837306d60d9467a44c989921a441bf837719fd1a46709838519e113262648e14809f184430f8617009d199e2e286c48a9b15cc2a6462b81ce35e22f4c5af186515be28783ef0ab5066e0da819a8a9b18dc1a7854c8ad3189c35745098962111222ec45d0c9513e628786c089eb189c69344e385de1dda26ac57303623742264cb9d1c4d117e2bf8a7288b32d4c5ad85cb16b1114e5fe80c91d7d083617780671cb60832228c45109161fe2228c451091e126c54944518fbe12043f042e58bd20b9454a87fb091a2bd221ec549175d10164c7850887f311d404c88ea8783198412e82fd153a0e821dcc19505250e7e2de85328733239413842d184aa0b421cac2fd04ba1af21c6c5b71b290cde4688656866338d465a42f7890a13842c342dd8aa206f216dc2db105e0b7441642db85ce0b8442c42c385de0b8c46242a98c4e1d0a14eccf5076233ca117c7811add0786008801501b1052e04f87b4829309544078802824b19fc0d48de681cb06a451a4073806a01ea006c149001a13440398b2b095205e2039c4d1096a05e2006c149087a135c268847b001a2b745798ae3082e12d427087f700e627ac7578081889e1cb427a40738fee3afc158897a801b13440a58149001a2abc1cb8ac7096a2ad43f584e10d250036268814902960aa4039856908f6003459883f50b56284421e83b901021d1c3148ebf1339)) (q (ReplayFast.packedGroup 6 0x100c61784e30b920674197864700ba039415382a889c710242fb419785da065a262c5bd0a9218d409d8e9c88b70bbc175884085531adc22d86250551116e4e189af085e2152154c45b0b5a0aa222dc4c511450aa6154845b098b222c415842f84a610ba22dc2e103ca1dbc30484c48553247c451845b05d60aa211fc8ef0c4a274c45289d510a608fc2714b278bae0d7c2af4b1b86ba2b5a178c50f0ace14c417881b502912bee19f8d4295bb027406c458b8b1626ba528c50f05e124f630f83b89187108457341498682052245fc3431a85226672984428f4f20742d687a69093226417082ef127a01b4424483785d60b7c17688bf00da20da2cbc2eb05be165c03688c281cb03942bb857b158928864ba8bec940317145e349118a6a14e430e8ea2902f144c28a84448a7f350c40b86110c3e185c30e87b707711256316891086a71d4c22941498a1e0d2452740e586a616f43238567029213445b8853f092a27dc7298a2101ca280470b82ac81cb11140724a218eee2ea224ac3530ace16f450085ff0292091c2b385bd0bee17fc268817515b20fa424a453f801e0d2429f8adc9403102c1a9453f8ace2dc4298861d0c2e1844500414986a6159c0a481bf0a7e159c28784030ace30bc18e85d716d906fe51081bf07d20914528859c8293191c02e83530a7e30bc2a0803f15f6005c19f8321063e20d443b81490cfa2c06549800295f7143c2b384030bae288257ac65f0a2215b2578c0f307712bb615989a895d304dc04e812295cf190c5c844038b7a2d7c201853295c72fc410e4adf826e2142211c61f0845226e159889a95bb159c29c8533069219fa56ccf4311aa14e2389c3430e26314a211c61108452b56733851305a10d4e1a9853e95a719f40914abb8ace17e62fc83e31c2d108e2118292955712a46f64a29901e1c1a29fc57b1575108e40781b886a7191c02e85bd0ace190461785410a1e00fc514842306a61304443853f16e20bc40da867d026e293a29fca290c8e16f402e8c2f0a82108c1a9888709822aac01f85670d8e3a7c02c813702920ab21a9c03f0a1e19042b3835316e20bc453181b5149e006c72987771dce01921a9c03f0a1e19042b38be9069612e4134831d147619f409b853f06a6048a211c647155601740bf8c2f0a8200fc19f86410ace143c51482f1036a006c323834304d212e433e8137013a108c0914aab985e150401f850f0c8216f42b38a2915562dc417881b51746293a555caab185e150401f86410b7a159c1a586c71d3e12e4134831d147619f409b873b02920a0c5e58634955730bc2a0803f0a1e19042b38343067e12e413482f1036a19f400d8137013a3afc0d78e1707921a82514c50f0c82159c55548b38cc2167240dc2ed016a15a216dc2db14520b8c17788b2856b305414641dd93520ad440d419983320772555c5d706be156a54ec7c9056a200a54ac25d05fa0e8439a8c1b18d52a4e5b7806a949f394c5bf4a358c420a1c23c43d580260f524ddc29304aa03dc04c8272888b03544dd433d89ae28d42228443067a1dda51ac4d70836394c3bb83450895120612e848103cd28a617482da944316fc61f4a1798961112509c5670b7e10346428c4094031a4422449f384ba0bf460e83a093c7119c0f080f30fc127262d9820c9377030c00d499b84c22df24c7c6f108d5065e20980b5032e10aa4c6c2b9054e27224c4c41305de15a2499c41f10fd245604d80d885af0b5c54441bf8b7e06fa202c41909a210121cbc4a5072d10163bc84a5080922d63af81fa876b22d448a8932852f306c14b43b3854e0af43e043af854a277a157c0cd1d7d08be1578e32820b08bc082829d853a0ecc1d783b518fd25ae68a81051af922d616f82eb1169252e2478a8a855f0abc4e4829f128d2526125821a928b034c277492383c209d2447c2ed05de223a157c2af16f5120660a8290847f104c240823e877f10540598197077d229e45382b5053e1f02453c8a7124513d628b8b9a8937126c27a493989b600c248ac2e105be223a484c5c700ee087a3e9c2bd0fa50b5e16b8a948d4f005435348ef8cb62aba46bc34913c61122371c2b50fd51b7628f86228913122436e45c18b7e39e224cc33d1dad05de1878176821f170403b821f09b6058420483c5074a0f9c46b84990dc6043a46bc01503de0502449cafb01ed0a7614e8c7c9113140c337488386d237222a3c50d0a8d21f60d485c50ef521ee2e18e5890eb072c66f41c59b5a344c0e28dda90e3074c0e58d8e90db2f94689485983b236ea428c4dd0cdd20460698810909701dc698483b81a613bc61c482d838e329a3b2c27d04f6359a388c7111b8917962d485cb0bc907460e88cc68b2f20ec176889c864b0b84171883c81033adc12d8621105a033413b8081089200fc2ac801a810302044258eb70c3e19b421d853083c71d946878bdd1c55020675c80cd0b2e213c42580cd1d6e188412d861f105a09dc75c8311010207d45f984490cda169c0f5800c8103033413b8eb70c42213c12d861f010214b41968e668103212c0668eb70c42185430f861b1d720204192866d03c60032427c0cd0dc1158630f86150c36188450d85609097033413b8eb70c42111c01f825b105a307a0f1cc2503c51d965bc87651a0920be4178a1707f62882417c3f507fa28a2416c2591d6d) (ReplayFast.packedGroup 6 0x2ec2a984a1154a219c54d898911b9154e2a986c8944704dc75f82550c821cec05680bb08221c5c1d088290942219c54d865d144520a612a86c9864e006a15fc1ad034a06a415f85cd87be2ff40db8e9b10520c4400b831582762dca15fc11f060e05d41f1840f075a12e4134813701fe06a40d2826704f23afc04482bf0e2e1b241d08ac70b9a08241f083df0d120c5457d468983b21a224aec4bf0b0a143c4ae810b104d257625f8451026e02b406c809d0aa612845528867153625745114a2783523df208fc11f144e3acc539864f0c2a09c45db8b6b03b61954327860f0c2a09c412885030cde085c1244b6b944e193c30a8273023a19525b3c1a517e52d3e0e58de4823f2ac433e811e944f289c5a74b5383b2074c0e58d88969f0e6413b8b3f062204745a5c8d904912cfe32b8e9506092cc613b811d07312cbe6568cb70b1e329258eccab195e0d8c6544aaf963a33123a2caaf0e8a2ad2513c57f144d2c7665f8363198100860108ce50b1e333a513c1a9163a09244458311144e0c12594c4bb0a0601e4035866e963b06a41248b1c964f06a41244b1f8396220e441837b06de371a441c8831b992c760d281b9163e2c723e6cdb50f9a36e258fcecb04aa18f41a84b1d862206a474d8b0b04de1c5c5b94b0d99aa345c2c78d0896170c44581cec3060917462e88ac4898f32e466143659a16041c64b41e3898e078a18acb0306ca0c546508d090736344a581ccfd1a06327418b839a95f7334467d858f19e52b8e0358310959300f401f8276823f0e6408f827693b314f45ba48af8f5224044ec88ae957b39246f9858f1c752056099812906c604b224fc815093e12144044815902a123458f4abb881e392c5d28d0a956f11642ed85850af2391a558c6a51e8609da51ac08102f127f634381b704e227f413b45eb8bd62d2a513c65704aa18f434189ba9433187c1964a139d7e119c320809c93b3039c02d8eb493a701ec52385c503522fa474a89a093a30fd457745eb9bfa2cfa0c6c18d04e5055e0ab85ea93870fbc634498d84e209cc01d8e7a8aaf155c149497388261974525495d882619724a2c081161e1ab42b4465d8cba0b8c2b4494192822a8454b847d156125064a08bdf08fe2c724a0cbcd1605248e4828125173d247e08e8ebe91e70da46c348db957e15e45aa443f948e10fc1ed48d9948e06a442dc85b04ed0e2e1fb83350715231e33f8a6313790ffe5c1834309ae170c1e3803707fe34cc03c44878c5e121c34d40bd97061b0405e80cb0cfd171e2e38bd6914f033431848a38c3a111a2e3c1ab07fd04960d485c7019202ec092833f1145171e0d485c704ea229c30f8b98914f06a413a8e010c3e29b2373cd3306790f6e1ed81a908aa1b9c2ac834915ad1fb61428e670d451e462e185631879122e3f6848b0fb91e3e3c8848b0f1d18c6318827291472b5c138489d8ac614e2447c4c311d5212e125884a911b25941fb8972907720ec1a080ce911715ec12b8e951d8631640d6891490d30344060867e8bcb0ff42f245e98b9617a240bc6c1102e2e0a22ac455024a379c30f8a268f6b185451a46a3850a313222dc2e108b5170632f86a2881b10342e0432186421ed2142c51315f50636142818c803f19a400f821e85ef196c17b446784aa119a114cc2f1619024611480908b133b8c6124497892e2ada2a3c6330a8d033e2c480ce892f2b2424b849d11e5216e01e85a290ab301c5e180f8907320e417782e110b520e646082e31071210e0698b869083143c602483181a62514454482b9c4a38c41b48d188e8718fc30f874315ad20a630f86150c420cb4403c3e90ac910e6311832308722f123a1c35d0ac91cce1f2871387ce11e2277c0cd09de2ea2318c6210e8609642228b9515ad126e34d86070c621f2c4f8849b10ad192620d84448b2f01b42cb894105c222722bdc1a5053d08fe11f882905c221022bbc5c30e2502ce05987ca8ae30bbc46344cb94321cca1dacb0b119d033e1388277019e2b5a154c2b909950a7e12c8922847f0bbc171888c82e315c40b8857b01ca08fa127c9db0b5a229211fc2a713b108362e2820c845f2b8c10d420d909608840388b1882e308340b8856718b9083632380e5041a15ec117420d8af605c455d82a917a105c6127823f0af60394403820d0c9215ec0728171114d08362bd820d0926192403683b50aee08fc2b3855f053d19262bd823f01ca1924403c081076519262bd864901ca05d445346498af6159c11f820d0abe100c2498577053f23bc3128649053e2e044b48a5d12b915de2bd80e5041a15dc4ee420d8ace1894072857b0c8e017411f855f185e0cbc2a0819d054e23bc4ed88a510a627442d6820d077608dc666460991de21a469288de8abf143c45f44e38682096422244c797162dac678837919fd131656b844504e508fe2bb80e5047e15ec15389dc8927124c55e85ad11b5124e2d485b111b1100e447883105d6210a154c0e50aee201a11fc23f049f03942bd898c847f03942bd8abb098e1504323805d0b7a03942b3823f098a06940db85d7080508fe2b380e50a82093c0d281b70af6191c02e82a914a2185415389db114a16b411f44038bee0f7c2af42a98ace03942a081a5036e2c9a127c57b0a82143c0728567106a100c154847b0926284c12742a98ace143c2de8541106a))) (q (q (ReplayFast.packedGroup 6 0x23645114035807a022447a8035031a195424986550856207c40287fd082618bc15387730e9a1f1a0c6c18d006a00f404488f50ace126c2c281a90a4604dc43d89131426222c18a8b588937063401a803d011223d409b86510c2a18e4139803b01b206a4295852d1116005c738836109421ad2249c17111b510ae4dd896a862b20e435b849a854720742d887a4831b05e4044c03d0af60c540ba89410112195c13882770c3e0964064818d0d1a2cb429a418d807a3a5441c865704ee02b42b3811f12261adc0c68b25161e104c4a2418d98e61a6a044c315006a00f4044818d15f600ec05d81a50c12124c266842b009e2384151449393b60a9c55f442b8a1e1334151831d00350a8e4a089151a8605c45758b0f125a2d120c6c089007a250418a80351d7e02ec0c68609085605c415188e1099a2b02215cb55156e2afa0c6cebf017602b401e82551826022401a8941026e15ec32081a50c121cec36484110e2e133474e8865152e124c32e8a1e811300d418a857b0b0a10ac57d83150b0a069401a803d128204dc0d68089015a06342bd852d0622289c6bd84a10d2e21945508a97092625ca0c6c0350af60c542c2842b0a5a06b40d2803d061e17342a9818d0245154e4a0813701121284560442b8ace00f44a081371d7e095439d84110e2e3a7441c86b7121a3afc0568b5708562c3c47b8552885710ac2b483550b6224143b58bb911fd0c5601a8399062a2c9c1884315806a0e64328861504e602ec2bd8ecb1d360c522bdc1a90af50a8e48a8ac0806b00f415184bb13761e6432b885b04e209dc30d85a3002600d443d850707561b2c15288208f330a8c25f84bb08f600f43cc87cf0c9e3acc307861510f609cc28381ad11162f4c06c801706c2078c35acaa910ca2a5c3f286b5143d1f3e3cc81ad0a561ef4151830f16511e6615188d88d971f1c08289e68d1b15840dd833085470a8c5b5457b84e2096430f861b1d2a1f3a2a9c2fd0d6e20e4365869a85472c9c48f811d1615022613780bb0aa500f60448ab1007904961a5840f063a133201ec0890af600f4323845102e212fc3cc81250cae216c34681bb13950496044857b007a1e640d488290a4e248c151864708a212fc0b881f71be204944ae84cd07ca38e42c783ed1c8d25761ee83e31c72163c72349238f3200f43238089097e114409b817111c6284c0fd85db11c237c472385d10b1e13341ee8e38905300f40d688290c8e02242288171097e1e641d989159c4634541b3837b07be38fa414c799007a191c04484bf08a204dc0b88ebf04aa036400b809f0e7620a2471cebf182624541d048b5802e004c06c48298bb60d8472383670ba11f3e6f385c50cde1e0c4d0412582e204923ccc089007a236444586470b0a143c25f8451026e284c500808916951dee17187988cb319f43bd4089811219643bdc11b04ed196633e80898cb2022413b803d02e2191c0ba811d04d234540e98dae8cb319641888175007a191c044811f0b0a09a413b811d019209c412c861f0c2a186c3108e950cae06dc4e988e28cb3022459f411f84ee0324138825912b9022601e81710c8e06a40d6811f0112020c0ba82691a2a19643b389be8cb3076470346098fda103a044c11f035a06940d4803d0c8e14b42c2817501122c9c2e6803d0c8e09a409b81ad035201e4295852d0cde18241f286588c1305c42508c21024b124c312864b0c121d8a044c11f007a191c0ba8269026e06b40d480790b0a14ac29681a51d7e0954320890d011202ec3a9829310520c3c74d866f0aa22c34092865987a61372092c17507c2076434487451c09047e01e864719c500f609287cf04e209dc30f811f0b4600f429a411f8f9e09dc138861f024a047c32c80c910fa14d43bd8923165a170c08d8e9504ee05d408e8269081e13344338ac315362acc54782c30c4e29723e7c125023e22d425f8451137621f40d6888b1562082409b87cf021625ac13780d9002e027c0bc887b1d3e2cbc1b0836715732ae45614b2f8e76288e1248a01860a0c423e7c7e910461ea43e785791b3d26ee42a8255131922d60ba867d023e06b40d28125115e076c45a8682921b0d4c75f48b5897209a409b8c631d7e190405d8829158e2db41f184cc915f21f412442bf84aa19044dd4125824a0afc184cf1d04ed0afe33e8125823e0afc13886571d2a09dc310861b0c2a04942d184bf08a2236442a8035116a09240b688af11b9049608f8585057e288c13882590c2a186c31082771d2a196449180c916e605d41348b2f16ea049445a8bfd067e21dc0b688dd107a23e448688ed118a0b8c184412584ee0324092807b14012dd62c2850f0e7208a43c888b502da237447c890d125a23b2597c2bf0cae2dcc0ba82770192047c2c2827104b2185430d86211d2a143c0db8b2f0a5219bc3c189a10b4e2cb42b24b2f84d21614287822911c722d42d3856507ca238c0e98b2e96e70afc5b5c11d04ed2cbe26381c3165d288e13886150c3618842878a2311b20f7c124831107c631a2511c27104b209dc0648175081e25763c8833f17f90afe08f81a9120a0afc44585850a5612fc22881370a1e284c42a8989035a14b44ae49899ce205e215fcb27023e06a4482852d0b0a19640ba826909720afc0d681a5035214b4511898915f709cc091825b01f9262609b80ad04de) (ReplayFast.packedGroup 6 0xaf455d8aee870f2a944ef84830c550e060038173000e2044134813704a218342074379870e0e041bc837b1a290e0668583811c7d120e5618a8f07f62aca128c00702de120c2de85831076193c128860f11cd120e02e80068857160c02e43f784ae0d9638b8c5886c7174c27a43138b7a145429b42dd8fce1f741fd87e284cb37fc06a8e18806b33a41b18cea800f00d40408ab1000d0746564831f0989060627681070f9238f2083c10710260fdc3f7410d87ca0fb435c40d9982e0b745f64007806a0204003865f0b6e19bc2688178800f001c32b81d1006a0364003827109a2186c3508264800f00d41b280d9000e00d4268810d0d3e1864350410d800e0364086803509a2198c18980810962060415fc3b3057e1fa20c0ceff09a20604188806b0d41060628384d10d4204a4099818106c605aa189c0351d7e030c18980351d7e030c12a800701b2134404086a1185e183c1d7c68308d5001e01a8365000d0c4e1a08e66800f00d406c84d10cc6030c003869f0836399a115c1890035001e1158007021a1a1c0eb42bf87660eba115c007006a03642688663086a043413780270d06075e12481da826b05c455c40278a1e1cec3348530800f00d406c84b1021a13443318eff01860354040850703ae21540d2852b0d0e1aec3378209027e018c04681290266024c07680070202046426285011e1e009c04580970456060c189813483af14ac2c2866f0a760afc09481330126075c2aa812c8787110c3368536807b00f458f81c31639029e053848886cb00fc0d2829f86821312132c10d049107ae01e81c7163e336c57f836319b1043601a81a90b8a09c412c8e95134209c413b80d50c3e1b0403d410787ea0ff43f9406980d2071c43a40699a9234ac6dd80691afd036651a8034814f221c24f409b813633141bf8dc881370e141bb8cbe806b00d45588659006b026c1b2809b014e043408385f9006a031c2e78265078626e204dc09b01b2195c0e8ce9514010366053809b053e00d408382450bde3a540fa8bec8137026c75f8ec31402026c7618107006a17bc3ad8bec8137029c08380350b6a197c04d89890baa17ea04dc65f007603642c1857d0a46074404d809d0eb60e8432240a7820e07ac2bd80bb019200d42da85d50a3e1fb4053439f9a32072c6f041eb806a041c06381eb04e209dc12c80c917fa05d42ea851d09b907ae2c18d1d0c7200ec05d81eb0a461d820f5c5b50bde07ac0c58bfd07521ae21b2cbb50069041e0838365006a216c1c64365820e00d45da8365020e09dc064827104b2096c01a8585071a2ef42ec86b886cb041c598424f83863322083c24f020e0d94086c035021a12fc47186871d8600ec06c809b17620c3c2e78bd30b82120a1b2c107049e095c01a865f1d8600ec05d8753023a147c32a81a50b9e1ba45b386b90bb21a0c32282fd0519043676182510b822f4c2e741078352093c083810d097e114447186870492104a086c1070b0a14ac29181ad034a00d45fe85d9075206ca083c24f1d8614ac291852d035a06a40d280350cbe15fc0dc839f1376238c06c8add002e19341b082491dfe2624250842b07d21fac2508413021a041c1528365192a326c2f089dc89070b94209442b84920f4c3f5810515122a2c2418412873f00d412785230a563b0c29681ad034a2ff408e86510c260ea4357832c849f093c01a887d034a07d42e785b70a22197c2c98c0b0df501360f5804d12e907ae28f81ea849f00d40d281a90a4614ac0fa890a83a306a42d38bec806b093c5588035085607441cf43879c46386c1c38cf683a3093c215849b0732114414f8657006a168c0db84128393074458b8cb1039236720e8cdbd03a236322e6ccb11b520dbc6d145a390b617cc520442b849e3d0c01a85bd0cba093c4dd85a30b9a17d432a8451026e00d42ff85f7061e06b43b3828d062a0fb426689df0f8205c4215465d806a16f412785a30bea19542288137131117d61278035097e12ec32785030c1e1a822e6c5a30bf200d22d1c035049e126c2c185a308a2173224dc24f093600d22d1c24f006a0c3c6d389bb051a126c2c18451026e0c543e5810b007615f4291864515b9126e2c184be849f1964127439f84e2187c1cf424f849e126c2bdc2730c2a193c2d1449b849e00d405d8175023a195413481370d421fb426e424f8cb2093a243c57b198d093e24d84870cae09c4310861b0c2a093c0ba82690972286c209424f890e00d432b8277019209c412c849b0ace09142f985f5036e19740ba824f04d21a445968a408d230c24346c1cb038632c232ec48716d518e675f8afa890f126c2438175097209a401a85cd9b4e104a243c49b090e168e75f817509722bea127c753049d121e3a984868aa7188c2898690890f00d412285531b4e126c2b3824f91de05d4187811d04d20a3418a89df114a214c4eb89d5049e0bbc2434553806a17d429685530be60f945b7866f1ed20f4c0ba84dc8af7372c1bd8dd48aa700d429685f5023a128224dc583006900860e381cb0041124e26381d90f990dce1b98cc506d633021b9c373070a3732209c413038e072c6704413998e07646de4315862a09fc13d8d6a862b1c9c6e14309998e373c1b78dd4831b19f41844035806a0c2433e8034811324fc5928be1161d00f64418aae806b00d432b80891d2a)) (q (ReplayFast.packedGroup 6 0xa7c1cb4105820a09dc03481750e1623642208454820b3a545114069820a01a430d827104e6001c0d48eff02f21b4c77b806a820b001c0bc8ec7010201a430d827104e606a430786191dfe2c041f2857a80d30414003806918263afc32b811f0c86095446884c50a01047e03482551826195c1cc800680d301a40a585bf03c6047c1f6894e84570c94161885c8043008424941e3823e01a41f281e304ee09cc7b4837707be0f4a0f1c14b048a01a42df811f0f3a078c1ef83e507a614b41bc41e38296047c03485bf04e2187c1bb85368297047c034814b07be078c139861f06ee16146a141e383c600ec1f2822b063a06945fe817884570f4c0d48efe83c71614138861f06ee350a0a5c11f000e0d7424f811f03c601a4003814b0c7e09920a5c27106ee1e4208fc1e300d2001c08f822b02960c42115c06903c6047c2df800704b23da411582730c42185412d888f0812126c1f38c850a5a0f4a115c1e3023e01a42df8259064e18441d9800704b200ec0d28bfd067e08aa1d9c26f000e39b4237432783c6001c12c826584de39a42a986230176026426184de84b3001c13b82710c4218542bd414b960616fc24483ef129d047e08f814b176e16140d481d68297047c2c2806904e2096c3f6411f800e078c08f825904e609c401d8687029600542eb848684b3001c31f86210c3e096c447857b093609dc34383ef0ac9047e00381e300d2047c12c8273007606940a5425980d2078c08f80070c3e096c2b0852d1cce08ae1d189fa823f001c31f82710c42096c08f888e829718fc137814b10fe02ec26183f883c701a4318806903c6135c2d0858501861fb20f1c007102e10fc5b24069800e01a432b8ebf1826095432181e31d8e07b45398add131a0a4c2a7868283c7001c034864304aa304c75f865703c6096411588d107d6130c56e898d1d1508ae00380690cae3afc60981e304b2095432183270456095456e898d0aad096612a89bd018619fa0f1c06918263afc32b800703c6234427a80690cae001c2638ebe83c7001c034825518263afc32b86f903c608ae6a080bb0455078e27a8255108106de0f181d30396362a034c069020b001c763817881371374372406980d2026c1d98b270b0a06da04dc069000e18fc04d827704e61a1c30f81050aba0fb42b0410584ee09cc0038687035a06a4283409b800e143c04d803b04de06941c3409b800e18fc1388621143604141d9809b01922c6c00381050c7e09c4310857a83c732bc0e18cc48137103c26182d317a60afc346809a836f09c41988259036d04161d981050b0a078c13b827304b614a20f1c3b3020a1614040800701aa030c33f81e304de138c13241e38b0a106420782711cce0d04752846103c60afa082c069010227f4082827704e6096c294827304ee001c1ed81ad0a0f169c3a1410580d2001c1d98105087f09bc420410584e20964003810506ba1112082c0c3000e18fc040841911d610fc12440698766041413b8507020a09dc3438007020a09cc30f8277076628d4761825b04b2188430a8593035a06a456b835d0a7a14b44fd8c3b01fe103c3a1859b03d604fc0348203958a2a441fd8ab480d3099c0348203039621622c9c007098623ac1ae81ad003504161d98a35020a164c06485070b0a001c13886210c2a187c56b8535063a15ea2c9c58503c206ec0ed4105946a001c08280bb0192164c1378e6910fd164e064827104b22ff41388621000e18fc1ae857b9cfe015423a4105800e18fc51a84c305a62f4c287809d15ba39a401d88eb020a1554209453d86ba1582294ce6716e219b42ac45078b0a2edc0ed45018986263426f8adc89eb095426189e2898f190c12a84c58832030c2a9449f84ee09cc12d8e668937122413986210c2a3d62244c0551cfe11da243c63f108e1592237c4c3131a11da1d9ca3507650dde5648b2c853b0afc04d81cb01360a7423782bd06ed11be3e181b10fe1026e04d848687671374350438980aa2f0c07a437d90860b4c09b437b9532391a1bcc3ed0bee0922082c1050a690dde57289e915d606c42634371899a16541bb837907120df41c18cf486cf0d9c29e837113b100d61d9803506d20dec70843b39c1e339c1b78e0c87330694287838788de24cc00d420399be32041018cd287032d74647437f8c7e270c23c437786f20e041bf83771a1d0e0667c83851c3d09461bd88f283030d7c1f841058c3e137c7728274800f0604082800704ee05bc7a14181820a001c06286a4820b001c0b9800702de041441d84ba820b001c082865507321944307861504e614ac39b41259af21d3c64c4105800e0414092833f019d0496082800702de20c42288137076614bc09281811d7d04960038105106209441c383b3007e05bc22881370a5e239c0928e9f01f20e021d9c105000e20c474f816f08a20e1c128865701f205cc564812507030ecc2078380870f001c082852d04ee05bc2948173014e04dc39b4105870e04141288007102205bc22881731d7e02fc3048379158e039468a81d9115e381a1c3c105000e20440b7845104a205cc42a80cf002e0a14304837907660e061c387e8820b001c408816f08a2041432b852b1d7e04dc0c0c737000d0416003881102e609a409b860d057e001c52380cf070220440b982690026215412884a107ca05cc03e8181020a) (q (ReplayFast.packedGroup 6 0x7ec197889d0cd207e40cd84010082048414182fb0246179c25c41218c8e048425c84128243190437880f109920dfc1f5812083f71894164869b06aa181c0eec4290566262a0cdc25f033504861c3801b0c420d7423c4115818e191c08a812100ba07742e2821b0cce14a20eec6470242017406381dc8243031c2018647024207262e2821b138e14a42e2821b09620c4c0fe412187b210040908403022a12a4063891308060f6421689c703f504862448403022a191c2de831115ee0a2c09081c90f46046c451845c8393057435083b9062606e40e443b9886e148422080b70245048608b812102ba1a84218843b0772187c22e428b8c1e184414586a108ba11043d1843b024512a620c84a90c8603c4347420d88321b0c50b820c891316f4522445b8ef21c7420c84a5041b2b9c06b41158c8e045422d85050419116e0638647022a01740eec913096601b41ec842d0c4a05bc35b81dd0ec61da425682c700da12242cb4115818e100c32381150b8a086c110845b0947161444e80391631116e0c78bcb05c70bf40fe41fb8d6e1c7c171845b0d3504563238403138e147c3238403138e12cc25184b903f6191c20189c70966128c25c850708ba187430b861f0c220ee418882fb022a0722283c6470806271c25984a309720f641d887a302460c4417d81c8894712cc06384030c8e128c28385c5043614a42e28495043514a62c289f703f912560c781fc85c70b8c24a45078c8e100c25984a30a0e147e2c280c712260f6421681f900fe1adc11f8201092b125434d4423884614ca283c647080612cc2518507098607ee1ec80db018e063c0fd807f02da1e7c6a381cf1a9d141e0c785bd09ba25fc54044a384ba0bf435e817889071c7c34d423f890608fa063c4030a22128c32f838d06820d2453189bd0966031c23bc3d9056611da282c05d0b09031e063865f08060e3425185b70a220d041a48b7f038b10dc33740c7976a191c2518585018e0f642598403176a191c1c684a30b0a144432f83410692298c4de85b70a0a1e8c2f78d2f056613b440181c48a0b14445da86470ec216120eec9c103b914060b782d289ff11ec16982690762310a27ac73507421db4271cc1b0519128e1ec84a309bf05bc20044a38b6e197c33784b309b9123e3c784a3091e218a245c48b0946252a26ac3d902ea131e3d782b3191913163218bc90da112ce1ec8175080112c67778220873b1aec1ce83a0890f0a9c243449397d2052a244c48905be0bac45e8837118217a445b4489935e122424985e91091127e26c8de710d22f5a24dc5c50a2a19fc03889a0892722441708934891324ec44b4487856624c2063c38d0876031a201c2b307b22a32065c4d100b61e8c02b84b30196112a177c2ef0805120e17682eb107d0bbe25182ef05da0bac3c442ef8f2e0bbc3c544778f56127444a42338efa2a8c24787e6801708cc00544738eda252221cc5850d4a020c21c446f836a0c043424461848e17ea1ecc65707b1117629a85370b7a161222ac2b9057a1f6a21fc5ef1a5d0b8e171857110bd10b62b38bb502e10b8e17082e3107d0d8e2da8362884f2b2c03388f8881b197c36e42a38f4e16a415144058b860de21fcc3670bda12821fbc62f08b90f6e28b8d20847b1f7c54187df0479032605d80c900350f6600382a887670ff4412423d847a23320ddc1bb176e317a06cc5b70376036440743a7869e13521ccc57915310b7616e88ed0b5e24621c4c4db0d990df62588eca86f30c1429b437796ee10b2193caf916120d3c54d42dd8b6616c45774107820e0b72192c34108890c161918b8c856b01e420641e7856a079a174c117051904c628f81310035096e32d8b4083c7078c46681e304b50b9e6fb84271a9906161818184858711ec33980a6857f035444c429f87ba0f6214ec5eb023e172c5c442778c261844196426f8c422862098ce2f026109965898bef1621047e08f8b4284b70ba441e42598cb6280a0face4b0905078e17782e710c106664728272831b0fb41f2819883132ef436b404d8eb601320a5c1f5144104c61d385de823f2cd42708b22820b0e8c19640d3969a2d042708b2a80d30bbc170878c800f0634034817301a6195c00380691d9e2fdc082811f14e63afc098864304aa15fc341830f051d04c60ac8ae2820b01a40698ebf017e001c56a865681a701a40b98069000e041430d8f4f04e609c4069811f1666160c0d48069020a186c139815904922b8a08fc4c306f9041603481050352171439b8276820b01a40038105188a0172082c069019e144c0098017000e39a441d8a231d8a095c49986230c76130c15f85850c121fb41b84069820a186c13881a9020a186c1388273007601a40038eff15c6069408f813107ca2dba098c60f0c3239f4098410580d205d400381050c8609546098ebf0cae052c14981890372143c6028adc8297001c0ba865704aa26341cb8527137904160348007020a052c0ba83890d4216f4282850309fe17ec1f68476829701a4082859d000e12ac122807f02ea27f41c484eb081610140a586a1034a140c26f8c7108e611dc13983e507da04345e9875d0539052e0348007020a13ac0ba838904e211cc28186a0820b04140d4824906222c0c034824902ea0c440828007095609bc01d887b034a0e642c2811f17a6173c1fb8304823f) (ReplayFast.packedGroup 6 0x116a0aec63d0c3a18844c740d182ba265c1a280d108950de612e82fd19b90d8e3bf894305da2172170c363113e0b844a1436385d60b7c46242d58bca0b542a341f583ea2d244e88ac286ab2b445708a2b10d6082c56d406980d21dec3c442fb861e17ea177cc49013211aa167c25f059b06d438342c9959a0f941b1419b8cbe066a055c42101550b163208a63051e0a440da8ef085871e8c09140cb8572032a145c0710515027e320825508ce263404f8c49052215442aa854f18d2092c0b142978d060a4a140c62f057229c2131c6a918f622aa11bc2fd090108ce2ec851c845316ec2ec83da841b0c046fd41f3942207cc33241b387de06ca0afc15f024d08061f183e9078907a635f81e883ef005c09d41c98baa1a52039c0731341066e28b8b7e832f0acc3d6419384a6065a0bbcef702ed06062bf822882db146c0cd415d883612620acc3430a7d053613187b88293197c2dd872081970acc4a940c78566255a050c61100fe03bc33f404180820f644e2407f8c3a185c49e406d8a6e06e41c840659dda064c0fe801505290106020847b018e100c32380a100ca01740b9806d0b8a2274280866706920d041628211132e0054164406d808211ec032864700ba05cc0638403085a01b40fc807f09b205bc44382c30c861b0c1a483410182298c4cb867f033610e203fc6470a0101960508041018e100c1ec864700fe1714122889d1dde1e8c06584ff00ca0b14607858505fa08da065c0a100fe191c12285c5113a3bbc063840301961c8433082c48197100c050807f048a191c2e2889d1dde031c5f48e9f073a268203fc0cb00fe05e2090c3490682231a08ac8e10b4a0fc2065c04100fe100c08a84a908ed01fe08a80a10492032c1ec840302ea134403f804108f616f4106848f0f42122c03380930cdd045602083d9098e010432381750dd50286020847b0142045426c81210b8a08840b78173110e0564361412189b2010423d80c70806191c0b78173110e0b0c3618349068203044638669167a23540ae4115818e100c32381150b8a08840e48b691dde08a208ac11502f2045402083d90806031c050847b02da116c3d0848f0916019c2d986b709a20bbc31281210292112c056814d0599048608a804107b2100c06380a108f605b422d87a1091e122c03386b700fe10b43238625024208cc2ed8585122234d469f832f0bc20eea090c115018e028426885bd00b604820b6c4d1074239545d58a170501045620180c7008211ec05081750c8e271c0b681f90302143c0cd8115113a0f0c336841b0eee112a08ac7a302290606323840308f612a421685db0b0a244443b820109da169448b8903157905b62de848909520c4457b816d0f4605741dc86a082db15042de83130a6e06e430e8bd90ea6111a050c0410c8e05b405085c50442086c06384030c8e271c24a8eef113902860208647014205b60b985008143191c20180c7008202841ec862502da2e844b78497143a094c4c282ce82db135402040a184ba0bf439a83a10b72028416986bd04d102860ba84510c860a5a020c0a10082031c201864700ba06040b681f70b8a199c44e834906822cf40b782c50422298c1648015132e130407982fb0012210217dc58508450b2624d801b18b6066c2c242c58b8a22743d1821f00ca161422b428b89b2003c068893683e30acc4d741818c8e028402e80c707b210b40fb85c5113a0cbc0b9818103e10a0e68581d31b5107c635b828303f60a2c16282df146228f451f8a2d03e22892162c98b12f6268c4ce81f112d90a2e4d782df14950a0e159858a8303191c050805d0806031c0fb85c5113a3a7c0b9840f0cc2097417e85a50506143c3208b6906f22eec262855103010a0e2e2889d17d206e42c282378722316a0fbc0a10082191c02e824882db05cc050c041018e100c050850f02da379c77787a303ee01962e2821f0a1e379c3208bdb068201944d08b3d16de07143af41f782da1714050850f1bce3bbc10f8403018e2fa474f81fd003e0e74428416d8142150412480408143010406384030c8e07dc0b685c5048a22742c28eef0692316c4fb821f0c2207f4050867e82db05b41ec8403018e07dc21682370d6e08fc2548282846f0bf439a83a10b72138a0fbc041018e100c32381f70b8a09142518585043e303c62d84570c2218020fbc3d9080205d41ec81f7047e010411b80c7085a189435b828b12261a6c162862d185a12b45a185ab16a10a2e0fb80c705160f64201842d0b7a063c29b861f15021c7c35b823f11361a6a145c16d03ee031c35b8be907b2010411f8403085a06e418789e50507226c24141f7818e100c323873503ee2fa428a845c8293235408ac50f0b4a05740a481f90335010602083d909bd010608a850f008217141108eef1bcd019633081ef149d010602083d90806031c08a850f152a08fc2a08913085a191c35b84b300ca227433681f903360a0c2c884008507189434d862f11d22c842788aa680cb0454020816d06920d0420180c70a1e2a5453181f9027a066c3bb801b1ca601920b6c3d9080104863378b3d02b90106201811507b2031c54a823f0a82244c21686470c4a1adc259869b0c0e0c440fc807f024201045e0816d1236237c278890e824302b473f856902da23ea020c07f0806143c3238541085a0f6448986b7047e))))) (q (q (q (ReplayFast.packedGroup 6 0xf8479083d2832b03c4321807f0b7a14dc1a3833f10660fbc20482fa832316f4617814b0a8100de41a814b0d061c1c4f28a63006e0c3c201414b868e128c2968a29035d03ce31084c91502064436f4089855600a402e80d309da12e4134808901e635cc0cf8d5d087a36b2044c02901a613b425c826918da16f40a580890c8230bc2be850f0a823a7c31a8304811300a402e84ed097209a423b80d30b7a065404481771b59052e014805d09da12e4134847701a631b42de819301121904617850f0a82128c2a48304811311dc13484b909da034c0ca814b1b5a022421e8209072237bc0f283b6832b13b406981d503a6070c1bf8d131bb61e8c6084193846e064c1d289b8832716f45da8dad039e070c702843f1bb5057e05880db031502f601480bd0952057205ec0290d3a00a40ab80d309da057402e84630c52096c05e815f090a240456885b307ea13da0afc1570052017423b80d309da057405e84630c52096c0af88cb0ee2161c38c83f506a9057e0ab802900ba11dc0af81838c8215f4272415f82ae00a406984ed02be05de28885bd0eae1b7a0afc38d06921d543b68057049d02f605e867d02a21f120aec2b1104d055e014806f16b5052e47c8901107a064c462406f80de0acc4d1806f00520acc3128401029622840ab83950d39055e2d885790bfa132c1d9414b90062f9c76c41158fea0ac44bc406f80522d34014806f022a052c2d8891c8297096c1fe86b10af217740a5823d16721bfa0a5c25b0d6215e40a583b305d626d20a5c25b113e23e424b8907082a206c0b7883c822b15e42ee814b0b62096c08a414b913e0ac43d4406f80de03de0148b4c80df15e42ee802907fa01bc156824d047a2ce407985b10256103c55585b101ed04ae61589ac81ef096c06984ed18621bfa079c481113d01be03784a9005215e41fe85dd00de096c06984ed01e619040b789f3027a0b8407b86290d262f8c4a1812b109903de1fe857901ee121448085b1076503de27985870e5616c438d883d1202241c10588c481e71614720840f07be0d0c05e867d105501be1fe85dd005203cc01483fd0af2177412d80f700de0b7408ac9b50c520efa037c50f18aa0b8420c85dd0b86135c5b286c111ae19f47b6883503362dfc482810100de071c37f40f787fa15e42ee858501ee0b742078c67077e26d207bc58506862d943c885cf1eda1252079c0a70982034c27681471c7a0d0c124805b07be1a2468940a98ad60b52014c0a90052296c155896c815300a405480e1087102a6014844101523b1c0798029022a03dc2d888cf0556228208ac491090a10ea07bc0f707fa15e415582411006055a07bc2d907fa1c3c53882f714e9013e02788e10a6103ce3c280a9805210c203ec00f002e03cc18088328053117c070807d00523b2c31e837902de29cc5e081171d8e20d41b0852d0a56148c42285670d060ba41a884c908da097c2c4814b12ea12b411f847b1aaa02540f583f307ba008418d8b470d6e1d1a04ac5d10e8a38240e38de2805329cc03e852d0a56148c2a488351e860f0413c868301521d240bc81410f7a05dc3ab8a2112ea00a41d58021135e0ac4410402989b618345c989b70252046477d8101011a018c09680e904ca174427383390666060c04a802881531a0c539852b0a923b2c25380a91b7e3ca433d817880fb03841e2816f04920f1407b83c1022a3b2c5e0831102ba183420785db097618f40ca832b00fe15b429b81410cda11940af807c88cb058406e815f8022057a195c46508d20e7419583f0832b3b2c5e08be902bf06e41d0415d82be03ea08ac5b712720e34288849281ef0f141ec849b07823b2c5e085db094e18f427680f700fe1b0420781150a6e19a41ed814102ba10d40ca83a082bb136461c8aad1f6e057207bc7b7170603da24dc65f09360e321e2c24902f23b2c08b83110c7a0de44228ec7098a176c26381630789131e7658bc10741131631e807f0cbe16dc51083c509923092259c0db096302bc07443b981b602bc1dd42e985d23b2a127c3b910e2093a1e2c1b90d4e06521ddc3bb078912b6313862912fa26bc4c0898713060b544af44a3867e0d1c531449b9d9629cc29084998c7a0d24219834116c112562ed8459169e19f468d448f8fea0adc530448b919a0adc3d4448995060adc41144838bb6120a177c64105dd120e22c8e0a811302245248881164a064c58744818556233223bc2fd09ea19044f94463975a3192164c8f9016a20f211bc6410591079e12e82370e6a0bf4320876d03cd11764d882b110450efe158882313561ea2129c253077d116e4c582b11001112e3288113052f095414b44419256268a21dc97d0556299221cc9b305562a1221bc7b1056e2532218ca790f760adc4ad442d90260ac44cf442989da0542032c6e500ee39dc4848ebb00c9107620e82b705561eca20ec95105621f5a0f0c1e1083706e45ff846a853f0a7c207440388121b141e943db8c7a00540dc86f087b311b43de43c59a8a076464343c393f6006a1ddc1cf03a632221dcc87119650e861d08b53105a328a1d0c1cf0386074c65d439d88c602da1c8c4ed031508761308b8e8317034c6ae4155843a08840c582e2828f13b4069840f03ea029c2608e3c81ef136447880f70f6e10740a38c38815302a40aa437f89da034c721434582e6) (ReplayFast.packedGroup 6 0x12e401582690052171456f40518c820c7418f82c3007e14b451d8289050e000c191403f881e01043d18050806700a42e28033178a1e5404e889d0cfa04da019c40f0052171401f81ab113a0104019805183ea0a0a01fc01b069603bc569889c807b100401b402b8026143c320845f001a00a413484b9007a00fc01581a304be074c3d18137080900ae01480130a1e003422f8a6d005613b425c826900ae01440ca886c80a313b4069886c80570034009803d08be12e401485c50a1e09a401f879514da006c19f828503022b4c07182330ace0eb432082870aa2155433e813708ee13b43a08a071dda104401581951a26388471683f706d201ba015c4ed01a6062c6898e211bde38b47228e3700560da42c7833a807f143c32080ef15d219f43d18790807b117c0af4021861e08ba00cc1d30b8a01b2009c03f001a00a42e281ff007a004c289801904d212e42c282850a62316c37d867d081e161407f83711dde2a6469e8d151c7e014471c4019801a00f400c803f005217145398ecb0042103c0dc82e9012a14b45e082e90026026c1f284dd00f62a4c337409b89da13743378151102a1d1204ac0130032171469b809b05c500867658bc10c7a00a42e2803d0a260cfc29b8683007e3b2c539856705d2045c14984ed08f6006418783a304de0d341ef83ed021a0b8c04a80210162046c27684fb0e5a101c1c78acf053a072c6ec402180422d5a08dc3fd016300845a3403d807e003401485c5007a1614058803906962f540d740398b0a27dc2e281ab113a2ed429981b90072184430089a0816316144fb84b904d217140e780ef084602c40ee81b902360c3c20941dd8d060a320e7c9f7003606ac35140b195a6108a01ec361007e0034014863d1d960de405881af002206ac0e785c50372103c1c689a11dd206dc207803d0405073e2e28011038b06ac01c801f10a106be1a581ae816318f47658379005201d408e80b080eb171400881ab068e01d40c940b18c7a00a453180b1035f074c0cdc01b0372266a058c4ed14e614b43d180b101d303a40a8880d01f502c653985210a5a18f41ed8404807f003401485c509760b940588ecb0026161402c804f007e00da0afc525097a13b4200815e8163036c25d82e506c23b2c2c28ad9007e02c46af8d5319220dd454c403f826e3b2c2c2803f13121332006c00d095205e20c9c38d134106463218a6315e2006a0c1c5c50b0a27dc5b88079003606e40bd40798b8a06ac1a4889c801b00a40c98191001a1b9c207850f17b6060c27685c500ae066c03d81c503a606bc3c0835b09421d1403c81dc838b143c5ed83410b4a07145268b7e838b171430c81c4820b0d6c082400d8052064c2878bdb0322171408e819b07fe01ec00681cf058900360c8811d005217140c9850f17b6066c006855883bb103c0fa8d0d1c3a38a41b48ac68337190432f82290bb206d434583a9149d064e0c180290322064c0cd41d38b8a14540d18536839f0c3c0aa41af8c3a2f6c729419b8dce13b42e28585081e27dc5b8804f0eee066c2ed83ab07e1066e2e28b7113ee14442e78bdb1de20b0a0c9c183005206442c28192832b0acc401419393ee17145b8877708ee045c09e84230356394c34c801a8323060c01485c509da063c0c886410982029c63682f11c86064c27c8041028d064e2878bdb0a5a068c52782050de506460c1818f032213b42c280a70aee390c07281468323060c260418f953a034a0c6c7c90562200a08fc5db09da05440b485eb09c2047c2e58b3a830718f4422817882f7190c10e4123824602e40bd414b866a0c3207bc343093d00a6014814b080203da0bbc43705620aac3ea40f781ee00a601484310ce21a720aec54101e2170c3c88b69068e128c38381b50aaa1f820abc919110a2724577414b82ea00a207bc02902ea03da055c261015503de01b802902e600a43388ecb14e603841be8bc10a0612cc1ec8543077103ce1588976817b12946f6403782ba26d2014c037005201e6159896c80df0acc4b04029806e00a4563403f8dc625b201bc037166e00dc24e80e5005200fc037869d08020e5426584a900f21adc05e869b03f618b41978c2f15d901e601b803f00de1004254802900ba16f434e839501e212740728237031a01e40a586d9082218842648a810d060c4c1978aed13821d8c38281dc818f0ae4063406f806e01bc044c2b3136500fe014869d0052022402e803f006e1274072847702ae03cc07b41578c4a1c7c3258763047e199416380bd817a1d2a079c037011203cc24e82b30052017423b84ed0972200c0c940f3806e039424e8089007e1c7c014805d08ee08fc332869b01e6226c07bc037008200a402e847702ed03ce044802900ba16f426b834307fe1e741e340bd8b5a07c2044c06f006e12742f580e511d2142a01bc03701ed00fe3208c2f0afa1504528803f180500de01489b500521a740ab802900ba11dc05e80890562209c01b847100f314440c1817700f2063c1f386d680f316f40bb818d031e28ba01bc02902ae02f4044805d056211dc41385bd032203cc01b80f10c86064403f805d0b7a14dc3d1834709460cfc4198a8103f20054204830f00f21e542fd83bb07da0b241358c770eb207641b78d9881e701740a580f10c86064403f85bd021a03cc36c414b832216f40ca814b07ce)) (q (ReplayFast.packedGroup 6 0x15b4090803e806b157c036402b803a00a42e28ad913ee004c15685f9002200e40c1806f09860b4c2988c5b11862fcc00d841f050a0c7420780330db20dc471f81b302690076014801300221714006805d0b0a143c00e81d30ac606ac7a1802b081e00cc01a813309860b4c2b68d0b01ba006c6ab835d0212128403f4035805200342e280110026017400e8563035600ac7a181d30b0a143c26c85c70182006c1ae89fb006a0e1c321880707ce1ed201ac40f026600ce08382bd03e900ae03b84db053e2d8a00ec013001a00a402e85850a1e004429688d5003a010420781f5026615b40908be9007d00762e284db09f2130c1698a5480270044321864f00223b1c21880290026074c2bf800d002207b407081431d960f040dc802b02f6050402881ab0a46006c20f801d0066031c3f1403382f61d247a1840f014204cc01a80b702061fbc3fd833500c90076008802903a617140dc817b001a0f0402881ab0036107c0f687491e8606740708ecb0056103c23d803300e204cc00e80b702061faa00ec13302f6006c0a181ff051a0c442f88469009a27ec1f485d11a22356c00e8d3a80e3041c417897105ae01c416f825280e3259c4b44033802200a40e981b902f600341e080510356006c20f81ed0e923d0c0a080e11d9600ac2078643028600cc0998035016e0d6420f871313f5019667a81cb1b9100d61838279051a0c44234820f006a2efc03280ed045a2c7c1c040659aa208b46c2405183a6171429b80ab00e201ba009c431002200340f680290a5a004c2bf8be903722354070806501420142063c2b112c9028608382b1111a10b2032c1b900a2041c01982b112d9014620781b68067041c1fe83f501e5004e1e084db00c90046008869d08be03440088029001a01444fb80a101be00cc06580130b8a013c3fb834f00ba1c243fb814d07ea031c207856b1c5500ce2e284db180200ca050c5c50a7214c40d580a081bf29cc028c00d0a0a18f4328802901a203a406f801103a606e431e805106a103a6014800d01a2038431e80110b8a14b423985c506a2186c1e7821281bf003428280d10052037c31e86510b8a045c608828c81bf0384068801100521714296847305d103460088430814f074c2e2821b071a0b8a00ec10900390046006816f00210256085807f832e1fa2008c00d002201fc014809500ba10040a3409583ce09a425c807500b204dc306407f801a05bc00680110052017405384c1031e13b403f840f028e38f415e810680ff136469980d0802300a42e2800d02de3b2c0f384bb051601640c684290cf50036006801101c21a72009cb0713210046009825f005227dc006801100fe0ab4166858480ff190c12f89f7034617142bf847300fe1efa008c0290026097c0d1800d002219040da816d00ff0a3c0f783008023004c01489f70b0a18f43288029002627dc2c2863d03a6097c28a80150022003403f8be908661e1424c840d083a016408f817680ff00a400989f703a6097c0d18515002a004469980df0b0a18f425d87a31aaa03a4202401380fe1904009800d005203bc078811b0ca61c2404a840f095205343fb810507620b0a04ac6410ca603c428785c502ba0cf456985750f2a02543d18122823700340778013095e1a72082c92d0e1a0b02077c00d00fe190407786530d3903be077807f08be12e2077c013001a1e1434e40cb8196269c53d407f801a01fc34e40c7818e09b2076c251193d02ae2e2819280ff3b2c009863d001a045c0dc8293051a014612e830080670cfc1a3819a802710c4006c029001a17e4122857d0026068c0e9873d0f461db41d04013805200345e585c50026008417182451175004e2fc857d179606e417e824501c2171420480750d2a015c1f785d507da29141718eab0e7a14b4291801302f60f0a009c269097216641fc8744801b00a40068051006601fc0288013001a00a4076845f0b8a03bc44e80f10a1e117c055841f06ba0cb41f386d8815706ac2e2801b10662bd405540ef8b8a07141ca845f0c860d2c20f835d0db203bc296856e81df3a7c5de850f0b8a3bbc1f787fe81db003406d807f0a1e117c028801300521714261803f113a06ac04d841f06ba23f41f3832c807f130c16986430052171446a8e9f007e04dc0d5852d0cea006c363835d0e520a1c23a40e388021162058c401104d01fe028800d005200cc02880130c86003401485c5037205e476380f113ca161401c807f09921bec0d78531063a1b6c0d980ab85c6008204dca630036179c77380aa80df187430b8513032100660d5807505fa0062028c013001a00a40288179059e03c407f80510a1e29b404d833f00de230c00d409b80a2143c22f85c5113a025420f8104812b1714287853101e229b453188330e0e0e1c2a8866b02c608541e3406f8a1e29b429d8643089a09e419f84a300360e1c21087331d0604bc61180ed044e0d7c355812d0daa0c641ab405180a20e5476380750b0a27dc1428a6315010146028858500db130c14288c3039d014632185c51d960f0403a80590056145412f81d300a2303c627829309660e72028c3cd096639da015c075037205ec00d867f067e0e8c1ac89fa80270034014802b002600ce5f481d2802700ac014801308be143c320800d0b8a09a425c803d006615d4028889d15a63a14009800d08be) (ReplayFast.packedGroup 6 0x3412a801905de06d401086570076007422f86a500221cec04e86c906420d9c01582b9158d008600e800d0026095400c82ef036a117c3528011005209342a880210c3219ac09b87f908a207442214021801a0954009801905de15440da80290022190439d8649013e195c067852b06521a2c0a7830104aa1d4c148401d80220034009825500320bbc0da845f0d4a00a4126864108f612fc5fb80d501861114192843507aa086420680270cca049c2b3823d050200ca009c01d001a004c0088ecf08a9007600680131d9e195c12a8ebf017e0ebc31e805d001a004c767865704aa3afc05f83af0c7a2fdc228800d00263b3c32b82551d7e02fc1d7863d002200a45fb823d049a12fc7a1858500ca338470388e115320dd47014013801a0064056800700a2004c072871f0082016a009c051001a001c014801d002630ec0ce802100ce01a42de803904b600fc4b1803711f208ec036403f801a00a401080070026014400e8019034a095402688cb06ca00fc58a404d801a00a401080070026014400e819d00ce01a400c804d0d0601c412380739e3a104a038c5bd0052001c01c81a50192044c14b83a904ed01b6565886f11f20c9c2138b97139101a62c2824d047a173c24185db08b21ab454c8c370af2055a033c00d003a06b400c80290042004c0038051009a02ec33f81a5015a0954296852f0df601a403381e304b60cbc58a81890c4e0ddc46586ee80cf019c1b24069800e093440540678baa1ae2026cc3b116a114425f8f4309160d84026848e80a30034003801d0032069401080cd064a11540d28255019a106c30780070052014463c80658b0a093411e84890b9e0e642414051800e03340bf4033857a0a8c034869a80270064006801d035a0694010802900a200cc00980bb01921fb419f8585056a003400e81a5003200840288033000e0a0407280ad04d2016e32587630e0a098c15c8a6a80270394003825503c2114425f8f430c1e05fc2ce824d0b0a004a019c00d0042006400e81a5035a014400380ad0052095401980bb01921fb419f858500b622cc48e84b904d22a1c11d83650a3a13b406985ef1c09016e09886fd056a1dd40f1891d04d22d6458a85ad0ad100ce003825503c212fc307817f0b3a00ca028c5c304aa033426b8c010835013602682b70fd2202440c8793069e019c69c404d80561f6453d8bcf14dd010615c879a806f189c020804d08fe219c01b88dc809b21cc01b890080832b4423f8a8e807f1dd416d8b2b158e052c579403987be0fb4230403784762722019c58508a2093411e84890732381a015c7d314b100a60d486568043003400c863d004209540f0844b0cad008631e8255055e3afc20d81a50cad007632b800c80333afc00640139c0e076468a4011800e003600680110ce21a7400681750023003400984ab055a05cc0068013095600a42e2801100322da40d582ad15b227dc2878477003a036c04d841f06ba146401983ef11f90066009800d09560ab40b98011001a004c255857d055a00a42e2850f08ee006406d80210056074c2b181ab1e86026c20f835d006613ac47e403381b617142588888805714b402080368043036c2e284d300ea19bc02c84b08033171405e83970ef21c740a4852d01ae00540394013801a004c53982ad02e600340098a730022190401485c50a1e14c45288b6903560ab40f38ad9003a114425f80db003204dc33a8287021626241b8807e803b1714287853102921c842af84570b4a0072009c011001a15fc1568173002215fc1568029001a17140f981e70afa143c320801308a212fc06d80190042158c0d58f43026e00cc0158641061e01ec1148154806715f42b18f43026e143c32085551312224c250809480430cbc296804108ba045437e83630b5e1dbc22d40198b8a134c03a88d30cdd004e15685c503ce15f432084d102921c8403c86190026006469b852d089208141d5801d8042000a00cc61b1dea07f400a846a8027186c2e2864109f20d0c1ff80d705de0f1c04c8551042a058c1484011801a00a42e2801109560ab400989f715b217e40dc803902f601bc00d8531083e0c7418f8173068a190c00c84b30cde02dc23c84fd08e90066001866f1cda140c4ca40138b8a12ac2c2805d1796091423b805b027a13ac2058a4503921a540aa83ed003209142ee83070b8a07fc29687830e7a19bc3b68c2300c63bec080812702a2059c78582250485004601485c5001a00444fb8ad9009e29cc15685f9007206e4009801d08a212fc01f8173006500fe2e7836701c6176c1bd403395b229cc58c86c7055a3a7c29380330c2a0a5401ac30f03b500ce06d8a7308a212fc09b802b016e042c058402b91260a3200ec1490e42038c2ed8168802729cc15685f90b8a134c0ac80310cde114425f80e30bb631ba008c0290b8a003400882ad0b0a01745e58245081629140e4869502aa0fbc0098019814e19dc5f840138a4214b47778c410d8212fa008c00d002205cc2184011886200341be863d0ca200a42e283c10026074c0dc8019003a3d0c008401d83a6171429b80ab0c3e01ec007846a803318f4328837d09a639dc00c8e830965004e2e2837d0c7a194446a801189662222006c00d0022004c0b7869c802300a400e89f700260ab42fc80110b8a2b64015850f0a6200d420780330266))) (q (q (ReplayFast.packedGroup 6 0x1bb438180ad0ca2184c76586550c2a09cc00f805f00ae018422388e10a12167c20780270a5a06f43d1802103860102030c29b12f9015e3288615015a09cc00f805f00c23b2c38186510c2602b40de85090dda13b400f861504e606c414d89a31006015c6ed40618536262a02fc05d0caa160c3288615015a09cc376899300be268c23e89b312da0ff44aa8a3680bf194430a80ad04e610940b98175015d017614d801e80b705d44d1401f8caa160c3288615015a09cc76589310c521bb44fc8613141a017442b80b505da27c4284859f140a27ac00f825900b616bc27b405d8ca2185405682731d9624c430988a902de02cc4f8405b89c2280a02cc059038e072c64a4059992607646b14057890a00ca029c0070f75011e0068486808b00343a84043811226c200ec01d19de072c6e2403f8b6204aa018c67d1d29006600c8007007900be0068a0e80530034012c2b11261007e4f583fb1419006e00a800d0f95005600682b7139d00261818009002a3c742098055062a092c37a82a91399005600480731e3a0adc00a83030012006c3e880bb00aa031409f801f004a331c0ef8f951bb900960e681cb1f2a345200fc0250386072c6588ca11ed2007c641402585420adc6ea8cc71b023594047804303be017c0b282271bba30d46d082351bbd007e0b2805f05420adc11881cb1932342c04b808b0089006e6e181cb19d9005618186971d2a297c00480731d85002e52f805080130024631860280131c0c0de4005801a001400489ee800b00145334009800e0a6c4c04005854227ba001c61714da0054773865f0cc217140018c5b117e14c40ce81a9065e00147b4820707963ba438081270266020c2f1802906da0e0c09683eb099e2bf451c8879085e2662002c0570c2e183c32f808316020e4c1f283bd02d604cc1f4836d0bee156c2e881688007197c330800302b6198432f80031dda005430d86170c1e18641d685c503fe014c3d18c2301f6040402380050442024c5b78025077a0fa43c3813302d2059c00540058cc2197c77681010422070409340038c2e29b432f80150b8a000c10f8739005e081c00440038cd6171429680030c0a1a02001c52d002a0eb40ff8f6900360f7433e83e1000604a46118119025e05441f18163062e0e6c00281010dee163c0f4401b8b8a19ac29683d100363ba41f481688037171400a8f690b9217ec00d81630cfa308c08c8127010a04cc16584e8803719ac29685c507a20f941c980151ed20eb477485c90c1e185c2b28efb1dce018c3308c23024e04cc0b581010036178417c85451485006e40a80910265005626d8031002a01dc26d85c5003e2d8c1eb833f007e058402c801b027219e41f488b904962fac02e4059821e212a01fc03f003e2d8c19f80b9039e10ac01f801f16c60cfc05c805a803f005402c8061003e160c425406180c2073c01f801500ee136c05c816102720c041ee80030c19016626d805d002a01dc2e2824b00b222e2030c33f07ba27fa01fc07700c200fc00a824b117203ac3984061802a05f202dc0150036212a01fc01500ba160c0df817c802b00fc00a801f8a5a0e2200ac4db00ee03dc2e2816f0cde186430786170c36007c7b3827100a600545198160807f136c2e286cf02de24e426d85c51e86016c45c82450cde08043078617010605a4004864f07ca156c01f405b80ee136c2e2820f00b303ac33740538a6e19a4311405184ae0612026c29b054a1ec2008c01111c20d841ef801701f20492024c7650e2101061b98308807f05c422c403b8d7226ba01bc00d13c100ce019800712da003414d89e0806700344f082a114b500ae6db81cb19ad00a600689dd0052295c003829b12d100a6014829912d100a60038a57001a0a844ee4027804e2584006829b13a9009e006800714a60a844ea40218b9a31841c2836b1955006e0d581a3003500760e681df1979006600682ba80270034154401180a60d82006c0110026006430b800d0afa1c92006c00d04aa004432180190cae185c139803b0026198400e80590cd606940108027000e29fc014824d024e08f40728083013e02fc067835d1dc2023429689fb1e5a04b4024865f03f20464111806104f20c04042830b02ca3dfc11c4027864a129415f4021801a004400980190c86095413986570076198400e8a7f00b200841698a148043003400880190cc200740038bf702fd007600383010da500660098011001a143c1688656802700440068337001a00a40088ebf0026198432f81f9000e195c01d8059003203840d2866b00fa01742338325057e12940bf4019849a046409380190616021477f806a8033197c33083b48027003400886571826069403782d08023004c008857d1746004c0068255002230bc39d832104e5004600c8011001a00a412680130c820074767802114fe195c015867d024e08f40728027010500ae320825518920a3c088879d00d5009e32b80cd049a154433e8163024e114c11e8113008204da010c0130c82003412a801d0032004439d802701920c8c76787170052008432b85cf1d3a1d4c1064027834a3a542374021802200340098019003a095476780c90e2e0ca401087531891008632b82550052154435c8e9d06020d4a00ec013001a00640088029049a1a9422f8021003a020c09380e50479007600986410a1e) (ReplayFast.packedGroup 5 0xa8401e800d0b7a0024009801512b216042c18c4712a606f44a6804f074e251a00ac005054e00241508a87002600242de8005054200342c08583188e06f443e803914b629f41d38a708027002400282a505421f6a004c005054a00f402980070049001601b8005001a006400380150f96004c35984ab115a12dc02289f90c2a27c423f800904e50066006803d12610016006803d12620064002800d000e005450687cb0b0228242b985bd0b06193c62381bd009e18444fc8b5f069e37440e587a31a090066017801900250016002801b0033001c014801880370014009802e800b003401e800500360114498401b8042006a002c00d000a1f2c0108014800b003400f847b000a124423f86ed13e9001600f847b001a001424286ed13d9008601e8579001a30640038011125e008423d87bb1d8e00ec4948927069e01041c58924808b211406687228083003400f88a71261007e7638c19001a27e400689f1003e0034504401f801a28141fe8a3709c2007a01ec2ab001a00f414d89ce807b0a6c1588267001a00943e5403b896a0042012c02500220104014c047004a00440174025807a12dc0148ec70ace11ec00f8033008a0a6c4d18993053630644d4863709c2105c0d8834f004a3b341c9871505ea15342a585c90a1a00ea022c029007a160c25b847b00663b1c00f800d140a00344fc8c1909c2105c006804507fa13cc396844f1d9a2822022c00d141900a60068029095e011c022829b141d011601484af008e26d2014c029007b0104006803d1261010614d82a7136900f61598a0e8053007c00684b71aaa00f4014880305362322014c041039a070c0148db2808337840ea81df1b1e19f4664403d9d6600340de40298cfa0e7a00fc00d1406007c14d899c803f001c1508a74801f04f409d800f003d009e01e8007008900962708e4f082e18cc1a7848518e9008600682a50049007e30581f7030d004632a8583000e009c7658931004e00443dd802900421c0c3768ecb132625b40d8805b069e121405489af021a03646e740118042007c38186ed1d9603fc019804d01fe039c1a7848d002235d46038d528053001c4d980278536009c76586f51419009e14d80271d96099c01481750f95009e01086ed1d9627e432a8033069e1c0c02088e10a5a1774328860f140a0ff42428da31c4e067c01388b080830a6c3768ecb13f2099c01086510c261c0c019834f008200a43e58175140a02a4505810d01b20e346e781cb0cfa3402020c48508fe281434f89f0804f103c1e48e76804300843818ecb05362822010c0070e0626a200fc6510c2a1c0c0568273003e01744d4401f8dea)) (q (ReplayFast.packedGroup 4 0x233411e840f007d003e00282a5007a1eec0128005054200f44ad4003800a0a8401e80a30132000c13a895b0132000c05182750031000e04c80a50146005c000800f04e6004429186230cbe000c5824011800a0a9401e87bb05420044012869c80231934008895a801f02642c6400b8026093400282a7001a0bcc11e802a80030014000827f03860734006800b066200b46b0400b800a0a8401e800912b60024002800104fe071c0e6800d001e002c0a281db0e5e35a2007c009000a000413d81c7039a004c1258df88003004c00282a5007a003400a804b0002077c49081db0036012402a8d7b1a9600740ff8217042a19bc69680870046360c0a9800e803b0054009804b03ad006e00d8015009600d200dc00d06060054025892103b6004c126820f000a0a9c150803d001a007400d895900a20bca00dc0150096007400281df0092076c009824d12420a94150803d0036256a00ac005054200f4004895b002a332c006802d001200546658005001a012401882fe80330014152803d004a1eea00ac013000a0a9c01e8015003200540038005054e004c1508a9f1505005600a8013000a0a8401985791509006e107800d0342069c02887d1188e309c5fe40198e7e010a00ac013007a3acc01980070ae615e44d2400b80160bfa009c005054e) (q (ReplayFast.packedGroup 3 0x1c00282a705422a1c000800d001e30640dd4001800a0a9401e80030f7600940004003800e0006000800d060500060048005054200f44ad80010006066478e8016800700245e08014800300141538009054200040098a83002229a4001800d00160c5400b8f1d0f463b0c52382f3049a08f4173401780120056009824b0029002e00282a7004e002408e8bc11d861b8400540158006001402c827f04fa005a001c003001a005407a4017997a07646db4015802a000c763800d01f900560078007000a0a9c1508a8680230014153802709de0014153802701023ae42b38013054229dc01983fd109e229c41d822b049a) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31393 : (runProg 6 (evenMask 217) (s31393,get4 s31393 0) p31393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h63 h64 h80 h84 h94 h100 h103 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s31393 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4867 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R Z5486 u109 109),Z1077,Z1077⟩,⟨(R Z2052 u39 39),Z6416,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2935 57),Z7713,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z298 u69 69),Z5052,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1358,(R (R Z5649 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2245,Z6726,Z2245,Z2245⟩,Z3333⟩,⟨⟨Z548,Z5283,Z548,Z548⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z5767 u63 63) u109 109) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨(R u80 Z2487 80),Z6865,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3690⟩,⟨⟨Z811,Z5375,Z811,Z811⟩,⟨Z1834,Z6012,Z1834,Z1834⟩,⟨Z2697,Z7328,Z2697,Z2697⟩,Z4197⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4900 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u94 94),(R Z5529 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2125 121),Z6492,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z7812,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5207 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z5676 u100 100),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2261,Z6775,Z2261,Z2261⟩,Z3415⟩,⟨⟨(R u80 Z590 80),Z5314,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u65 Z1694 65),(R (R Z5801 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2589 114),Z6912,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3739⟩,⟨⟨Z895,Z5401,Z895,Z895⟩,⟨(R Z1897 u39 39),Z6100,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2767,Z7547,Z2767,Z2767⟩,Z4775⟩⟩,⟨⟨⟨Z87,Z4938,Z87,Z87⟩,⟨(R u20 Z1200 20),Z5577,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2180,Z6584,Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z7846,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,Z5231,Z473,Z473⟩,⟨Z1449,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1449,Z1449⟩,⟨(R Z2293 u100 100),Z6811,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3531⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5337,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u114 Z1746 114),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2625,Z7048,Z2625,Z2625⟩,Z3806⟩,⟨⟨(R u20 Z971 20),Z5426,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1954,Z6200,Z1954,Z1954⟩,⟨(R u126 Z2813 126),Z7587,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4989,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z5606,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,Z6672,Z2217,Z2217⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z492,Z5258,Z492,Z492⟩,⟨(R u62 Z1509 62),Z5736,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2402,Z6835,Z2402,Z2402⟩,Z3644⟩,⟨⟨(R Z703 u94 94),(R Z5354 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5902,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2663,Z7213,Z2663,Z2663⟩,Z3858⟩,⟨⟨Z1023,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1023,Z1023⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6280,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2888,Z7630,Z2888,Z2888⟩,(R Z4840 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1098,(R (R Z5502 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u103 Z2059 103),Z6436,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2945 57),Z7731,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5056 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5653 u100 100),Z1384,Z1384⟩,⟨Z2249,Z6737,Z2249,Z2249⟩,Z3351⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1607 28),Z5781,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2501 u128 128),Z6870,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3712⟩,⟨⟨(R u65 Z840 65),Z5380,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1838,Z6028,Z1838,Z1838⟩,⟨Z2723,Z7490,Z2723,Z2723⟩,Z4734⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4921,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),Z5539,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2157 u46 46),Z6513,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7824,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5214 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1404 28),(R (R Z5683 u100 100) u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2272,Z6798,Z2272,Z2272⟩,Z3427⟩,⟨⟨Z606,Z5318,Z606,Z606⟩,⟨(R u65 Z1703 65),(R (R Z5815 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2598 114),Z6959,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3758⟩,⟨⟨(R u114 Z908 114),(R (R Z5411 u63 63) u127 127),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u103 Z1909 103),Z6128,(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u62 Z2774 62),Z7557,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5582,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R Z2187 u122 122),Z6604,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u28 Z3091 28),Z7852,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z480,Z5240,Z480,Z480⟩,⟨Z1459,Z5713,Z1459,Z1459⟩,⟨Z2313,Z6815,Z2313,Z2313⟩,Z3582⟩,⟨⟨Z660,Z5341,Z660,Z660⟩,⟨(R u114 Z1758 114),Z5850,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2635,Z7102,Z2635,Z2635⟩,Z3824⟩,⟨⟨(R u20 Z976 20),(R Z5431 u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1961,Z6224,Z1961,Z1961⟩,⟨Z2825,Z7607,Z2825,Z2825⟩,Z4811⟩⟩,⟨⟨⟨Z268,(R (R (R Z5001 u63 63) u100 100) u127 127),Z268,Z268⟩,⟨(R u28 Z1300 28),Z5615,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2224,Z6684,Z2224,Z2224⟩,(R u126 Z3197 126)⟩,⟨⟨Z514,Z5264,Z514,Z514⟩,⟨(R u62 Z1516 62),Z5747,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2427 u39 39) u63 63),Z6849,(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,Z3653⟩,⟨⟨(R u7 Z722 7),(R Z5360 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨Z2671,Z7246,Z2671,Z2671⟩,Z3862⟩,⟨⟨Z1046,Z5462,Z1046,Z1046⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6292,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R Z2902 u64 64),Z7641,(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R Z4847 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R Z5513 u109 109),Z1105,Z1105⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z7777,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z5197,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1390 u92 92),(R (R (R Z5662 u63 63) u100 100) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2253,Z6744,Z2253,Z2253⟩,Z3375⟩,⟨⟨Z574,(R (R Z5306 u63 63) u127 127),Z574,Z574⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5785 u63 63) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6877,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3718⟩,⟨⟨(R u65 Z849 65),Z5388,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1844,Z6056,Z1844,Z1844⟩,⟨Z2738,Z7499,Z2738,Z2738⟩,Z4742⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4925 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2163,Z6521,Z2163,Z2163⟩,⟨(R u57 Z3022 57),Z7830,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z453,(R (R Z5221 u63 63) u127 127),Z453,Z453⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5689 u100 100),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2280,Z6802,Z2280,Z2280⟩,Z3447⟩,⟨⟨Z621,(R (R Z5326 u63 63) u127 127),Z621,Z621⟩,⟨Z1713,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1713,Z1713⟩,⟨(R (R u114 Z2607 114) u122 122),Z6980,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3762⟩,⟨⟨(R u20 Z926 20),Z5415,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1928,Z6152,Z1928,Z1928⟩,⟨(R u62 Z2787 62),Z7563,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4790⟩⟩,⟨⟨⟨Z163,Z4952,Z163,Z163⟩,⟨(R u57 Z1239 57),(R Z5588 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2200,Z6636,Z2200,Z2200⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z484,(R Z5248 u100 100),Z484,Z484⟩,⟨Z1472,Z5723,Z1472,Z1472⟩,⟨(R u126 Z2386 126),Z6821,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3610⟩,⟨⟨(R u80 Z680 80),Z5345,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1787 u39 39),(R (R Z5867 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2646,Z7147,Z2646,Z2646⟩,Z3829⟩,⟨⟨(R u20 Z982 20),(R Z5443 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1971,Z6244,Z1971,Z1971⟩,⟨(R (R Z2851 u39 39) u63 63),Z7616,(R (R Z2851 u39 39) u63 63),(R (R Z2851 u39 39) u63 63)⟩,(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5020 u63 63) u127 127),Z290,Z290⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5624 u63 63) u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2237,Z6704,Z2237,Z2237⟩,Z3318⟩,⟨⟨Z529,Z5268,Z529,Z529⟩,⟨Z1553,(R (R Z5751 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2459,Z6856,Z2459,Z2459⟩,Z3663⟩,⟨⟨(R u80 Z797 80),(R Z5365 u109 109),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1826,Z5976,Z1826,Z1826⟩,⟨(R u20 Z2675 20),Z7267,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3873⟩,⟨⟨Z1056,(R (R Z5472 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u103 Z2024 103),Z6368,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2916,Z7683,Z2916,Z2916⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4896,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R Z5522 u100 100),Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z6476,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2959 121),Z7804,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5203,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1395 28),(R Z5669 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2257,Z6760,Z2257,Z2257⟩,Z3386⟩,⟨⟨Z581,Z5310,Z581,Z581⟩,⟨(R u1 Z1672 1),(R Z5794 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6881,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩,⟨⟨(R u65 Z856 65),(R Z5394 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z6076,Z1888,Z1888⟩,⟨Z2744,Z7515,Z2744,Z2744⟩,Z4770⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4933,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1183 20),(R Z5563 u109 109),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2171,Z6532,Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z7838,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z467,Z5226,Z467,Z467⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5700 u100 100),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R Z2289 u100 100),Z6806,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3501⟩,⟨⟨Z631,(R Z5332 u109 109),Z631,Z631⟩,⟨Z1727,(R Z5833 u109 109),Z1727,Z1727⟩,⟨(R (R u114 Z2612 114) u122 122),Z7018,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3789⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5420,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z1948 u46 46),Z6180,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u126 Z2806 126),Z7582,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4797⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z4966,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u121 Z1270 121),(R Z5596 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2208,Z6656,Z2208,Z2208⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z488,(R Z5254 u100 100),Z488,Z488⟩,⟨(R Z1497 u94 94),(R Z5729 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2393 126),Z6831,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨(R u80 Z689 80),Z5350,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u103 Z1802 103),(R (R Z5871 u63 63) u127 127),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2658,Z7164,Z2658,Z2658⟩,Z3835⟩,⟨⟨(R u28 (R u20 Z987 20) 28),(R Z5449 u100 100),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1975,Z6264,Z1975,Z1975⟩,⟨(R u103 Z2863 103),Z7626,(R u103 Z2863 103),(R u103 Z2863 103)⟩,Z4836⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5033 u109 109),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1341,(R (R Z5637 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2241,Z6719,Z2241,Z2241⟩,Z3324⟩,⟨⟨(R Z543 u67 67),Z5275,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1578 u63 63),Z5759,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6861,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3674⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),Z5371,(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,⟨Z1830,Z5996,Z1830,Z1830⟩,⟨(R u20 Z2685 20),Z7283,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z3877⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5480 u63 63) u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2043,Z6392,Z2043,Z2043⟩,⟨(R Z2926 u128 128),Z7703,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4869,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1079,Z1079⟩,⟨(R Z2053 u39 39),Z6424,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2936 57),Z7714,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z5053 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1378,Z5650,Z1378,Z1378⟩,⟨Z2246,Z6727,Z2246,Z2246⟩,Z3335⟩,⟨⟨(R u28 Z549 28),(R (R Z5284 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5770,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u80 Z2493 80),Z6866,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3707⟩,⟨⟨(R u1 Z823 1),Z5377,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1835,Z6016,Z1835,Z1835⟩,⟨(R u114 Z2703 114),Z7330,(R u114 Z2703 114),(R u114 Z2703 114)⟩,(R (R Z4669 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4901,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R Z5530 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u109 109),Z6500,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7813,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z5208,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1401 28),(R Z5677 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2262,Z6793,Z2262,Z2262⟩,Z3422⟩,⟨⟨(R Z596 u92 92),(R Z5315 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1695 65),(R (R Z5810 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2590 114),Z6954,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3752⟩,⟨⟨(R u114 Z897 114),(R (R Z5402 u63 63) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u103 Z1898 103),Z6108,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2769,Z7548,Z2769,Z2769⟩,(R Z4776 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4940 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1206,Z5578,Z1206,Z1206⟩,⟨(R Z2183 u122 122),Z6592,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3060 121),Z7849,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z476,Z5232,Z476,Z476⟩,⟨Z1450,(R Z5705 u100 100),Z1450,Z1450⟩,⟨(R Z2294 u100 100),Z6812,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3550⟩,⟨⟨Z652,Z5338,Z652,Z652⟩,⟨(R u114 Z1755 114),(R (R Z5846 u63 63) u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2630,Z7049,Z2630,Z2630⟩,Z3808⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z5427,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1955,Z6208,Z1955,Z1955⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7601,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z4802⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4993 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5607 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6676,Z2219,Z2219⟩,(R u62 Z3183 62)⟩,⟨⟨Z493,(R Z5260 u109 109),Z493,Z493⟩,⟨(R u62 Z1510 62),(R (R Z5737 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2414,Z6837,Z2414,Z2414⟩,Z3645⟩,⟨⟨(R u7 Z716 7),(R (R Z5355 u100 100) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z5906,Z1819,Z1819⟩,⟨Z2664,Z7216,Z2664,Z2664⟩,Z3859⟩,⟨⟨Z1027,Z5455,Z1027,Z1027⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6281,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z2897,Z7631,Z2897,Z2897⟩,(R Z4842 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4875 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1100,(R (R Z5505 u63 63) u127 127),Z1100,Z1100⟩,⟨(R u103 Z2064 103),Z6440,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2946 57),Z7732,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),Z5193,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,(R Z5654 u100 100),Z1386,Z1386⟩,⟨Z2250,Z6740,Z2250,Z2250⟩,Z3353⟩,⟨⟨(R u28 Z562 28),Z5294,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1611 28),(R (R Z5782 u63 63) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2507,Z6874,Z2507,Z2507⟩,Z3713⟩,⟨⟨(R u65 Z843 65),(R (R Z5381 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1839,Z6040,Z1839,Z1839⟩,⟨Z2731,Z7496,Z2731,Z2731⟩,Z4735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4922,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),Z5540,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u46 46),Z6515,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3018,Z7825,Z3018,Z3018⟩⟩,⟨⟨Z436,Z5215,Z436,Z436⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z5684 u100 100) u109 109),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2274,Z6799,Z2274,Z2274⟩,Z3430⟩,⟨⟨Z609,(R Z5319 u109 109),Z609,Z609⟩,⟨(R u65 Z1704 65),(R (R Z5816 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2599 114),Z6966,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3759⟩,⟨⟨(R u114 Z909 114),Z5412,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6136,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u62 Z2780 62),Z7558,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z4949,Z141,Z141⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R Z5583 u63 63) u127 127),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨(R Z2188 u122 122),Z6620,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R Z3092 u64 64)⟩,⟨⟨Z481,Z5243,Z481,Z481⟩,⟨Z1461,Z5715,Z1461,Z1461⟩,⟨(R Z2316 u46 46),Z6816,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3589⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5342,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R Z1760 u100 100),(R (R Z5851 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2637,Z7105,Z2637,Z2637⟩,Z3826⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z5440,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1963,Z6228,Z1963,Z1963⟩,⟨Z2826,Z7608,Z2826,Z2826⟩,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,Z5010,Z269,Z269⟩,⟨(R u28 Z1302 28),(R (R Z5616 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2228,Z6688,Z2228,Z2228⟩,(R u126 Z3198 126)⟩,⟨⟨Z515,Z5265,Z515,Z515⟩,⟨(R u62 Z1518 62),Z5748,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u103 Z2432 103),Z6851,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3654⟩,⟨⟨(R u7 Z723 7),(R Z5361 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z5960,Z1823,Z1823⟩,⟨Z2672,Z7261,Z2672,Z2672⟩,Z3863⟩,⟨⟨Z1047,(R (R Z5463 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6352,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R Z2904 u64 64),Z7662,(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R (R Z4848 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5517,Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6464,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z7798,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z5198,Z387,Z387⟩,⟨(R Z1391 u92 92),(R Z5663 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2254,Z6751,Z2254,Z2254⟩,Z3382⟩,⟨⟨Z576,Z5307,Z576,Z576⟩,⟨Z1659,(R (R Z5787 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6878,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3719⟩,⟨⟨(R u65 Z851 65),(R (R Z5389 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,⟨Z2740,Z7507,Z2740,Z2740⟩,Z4749⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4927,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R (R Z5558 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z6524,Z2164,Z2164⟩,⟨(R u57 Z3032 57),Z7833,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z456,Z5222,Z456,Z456⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5691 u100 100),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2281,Z6803,Z2281,Z2281⟩,Z3452⟩,⟨⟨Z623,(R Z5328 u100 100),Z623,Z623⟩,⟨Z1714,(R Z5828 u109 109),Z1714,Z1714⟩,⟨(R (R u114 Z2608 114) u122 122),Z6988,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3763⟩,⟨⟨Z943,(R (R Z5416 u63 63) u127 127),Z943,Z943⟩,⟨Z1931,Z6160,Z1931,Z1931⟩,⟨(R u62 Z2792 62),Z7564,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4792⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R Z4954 u100 100),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u57 Z1242 57),(R Z5589 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,Z6644,Z2202,Z2202⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z485,(R Z5249 u100 100),Z485,Z485⟩,⟨Z1487,(R (R Z5724 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z6824,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3611⟩,⟨⟨(R u80 Z682 80),Z5347,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1788 u39 39),(R (R Z5868 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2647,Z7154,Z2647,Z2647⟩,Z3830⟩,⟨⟨(R u28 (R u20 Z984 20) 28),(R Z5444 u100 100),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1972,Z6248,Z1972,Z1972⟩,⟨Z2852,Z7618,Z2852,Z2852⟩,(R Z4826 u100 100)⟩⟩,⟨⟨⟨Z291,Z5027,Z291,Z291⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5628 u109 109),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2238,Z6708,Z2238,Z2238⟩,Z3319⟩,⟨⟨Z535,Z5270,Z535,Z535⟩,⟨Z1554,(R (R Z5752 u63 63) u127 127),Z1554,Z1554⟩,⟨(R (R Z2475 u46 46) u64 64),Z6857,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3665⟩,⟨⟨(R u80 Z800 80),Z5366,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨(R u20 Z2676 20),Z7268,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3874⟩,⟨⟨Z1058,(R Z5473 u109 109),Z1058,Z1058⟩,⟨Z2030,Z6376,Z2030,Z2030⟩,⟨Z2917,Z7685,Z2917,Z2917⟩,Z4856⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4897 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1124 u94 94),(R (R Z5524 u100 100) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),Z6480,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),Z7808,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5204,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5670 u100 100),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2258,Z6763,Z2258,Z2258⟩,Z3388⟩,⟨⟨(R u80 Z583 80),(R (R Z5311 u63 63) u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u1 Z1675 1),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z6883,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩,⟨⟨Z859,(R Z5395 u109 109),Z859,Z859⟩,⟨(R Z1893 u39 39),Z6080,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2761,Z7517,Z2761,Z2761⟩,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4934,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1193 20),(R Z5564 u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2173,Z6572,Z2173,Z2173⟩,⟨(R u121 Z3047 121),Z7840,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z469,(R Z5227 u109 109),Z469,Z469⟩,⟨(R u28 Z1413 28),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2290 u100 100),Z6807,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3505⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5333,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1735 u50 50),(R (R (R Z5834 u63 63) u109 109) u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2613,Z7030,Z2613,Z2613⟩,Z3801⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5421,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1950 u46 46),Z6184,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u126 Z2807 126),Z7583,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),Z4975,(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u121 Z1271 121),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6660,Z2210,Z2210⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z489,(R Z5255 u100 100),Z489,Z489⟩,⟨(R Z1498 u94 94),(R Z5730 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2394 126),Z6832,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3632⟩,⟨⟨(R u80 Z691 80),(R (R Z5351 u63 63) u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u103 Z1803 103),(R (R Z5872 u63 63) u127 127),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2660,Z7166,Z2660,Z2660⟩,Z3839⟩,⟨⟨(R u28 (R u20 Z988 20) 28),(R Z5450 u100 100),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1976,Z6268,Z1976,Z1976⟩,⟨(R (R Z2873 u87 87) u127 127),Z7627,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R (R Z4837 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1346 28),Z5645,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2242,Z6720,Z2242,Z2242⟩,Z3325⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5276 u63 63) u127 127),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1579 u63 63),(R (R Z5760 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6862,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R (R Z5372 u63 63) u127 127),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨Z1831,Z6000,Z1831,Z1831⟩,⟨(R u20 Z2686 20),Z7284,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3878⟩,⟨⟨(R Z1074 u69 69),(R Z5481 u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2044,Z6400,Z2044,Z2044⟩,⟨(R Z2928 u128 128),Z7705,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4872,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1082,(R (R Z5493 u63 63) u127 127),Z1082,Z1082⟩,⟨(R Z2054 u39 39),Z6428,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2939 57),Z7727,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z5054,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1379,(R (R Z5651 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2247,Z6731,Z2247,Z2247⟩,Z3337⟩,⟨⟨(R u28 Z554 28),(R Z5288 u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5772,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u80 Z2495 80),Z6867,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3708⟩,⟨⟨(R u1 Z828 1),Z5378,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1836,Z6020,Z1836,Z1836⟩,⟨(R (R Z2717 u84 84) u100 100),Z7372,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4902 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6508,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7815,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5210 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z5678 u100 100),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2269,Z6794,Z2269,Z2269⟩,Z3424⟩,⟨⟨Z599,Z5316,Z599,Z599⟩,⟨(R u65 Z1700 65),Z5812,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2592 114),Z6955,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3754⟩,⟨⟨(R u114 Z899 114),Z5409,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u103 Z1900 103),Z6116,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨Z2770,Z7552,Z2770,Z2770⟩,Z4780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4941,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1223,(R (R Z5580 u63 63) u127 127),Z1223,Z1223⟩,⟨(R Z2185 u122 122),Z6596,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3069 u127 127),Z7850,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z478,Z5233,Z478,Z478⟩,⟨Z1455,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1455,Z1455⟩,⟨Z2308,Z6813,Z2308,Z2308⟩,Z3566⟩,⟨⟨Z657,(R (R Z5339 u63 63) u127 127),Z657,Z657⟩,⟨Z1756,Z5848,Z1756,Z1756⟩,⟨Z2632,Z7084,Z2632,Z2632⟩,Z3821⟩,⟨⟨(R u20 Z973 20),Z5429,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1957,Z6212,Z1957,Z1957⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7603,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R Z4805 u109 109)⟩⟩,⟨⟨⟨Z247,(R Z4998 u100 100),Z247,Z247⟩,⟨(R u121 Z1280 121),Z5608,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,Z6680,Z2222,Z2222⟩,(R u62 Z3192 62)⟩,⟨⟨Z497,Z5261,Z497,Z497⟩,⟨(R u62 Z1513 62),Z5745,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2423 u39 39),Z6838,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3647⟩,⟨⟨(R u7 Z719 7),(R Z5356 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,Z5910,Z1820,Z1820⟩,⟨Z2665,Z7223,Z2665,Z2665⟩,Z3860⟩,⟨⟨Z1032,Z5457,Z1032,Z1032⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6284,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R Z2899 u64 64),Z7632,(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R Z4845 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4879 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,(R (R Z5507 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2070,Z6448,Z2070,Z2070⟩,⟨(R u57 Z2948 57),Z7769,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z340 7),Z5194,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1388 u92 92),(R (R Z5655 u100 100) u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2251,Z6741,Z2251,Z2251⟩,Z3372⟩,⟨⟨(R u28 Z566 28),Z5296,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5783,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u57 Z2518 57),Z6875,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨(R u65 Z845 65),Z5383,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1842,Z6048,Z1842,Z1842⟩,⟨Z2732,Z7497,Z2732,Z2732⟩,Z4737⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4923,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u46 46),Z6516,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3020 57),Z7827,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z5218,Z440,Z440⟩,⟨(R u28 Z1406 28),(R (R Z5685 u100 100) u109 109),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2275,Z6800,Z2275,Z2275⟩,Z3443⟩,⟨⟨Z615,Z5320,Z615,Z615⟩,⟨Z1706,(R Z5819 u109 109),Z1706,Z1706⟩,⟨(R u114 Z2602 114),Z6969,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3760⟩,⟨⟨(R u114 Z910 114),Z5413,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1924,Z6144,Z1924,Z1924⟩,⟨(R u62 Z2781 62),Z7561,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4950,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5585 u63 63) u127 127),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,Z3105⟩,⟨⟨Z482,Z5245,Z482,Z482⟩,⟨Z1464,(R (R Z5716 u63 63) u127 127),Z1464,Z1464⟩,⟨(R Z2318 u46 46),Z6817,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3595⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z5343,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1765,(R (R Z5852 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2638,Z7119,Z2638,Z2638⟩,Z3827⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z5441,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1968,Z6232,Z1968,Z1968⟩,⟨(R (R Z2849 u39 39) u63 63),Z7613,(R (R Z2849 u39 39) u63 63),(R (R Z2849 u39 39) u63 63)⟩,(R Z4818 u109 109)⟩⟩,⟨⟨⟨Z270,(R (R Z5011 u63 63) u127 127),Z270,Z270⟩,⟨Z1313,(R Z5617 u109 109),Z1313,Z1313⟩,⟨Z2233,Z6692,Z2233,Z2233⟩,(R u126 Z3207 126)⟩,⟨⟨Z519,Z5266,Z519,Z519⟩,⟨(R u62 Z1519 62),(R (R Z5749 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6852,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3656⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,Z5964,Z1824,Z1824⟩,⟨(R u20 Z2673 20),Z7263,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3866⟩,⟨⟨Z1049,Z5464,Z1049,Z1049⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6356,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨Z2910,Z7668,Z2910,Z2910⟩,Z4850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4887,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z5520 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6468,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z7799,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5200 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1392 u92 92),(R Z5665 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2255,Z6753,Z2255,Z2255⟩,Z3384⟩,⟨⟨(R u80 Z577 80),Z5308,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u1 Z1663 1),(R (R Z5788 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6879,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3721⟩,⟨⟨(R u65 Z853 65),(R Z5392 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z6068,Z1876,Z1876⟩,⟨Z2741,Z7508,Z2741,Z2741⟩,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4928,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z5561 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z6528,Z2166,Z2166⟩,⟨(R u57 Z3033 57),Z7834,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,(R Z5223 u100 100),Z459,Z459⟩,⟨(R u28 Z1410 28),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2284,Z6804,Z2284,Z2284⟩,Z3454⟩,⟨⟨Z624,Z5329,Z624,Z624⟩,⟨Z1723,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1723,Z1723⟩,⟨(R (R u114 Z2610 114) u122 122),Z6990,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3784⟩,⟨⟨Z958,(R (R Z5417 u63 63) u127 127),Z958,Z958⟩,⟨Z1937,Z6168,Z1937,Z1937⟩,⟨(R u126 Z2800 126),Z7567,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4795⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4962,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1265 121),(R Z5591 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2206,Z6648,Z2206,Z2206⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z486,(R (R Z5250 u100 100) u109 109),Z486,Z486⟩,⟨(R Z1495 u94 94),(R Z5725 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2390 126),Z6825,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3613⟩,⟨⟨Z683,Z5348,Z683,Z683⟩,⟨(R Z1790 u39 39),Z5869,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2649,Z7158,Z2649,Z2649⟩,Z3831⟩,⟨⟨(R u28 (R u20 Z985 20) 28),(R Z5445 u100 100),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1973,Z6252,Z1973,Z1973⟩,⟨(R u103 Z2854 103),Z7623,(R u103 Z2854 103),(R u103 Z2854 103)⟩,Z4829⟩⟩,⟨⟨⟨Z292,(R (R Z5028 u63 63) u127 127),Z292,Z292⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5631 u63 63) u109 109) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2239,Z6712,Z2239,Z2239⟩,Z3320⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5273,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1574,Z5754,Z1574,Z1574⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6858,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3666⟩,⟨⟨(R u80 Z803 80),Z5369,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1828,Z5984,Z1828,Z1828⟩,⟨Z2683,Z7274,Z2683,Z2683⟩,Z3875⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5474,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2041,Z6380,Z2041,Z2041⟩,⟨Z2923,Z7686,Z2923,Z2923⟩,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4898,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u94 94),(R Z5525 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),Z6484,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z7809,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),Z5205,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1397 28),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2259,Z6772,Z2259,Z2259⟩,Z3390⟩,⟨⟨(R u80 Z585 80),(R (R Z5312 u63 63) u127 127),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u65 Z1689 65),Z5798,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z6909,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3737⟩,⟨⟨Z864,(R (R (R Z5396 u63 63) u109 109) u127 127),Z864,Z864⟩,⟨(R Z1894 u39 39),Z6084,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2764,Z7518,Z2764,Z2764⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4935,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1195 20),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2175,Z6576,Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z7843,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z470,Z5228,Z470,Z470⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z5702 u100 100),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2291,Z6809,Z2291,Z2291⟩,Z3519⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5335,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1743,(R Z5835 u109 109),Z1743,Z1743⟩,⟨Z2619,Z7032,Z2619,Z2619⟩,Z3803⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5422,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1951,Z6188,Z1951,Z1951⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7584,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z4799⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4977,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1274 121),Z5604,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z6664,Z2212,Z2212⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z490,(R Z5256 u100 100),Z490,Z490⟩,⟨(R u62 Z1504 62),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2396 u109 109),Z6833,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3635⟩,⟨⟨(R u80 Z693 80),(R Z5352 u100 100),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1805,Z5874,Z1805,Z1805⟩,⟨Z2661,Z7167,Z2661,Z2661⟩,Z3840⟩,⟨⟨(R u20 Z989 20),(R Z5451 u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6272,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨Z2878,Z7628,Z2878,Z2878⟩,(R Z4838 u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5041 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1347 28),(R (R Z5646 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2243,Z6723,Z2243,Z2243⟩,Z3326⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5277 u109 109),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1580,(R Z5765 u109 109),Z1580,Z1580⟩,⟨Z2481,Z6863,Z2481,Z2481⟩,Z3677⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),Z5373,(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨Z1832,Z6004,Z1832,Z1832⟩,⟨(R u114 Z2693 114),Z7288,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3879⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5484 u109 109),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2047,Z6404,Z2047,Z2047⟩,⟨(R Z2929 u128 128),Z7707,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,Z5499,Z1088,Z1088⟩,⟨(R Z2055 u39 39),Z6432,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2940 57),Z7728,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5055 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,(R (R Z5652 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2248,Z6734,Z2248,Z2248⟩,Z3341⟩,⟨⟨(R u28 Z556 28),(R Z5290 u109 109),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1606,(R (R Z5773 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u80 Z2498 80),Z6869,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3710⟩,⟨⟨(R u1 Z830 1),Z5379,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1837,Z6024,Z1837,Z1837⟩,⟨Z2722,Z7378,Z2722,Z2722⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4903 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R Z5534 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6512,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7823,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z5211,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2271,Z6795,Z2271,Z2271⟩,Z3425⟩,⟨⟨Z602,Z5317,Z602,Z602⟩,⟨(R u65 Z1701 65),(R (R Z5813 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2596 114),Z6957,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3756⟩,⟨⟨Z907,Z5410,Z907,Z907⟩,⟨Z1903,Z6124,Z1903,Z1903⟩,⟨Z2771,Z7553,Z2771,Z2771⟩,Z4781⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4942,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5581,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R Z2186 u122 122),Z6600,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3071,Z7851,Z3071,Z3071⟩⟩,⟨⟨Z479,(R (R Z5234 u63 63) u127 127),Z479,Z479⟩,⟨Z1458,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1458,Z1458⟩,⟨Z2310,Z6814,Z2310,Z2310⟩,Z3570⟩,⟨⟨Z658,(R Z5340 u100 100),Z658,Z658⟩,⟨(R u114 Z1757 114),(R (R Z5849 u63 63) u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2634,Z7091,Z2634,Z2634⟩,Z3823⟩,⟨⟨(R u28 (R u20 Z975 20) 28),(R (R Z5430 u63 63) u127 127),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1959,Z6216,Z1959,Z1959⟩,⟨(R u126 Z2818 126),Z7605,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4809⟩⟩,⟨⟨⟨Z267,(R Z5000 u100 100),Z267,Z267⟩,⟨Z1288,Z5610,Z1288,Z1288⟩,⟨Z2223,Z6681,Z2223,Z2223⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨Z503,Z5263,Z503,Z503⟩,⟨(R u62 Z1515 62),(R (R Z5746 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2425 u39 39) u63 63),Z6848,(R (R Z2425 u39 39) u63 63),(R (R Z2425 u39 39) u63 63)⟩,Z3651⟩,⟨⟨(R u7 Z720 7),(R Z5359 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,Z5918,Z1821,Z1821⟩,⟨Z2666,Z7225,Z2666,Z2666⟩,Z3861⟩,⟨⟨Z1044,Z5460,Z1044,Z1044⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6288,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R Z2900 u64 64),Z7639,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4846 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4881 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5508 u63 63) u127 127),Z1103,Z1103⟩,⟨(R (R Z2082 u72 72) u100 100),Z6452,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u121 Z2954 121),Z7771,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5196 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1389 u92 92),(R Z5661 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2252,Z6743,Z2252,Z2252⟩,Z3373⟩,⟨⟨(R u80 Z573 80),(R (R Z5297 u63 63) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u80 Z1640 80),Z5784,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6876,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3716⟩,⟨⟨(R u65 Z847 65),Z5386,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1843,Z6052,Z1843,Z1843⟩,⟨Z2735,Z7498,Z2735,Z2735⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4924,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),Z5544,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u46 46),Z6520,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3021 57),Z7828,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z452,Z5220,Z452,Z452⟩,⟨(R u28 Z1407 28),(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2278,Z6801,Z2278,Z2278⟩,Z3446⟩,⟨⟨Z620,Z5322,Z620,Z620⟩,⟨Z1712,(R Z5821 u109 109),Z1712,Z1712⟩,⟨(R u114 Z2605 114),Z6978,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3761⟩,⟨⟨(R Z911 u84 84),(R (R Z5414 u63 63) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1925,Z6148,Z1925,Z1925⟩,⟨(R u62 Z2786 62),Z7562,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4789⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4951 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1235,(R (R Z5586 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2198,Z6632,Z2198,Z2198⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z483,(R (R Z5246 u63 63) u127 127),Z483,Z483⟩,⟨Z1469,(R Z5717 u109 109),Z1469,Z1469⟩,⟨(R Z2320 u46 46),Z6818,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3608⟩,⟨⟨(R u80 Z679 80),(R Z5344 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1773,(R (R Z5865 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2643,Z7124,Z2643,Z2643⟩,Z3828⟩,⟨⟨(R u28 (R u20 Z981 20) 28),(R (R Z5442 u63 63) u127 127),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1969,Z6240,Z1969,Z1969⟩,⟨(R (R Z2850 u39 39) u63 63),Z7614,(R (R Z2850 u39 39) u63 63),(R (R Z2850 u39 39) u63 63)⟩,Z4824⟩⟩,⟨⟨⟨Z271,Z5019,Z271,Z271⟩,⟨Z1322,Z5623,Z1322,Z1322⟩,⟨Z2236,Z6700,Z2236,Z2236⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨Z522,(R (R Z5267 u63 63) u127 127),Z522,Z522⟩,⟨(R u62 Z1520 62),Z5750,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,Z6854,Z2454,Z2454⟩,Z3658⟩,⟨⟨(R u80 Z796 80),Z5364,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1825,Z5968,Z1825,Z1825⟩,⟨Z2674,Z7266,Z2674,Z2674⟩,Z3868⟩,⟨⟨Z1054,Z5466,Z1054,Z1054⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6360,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z2911,Z7682,Z2911,Z2911⟩,Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4888 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R Z5521 u100 100),Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z6472,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),Z7801,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5201,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5668 u100 100),Z1393,Z1393⟩,⟨Z2256,Z6759,Z2256,Z2256⟩,Z3385⟩,⟨⟨(R u80 Z579 80),(R (R Z5309 u63 63) u127 127),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u1 Z1666 1),(R Z5792 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z6880,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3722⟩,⟨⟨(R u65 Z854 65),(R Z5393 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z6073,Z1879,Z1879⟩,⟨Z2743,Z7510,Z2743,Z2743⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4932,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z5562 u109 109),Z1182,Z1182⟩,⟨Z2167,Z6529,Z2167,Z2167⟩,⟨(R u57 Z3034 57),Z7837,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z461,Z5224,Z461,Z461⟩,⟨(R u28 (R u20 Z1411 20) 28),(R Z5699 u100 100),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2287,Z6805,Z2287,Z2287⟩,Z3458⟩,⟨⟨Z625,Z5330,Z625,Z625⟩,⟨Z1725,(R Z5832 u109 109),Z1725,Z1725⟩,⟨(R (R u114 Z2611 114) u122 122),Z7012,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3787⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5418,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R Z1945 u46 46),Z6172,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7579,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,Z4796⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R Z4965 u63 63) u127 127),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u121 Z1268 121),(R Z5595 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6652,Z2207,Z2207⟩,Z3124⟩,⟨⟨Z487,(R Z5251 u100 100),Z487,Z487⟩,⟨(R Z1496 u94 94),(R Z5728 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2391 126),Z6830,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3615⟩,⟨⟨Z685,Z5349,Z685,Z685⟩,⟨(R Z1791 u39 39),(R (R Z5870 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2655,Z7163,Z2655,Z2655⟩,Z3833⟩,⟨⟨(R u20 Z986 20),(R Z5447 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1974,Z6260,Z1974,Z1974⟩,⟨(R u103 Z2857 103),Z7624,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4831⟩⟩,⟨⟨⟨Z293,(R Z5032 u109 109),Z293,Z293⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5636,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2240,Z6717,Z2240,Z2240⟩,Z3322⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5274,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1577 u63 63),Z5757,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6859,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3668⟩,⟨⟨(R u80 (R (R Z805 u72 72) u79 79) 80),Z5370,(R u80 (R (R Z805 u72 72) u79 79) 80),(R u80 (R (R Z805 u72 72) u79 79) 80)⟩,⟨Z1829,Z5988,Z1829,Z1829⟩,⟨(R u20 Z2684 20),Z7278,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3876⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5479,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2042,Z6384,Z2042,Z2042⟩,⟨(R Z2925 u128 128),Z7697,(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R Z4858 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4899,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u94 94),(R Z5528 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z6488,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z7810,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5206,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1398 28),(R Z5673 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2260,Z6774,Z2260,Z2260⟩,Z3412⟩,⟨⟨Z587,Z5313,Z587,Z587⟩,⟨(R u65 Z1692 65),Z5800,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6911,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3738⟩,⟨⟨(R u20 Z875 20),Z5400,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1895 u39 39),Z6092,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨Z2766,Z7520,Z2766,Z2766⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4936 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,(R (R Z5571 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2177,Z6580,Z2177,Z2177⟩,⟨(R u121 Z3058 121),Z7844,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z472,Z5230,Z472,Z472⟩,⟨(R u28 Z1417 28),(R Z5703 u100 100),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R Z2292 u100 100),Z6810,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3524⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5336,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u114 Z1744 114),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2623,Z7036,Z2623,Z2623⟩,Z3805⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5423 u109 109),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1952,Z6192,Z1952,Z1952⟩,⟨(R u126 Z2812 126),Z7586,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4800⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4978 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z5605,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,Z6668,Z2213,Z2213⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z491,(R (R (R Z5257 u63 63) u100 100) u127 127),Z491,Z491⟩,⟨(R u62 Z1507 62),Z5734,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2401,Z6834,Z2401,Z2401⟩,Z3642⟩,⟨⟨Z696,(R Z5353 u100 100),Z696,Z696⟩,⟨(R u103 Z1808 103),Z5890,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2662,Z7168,Z2662,Z2662⟩,Z3854⟩,⟨⟨(R u28 (R u20 Z990 20) 28),(R Z5452 u100 100),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6276,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2884,Z7629,Z2884,Z2884⟩,(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5050 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u28 Z1349 28),Z5648,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2244,Z6725,Z2244,Z2244⟩,Z3328⟩,⟨⟨Z546,Z5281,Z546,Z546⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5766 u109 109),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u80 Z2484 80),Z6864,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3689⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R Z5374 u109 109),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u114 Z2694 114),Z7327,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3881⟩,⟨⟨Z1076,(R Z5485 u109 109),Z1076,Z1076⟩,⟨(R Z2051 u39 39),Z6408,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2930 u128 128),Z7708,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31393 ok31393)
