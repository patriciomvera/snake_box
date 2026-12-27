import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s19397 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8781505945485701529622) (lf 155653) (lf 155653)) (lf 102266796671155) (lf 132506789388457) (lf 125354795368476)) (node (lf 116560313385109) (lf 1144019321196232862) (lf 111830139851395718072385586) (lf 12080185396)) (node (lf 6375596059) (lf 12544308438262509879316) (lf 3457325) (lf 15033172040)) (node (lf 127555161366664) (lf 123710025162911) (lf 3424627) (lf 17047535718))) (node (node (node (lf 1155085) (lf 936853181466918948) (lf 1155085) (lf 1155085)) (lf 65425170161687) (lf 7315742797) (lf 116559507521576)) (node (lf 2214797321) (lf 57729796874311) (lf 1007723) (lf 123157382692916)) (node (lf 6509830173) (lf 1777753) (lf 3424585) (lf 126457528238156)) (node (lf 59926672416805) (lf 53332689952801) (lf 10200743943) (lf 1044926381270302758))) (node (node (node (lf 1695889) (lf 8560145027595900534826) (lf 1695889) (lf 1695889)) (lf 94905178124558541550665770) (lf 140203773485287) (lf 100067101294636)) (node (lf 1269787) (lf 12249124504285802504266) (lf 140204310388959) (lf 117659958689846)) (node (lf 2885984291) (lf 119311374647448) (lf 3473755) (lf 128657088397396)) (node (lf 11879702695) (lf 7181492323) (lf 117657945423896) (lf 7969714090555602108424))) (node (node (node (lf 14026940553) (lf 8781623061066245931070) (lf 14026940553) (lf 14026940553)) (lf 499741) (lf 13577312605488510795824) (lf 123156845821996)) (node (lf 33537319477269) (lf 62128917192777) (lf 3162383) (lf 8634103149472806371386)) (node (lf 1035927981531660455) (lf 6241869853) (lf 3408231) (lf 1144042962843156570)) (node (lf 132503030849709) (lf 135255501365414) (lf 100066027552796) (lf 972854491232124940)))) (node (node (node (node (lf 872488965) (lf 7674701303260138422298) (lf 872488965) (lf 872488965)) (lf 3557072917) (lf 131957033582760) (lf 131951865233436)) (node (lf 84023517546408279848181766) (lf 4228259873) (lf 958549) (lf 8633995059783214399540)) (node (lf 14966595743) (lf 1761367) (lf 3359035) (lf 16107044936)) (node (lf 102816082665643) (lf 140202699612319) (lf 3252619) (lf 720652914045222924))) (node (node (node (lf 95118293082253) (lf 972891874627551268) (lf 95118293082253) (lf 95118293082253)) (lf 1107989974220161190) (lf 7584194605) (lf 125355600674856)) (node (lf 84122774184073) (lf 57729259986953) (lf 1007709) (lf 126455917625396)) (node (lf 88521357631641) (lf 53332287348809) (lf 3391829) (lf 17047322700)) (node (lf 90673421238059478307602444) (lf 12986944728738600452128) (lf 8412417942723020161048) (lf 1044931878828441648))) (node (node (node (lf 113261375897744) (lf 972874282441424944) (lf 113261375897744) (lf 113261375897744)) (lf 105015911211163) (lf 140203773485231) (lf 1026915279751938092)) (node (lf 120409073885339) (lf 13960323212) (lf 2089185) (lf 126456051843126)) (node (lf 55528894341157) (lf 52232909840411) (lf 3375457) (lf 123159664394326)) (node (lf 12819226795) (lf 107598678076773038304280612) (lf 125354526933016) (lf 7969849198544423469064))) (node (node (node (lf 7674638256168252833928) (lf 999917870841004102) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1564735) (lf 16175194289) (lf 126455380754476)) (node (lf 88521223397517) (lf 1080987069898670284) (lf 3227927) (lf 1144042960695672890)) (node (lf 2751782921) (lf 6241820749) (lf 3391851) (lf 1144039664710877280)) (node (lf 1080961229026328744) (lf 57731273498697) (lf 1008892084880998428) (lf 7969930269934786052116)))) (node (node (node (node (lf 188423) (lf 7969786161343779700768) (lf 188423) (lf 188423)) (lf 12148162708) (lf 109412288176133265261609034) (lf 6862999535715749363752)) (node (lf 100066162573463) (lf 1441185969645944864) (lf 7986798647) (lf 8265096207105371308084)) (node (lf 12819095703) (lf 103367511432038939215151126) (lf 3506491) (lf 8265123241897275113548)) (node (lf 102266259734699) (lf 8265145767599913156766) (lf 3375485) (lf 792710508485935116))) (node (node (node (lf 94568470151309) (lf 7969849215037097885734) (lf 94568470151309) (lf 94568470151309)) (lf 9076653868811560468630) (lf 1957999) (lf 17047027752)) (node (lf 119307817394325) (lf 57730333745161) (lf 761917) (lf 8264979114614571089974)) (node (lf 123705863938201) (lf 53332287332377) (lf 3539285) (lf 8486484175180238897236)) (node (lf 96768634470540) (lf 15101321425) (lf 98966247473176) (lf 972891876573773904))) (node (node (node (lf 3288473609) (lf 1044939574134489150) (lf 3288473609) (lf 3288473609)) (lf 104466155389082) (lf 9372026984762366017710) (lf 8633995055385167888428)) (node (lf 119859250954395) (lf 16040730831) (lf 3482023) (lf 1080966172667084858)) (node (lf 56628540153895) (lf 104576584816600607743361050) (lf 3514795) (lf 128657222615126)) (node (lf 3288719405) (lf 1900773) (lf 17046896664) (lf 936823494653034504))) (node (node (lf 46732801187861) (lf 140200551866551) (lf 974965) (lf 17047060524)) (node (lf 87971467575444) (lf 1080987069898670224) (lf 3473693) (lf 139651667558472)) (node (lf 97318121824393) (lf 53332690034775) (lf 3375473) (lf 17047486560)) (node (lf 1080961228892078224) (lf 57731273269289) (lf 8265096193911231774748) (lf 7969714098252183502870)))) (node (node (node (node (lf 11275468937) (lf 8191210140623480274976) (lf 11275468937) (lf 11275468937)) (lf 4228309015) (lf 15973834922) (lf 102265856147496)) (node (lf 1253401) (lf 15369674957) (lf 17114783927) (lf 117659824472116)) (node (lf 1318945) (lf 122060287959190) (lf 3440961) (lf 123158993305676)) (node (lf 128655344124075) (lf 9371950412022486253726) (lf 3473789) (lf 936836691275677728))) (node (node (node (lf 112161730035853) (lf 972868784883286054) (lf 112161730035853) (lf 112161730035853)) (lf 434217) (lf 132507192090855) (lf 8633886968994110799916)) (node (lf 972865490711134356) (lf 58829174317131) (lf 17114783935) (lf 112162400469046)) (node (lf 1008894837821505688) (lf 119311441764505) (lf 3490135) (lf 8486529211176512684116)) (node (lf 7449485359) (lf 15101206689) (lf 1144016570134511640) (lf 5903633718300100444168))) (node (node (node (lf 11879456909) (lf 8191291221909447508030) (lf 11879456909) (lf 11879456909)) (lf 4094124077) (lf 62129856913457) (lf 116559775957036)) (node (lf 33537319477275) (lf 62127843434569) (lf 3293449) (lf 117660227125306)) (node (lf 127005875314855) (lf 14899962010) (lf 3457381) (lf 123159932829786)) (node (lf 7583703085) (lf 131407277777063) (lf 94568469331996) (lf 8560226073697495678984))) (node (node (lf 117110136316053) (lf 140200551833759) (lf 974947) (lf 8486340042399976734772)) (node (lf 1302559) (lf 6107619411) (lf 3309861) (lf 981902372551442504)) (node (lf 96768366002312) (lf 123710025195735) (lf 3482023) (lf 131956697071716)) (node (lf 3959873587) (lf 62129453998121) (lf 119857237147676) (lf 855766397270605846))))) (node (node (node (node (node (lf 286725) (lf 7969930271034297679894) (lf 286725) (lf 286725)) (lf 1482805) (lf 131957033582820) (lf 1144039660147474460)) (node (lf 116560313417877) (lf 516157) (lf 2023603) (lf 7822338320538517733428)) (node (lf 10805829787) (lf 12544308438262711230484) (lf 3522861) (lf 15301640264)) (node (lf 1400875) (lf 140202699612375) (lf 3473779) (lf 131957099724906))) (node (node (node (lf 42334217805837) (lf 1071961172301299748) (lf 42334217805837) (lf 42334217805837)) (lf 105015642841255) (lf 7315742765) (lf 117659019165736)) (node (lf 5972959257) (lf 44535120453641) (lf 1007707) (lf 8486529193584326639668)) (node (lf 6509830169) (lf 53332287348821) (lf 3457357) (lf 8855491109851092566092)) (node (lf 90673421238059478307651620) (lf 53332287299617) (lf 11274616843) (lf 936845487368699952))) (node (node (node (lf 1433759) (lf 8781505956480817807402) (lf 1433759) (lf 1433759)) (lf 94905178124558541550665754) (lf 131407411994831) (lf 1144014372453400620)) (node (lf 50031738724379) (lf 100344827939109294114947084) (lf 140204310257855) (lf 119858981978166)) (node (lf 29140078370853) (lf 123159866687640) (lf 3490139) (lf 131955623329876)) (node (lf 12819243183) (lf 6913024035) (lf 119856968712216) (lf 972852292208590856))) (node (node (node (lf 11879587985) (lf 8781695118660283990078) (lf 11879587985) (lf 11879587985)) (lf 4094074925) (lf 13577312604388730732592) (lf 8634103141776224976940)) (node (lf 85837127663781805736280084) (lf 62127843385361) (lf 3211535) (lf 125356808634426)) (node (lf 126456052433063) (lf 6510321749) (lf 3424615) (lf 131956025983066)) (node (lf 97318390276241) (lf 135255904018598) (lf 837755297430192156) (lf 7969930265536739541004)))) (node (node (node (node (lf 2483101701) (lf 8781505947684724785178) (lf 2483101701) (lf 2483101701)) (lf 93091568025196665124454420) (lf 131957033566376) (lf 17046929436)) (node (lf 100615985504407) (lf 499761) (lf 958517) (lf 8855355988668131672116)) (node (lf 10671579287) (lf 52232775721031) (lf 3391803) (lf 2080840)) (node (lf 129204361732267) (lf 140202699579599) (lf 3449251) (lf 720652914447876108))) (node (node (node (lf 112710479126669) (lf 1044949469739221028) (lf 112710479126669) (lf 112710479126669)) (lf 1107989974220161174) (lf 7315693645) (lf 126455112319016)) (node (lf 119307280507029) (lf 57730333810761) (lf 1007677) (lf 128654940913716)) (node (lf 123705863954589) (lf 53332287348761) (lf 3424597) (lf 8043744303011894837332)) (node (lf 97318390292621) (lf 12986944727638820388896) (lf 85772107743256) (lf 972881980969123902))) (node (node (node (lf 1140957193) (lf 1071953475719970864) (lf 1140957193) (lf 1140957193)) (lf 102816351084699) (lf 140203773452495) (lf 11543314476)) (node (lf 120409073901723) (lf 5436465227) (lf 1974497) (lf 128655075131446)) (node (lf 55528894275589) (lf 104576584825608357357961290) (lf 3408225) (lf 125358687682646)) (node (lf 16040452267) (lf 13134604255219359170596) (lf 126454038577176) (lf 8191210127429340741640))) (node (node (node (lf 1220629) (lf 1044953867785797702) (lf 1220629) (lf 1220629)) (lf 4228341815) (lf 132507191877809) (lf 8855491092258906521644)) (node (lf 86322065875085) (lf 1008921229322190992) (lf 3293463) (lf 131953878499386)) (node (lf 2751766537) (lf 6241820701) (lf 3441003) (lf 126458870415456)) (node (lf 8855234388183685070992) (lf 57731273498665) (lf 10469572636) (lf 8560226080294565445652)))) (node (node (node (node (lf 79790579942186610048679940) (lf 8191147090228696973344) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1482900) (lf 109412288176133265261609002) (lf 98967321215016)) (node (lf 117658348617879) (lf 1745101) (lf 7986667575) (lf 8634031088580233429044)) (node (lf 14966579351) (lf 103367511405016791359471638) (lf 3522875) (lf 119860458373196)) (node (lf 128654538801323) (lf 9371954918371161194654) (lf 3391869) (lf 76974068908044))) (node (node (node (lf 112160656195725) (lf 8191210143922015158310) (lf 112160656195725) (lf 112160656195725)) (lf 450613) (lf 62129856929895) (lf 7527082324569524437036)) (node (lf 119307280490633) (lf 12101532535098593321030) (lf 14020074998952721350716) (lf 102266795671606)) (node (lf 123705863938193) (lf 48933972287513) (lf 3359063) (lf 8634058127770183745620)) (node (lf 11611226252) (lf 123710025113761) (lf 100065759117336) (lf 972891876976427088))) (node (node (node (lf 5436219409) (lf 972881979022852158) (lf 5436219409) (lf 5436219409)) (lf 102816283967642) (lf 9372026984762365821102) (lf 8855355984270085161004)) (node (lf 119859250970779) (lf 16040845519) (lf 3383707) (lf 12482838586)) (node (lf 88858040197222780681601030) (lf 1818843) (lf 3375461) (lf 131955757547606)) (node (lf 3288703017) (lf 1892455) (lf 92369446043676) (lf 972852292208869384))) (node (node (lf 46732801122309) (lf 140200551866543) (lf 958563) (lf 100067638165556)) (node (lf 87971467575436) (lf 1080987069898653840) (lf 3490077) (lf 1026937269984591944)) (node (lf 128104984289447) (lf 53332690001999) (lf 3408241) (lf 126459138850916)) (node (lf 1466419) (lf 62129454227529) (lf 116558702215196) (lf 747680006481952790)))) (node (node (node (node (lf 106507) (lf 8781505950983259668512) (lf 106507) (lf 106507)) (lf 7986470967) (lf 1925290) (lf 11274879016)) (node (lf 2214797335) (lf 15302557900) (lf 16577781975) (lf 8265123228703135580212)) (node (lf 6509830175) (lf 1108007568621101206) (lf 3522881) (lf 8634103159368411021388)) (node (lf 1417261) (lf 1843297) (lf 3506557) (lf 1044923082332766240))) (node (node (node (lf 81605370723245044590002182) (lf 7969930279830390702118) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 434201) (lf 132507192090831) (lf 8855247897879028072492)) (node (lf 972861642219094152) (lf 58829979623499) (lf 17114718431) (lf 8265096208204882935862)) (node (lf 1008894837821505680) (lf 123709622509721) (lf 3359067) (lf 125358553464916)) (node (lf 7449468971) (lf 1013431976446263456) (lf 10201137176) (lf 7010438362724686807048))) (node (node (node (lf 14026940557) (lf 8560226103384309628990) (lf 14026940557) (lf 14026940557)) (lf 4094124061) (lf 62129856716849) (lf 117659287601196)) (node (lf 15944730714125) (lf 53331750395977) (lf 3178765) (lf 119859250413626)) (node (lf 127005875364007) (lf 6510321755) (lf 3506533) (lf 125358956118106)) (node (lf 7583703081) (lf 135255904026855) (lf 6862999529118679597084) (lf 8560262102494514708488))) (node (node (lf 117110136348821) (lf 860289795624386718) (lf 1007715) (lf 102266661453876)) (node (lf 2214846491) (lf 12544308438262711230546) (lf 3309863) (lf 14362001480)) (node (lf 127555161366694) (lf 123710025195727) (lf 3506545) (lf 17047519332)) (node (lf 12282405043) (lf 132506789404901) (lf 8412724189696705167388) (lf 855766397539041302))))) (node (node (node (node (node (lf 286739) (lf 7010510430214329516058) (lf 286739) (lf 286739)) (lf 3557187621) (lf 1080992019110461608) (lf 126454307012636)) (node (lf 47832447000599) (lf 516145) (lf 2015410) (lf 8043699249423435006004)) (node (lf 10805829783) (lf 14564368533) (lf 3424565) (lf 15435874376)) (node (lf 58827831877675) (lf 122610245099679) (lf 3506547) (lf 17047568490))) (node (node (node (lf 80999653353768227677749252) (lf 118753161953316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 135801968320663) (lf 7584194661) (lf 119858042454056)) (node (lf 5972893705) (lf 57730333745223) (lf 1007675) (lf 125356405981236)) (node (lf 6509830161) (lf 48934106603593) (lf 3490125) (lf 128656551526476)) (node (lf 90673421238059478307651596) (lf 12986944728738600517712) (lf 16107044871) (lf 936845487771353136))) (node (node (node (lf 1695903) (lf 7969849220534656024624) (lf 1695903) (lf 1695903)) (lf 94905178115550791936065562) (lf 131407411994799) (lf 102266124582956)) (node (lf 102815008792731) (lf 12249124504285802504204) (lf 1148553160883421374) (lf 123157516910646)) (node (lf 55528357437477) (lf 123159866671256) (lf 3211615) (lf 17047388244)) (node (lf 16040468655) (lf 1876069) (lf 8412724187497681911832) (lf 7969741112153366380552))) (node (node (node (lf 14027071633) (lf 972891874627551302) (lf 14027071633) (lf 14027071633)) (lf 4094074909) (lf 16175194345) (lf 8855464070661142249516)) (node (lf 85837127663781805736280076) (lf 123709085573325) (lf 3244303) (lf 126456320278586)) (node (lf 1384489) (lf 6510321741) (lf 3457383) (lf 17047437402)) (node (lf 132503030833321) (lf 1908841) (lf 8855274910680699322396) (lf 8560226075896518934540)))) (node (node (node (node (lf 2483134469) (lf 8560226083593100328986) (lf 2483134469) (lf 2483134469)) (lf 1482930) (lf 1925227) (lf 6641602578033813061672)) (node (lf 118208171548823) (lf 499745) (lf 2023543) (lf 112162266251316)) (node (lf 12819095707) (lf 52232775720983) (lf 3440955) (lf 116561923440716)) (node (lf 129205167038635) (lf 140202699579551) (lf 3187075) (lf 76974068629516))) (node (node (node (lf 112711552868493) (lf 855775193363628070) (lf 112711552868493) (lf 112711552868493)) (lf 1107986125593821334) (lf 7315693613) (lf 128654135607336)) (node (lf 119307280507017) (lf 48933703852041) (lf 893021) (lf 131953475846196)) (node (lf 123705863954585) (lf 48934106505241) (lf 3473749) (lf 117661971955796)) (node (lf 96768634470540) (lf 15101321433) (lf 92369177608216) (lf 1071961172771455038))) (node (node (node (lf 2214731789) (lf 972881979022819390) (lf 2214731789) (lf 2214731789)) (lf 104466155454634) (lf 140203773452463) (lf 8265060173910305767468)) (node (lf 102265185861787) (lf 7449731143) (lf 17047617760) (lf 131953610063926)) (node (lf 88255274414894044227608610) (lf 104576584825608357357961242) (lf 3440993) (lf 1144039664039788630)) (node (lf 16040452263) (lf 13134604257418382426148) (lf 128653061865496) (lf 8560145008904202862600))) (node (node (node (lf 46732801122323) (lf 972891874627551306) (lf 46732801122323) (lf 46732801122323)) (lf 105015911309487) (lf 16175145169) (lf 128654404042796)) (node (lf 88521223348365) (lf 1080978823360118928) (lf 3375389) (lf 17047175226)) (node (lf 3288670217) (lf 6241755165) (lf 3457387) (lf 128657893703776)) (node (lf 1080961229026328720) (lf 62129454243913) (lf 112160655638556) (lf 7010456384819777716246)))) (node (node (node (node (lf 92919001391241) (lf 7674701306558673305632) (lf 92919001391241) (lf 92919001391241)) (lf 4228309043) (lf 109412288167125515646877738) (lf 100066832859176)) (node (lf 117659959230615) (lf 1876173) (lf 17114783975) (lf 116560312827956)) (node (lf 14966841503) (lf 122610110881943) (lf 3375425) (lf 8412724216084984234060)) (node (lf 1053944579064430763) (lf 9371954918371161129118) (lf 3416479) (lf 936830094608564244))) (node (node (node (lf 112161729937549) (lf 8560145025396877279270) (lf 112161729937549) (lf 112161729937549)) (lf 450601) (lf 62129856897103) (lf 8043591158634331406380)) (node (lf 119307817394313) (lf 99135754527527676485877768) (lf 17114783983) (lf 12214403126)) (node (lf 123705863905425) (lf 53332287234073) (lf 3408215) (lf 119860995244116)) (node (lf 11812577420) (lf 15101272273) (lf 1144014371111223320) (lf 1044949471014486096))) (node (node (node (lf 9731940489) (lf 1044939574134521918) (lf 9731940489) (lf 9731940489)) (lf 499771) (lf 9372026984762097385646) (lf 112161729380396)) (node (lf 1286173) (lf 130856783577295) (lf 3178761) (lf 112162668904506)) (node (lf 100617059377319) (lf 14899962010) (lf 3391845) (lf 17047404630)) (node (lf 62125695672361) (lf 108203214782563847118798918) (lf 6641602571436743295004) (lf 1044909887320539144))) (node (node (lf 99516339658901) (lf 140200551866527) (lf 958547) (lf 837768491569725492)) (node (lf 86321998758028) (lf 5839167571) (lf 3522845) (lf 14227767368)) (node (lf 128104447402121) (lf 53332690001951) (lf 3441009) (lf 8855491123045232099428)) (node (lf 3691421747) (lf 62129454227497) (lf 117658213859356) (lf 7969741119849947774998)))) (node (node (node (node (lf 352267) (lf 8560226086891635212320) (lf 352267) (lf 352267)) (lf 3691307031) (lf 7584194667) (lf 112161460944936)) (node (lf 1677910025) (lf 56630687899719) (lf 16577781943) (lf 8634058110177997701172)) (node (lf 2214830105) (lf 135254427492502) (lf 3547567) (lf 8855464088253328293964)) (node (lf 59926672416811) (lf 53332690018385) (lf 3539325) (lf 114357464334372))) (node (node (node (lf 1302673) (lf 7674701312056231444522) (lf 1302673) (lf 1302673)) (lf 335897) (lf 132507192090799) (lf 98967589650476)) (node (lf 972865490711134344) (lf 1679437) (lf 17114718399) (lf 116560447045686)) (node (lf 1008894837821472912) (lf 123709622493337) (lf 3391835) (lf 1144039663905570900)) (node (lf 7449468967) (lf 6913040483) (lf 112160387203096) (lf 7969669054559328321544))) (node (node (node (lf 10805715081) (lf 8191327250706466537534) (lf 10805715081) (lf 10805715081)) (lf 499765) (lf 13577312605488510992464) (lf 119858310889516)) (node (lf 33537051025429) (lf 62127843418185) (lf 3195149) (lf 1144034164602519610)) (node (lf 100067236446375) (lf 6241869909) (lf 3539301) (lf 126458467762266)) (node (lf 7583703057) (lf 1108016365787996326) (lf 810733699665920028) (lf 7674566187574735667212))) (node (node (lf 98966516727957) (lf 1144019321196298414) (lf 1007699) (lf 918833285130944564)) (node (lf 2214846487) (lf 102762974726248130400632852) (lf 3195179) (lf 1008926169741606984)) (node (lf 1044931881915957384) (lf 123710025162959) (lf 3359091) (lf 128658296356966)) (node (lf 12550840499) (lf 128108608659625) (lf 123155772080156) (lf 7969849206241004863510))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 7674638252865355120666) (lf 9518673074317735018500) (lf 9518673074317735018500)) (lf 4094074917) (lf 128108541542568) (lf 128653330300956)) (node (lf 84022336846697872777953286) (lf 516129) (lf 958565) (lf 8265060178308352278580)) (node (lf 12819112095) (lf 14497259668) (lf 3473717) (lf 15704342600)) (node (lf 90068884478223274941366282) (lf 140202699612367) (lf 3539315) (lf 17047617648))) (node (node (node (lf 81000833945388945089052676) (lf 130849266253860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 855784546461073558) (lf 7584194637) (lf 123156577386536)) (node (lf 88520954929301) (lf 48933166964745) (lf 1007725) (lf 1144039661758087220)) (node (lf 87046200935750735069642768) (lf 48934106603545) (lf 3375445) (lf 131955086458956)) (node (lf 90673421238057828838834188) (lf 12986944728738600517664) (lf 16107044875) (lf 972874284790382640))) (node (node (node (lf 1695919) (lf 8191210149419573297200) (lf 1695919) (lf 1695919)) (lf 105015911276715) (lf 140203773485263) (lf 1144016571476688940)) (node (lf 120407194837147) (lf 14027432077) (lf 2089201) (lf 125356540198966)) (node (lf 55528894308389) (lf 1794139) (lf 3318163) (lf 119861129461846)) (node (lf 11745452199) (lf 13134604257418583777378) (lf 123155503644696) (lf 7674701293364533772296))) (node (node (node (lf 14027202705) (lf 1044949469739221062) (lf 14027202705) (lf 14027202705)) (lf 4094009373) (lf 16175194321) (lf 125355869110316)) (node (lf 85837127663781805736230924) (lf 123709085556881) (lf 3162391) (lf 128655343566906)) (node (lf 22542605918217) (lf 6510321693) (lf 3359083) (lf 125359358771296)) (node (lf 132503030833297) (lf 62129454243941) (lf 102265050841116) (lf 972858889278636052)))) (node (node (node (node (lf 73735) (lf 7010528447911373914144) (lf 73735) (lf 73735)) (lf 12148162708) (lf 61030076604459) (lf 94569274638376)) (node (lf 118209782161559) (lf 401441) (lf 7986798679) (lf 8043735278220454035508)) (node (lf 14966579355) (lf 103367511432038939215151174) (lf 3473723) (lf 117661435084876)) (node (lf 129205167055019) (lf 9371954918371161194702) (lf 3219847) (lf 792710508083281932))) (node (node (node (lf 112711552966797) (lf 855775193632063526) (lf 112711552966797) (lf 112711552966797)) (lf 1107989974220062870) (lf 7315497005) (lf 131952670539816)) (node (lf 88520954912905) (lf 57729796874249) (lf 892989) (lf 17047126068)) (node (lf 88521223381137) (lf 53332287332425) (lf 3490133) (lf 8265123246295321624660)) (node (lf 11812577450) (lf 123710025179297) (lf 94568200896536) (lf 118755510911046))) (node (node (node (lf 2214731785) (lf 999903577189695550) (lf 2214731785) (lf 2214731785)) (lf 104466155454618) (lf 9372026984762366017742) (lf 8412634126500250615852)) (node (lf 119857371906203) (lf 14966989007) (lf 3195139) (lf 17047142454)) (node (lf 88255274414894044227608580) (lf 104576584825608357357895706) (lf 3490145) (lf 126458199326806)) (node (lf 1450033) (lf 13134604257418583777316) (lf 131951596797976) (lf 8781505937789120135176))) (node (node (node (lf 46732801155093) (lf 8560262142076933308496) (lf 46732801155093) (lf 46732801155093)) (lf 105015911309471) (lf 16174948529) (lf 131952938975276)) (node (lf 720662262378037388) (lf 8855446076609906966672) (lf 3391773) (lf 13690830920)) (node (lf 7046766601) (lf 1826911) (lf 3162479) (lf 131956428636256)) (node (lf 1080961229026295952) (lf 62129454243881) (lf 8043735265026314502172) (lf 7010483406417541988374)))) (node (node (node (node (lf 10201727113) (lf 7969849211738563002400) (lf 10201727113) (lf 10201727113)) (lf 4228309031) (lf 1949931) (lf 8264979106917989695528)) (node (lf 117659959279767) (lf 1876181) (lf 17114783959) (lf 1144030865664933940)) (node (lf 8191210140627843104918) (lf 135254830153943) (lf 3408193) (lf 8634085144969901506636)) (node (lf 128655344107691) (lf 9371954918370892693662) (lf 3441021) (lf 792721503199559712))) (node (node (node (lf 918828892453732493) (lf 8781505954281794551846) (lf 918828892453732493) (lf 918828892453732493)) (lf 450585) (lf 13503516619794991923246) (lf 8264952087519248678956)) (node (lf 720660063086346376) (lf 12101532535098593320968) (lf 17114783967) (lf 139650191130678)) (node (lf 725166411895472272) (lf 123709622509781) (lf 3424599) (lf 123159530176596)) (node (lf 3288719399) (lf 15101272225) (lf 102264782405656) (lf 7969624018563054534664))) (node (node (node (lf 10805715085) (lf 7969930293024530235454) (lf 10805715085) (lf 10805715085)) (lf 4094124085) (lf 1974385) (lf 8634031084182186917932)) (node (lf 18143888236565) (lf 1712209) (lf 3227913) (lf 116560715481146)) (node (lf 127005338443943) (lf 1794202) (lf 3424613) (lf 8634085152666482901082)) (node (lf 3288702993) (lf 108203214755541699262988326) (lf 6862963500321660567580) (lf 7969930263337716285448))) (node (node (lf 117108525703317) (lf 140200551833775) (lf 1007735) (lf 8264979113515059462196)) (node (lf 87971467526284) (lf 6107603027) (lf 3244321) (lf 139652204494920)) (node (lf 128104984289417) (lf 12913148743045081579550) (lf 3457393) (lf 128658162139236)) (node (lf 3959857203) (lf 57731139051561) (lf 8265123215508996046876) (lf 8560036930209727168534)))) (node (node (node (node (lf 614411) (lf 1044931877552914468) (lf 614411) (lf 614411)) (lf 34638307680279) (lf 7315742821) (lf 8265096200508301541416)) (node (lf 5972893719) (lf 48933703852103) (lf 16577650871) (lf 119858847760436)) (node (lf 53328528777241) (lf 135254830145686) (lf 3408201) (lf 125358016593996)) (node (lf 24741897609229) (lf 53332690018337) (lf 3383707) (lf 127551604064292))) (node (node (node (lf 1433745) (lf 7969849217236121141290) (lf 1433745) (lf 1433745)) (lf 1531963) (lf 132507192058031) (lf 1144013272941756460)) (node (lf 972865490711117960) (lf 51132458688525) (lf 17114587327) (lf 1144030865799151670)) (node (lf 1008894837687255184) (lf 123159866687700) (lf 3440987) (lf 126458065109076)) (node (lf 11879702699) (lf 7181475939) (lf 116558433779736) (lf 7010483398720960593928))) (node (node (node (lf 11879456905) (lf 8560262132181328658494) (lf 11879456905) (lf 11879456905)) (lf 499757) (lf 13577312605488510992432) (lf 8634085127377715462188)) (node (lf 18143888187405) (lf 62128917192781) (lf 3244301) (lf 123157785346106)) (node (lf 126455515512999) (lf 6241869901) (lf 3359079) (lf 128657491050586)) (node (lf 97318524526761) (lf 130857454854310) (lf 98966515908636) (lf 7674701295563557027852))) (node (node (lf 116558702772373) (lf 1144019321196298398) (lf 811091) (lf 954862082686779444)) (node (lf 6375612447) (lf 12544308436063486623764) (lf 3440941) (lf 14630469704)) (node (lf 127554691580040) (lf 140202833862871) (lf 3391859) (lf 131956831289446)) (node (lf 12550856883) (lf 132506789404841) (lf 8486529180390187106332) (lf 8191210135125922136086))))))
set_option maxRecDepth 524288 in
private def p19397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24de16e845c90670ef424384e48fff1ffc10e8832926b0b7c20a493384f60e9a498c52f05f524be03c8212925b01dc07a45078ab2141a495c06b01e924a619b8306924f0efc1e4492587ca0f42491c2bb0799248615d834a923f0cc448ec2f705f9246e1df81850576104a48cc58504fe1172287c5670a1d13462688584922f161448ac559078d244e2b3841083cf079c2084907894a096448349118b0a09fc230490f894a241a486c4270b2523364668582921723b417d415f838e057a23cc47908fe0c3a484c08f0639241e21181850b0e2416274824085df019c177490380c6041c024410980c604240244901884a23ea47fc337115d13861df802489af135c00d427b8a9e164a07ec49d0909022607e84e1011107c60868249039209ea0f4c1f1007e07a247ec02f01ed22ce258832311651fd610c87f491f70ef41e448f985ea0c8c17e48f780ea083a277c4ef0a9523d62ab856a91e700bc0da48f183b20b841f988ef8b0a09fc23148ed8a5e164a475c35b074d23a62848555078e11fc17d48e7805e239606480f491c7023c470c49f063d237e2c2856708252376064835691b7127c047822a91b307f40c6825291af14ac28648d589e6164a469c54b0749234624f808f06720c6a467c0c906a9233629582fc9107072414041e78abe161a0f0c1e103cd04ce1ae8882825704cc0958048919701ec10848c983b20692276c4e909d9231e0c684189187230c2c348c58b0e07dc461c4e9048923060c6824c917f148c2a048bd83fa0932417c1f704891fee03d82128987130c12740e582420392271c7fb09c60874417488385ee0d422bec4970989159602b8048875f15942be4065821201941d747fb89c61fea43bc10b0199167602f859c90eb0de41a943158122025c18a80be8fe7109c22f459f838607b22cec1770031166e0fd820c8b33044c04842eb80c60ee4175459780be005a21dc43b0091164613f857c89ef0bdc2c8412789ee049a2cac1f70481164628984808a37146c259458d912600922c5c5390afd149602a8018882b164c2a783a4845f14942c94227844e120c11742a187ca0a8214fc2ad053d004e00780128827128420a44118942104a1e6c4a108210d3e251834e8697128c1a543cb890e0f2a012c4870799006e00d80248113004404440278036009a2c0c2df10ed082e245820a85ff122417f430389120c0a180c48906010bf624482fc84831294120435189460d421a6c4a3069915e62518882848b12941224243894a090a17dc48905f515be12f8874879f121c1e743c7890e0f1a1e4c487079115b62c585808ac7162c2b145378b1614da290c58b0a41155e2c585568aa316542c844ef8b2a13ba28ec58d0add146e28e851a8a27147428945038a3a140a27ac51d09e9153e2a8854e8a8715442a145398aa214e2297c5510a5d14962a8852489e7154427945678af215b22b2c5790ac9148e2bc85228ab315e42ac45018b3e14022afc59f0acd151e2cf855e89f3151c27c44b38b3a12ca2c9c59b096516462c984b28b0f164425945858b3212ca2c1c597096512062c384808aff1614240457d8b061202280c57d090113ee25188bc876701941d944eb80aa005a053c105014e0242273c5790a01001610e800489c7085c10c87f2899f043c26744df83ee095c27244cf80ce0ebe167804884430ebc18e421f837e01220f3c1e70091059e110821f09c9054e2ca857f090100ee00781670016004a002c00f0002151c27d8153000a000c2734001801e13642758000800f001c01d84e3099d135e26b84de917b0d6c17c83710699222e0e182808a171654285458f8382057229ec43107c514a62ca853c8a13165429444d389a614222c4c2d1009115de02a803089fb00f40184187830e00ec27184fc89ef13dc26bc58909ad13a62cf850889bb163c26e44e5890212cc445857c810f12042bb85528003004c000808689c300ec274858909c91356009803b09c21352271c58f09c5139e043801309ce163426a45778b3e15f22b4c5950ad113862c684e089a3117c13fc4d10aed09f613f804304f922ee047822c9173030c07148b580ea22d245bc48f053a0c3a45ac1fb041d229e02383968a2b12cc1d488a70b25134e269851491670e9c24482f50a9a14ac17e48b180ea22b2457c07b060d22b60fe820e91570e94454c529114f16542a548a5825e01dc07848a38672228603b8306913f07f403c820e8b031604240452b8b1614aa288c5430aa2144229dc59f0a7522761a6853f890214fc2c585808fab149c299c59f0a6514162c585048fa700ac09980f28fa3124c195808506210bce0e4819085d3071c0c942ab85d2010417942a589120c9417a82fa85430a943eb82a10fa50a9614f87d9054a1f4214fc2ab053e1f5244dc05d015e005a44cc1fd0419225e2128895890e0f3c449c4b30aae162c2cb413f81620d1209cc13f007a04e21d9c3b311230b3c178488f808604ea1c9c06303d90e3e1c98045071d0e5608483b3059e0e52446c4b30a76222e2cf85908aab16542aa48898346221e25985010af21662442c4a306be0aec1a8488386b60d322f2c25504c21792440c42910ff0764231487d894a07e41358255048121ee0e3816290f30d6c251837105f20d2a43bc42706ca0b0243ac1d90852068a439c2dd05c21c62438c29d0565) (ReplayFast.packedGroup 6 0x1c6433087010576098c16e822f12992a0e131867095030dc446988788ca319442108423083a194a519c335146529ce5398423083a19ba53fca7f0842108c32a4a7f8cda10bc3924a25893a05641fe83dc925703040c184128a3307fc51244ff83b213fc28c856f0352060c010824d01ee09a408c82908ec3128c3b041a78916160c2c2850509ce082c0d38021125529f608c80f094f707fc138824e94f3060c53bc1ff04e20932520c4a3148129d60ff827109322892539c783085219b23c6c95b12722202391c0230f1919ae0a488948ca31944391842f0cd51dd60a480248ca3109c21486508cc71dd421484250cc51dd63ba842d0cd529c6048831e93370d9c4cd44ef86ce13ba537c26314db05242c64a6b8476170a533ca6714d30d7c1ad871894cf1d641b28712944b28941264a658eb60d6c3b34a63829219c2530ca610eb20d842fe4a6186b60d9c2fc46878d0e0d7c34d4a5f85d2093231bc25f0c6d0726129824f0392064a52ec1ff1295296e2ab802481cb008c0724a59841206a252bc2330c812956263877a94a71a841b385de8e5f1cbc2f683650bf91cbe1b683670e3117c619083068bdf17bc1ad83610be117be39783670bdd29460f281b4949f10b42a84a4d92622522525c98d126324c42ad4a4985ee291e17a87468bab098412f85d48bef0dac2fb4a4586ba0da43424a43865e0bea2fbc35d06c617da520c2f7121528fe01781b2944305645104a3d84c605245154a3784c628da51dc25f0b2528e611c86248e230d741b483630e2128de0a489f4942328442ad4a3583ea12442804a33824609ea518c1ff145f12741164a2d808604da485c489121528ae2c2855909c128a624f808f0635289e0a484e0944b0ba44c04a1f883e287a511c423084218ca510c49d13011c6e38d842d0856194238dc663085e1c6a50fc4230842193a50eca1d0be60db43864a1d86d20dac2f64a1b94021a52283c5070415286611986c493ff27fc3504a1793ee177a50ac1e5035d284e210841f0e3d28462978302941f0cbc382494384661ae2470c8e11286023c1a24a0d830225b40da4a0b84721872504c3fb07a1281e01081b491db23b41814a058ece0c8c3a54a0383fe03f2500c2330d7927fe11c862693fb08cc2f049fb84661b0a4fcc613046a19ca4fbc2390ba527d625083bf083e224c1e449f3892e12122e2c121023a17124f8c4c90f09237e12e88de8bbb09742ee49af84ba26ba4f7c3f30e0d19d612e82550ce915ae2b58557129127b624386a493d7011404849e9821a0a02469c52911a5279e11c862e93cb08e431849e3847617424f0c2f50ad9277e11d85cc93bb0c0c17d8209128d276e094804893b3131c35749d584e227520b4c25d02d1275e24d831693ab126426249898a5e156a209c98908e611d4209854106a126262c388df0a7626224e9c49507c5274619d8316939f11fc18049cd84661b324e5c1ff13612726060824e938f048407349c591aa039a4e1c3bd07ce109448b49c185c209ea150c06703dd0a7e150829e937f08cc36049bd847218b24ddc53b0a9126e626486ae905f095c41749b784ba146e28d8290936b0a741ea4999883a26624b1c32300e204844b188f8936708cc36349b184661b2a4d7c2610bbd26b630480710e85022624486948023004404448df8942237a4d5c50b10f926a6090827a934f109425949a5883a1de24d1c32f0e0526861978706933f076c47745dd84c217724c9c487132526761f9898c93370484071499985c223ba277c121075613bc0714997838e06624cac32f06461bea4c9c4a1083e264a462c2571189264e1df88de918b129446245db8f0610943bb431586461a620b4c26104aa176a089c113062900160b4800493230ce448e498f80c2005a26bc25b09ad247e1ae891e931b107c4a449038386240a270c41f09c1250620e894092030f9c48048f986c623e24c5c1c70321262623f8350930f0b4c0e58048930b0b7c1d249838916129412b8584910f05240d341a5910e06924c0c1ff045125fe21283c692fb07f4127497b80b600da4bcc49707060c5a4bbc38306a925d6247878092e3019c03183ba8fb70fcc4b843ef87e60fb43b942af893a0f6a154c61b07de1c12150c2a905410a7e15487d9053e1f6a154c2a9055d25ce381897187f218a2009c3e707e61c12004c009002525be21283cf1272117a4b6c055006522e608780cc89af0d8445c40138096135c00944518142013c009444f889e011c228496b831a06ba4b4c32706561cda4b3c42b078d03a6074803292cb0d7417b82fa92c714242a583aa84f709ec1d54961893e08c24a8c18510f90aa615382a3055221ba48ec49f121111e60648950856311e41ea412786ba247201dc12700750abe15882ad055e21aa158c8650562219a4afc3bf083e0f224aec3bd078d256e0a4842d079d256617a88b692af1094499495585ea0bea3dcc09f0f71162e247858b116d254e17a88b7074a14cc2a44005813a00124a8c1ff049d253e11e823b0c2515062b38540913b0d8425181f9018622724a6c42f0581252e24f848492930efc1e348e9884a0d8c19783f311d1251e23f8024928b161429182c49287127c18b458186ca08bc2c0494188660f041e6493f805e06c249ec33d060d24ee03582129273155c2ba43a986de0ea248dc4211235)) (q (ReplayFast.packedGroup 6 0x286453d865714ed1cce4be88bd0caf03040c1825f0d1e161c2a1855f069a1ccc2084215834a09c410a83a394321a8210ac1a504e21b140fe823711ee171a0d2c2e90cae22641b18aaf090e2a140d2863d0cda197420f825d0b0614ac11785af0326295a0d2c3a305d22abc542865711320d8c243842d1562097c2c185570a5608540d28a270437131c35642158d5608bc11985cd03261b2a0d2caaf150a0d8c24b81a5029229120d2c25f06c60efc0ec8487085a0bdc0d282150a3219ca0d2c42d06c6121c12f85830a560bdc0d242158aa2145c148821504361392558caaf1132125c28c89608747226413883a314ae18f21d1c2e90cae22641388aaf04d20e8c53ec4c7136128ee1f486809363273435643a3950a25841d189b10d550e8e17b842d06c6121c12f81d90d1e154429785170522069617d811906c61a3c2a182f7073e0e8c2bc834b0cfe030420781a501e5250e4a1868c92c327ec34f488d8a7615e22b5c56b12551cce1b784310989195e1748aaf0e66195c32c87410e6a223434a814904c60d6c4b0488d892e22344f0c2710a31223635e81fd11ee2a0a174c89905d21cdc3b686610e921a840a4888d14ea1b12446c1f5092628ea174c1331562223444c89e105d229f4191823314ea1b0253ec2e914ea121c1b18a8504ba164c29789fb05ee0bf40358233150a1b043ab8371018229f449942e9950a0d8c243863d0d321a7c18a86ab04be1a3c1b8852f0a8624cc2bc88f90232030417449e1911a22640648a7b156626c444c888d156609740648a7b06c6121c25083bf0b06155c27081490cb627843204ab386c618f434c83150d56097c17a84a112152ac626386628caf10b420f8656911b2264243872d0cb21d0434a842d04be128455880c10192223439a4ab194f628023abc6cb0c821b043ab86c2950708dc2df48bf917e0b02522c41f0942275251dc3bf0942121c17a85010aa61382480c5571201069e0a481f5034d28ae0fa84930ad927860fa849313c1288e2ab854c943f0b7c13d49d584be25862438a2a834b00840d246638cc61074211841f0cc922361ad888d09f524ae1df8410923f128444989489227140c2ae41a584be07640d2491185c228ca455c93908c51f462c283bf12251d862ab84fe8eaf13ec2a1868e8e3715041e64711860226244a4469d818213ea34dc1f505f2124c2724697943e1c6a349c48713e90c462498310872f01041cb468f8942108c51d4687866a1bd2342c2350d7904ce44c813285df0bbc033804703d91a0e31f83a48cff076412f891089a30764268465f8a760d32107c06b041d193616d832f1156259231fc54f0af518e617c83710fa118de16f84608c6b076422f45718a8e15c2099c8dd026518ce250878485d301ac078423189421542117c06f123d064e047823082670a540998635052e2a8c0c986850d1a1a0434a869f0d560bdc15d8638832718d455186870d2218dc34d413382660a540c982e90e2208bc31984af04c6197433686550c9618ee17b82bb065e18e616d82fb0582148c296463385d21c444fd8a7f148208cc554434f84661ad2117c7170c9a1db4263822e85d30a5c5004193852e1d1438887711506197c2458a7f0b2614bc0c986ff0e260cbc16d830304f625140358119004203da0c9c70b065e2902099c29502660a5c551808905d229ec53b80c1098e064c1b7834f0d2e1a7c52286350d3a0bdc2bc86330a86152c2c983a50cfa18ea1a7c6830cfe1a3c349834f0d210ba614b813315460a54174863f148a1a7c5208635944618d431c4697948a1a6c32686378c6e2902174c2970d2d04ce14a82970eae2a145338a7f091604cc53d8a77018209742c985430a9e0ba40c9836f0af21c4c37f82db065e0e922bcc2f70af1064e4ea81cb03250ba638c8aa50eb222143b64133852e1d5c5338a7f091607fc12e87710ec20ba40e48a850b26150c29781ff0182092409987130dfe0b6c51982a50b861d1c04789608ec329fc2458a850b26150c0ff825301821d94099c1330e520aec3c24757950a299c53f87350e821964386826305761d1453d892b14ed1c5e25184a10ead197e25087608c9b197c21084230c99197e38b842f0cbd2abe1c188ce955b0ff41e84aab84ba097c31e433186622a7a399c4a309421cca198c33106661c02554c6c5065e1ad2553c36306ba1d62552c75905ee1cda551c6810d420cbc34a4aa18d0208ec2dd4a5f8466297a54fc5c70b760cbc2df4a9d847216b254cc1d911dd2a5e17a890a932b2a644ca8a9692d32a644ca85bf12d21cb254cca990e6d2a6e1ad873491a70d6c4694a998e020c943a44a978e5a0ca437a467d85be0b8433e48a580ee229401a80f491a713ec1b888d2869f0aec16d834e952b0f0421984108d3b128c250869c937716c411b8672869f0d6c1d289bb069d2a4e1f686a8952307f4465463f84be18fa547c25f0c71183612f860c8c77097c31d4689820e03c231ac42f0d1118ce294855104be18e431988850c691a161b2835b0d090e460208390845f08bc3ac4a8d86e21d4a1cec39d10b20e8c40c439d873e0e7440a43a1902e215c1d0885c93d727ac18f4a8b846608ec2d94a8985c22202543c1d90cd92a1625184a10ebd297e11c8614846307fc138849914be08c24a6c5870a76221249ac365126908be2458a670ede) (q (ReplayFast.packedGroup 6 0xee027803a949f121c5274ad5891209544764ad383ca0602568c35f0b052b3e12f81d905212b360908367074d2b2e5658783084e1c92565c41d08421c9a564c03f0082114a563c043008a114a562c41913160f8a528c02f14a1015602a803495871d5438583250e8920464088845051e205a11ec23d158310041e84ab3807a04bc559428185ee0c0208ac115050122d624e83e0887f10e421f81988f47040c069465783fe195a11ec9e50f4618c445a823d0ba1282e505868c957f28e434f4abd83f603f20d1c18503452aee14e87548dd3129425086e895030d6c54046dd8946129436e4ab9819203ca55bcab70e6e0d943864ab786c60da438c4ab5885e0b6c1b2827a9567034c0794ab186c60eaa554c1bf038a1062552c10b01252a7e08580908b2b095c2ca4905920a149a535ca6b0c792a7611682290222024a442c03d11092a3e31582390d510226245808894cb29943384a478dda09ac36743858d8608d431242e785ce291c39a40c7870a031c1aa4129818a09bc094808b022d2a2e30d862705b61872541c2390c3529f634c8a6f8472188a535c67b030a1aaa532c785030a1bb252dc41b087a0642520c64b0cc20cbc32c4a3786ae03ac18349fb82461a1e1b282db07550cc61988a9f0d0e1cda31dc4210c7527e6063812901e127964f286ae93eb00bc16449e1811e089a4edc0750425231624588c493932a8c1198aa90d79253e3858745065e1dc2423c87d0dad206636d887d0d8520461428287102116e613585b89027204c142828f1031204e42382871025020604081fb090924a64fa894f153916b64948235046e16b2494c5b3047a1852465ca830d791e8e31882350d9d1d8631082390d2904f60208045027919ae09789da8a33041c14044ff8f4623ba17eca5f13f109b635681db0c2507260c6841a834f098c33541a58266132c17e8a5b034e069452e866303fe232c4fd87510f0627bc38386ab065a173403b866d0292272427f41a7834e19c409981a514b607fc3b08929093e072406280eb13c209b428c4761834e1e1c51b82fd034a198c52d81a703fe1abc0a4825f0e161d541f9832d0ec201dc2e84a37834a296c0ff88ca834b069c3c281a70ce2296c0d38a41090e1d140d287650d5e0d7451b8a458f0e0fcc38541a583fe0692520c1ff04190c9e5228a4106660c9c37d4a5b94b6069c34e4a6385ee0d7432f4a5b834e07f417e8a910e8a23dc2e883330e15293624d83dc948b1cb42df832d0de929062dd83250b8128f618e8599062d289e53186ae93c3085416449c98aae256a17ec2fd13c222844e481a713a927ee12e8a8e93eb253c2d8417d880605f24f1c66902921aa24f0c2fd0266069c4e4833d13a926f64de86aa93ab278c35749cb8292051c30748f191e21ab21e6c3bf0799272654882fc93770fa43bf494d899604ca17ec2fd026607fc0fe84c90d39249e21989b485fb069c11781a50e8a0bf4336875f04be22f61ae8a4085fb069c3a282fd034a1d9217ec2f705f9197e32f85868d1f244c0d442fd8ce218cc1178487034a1d941ae868f0a5e0bf403589d50292084435747618ec2249a45dc3f31499221602083988a8315041ae835f0e19150639a83690e250ba613a80c5049d0b9e17b82f90e59085617382e50091069e2648132832715044424133834e04cc3b38133034e064c3bb41a5819207220c9c133034e1dec09981a7034a1a940c981ff1365064e0d381330cce069410a8a650eb61a940c982e90e96228c4a58a8a85d31284131848b0846161c29d84fb05d2272210ac133034e085435241a583fa06920d3c8bb0eda22ec0d384a1083e0efc0fe86a10cc224b40c988dd0526299a45dc8bb117a272c0d345078292098c28384e0925b121c53748f187e61a0245ec8bb034e07fc52b88bb04ba0efc20f84a1034e07fc243814914b6160c1ad89fa9177069c0fe88f111791d5e3b783f30e011c5e250835f12991a6e11d85c6834f069c34d8a1914ea1dc234dc1a7034a1a820d3c193034e228c0d2869b093e1c5c28c827113c51c5e4f086ae8d37064c0d388a3034a116654589ba834f22ec0d381a508b20d6c2518193045e1a6c060845904ba0d6c251822f090e161c29d84fb14ea1d5234dc25d090e29ec1298671030612cc281823b110e1744010892c88b30d6c24386ab0c7a1a64347854309f6030453d86ae834f22ec0d288f108b203040d3445986b60d1c24382330ead069e0d288bb11e209741ad84a3045e121c1298183034e0efc22c81490c821a6c32d41a784ba08bc33681a70d951166478835b09460efc12e822f090e161c4fa855f0822295c24384b30a061c5c0d1845914f923c61ad84a3045e121c31e825f0d5e131c35688f10d0122ee51388bb019229d43b24a27834a22f44fdc8dd13f522f646e869e917729ec46e87648e6729ac34f41a59196064e0c981330ef6064c3b881930ce2069444c822f03260d8c24386330d5e28f43c247178d5e1b3c13181a68d3b1abc11986ce8caf127c45d422f885a107c33641a58e8a064e0d281330e7604cc33388990d4a098c3bb842309421d9c1b184890b2614bc2a182150eb608bc2e489b3032629ec34e874a85d309c44d94215819229ec4d941a585d22abc0d28717092e1cdc3ac8aa5154e08543b683bf083e198424387330d4219841df841f090e) (ReplayFast.packedGroup 6 0x2a0e541868083a7074c0ed866e970b121c244873a873f096c1cf4b838d8e2e0611a862896ff1b3413586ea96fb174c11a85e096f71b345bcc2350c5d2dde31781d90c1d11460b5845086970d7c1e08433069501a600a813500d12dd62e7823b0d59135625286ec859b1dbc3a983230e8506c643d817880a306340d8400f80a2003c0dc82cd09a92dce38583250ea92dc645c80d085e3019c178432b8e020cac2dd48d592560d9c46a4b6f8b821bec19a8748861b0c2c18687f896db120c1ee4b6b80620b225b4cb690e3e10bc3334b69885a10ac32a4ad9845e199c21187768a930c941528ad905650ac6158854907490e9e1f483a68b170ca417c83710b15050620483d0803b050400e4b67884a20ca5b2c0c316b92426243891e919b0b84340439f85ee030c2528a63119a0e7c4844b6385be118a5b0c2e113510e561ca85e68a23111420b424386d6030c17b851104850e5603886d686330e5418c4b5f8cf608ec2db469b8d361a825aec26b048520b6416854b09120b6c19788ed0756037c4a24b5b82422baa5acc9e70d592d5e2ef823b0b552d5631482390d492d4e1c18977092e21dc18d4b518ede04843044b4f92da05e25a6c87b02c6073420c49a193421db25a5c5c904761a925a4c483132e2bc41ee4b47898e1b325a2c2bb15012d0e1b882db117d18d6214863481c709940714a4386c6290a0d1c423034506961e281a49647019c5914b4189360f6a590c05f164111ae033846a945702a403e43e189360f82163c0ed0d1d042e08580d280b7016c163492d885a24b24dbc48b136d104e25184129177107c45d4711883e1c4233fc4290cfd13be13084ee81cb097c072496386d6258a326c48b145518ee1b1864c8ad7107c2b540e986ba18ea02bc05701d12cfe0e081088a37129428d4b3d80f22cb238dc3650e35021604288029677161c27482428fa3109c3e84b398912233259bc077017d2cd619e88a08cbf0d84061865e88a70b4c2294b3384c2160a449c48707d20ef4215889312cd2cc624e8b0e933701c44cd40e380e20dac0714b278f021e1c219878496470b445914aff89360c7257bc441082d266624c822915ee08b2379c48709121bca0c3c41b082e072c22a401d803a061a105c1f704ae082a26bc0c304b6047413584d709da090a22dc0c304850e9e1de896681c3150c29485930a9603841d34153894a07e40a943a98862116c1d484c4905f06144174481877a123c240454786b60ca41b884148a6712844cc416187b20582158c48f0a66151c15845d784be09542eb48ed891223b2516c03f14592b9602b8036952b129457249c5830a2a521bec37d063126ee03c83068a1f104428782409213096c46a84d68d1f015c019421183e60842269c49b12110a46135887d09a60a421f7cb2707de1a3c3bc49398d6a08cc340468f878a0fbc4dd43c98d1e0f223e8c2df08b910f620f87d0887710f421d47898f121e2c4e24921884a0f9c1de845d12720f1a45fc35f08420aec45f89208f73019c44840a381461ee2443c1f7083e09940a48aff030a221c06d820a965f131c11e4b2d86720c1a54ac41d15292cae21983ed08b92ca6218841896170d0c1834aa796160dac1b3873695372a9c54d873694c7128c2448a6288d7071423581ec964f1c0c0098708964b106c22744d989f213622c4c067038a1622591c46b05e12c860b88018921f13244ea422184420c7a3f8c02901ed1f062de823b0d19191e12c81f9121d190e321826b0c8d16e62dc85b48f731ee43e0809d0fe11ee605287b8935309844d44b1f88720f72129c253021a093258ec485048e106a2f1c26104aa178a38bc4210e2d2c6e09084d6963309540fc826b121d287e1b28a1e8e370b7c1d5451b84aa146a1a5c2bb08421c6c1a54b17841a2c5624183da962713a443e434d85f20d324d4c36713512c4624183e0961f05641f048ab892a22aa586c15903ca0ffc0bd4b0b8be60d8c2fe496b831a25ac584c1b300b200ca583c26706ce1542582c36f0a29021e04383c6858f0b1c0194917877a245a581c0710bd5247e20f891e93471cec4d187669603016407b4aff83ee06141224a4d8816293257ec44108312bee0f181b495f300a40da45f7839e17da4afc2dd11dd244e0c2895f122615ba57bc279012528861388a2091730d5c45c8352834709640d148ab88820f6a0b6c42502d605b445583ce95eb125422083dc924f0fb4493492185f22482579c439082d2bc60e5819895df05640bd482d89120dac2a841438286051435242a98552186c31483f30c5d0aa615487090f7b0fdc3bc42a987f20aa2051c09b0142028c3de4649868e033a1d0c429084a1922176c03d008a0bb2121c1f9048508061008484873b087441641c7873a0e820aec1c702b92bb6275817882c307340b048eb86e223aa575c36712652ba6241820c875f0ebc1ea4ae790f605ea572c25b0aa117de2b385f695c70e0c1a945118a220d323e8c4870fa12b863bb8adf88561c9256ec6c904661aa20c7c18f031204ca56dc2df0a292b66284851e8b03109c2c044c38906032426188ce930b0d944c24ad7818613ea4f6c1f704ae090a416c2191059266e1b583028a0312940fb85008bef17dc0c181ae925709844cd43cd883e0f322fbc41f125517be2fb85ee8bab09742ea4957891627b2027c48712ad)))) (q (q (ReplayFast.packedGroup 6 0x197a0f3c4a103cd0f26251854682df10b41e4416d82de05b221ec4a108790a4612a82908903121c2404a35883a2caa493c48b146903961b380e48bf7123c49345a98b52048c2fd415782ae077c0bc4aa5805a2bea548c49b07c52a0610989bb00fd29c60da8939036526ee51f88f31273077c0cc491b83be05ea478c495090923ae03d8b0a8c1b097430648d985ae27d2469cac708a629c2063c379018d032e0658356818f031c53848b383ca2b9c50a48b186de0d4a132c36b04c922b602a80f6915719ac07b44d989b2053a137c08b04de089a44fc1210d0d223e252890a8cf3095412e859b0cf10996132807116711b8625286e0872f00f41cb422d8116089a049c0930459038e0ff80e3049d175e13085d6911b09845ad488b911605ea3edc131166d1e8e1388478889b113422580488f13109c50f46ff87420e4a370c4a10dc11bf601780f28de701e449e410b826203c408580b88ceb110c22280488bd701bc38545dd86e22272270c0230f11064e1b882f91139038606182f901c101be263806e81c3064c48d406f8e1217ac037836709921c02037c70301c2138403789390bba12dc34082390c3628841f887048bd703842f544e18cea138403746758f4601be07085e30de601bc25b8703090e19d436987090bd61094264870106ce164c2a189bb127222e437f8ad713221bea379c703090e1bcc19080e100de17ac13087a306720cf438484250e021bec0908367096e164c2a7893311d60dbc37e47a391322a82379c06f0cea0ce426480e10bc60c8425b8703090e17ac38487010df610940908aeb06de0dc437e46759542166c5c845e983be078c02443a1807e223a09bc041008a04da115c38b0091083e3d180f481c31c2411583a101c201bc10784c911ba01dc25b8703090e1c0432586ff04be0d6c25985030bd223c2270c89f00dd08ae384806f01c2083c2648077114608ac4738703115a0ecc47e8119096e1c0437f86fb0d020d6c1b8825d009d08ae03780e1041e23741d9806f0992228c25b8703090e109437787010dfe1bec16f83711502234c49a82bb0182097438388d90d01083e070806f15222a82070c4c900de12dc379836f045619d44ab80e10e062a843848757084a083c377893507670c84450420f8de608ac07086d30e062a84384806f00ee0fbc1f283b31156083c325897303b21f6c27043b391fa0ecc4fa46f3899201bc115867512ae1bcc381870901c20f943de83ef0eae056457a8973111a0a4c377488d896e160415d86fd86a61bfa070c22b0e061c24212806f12ae19d42648aa111420c8414984b70e121bbc380836505be038450f46f3845624e2107c20f0d01070e0f681c3038a13122cbc17f0b2e05ea344c1af036601640f7422b8ff601ba107c1490c9504360868688806f016401b406f898e01bc37a40e3954a08aa037c7030dfa132410788b300de1bcc384870101c60cc444c8ab281c712dc2f58261084a164c2798b330a56048444c86811606038c09380c112ee1bfa37ec8b300de2abc264888d06ba0d8c37e488d8e06132403788b30e12223419888b115672a8c11986b511b707fc13888da8bd3052411985e90add22360378aaf0dfe0bdc212888c91e322b434048b38df6132438188f1174622ca478c3630e0122ce17a84c900de2654446cb99096e097448545e994f21ad22bcc25d0d0101be263806e87bf03044bb420f86d60d8c2f4406f8da601bc37987030e12109437a84b704aa132438083630b0614ac1a98383132a255437d40e1851e23ba037c4c700dd03760158ab281b30dc406e81271166149c06c888c81bb0374070857880df1bd437f86d317420a6c37984b705ee0d743818ba507ca25cc3de83ef077e107c12a85850b2612cc27385670a5e144c3848b5d0d6a0564037864b03b206140d18411029210c4180868116da083a037c15906ba095425b85930a5e0f9417b859b11e20f7c225844d060201ac0378b0311fa19ac2dd4b5d84aa2d725d2c6f317421b4c381835d04aa247c3834b5d83f209ac43e8b5d120e060c061864b147e17aa2fbc27f084a17dc22f4ba18dfe1c0c5d08ba3884a1c225d0cba107ca22ac1f74ba18de61c0c5d08af70e092e8625b835d0da6095448b4b9f82b22bd23edc7db0ab90f3615d83cc973709541f846f986921be25cacaa900b207b225bc4b70e152dbe0ff8484896f2dbc1ab8b9b172a12dc5cec4850496106a25bcb6f096e0d4a5cdc4a10e0d2c0e58186f491532b3445488f8973322643404b6f89461bfa028c02900a10cae1958b6e972f152c5664b95894a1b4a3d1c7a301ed2e4e03181bf03dd2e462dd82370d69249e1e0892695a30bd459c492388562b42210c42112452e3e12d8242931326244bf4b8d886618d25c5c41d09c92b462518ad08ff314b421283e70ff1245612a8b5c8ff30ef448a439d873a1fe25c4c41d086611725a1c44113a5270e1de83e7078d0fc624389c287d72d0c1f5877307ee1c121f5c3f107d61c0a5a1c61b0c520fa43154805832210623f6c805043a1fb249bcb2710c523d6313862d0c46186c3128b430c39072e20b841b039606420afc15f1301215621389369083218c42a840f10810f364c688f507992e1e26389e493df1bac1f986d292e71ddc4f787828fb7140c0d147bd8fb61c243de862e8fb71f6c4b983f50c35) (ReplayFast.packedGroup 6 0x14c2658a47082e22e436e8b71154a2e1413e8675025a0cdc0db82d70152045c1b783810ca60bb43a28a49060214ac599860a85af1f840c041b7866e105c2658431083622e45c28483039e06ac16482d7076227440db877b059710943c341b78dba1d1452483010a5a14bc13f859308c217920d8c42508561c9a029c031125e0a6a00fcb09035d00460058213006224bc106848304fa06c445c80d1099a079450a8a470022265c1ac8179016602a418e4011942a0794552892f042609f404c841703162bcc21d8163116605e423680b3015e02a408b838f0612253c422885710a6205c41882170ffa014c0db801f059600421ccc40307de24da1acc33f132a0e3c592885c85db12bc21282428363002c26681e5142a28340da83ff12da06c2175c187008a0b4c06683588017002c26582ea81c3291c07042eb85d60a5401881cb00161bcc5c28a47066e0bb4070433791720c665d1873506c217ca176c6f3170a1ba433185d70b0614ac2ab8a470bd62e143318213041a01ac0f980b1060211fc1e3897313de241c17842eb84fa0bac0e58197148e2ab42278b2714ca210a175c03100161bcc14d41eb922a1cd406185f2826f06044e1817e81c31b8c363877703f20baa005c20d03e6084c03581370bae002c5608b85154e291c26a8a5b01621e14175894f01c1002e005813704fa291c0f581cb0f0e065c3858295033f0aac01c88731042215c3ef883d033e2902005c321041a07cc109806b026e175c0058ac1170a2a9c52384d503961e1405880e105d71b8c483866681c3107c47640b181c21962005c031042602c4059827d0406059452382eb078a072c3c38197052a0aac01c800b001b21cc562400b902a20843ef883d0f8e002c006819f09b10bae09b81eb954e175c5c285eb03961e1c3c2877b07e6247a09bc92f0061047e11b86cc814b04842e34031806202943fa801700c2047c1dd8041007a083444c8483117228f41cc411f8f7e2e4a052c89901490416429883f081e2182070c741120e1b5a053c105012102965c980a5041a120c0538297052628f404a85eb01c204dc34781b505d6174413e8a4703d50386053820d090628f404a80a30ba1029e01883b7066e025413e8a470c8502963df83070f7e00c414982971172047c51680a70322029420d827d01c2291c04fc09f0ffa02743e441eb813e0652052c0a711722b9c18c85eb03d6132c201409f813e02943dd419590ae1f24151884c823f00c43df8293052e22e408f80950146132c2dc827d0bd60654070841b0a22064208fc7bf006209f42f5829315ce047c05185b9099606561f784030f9a2144153885e823f02442cc83bb09960bb2018c7ef113200c4408811f04fa065411b86ce832b16e41988aa70b5e16dc2d985cd0f56191a08fc3450063226410987bf04fa204409c811f0aee00c427e803f0122065405185b90b5e16ac2db85c70b9a0614090880e823f133408f898f08dd047e3df881104fa083408f801700be1c740e3c4831479047e035827d027208340f9829705261cbc34b8bb7023e028c54f859906aa071c36f87590d8a135c2fe4bb78b7216bc2db85c90b9a121c48347bf860a084a321c7bf0ba111be236846f0301047e3978139023e190a548ca9102ea2d02569c03f02c5204640887ef976a2b4c26647bf8f7e028404d87ba8f7f1fbc04e87be95a72acc1ff8ad2976b005c275805f03692ece0fe81ca94b7296c20b4bb1808600f40f64b8f846e1782408c89903951c7609c832b102103862e685ab0b82170c2db85c90b7a03842d7466594922ce2329cb8f0e75138625184a50db5090e3a186cd0c121d8c12186ea84cf1b744768744823f182c08f872904ce1382327c6530852109c212864e8ca7194c332842f0e39194e215842d0ca52ebe214842d0ef12c963b8876506e21d524ebc49b15f5114e0e2844f08a6275a110c0a704410bc633383f30cdd011e02382f0815702ac18f41eb83d60a7a2ddc8730e4e0b6c3b7413f827e029c18e40ab81560c5a156c2ad0fc507ae182807e808f011c02081ea810b0aac2dd86fb0d6a0214562c7090dde0b7c380483b88722b123f0c3d902f10ab615682a30fc105860ae8161083116d62e783f30b910cb605185b486570cb4195483982ee05c45884825964a10623fac89b04251f0e3e188290546209210bc7f5043a085c3fe47f58fea20c23e2c7c510720a8c41d4bad8866117a5d5c3c108660eba049c1fb093a024a341c899052a06d40d78033007e066219ac2e10d050cb6196833506521702196c5c7065a1d225d4c29905552e9e30e82bb0c492846508898c823f17443b8811f0c152e960c2865897470dac1ae85f8971f180437186c7171e1d6a5d0c2db0e4d1a0e341846297330dac252825b16712e4e03f821296bb12242c28559078e11fc4854b5b85ba152259bc29d0a912cae44283ba95f323cc51f81bf837e06624e7c4a511dd1fc64e783c6825f04bc3f841e183c22be40244b0b81862452292c5250b3a06d2581c2f9124d0846035821095f70d1451e4aed91e62e4c51f468b85b61a2a2e2caad0b892bae1708b8895cf126c19b8a3c8e2b0b8438a422b871a08aa559c1e50b89270e0e081628b8b06bc0da887b15d916a62e285a88a03122c28047db867a1f6a228c4251385002e00584508cbf12843554547894a)) (q (ReplayFast.packedGroup 6 0xee5c2830d14fe0b5c01d88ed07d21cfa0a7c4c70b36132419985d7053e084c03c8a1d00d62654574805394fe0b5c242805311da07cc3a0873f0dae053c3a183c1086609ac2874333898e132414f821300f228740e5820d0b36007c43d818303e601ac4ca829b07a205d41f281cf082e22e421882a3066e1b5435c826b06650cde19b84e10682109c2b9866500a6142c42343418fe60cda199c3330ddd0cde3b186cd0dd61d0c4b288d710f90cce38686d50e1e2414152432d8dca18143ae8b650d910c9e371826b0d8d0c7e15d8412861b1ddc37186c71632199a068c7050c961bd4383843301a10c263a7873f06461daa181c2a31626161a14fc213041a0a7c263801783f6100c00b42ed87d21daa175c1f90a261202172c5cf0b7a172c2e085c30b8e173417c83710695042e0858640827304e424385a90f3500ee2438a7f0966161428985590076259c1d383bf0ef90b5e25284a10dcd047633689090ccd0296073811d01490ab625a84168547098412a85e6853f0a5c03f411f823e173a121cb7f0485088621784290e4d085e2cd81cd8992002a0dbc447082d05d65a781b4822b27a408a835482e70e4c0bc414d85a6061a095c00b092a11041f1812393162bf203dc07b11710476091811d0bf9042e11b85ae820b060c20d40fb94262b7a076c4a30ec9038624389168023097c00840d1891202c612f84d080eb019c03a40a78e1e0da439640a1975e19bc21286668137097c0684097855a1eda03acaa903d9011636382370b9101064d08b5c80170104265800a8077011436a400b913201d404b844f001609f4020839b148e2c9c1cc829713b60a545c88213041a005c0f984830076065c2e888430136053c2a0833310ea028204dc27d148e17445c887ad0162026c19980a18682218201dc8230426276c06a85c5176a29c40b987cf01d603b441b880b103603ec050803a8137291c13e85d10136088440d409b8136028440087cf09d6029a04bc0970419029e54f80a701e5025e00589db00161fec070807504fa072c1938341082e061c5da8b9105a2025a070c00b13b601042418075030e28f41d689ea802f04dc2cb8ad3002d01d644c807481231d941ae874480eb083400589db04262ab40488b1500ea002c564801700f62b240c0812d13760a6a04fc2550b6d01d60488b1516220734005807b00ea0104221812b07a202542f583270682027c0518bb51316106a04fc27d0b7216d442f40918016276c1098075012a120c13e800b00f60d0404883e302ea291c04f85d0812301d4005807b06820c9c04a827d07b2085c0488ac9148e16cc00b809e81230f6400580750082110c222812b04fa025403d8341064e085c5d98bb5065901d644c820d0082002c43a80750016010424d887501222d040e383e1039a234c08283d101c104165d983b513e9038647f829a8123024402083fd001623fc5c281f30536105c4dd8a470f0a1bb43b286710e8a0d7448340c7846e1b2a048c3fd093601040058091018e0de44e84091812201d603a833b0215024624d88ff147a0a6c04883ad063d024654f80a7012203cc0218ac7005e0412020c8990081034612a8644808b1ae432a89510e49010602084cd008a105c068820d142a2d2445940d18016133411e85eb008a010420b8a470dd209f40cb8b170ff62e143bd80e10e8a1e041de83e9036e0f1c4208559029a1db2020c4cd00160f941ff840101a2296c374804105262e143bd80e10e8a1e044ae81b70ab21614117c3630ee1010600584cd080201020dbc25f0ce10656484877c81a30ffc068414f8e822e9436b414d86c61612001c14d0006053a0bbc3e70bed055e12a86ea81a3276c559404580160114266846508ce0b2414982950bd6276c06841358b0a242c2ac894681c312b411780e081a313ac1a2829e80831fec14d403f807e010422a40458016276c022405580aa02d407b4045808a133450a843f15650116005804501a222bc11e829a825b07140f640d180160114457833105562e440688017007e2b24082c1910835034613e8097948e0652029c6bd15aa1aca022c00b0ff60d12018c015026a02f2008c2610bb1002e44c80310016083410981f3090624bc035801107a22b04556829507ca007c0c1887b022e105c0c3810508620b44020804505a6034401980ab036a025c0bb8a1d148e09f409680530d6e1fb43ff84e3061a1be2029c27d00a60c343aa412d948e1b7413e812d0bc61bc437b830311da149c21384e904821b42096c053025a0c0c296827f0f0e2154394412d8d7e1fb41ce84e306921cc414e872a822f0a5400f89390d0504161758416815f1f3442d82a310a1014e3e5884f05462162008c27d0022132c0578a4700a62c9c227840307de218a029c031001624bc008820d00a6132c45c80af0ef60cdc523821300d6120c13e85eb022e04b40828a910f0a055c0d78b4907ca1d14524871082af05dc5908b6c820b132c0ab8199035e06dc10a83b9017a02343c281050e8a2924192871104cf0fcc3a941b7853e05cc1f1412d91721dec5638af1035e114c2c487850e8a20e414f8a4907ca1c4208bc5eb11721dec03583210596099c08b83f30bc9045e3c28a110e8902be018801100a6132c1098417022e100c0c3813705a60b9405980af0775045e018800b125e084c0358011041a) (q (ReplayFast.packedGroup 6 0x13c03d8097014a1af204bc4c9059a10942528aa703f2106c1ab82a303060304461407b940a1cea027c041094a031c00b84c902162a9c08f8b85009e1b1c35e86c10d92178436682f5077a096c2128b9904221392027c4a509922a9c5c2800103f2106c1ab82a303060304122851309662e042128b788083005c264810b154e000408f82a9080a2e1437286190d661b6437186d70dd60ef40a882f5084a106c1ab809b054605740f887f70f42059c41a40178216000426484c7023e0aa45c284e1009e021403d8017013a025c02085fc812f01ec05281f9059a031c17385ef04b6025c2b080a301b22d9c04f40d98ed61d241de8151113a0c2c1eb40a5814a1b02051c75d16ce1d8a04bc0c70a52028c1de81530d821b0c56b86c480f7031c173873f0e6e17cc35e872d00f61cd200bc2e709c217bc00082a3002e025c485404f89c22e142f785e70db61b6437186df0dae1bac1b88323084a03640ba804f01ae298a08fc0010281042e45c820d03e60a5c264800109c2031c04980ab1706121c08586c10d861b242f082f915ae0ef429f410b846a031c30a810b0c49044600085ac8217121c31586230ba60ef40c940938126189a07cc0011705031e06386c1091e1b22063c49109261d3a055c619046a1aca052c3230d89027e3a783230e7d027631386230646188204dc87706ad024e11a86c480f70ef42ee4053846a1b2a022c76304862a343b74041864617d200bc6bd046a1882005c2210caa109c33740019132166c00080170936002c0228041070602ac1094041808a276c270804500160004151821300d601e418c81cd098e2ab40298b8500f608742c184b30aae144c04a8041013d01ee0008af7001501062f5899d07e60102022c001002e01140e689d6808b005c1098045060a071a022c00b11e2000200fc3f316b9005e000801f0b36000400b8093008a2ab457b8af90535011604989db0002085c263812b14e60b5c04d80171196044402281eb06c62e142c1852b132a17ac152826716b9005e00b807b0425024e45c80178002005c00fcabd0015005e2cd801713b6007c10b8001098e084c556806b170a027457b821c803f24bc00bc001002e024c00540178b36029410b84c7023e03e4063841d002e026c540801e802f085c05288cb09120004263811f09c22ab40228425042601ac00b40a5800202940fd81591331029610b84c711d6085c07c8111023e042c109806b042e031c20e82a309c229840228487096613d45388021014a2e3c2d5410b89c22984063811f083a0a8c02284870b0e14ec25985130216065c0c28a61036e25440cf82298d8a13ec3604111955a000207ccaf70001024e24e81fb02b208a451781110125027e07c86d6803f232c55b89691492007c17d87d5013d007e270801e813f027c12a86d90db61b7c31c86b2818f031c2e6412382462bd2058c429016108de1708b36843b176c20f89a480ff1d041b58606807717641b38660802f2a6c4b485930cca14e435e85bf0e5a1cdc31c87348003226403f800113b600ec263801683d71b1411b85c6836f1b0c11b85c282eb138454d866481a32aec385400180fe131c000859b041a084c0f9806b0992034414a82a3170a22e402981b709c22a9c2c284b30ab2144c0ba8094836f138425784250efe1d0c3668763012a0ef424884f680a71b8c300875b0ece014c2768b1a813b0a8c2708aa70b0612cc04e8592812f12bc2128096810b1d6c3a5808506e21d9a0cfc4e110320c0c06185e0832f1acc11b85b682eb114419640f983d61af2051c6050e9e1d7456b876a813b14ac2a18513013a028c2f985f511f217f2051c0a301f20e7c06189150d8903e63a388f90eb1028e396873515ae1cda04ec6d70db223e436f409789c21dfc3a986eb0e861de4366809505ea0baa04ac6090dd62dfc366845b0ec50216193865280a71b8c3638b0b0eb5012e4808582802f005c106403b852a000200fca491215000644c800100fd000e4f4851901e5000600f80030426083424187fb098e276c2cd8001176a13245388afb068a0b1c075809501460d5c17240038b361324000801f0426276c3fd806b00062adc04d806f066200ea001c4c9003e083456087fb156e120c109806b13b6026c000833100a5000603f8001092e007c2cd89db003e1fec10b8afb000301fc263800102ea0a6a000c21702ea007c0b28203078a166c4ed89690686047c15581b7039602545a6841b033617140428bb5035617a404b87c50f8621cc07c800310061f5c27c821d013a012c00041758ff6007a0a7c2dd0e29007e44c801e827f076444441398e5a1cfc14e86f4826f1ca438588930f01045e243858c803f007c03fc59b0015007e263801f00fe045c068c0d10419007e03f820d0b36053c00f887b0316131c0688213092e2e4c0ba81e3045602aa068c297125e005a03fc4c70b3604e4264872f0396175c0a7821300fe0a7c5a9407f8426175c26481cb02721cbc0a7829f032e194415585d705ae01fc035872f092e014c09f8317063a29041b780a9048604dc0ec83e5097e03440cf8873050e1e64477429f80d6125c19080528273053c09c81fb129504e6264814f167a2b8c14b806f0c9e175c1f784030272011439784e10b0e13a419688930e4e1c6448885bc829f0ccc14f821300f2053c08bc1170535) (ReplayFast.packedGroup 6 0x12640ac81eb07c500d6056849916de0f1401a80ad0932131c0f8840303f2043453381b100de04bc03b88a300020c1c24280af02f6060411180b501e20304069810f098a10c40d7818301b21a8446286de81b3138453383c507de06c406c81570cf2003449040d9890e0452057c3c5041e138453383ef08060aac0d8806f01b20dbc0d584bf083608a40b880af02521c643a487590ede1dac0a0876c81b313840fc820f0356106c0ba8279097a03620baca67078a01bc24c8229098a05c421880af02521c643ac83cd0ed904a62438283022b245c0e2410d825e01dc4fc8175009102b601a8077114604541c78b25099a07940d780ad03f2060445080b501e204340f28249102504364f48812815b07940d781db015a04a40c4846d08ca0b540f040ad80ee0c1c4cb810d02f2220c0564115806a04bc03b88a3078a0c1c4fc88dd03da07ec0fc8115045213340f281af06a6265c4c3841683f7100c0f281af03b60d4c453819883db2c342664035878a00d40f684c7014107b601a80f7885a19c201ac1ed006a0f1407b41c58eba1c843a782db079103de1f28077060e131c1f7815902f605fc11480150b3d00d6149803480b30bb43804035806a19c202ac3e90e1500d60f681c500ee228c00088a11556299c59280ed006a1c643808757112607ea01ac32107ca121c499811900aa03dc01a8059030107ee0fd876a838b237426a80010d5e090c49683bd0f0207ec0e24229815a05fa113c1490d5d02b6056822683db0a4c0f6414d829a0d4a0f6c229098e0f140e2840303d9069e24381a7122e1aa2116c2d7045908a633883b3000208a41228a6701da069c357424580022aac24388dd09aa090c48b81a703f61aa2114c8a3000208a45558b2514ce03b4527854b034e1ab435089850d1908a624388dd1556135411481a70d5a076400688ee845309142b982290d420d943464245848a1dbc006887e848b0d943778a890e4d090e3b883650e5108b635581a7885a069a114c55512b50886047833b018e00c426584c906fa100c5148381009205544f086571115085e0bd817f145600542cf8226842b280c45c421387fe2c7a108c13100ee22b43ed41fb80ee0ffc0ac817f00aa0c1a0e2c159021a07ec0bc88a500ee127450180d307c60d4c09681c505a6016445541ed80ee07b40fdc055114107b60bf818102aa07b41c98b00817714bc5214019803202ea06ec0dd0456238a0fcc1551235031e19d84d28117133455280c6808707e452884cc8007010c137808b0006089a0fcc4c7005e100c510815d14e1043603b808b021a089a0f8c159025e071c22689d283d7071c226412f80ee04ba0edc465082d01a633a83e2805b0f8c2228443042a01242f4802d00d1074e137808b044e146405e41cd8aca06d20e3c279045906de1388980833f060c2b5419795e60faa0a6c14d082d062e0178a3f11e6062c15082c8832712ec20b418791ba072a0bac38706a505ce25282570aa1059e1de850082c30ef4493415f851a0eaa0aec499088205641f14153802a01220a8c1490e45050617c834a81f70f1407d412b884e24d2043c487010d047e1b4882c8223098446a410b8946162a07cc4a51735038e0c688c704a619d441240338d1e00cc02d8b2a813f22144b8405f94120ff404f8159144a05fc02f812c818f031c47140d985aa0122063c22b017309dc0aa89e08167025c42a40ab893209c407140a5893209c40af8a7681470e840b9409f87fa2bba02ac0b300a902761b288ee80bb043c02440198032017405c403f882e061c01f82d116d5025e2188416812b074c5bb40178b36005a049c36b05f500f601e8390810b0dc453140179132005a03dcaed11f9014e22484470091013e30e83f50e4d01163c187270ec61dbc3a180e90e11005e00b89db022101065098ae0802f131c00b800116f5005e03d8001002e0114027821d05ae0a8c26480ab00822e1455380530966144c04282350d8e0fd448440858c2a025c1ef8914809f11040278a4c80f70a5404281db00f60b5c1518acb09921cbc1e883e5001a0a5c47784890d09021614a800100f618b420e85d305ae0a8c30e836d0992189c30d8297105a188203dcaf70089013e220815d083101160008b7b002e1324151800115c6047c530809309c22e0c2438425096602ac27a8513012e08d45be86c312762c6a020c001167a16b200bc4c711720a8c00b84c9009e025417384e114c20004022807b170a02142128587008214ec5be8385046a030c114407b80020f441f2807b052a0cfc4ca8a610556003447a8acb0f62267a04ac5e70db21b7c36b86db06e20c8c4b28509172d013e1518017009e0a5c10e84c90002027c04e80f9090e138453084b30a2602541fa80978c2a025c2e9409f802e013c264829701f22984000890900a7014c316409d8c321bac1fa86e28137026c2fc835f0bd9026e1b683610e25025e585862480f711040b089d2809f12540008441083205741f140418c4e188c2e9862506e2151a00bc4c7002e0b5c151810b000213245538041009e2e1410e82a90aa215cc11a86c90d961b340ed8bac809f00041518aa700820b5c14a8acb046a1af436285e10d9a1ae405284890242287a020c0c705ae18b431586150c32188c310862f078207e417a84891715005e26380170992042c08f8b850082))))) (q (q (q (ReplayFast.packedGroup 6 0x39a066c027006602d43c040bb804e00cc05a810f045e000406683bd090e02ec25b86810c9610b453640bb800203343b883e9077a000407b80ba819b121c3b587050cd2278c197842d00a902d624f80b481172b8c54d4059956e29445534033804e131c3858015004e0334086899501a61e0402c80010eaa0fa41de82f512ea2554296852f00661aba02cc3c5156e2a9c1b1804300b2022a06cc04310d5033600a8027021e131c06640bb86c602bc05d83c6819b000408a811d0ee226540008363019a04a425b864b085a0362094c00101ee03ee1f480fb0d5d0336334842d0199047624e8159042504564ca83c515b218cc11780d981b21aba087c015004e04362638744820b097435740bd81362baa019c559006501a629782fe804f00540008027013e02f403480d081f302f4258825d006a255434c40d184ba1a82034c00104ba01a434040cd890e278c1848055826a11ec23e8931004900ce24383c70796129c102857e804f005400083c501a2009c20183ef00aa00cc3b5808b019a03e436f88db0ee1033654d8ae30ee1022e3b58701067e265407e8748806710941b1810d00660fc45074055884a1a5439b86f50e7e0b8422889210f1a154c2aa87450866196427485730e82118c07882850dae04142ca402781a2015400a80cd021e1d5c01381590cae278400086a101161b7c33082f30292106c489876c804f009c484876d02ba1dc2013c9950e921c0400086a102b20f4c15e83c506d62a9c0138661008622d2013c425117a1d6417a814903b2256c3c6896f0ab6157416c82e30a5e140c17f81a90ade01ac0398021004e06ec47284db0dbe14740d18436821f109400a8001090e0d8c08685850b061564295810f1216277423f868107e625fa087c32109a62652086c47b08fa12dc52183f31311033621280010d2a1cdc37a82e107e61e3432c808b0dea1cdc24383c50e5a0f2439a810d12121d040ae80cc821b2a9c0218b3081a3015400a8001078a1ab43b787430e120cbc068840307de04343c388db01722b8c37580dd0ec618244b280c300e214c427a892a821b1dfc3b787090e860cbc19f875301fb0a7443540fb865e0d8c06c895d017711f405d855a81a31dbc38480150e860cbc1b180010d5a0f1406880d9043a05743c340d9890e23b4104813481a312943c38a210dd5032e12e828b0d422d8c34640bf84ba1aa205ec25d0d29027e12e86ac813715c42fd406989620b84474832f0a96057a02ac3c5002a0a6a01ac6a1062a1a52019c4870b0a160c2ac852b006a114401940358d5a27743a140338e7e27743544031893206da00ac01509960a4c00a84c9002a00d401981b10002121c1e28b3507de100c4d7805502f600c404d80ed0aa2245c48485730e0a1c843bf80b30ef900c60aa833d11720d4c06581ff06f612140248225006101560e783c507de06c42438055013603b448b87050e42257c3bf405591720d4c065837b0bd100ce19e80c7166a015410a8033036901560008b35135e0cf40ac849d0362121c0e781df03c6280c10a84d5013616142ac827f116a0f8c1f2859d086226340e9845f00d21e0a01ac293002a132400a8035127a2cd40008aab078a02841f78403013e22e41a9805501960dec10b818102aa054a04fc09b01da02ba02ac33d000222e41a981ff06f6121410b822502e22cfc05e4035927a05640638b3500022aac19e82150136015404f8035145628c410b83e5017d027e19e80c702b224f459a821500aa000401a8a2b1462072a02ac49d013e04b41f1403582b205e2006c00d0ede2e843844015802a131c02a40158526015401a8001135e0f14037848705561cbc0d8801501a226441f7840312121c943b686070ea21e0c16d83290f6a2d82068c01500aa06c401a872f000226bc2438a2105ae161413f80d0802b01540d883c5002a05741f780d901e307fc13888c081b301540ae8035000222e427080d880ab0a4c02a40d9935e121c530859309e6245c06c86050ed61b9458d875c80ab00542668b0d006a00044d780550e5e18cc24380fb03ca28341f289170329015600a84cd161a264401a872f000226bc0e488b900aa10ac394405589aa121c0868055122d03662438895122e082435440d1806a1cbc00089af093a056400a80d112da280c07e83e310722bc40d640d1836205fc0bc83e5039e2424392876d16c61e0a00ac293002903361a9841708360d5c1cb810f130d028e0688780802b00d406c80010baa0f145b4872f00de028c00a84c702b2288439780010baa03341f28216819b00040ae80bf92120f14116811c802b0f145b48001002a175439783c500de028e26380a2815b1c3c14e872081470f1415583ef080602bc2dd87b4802b131c5108159038e03341ab84e1078a01bc3978b690002175424385850b06161c273850509d200541f282f107e627bc5cf86090d5a221c4b94015800217545108159038e03341ab84e1090e1cbc1e28b690b26153c07880a3002a02b2051c0a3017d03c639785d512120c840788b430459036626683c516d200d400085d501a60362086c705038a1daa078c5d90cc2195444f864a81b31cbc243803901b2161405785590f020fa41de86810eea192a06cc60b0d5e19c40a8872881a7127405ac15907fe05ec23483dc815f121c0d389170cd100d61498034815b) (ReplayFast.packedGroup 6 0xc1e284c70f7900b60e7851a801f000c5c3800e803b08e4307400f818e000c071800f0d5a184c01680310d2a0074350403180621a843568077119a01bc1b2835b0d1a239c34f406f8d5a1094350800304da118c2bd854f0ae601bc14685f1075501be3568425090e154405384cc8063000c13686ad0d421094243867b094a0954018869506c623bc16f868d11e628fc0c581be80630954252826d0d5a1a84212848700ee2334477836500f61a32016c00f01c600b433d89af14a6000c13686ad0d42121c26680f1137a14cc340402d801e1a844d78a53000609b43568425090e1294066401d95460072007c0e3018e0404007825d047200b400189e7084a27fc31080e70f4629ec46d862501820214537402d800627fc03b812f04ba00b41b2835b1416239c51c402d8006133405280f10f4600c453b89bd02b6060c34981ef1326051c4798ba6801f000c4ff800f01f6279c11c84250c321294016400f800627fc0718101018e01dc007836500f6282a007c00304ba27fc26689e7084a003c11c8619094a2252007c07713ce109404c8487078a051c0a585a30c3212940b9851f0ae60c1c037832105c20acc15b89c108ba23bc08d800e805b188430c82570059040600189ff13ee0d9c4f389af01c6040426680f1121226f2080c00313ee26bc08084a5021b08e430c4101847210941b380030c320404312810d04122252086c425090e0444060835682030d9c2438425096613d458d8209112d039e00189e481c7000c1e280e30d5a184c31e81d5028a039a071c3c50006272c07140fb86c61d8207cc62706c61882073c1e901a5038e0f4809501a7102c40f401d803a1a02066c8cd11dd031e00189288177051c34940a781e2197a00ec8e905c2147c0b682b6802b095412e86108007000400e8003098e0412001c01d000200540008003003a26bc555825516be014405380c70002000c12a8b5f16ea02fc073843313aa067c53b405183fe03c407181e300a102d6117874481571db41b28724804f1dac1b28720804b1dbc1b28726803f0a3c4e0401d803a132405d401d8002000c012801d003e02ac01380b50002000c07b84c716ea03ec1f840ab800602ac05d401f81760004001801d098e007a00ec0cd003902be34c823b0b8100760008003004a034c00e80af01f103de07b85ca81f3127c000800301ce2dd4212869b090e2a8417089d504e203e407dc4a315c61cca07cc551123223bc2a5828f075102be34d836706b62d5c39987a3099900760698001000600940738b750d3602bc55082e1084a121c5af84a50b06161c2a8891911de28cc2ab84e90ae606e40ec81dd051e0a142d885a10b9614544f68595146a10d447d8101003903de11d86a881cf2dd402c83e70476172a069c00100062dd4012869b078a2a84195840307de0d0c170886f00fb0a4c155401f96ea009c550833116be01f4252801f0d29009601280cd898e02ea012c025018f288426640258002000c0128aa116ea1a6c05784250006000424382e10176031c5af84a51465031e17083f3084a121c2db85b1094a260c2c388ef0ab213a4142859503062bf44a480a68177000c05ac00113a902be0018001099a02bc350835b15c61a7a057c23b0b8e0d6c57185c2814f277c3554025800600941ff849d02b22c4454e40918b5e08ec31e40258002000c0128a2113a90096000800315422dd41f9832b084a00940138b5f00fa12945ae869480fb08ec5af85bf094a007a013c0270476015635083630d29009e2e383630b7d0096000800315422dd41f983430656109424e8159090e0c1c03e802505260aac00687b30a7a2462012c2930f82299c155800d10da28dc15f87e2800700940018001002b13240824003804a132401284cb004a02bc1e283ef0006009c00a80010e8a01540e480a70d5d01563a2809106d60da43058729026200bc55c4027804a132c0578003004a005400083c504420f140508745004e015435740278e8a0f141f780a10952009c1b587290122182c0c381a4815f280c00140a7878a0874319802c80ab121c5b980550ce1021e1b4872880b31ab41f386a8804f0da40574003804a132c00184c90049000e3858003004e00941e283ef00020164034c33b1239016626a875505ea25d41928059054a007c29386ad0dd6059c3bf40598eaa12b426a82f512ea1abc37681f7010e0ef43c04027802a1d12001c025099600942648a450e1600043578015004a009c3a284d5018e0f14001821d005a1d541b4836b064a0bd43c3860b0e521e1409888fd133a01ac034855a80070054013874509aa000c165802d890e22542c182090aae14ac3f8400382b20094063849d002a0dac02c80a70bea00b4017800280b30da41b584ad093a05641f1843105ea0c9402c8573095a1e1c305872911b2117202cc5550a120f3c10482fe804f0094265802680670bd41928a4a804f009426480010d5e1e1c38586710dda0fcc0a4891303961e1200fc425003d009600080270066034400a89af1556009405a8a51017e097455186810d1a0a341d38a230d0d009600080150066009c25780f901a614b405f8559077a00941e38207147501560a480548067009c263870b0ee2009c0878015006602ec02c80cd00020cbc07d84a703ca02d400081370d5e29443058121133601c429884f5140e)) (q (ReplayFast.packedGroup 6 0x28c39483ed03b2008c3c9806e8077132c002403180060014013c4c90ef500962bb803703010076593808909aa1e1c38586af0eaa1e043a286ed0f0a028c4ba83ed05ea07dc1e083ae801f128c1b8812a800f18f421486ac800b001c0028a82800f00143808007000a131c3854007800a1a04002800f000e122c32587090852098c02f8705004a2a8446d86d303961c1c21983c1030a079c4c8808a801f0014340800f004a001400e802700be1c1200ec36306ca0072013c7090c9607641318429096e1bec2458031132a1bd4568802704121b4c53c8888806312dc384864b091600c43698a750532003420b84310cfd00c63258263091612dc38484290b0a159c4e2806d0e0d009e17a832306c6098c4474025800a1c2a00ec6ef05321bd2007c005000f000c3814005800a001c3b784c70ee2001e002800f04360014003800f098e05944f3400f80f6001e00e8003000a001c1b184c7001d00760038003000a0d8c0078067047a1cbc14c8aa6801f1de401282990e85001e0028031001e00140238027098e2b8c002866f04c602143a1832f0ea60bd40038a730f06128400e8ad10dd61e8c4d640078ea60cfc3a1832f0cde169c2d2815d0efe0a7404887a30dd6001c00682ab10c9001e197829d0f5e0bd4131848b0076001c4854091935a020c3f34085800a000c14b877880db126424281ff0395011e3188067000a2b043c3400f800a003c018c9d90d59009e263862e803b07dc131848b08462ce41048030801f003c2638005003a122c337876304c6128c5ba8027065e0ca43a187530532228c468800d00162d445824027852e1d0c01388db0cde011c0e58a72808f098c45e40278ea60dc431d82950e4d007600184c70ef1003e318800515562754033800f065e0ca4560874313221d4a007c0ed0916133411e86710c16048455a82950e510016002816513fe0074002816506c61d8400283f905c200741b28003001e08e414c868c801f059422b840b0cce050c0ea882b008e003a00ec00502ca27fc013800502ca01b400e807b05c202241fc816508ae07a404a8aab0ec223bc19787a715c60cfa03dc16513c901b61708027011200141fc816500da0076214801c80db115c04a8aab11de128c55f4027800a009c0b289fe804f00141fc816508ae000c170802703d20254555801d08522ea43d284fe803b007431e402782ca115c20589570d4a0284333814303aa098c3cf88ee800b00144ff8027000a115c34d806d1322022c266406d8cc20764001876708ae1d2402f876b07da0a7414b833f132a2adc01d876d0bf615c45c6403b882e21245918b950591009e00289ff000a000c3b386a10d36009c02f876b00761dc425288db0dbd00ee33086a104c610a424585510ae61a6c01383ed171a02c43b8876d0862236c05c8804804f19840018767004e0cfc4ca873700be1d2417a876b053a1ebc21482631215009e3b88499004e12945b786de804f122c001876708ae009c3b58a25053210c4006867e804f10a4131848b08ae07641f688ef05320032002c003000a009c1b2862901f20a6430e4027800a183422b81e912520b8400186130c1e0254314848b0852009c04288db0c32129433f88ef08620f941f682af0c55009e309848b05c2115c3118329079228e401382ab0f4a01b2013c62306520a643b0833f05ea1e9c4854005800a0d941b183670006009c01d807b016a2b8c042407b956e1cbc45187c080771a94300873b0476228c2e4402786ca0d8c03d8499014e02441b18365014e00ec0638299004e02ac05e870e818f1cb43a0873f017b0fb405e403b86c60d94053803b07da009c14c873e80770d8c1b2807b014e00ec533872f0f46072a01dc35b06c60b8401d88810aea148414c89950e5a21c439f40b585322a6a01dc03b030e1972053c0030e760a4c38f407b80f6019a048c3fd161d01ee05a82990485019e001877a800b0b84042806700be0b840338457000a10a40058a73012219a403d83ed014e196c46d81ca814f0a7420b843105620dbc1b883530cb9001617080671556029c549863d110215cc00280a50aa20a5c04440a5894a19ec0ff89f2800b029c31e82e1152622042bd854f0aea158c29b85210d52029434c847108e611d4194829d116e0eac15a83d707aa0c4c1ba8125037a0012053c2e100ce249424582e109322aac053866903b223bc2528b6f0dc9029e24580a514ba122c55582e1014e0b5c477891908662a1a053c48b15560b8405380c712322b8c27040c7886203341c180c6819b122c2708a98814f2aac0488645017212940c88b291231029655580a514ea0b8406682d708662a1c47740a589322aac0528b6f05c2033421880a7065207644e786d8814f029c1b780c6819b0b8448c845d08f6129423b85750db2158c4da40c78932106417984c4814f076419a40a59556196c194801f094a2dbc322401f85c2007c477406789322aac22b800312ae028433381d900ce28840ac86e3094a19fc477843107ca0f72033c45707de100c47787b50f52019c3dc81c2810b115c266407b85322902036c8b10829001e0fb848f05ea06840e881d7050a0674120850d0a0a14dc2b6820b12b20f0c036807306ea0dcc00340038b36000c26480e680df0db44af400f8f7a034a001c00f0006039a018c185094a222414289068007) (q (ReplayFast.packedGroup 6 0x39e00185e0812f08e404b40b384be02ca071c3ed15d503760018b7c81b3000c34e40d380062862066c0031365032e1ae8280818f000c52f40bf8006258205cc003139102d62138b62816710a4464409d884e0272058c1970f79027616f809c815f0f04210403387e600ca018c0310b0902b600183a2815702441018001012e18ba053c0030156029c30b40ab800219dc11986b0814f08d435840a580a6231a00ec01d0c81028e0408672813708cc00186ca8133000c4a14097846a009a04acb3d00a1007600e86c680d3126c20340278006009c339404380861b0a028c06900a1024600189b0811f1324022406580061aec11982350d22000430f405580ca27d2022c003008a08cc02a8001046a03e2043c003010e2b72045c2f90c99021e00b8780810b122c0b94069800201a2041c003143502062f080710d7901fe00189bf0d31016602c86a480f701ec3408003069d01ee00186b5000208d430d406f8006131c34e406d80060bf2034c0030b59017e10f81b280a3000c22c404b884a012a022c6bd06c61b12021c6cf03260d4a01ec79715ca1e3a018c43302ed009e00b86ce803b05240a286730002185200cc9250161005636684c70d9d002601e8890800b0b4c1f140038b36000c26480448007000c1e8800300620fec00280190086228c00e89ff0ec22a0c5ac832f052a282c21384cd11b600ec45e8ae3157d001600183d1003a27fc001805f15060fec5ac82e100a2010c04c8005003203540cd8525052a282c1558365084e009c3d887b310521f5c0b58009140600544a2405f8006006400e8031052a2a3c53e8a83053a2cbc4ff8a8314160b6c5ac82ab07da219a018c003003200745978408803300642638044804f0a5c19f401980860074013808f0062264404180188063009c021801d067227fc5418b5905c2017c50582ab084e011446d816901061d8450b8031023d019e1b7812a80bf0a540014045803a2792013c003003a0014022805f00a20a54041802680bf011419f4051950627fc1948a7c808b0a5c0014043803a24a2013c2ab07a2149400687e910521f5c104816b0c25000e00e800316a9007e20e8264803b0074560800314aa007600e801f00d2243c00fc005003a009c00f899101120a5455b80431596003426688db01722b8c01d819905ae06bc1e881cf07ca23bc0224043803a009c002801f13220a5455b8089124a010c00681c9099a2b8c20d84e10306014402f84270ede1c243a187630c760dbc470405f956e1c6434686ef0e1a1b54389832f12ca149c28484e90a96165414383aa80a3011c38487430ec622f4197876e808f025c48c4031894a02941ca8794803f00740138031155a127c1558b750d362a8407b87c1001a0fb41b28427052e0224198834510521ecc04087e9041216c400f89fb0c7e032a018c295004f007401380031696264414d4027803a000c5a58027099a236c05c8ae301b9009e00182930e761a943bc860100e21d9c30081210e06268c1708ab109de152c0608509024e0d5c3ad401d804e2b0400e40278006295400ec027003a13243c3401d804e00745568031008e0144264875509921e0424784a901121d14593844f0e161abc051878505ea0fb41e08067075d0146013805f004e00c40288027008e01b420e89f080db009c018804709921d143198105152d019e1028826808f00c4013801d155a011c2648295029a1502023c02700620144023805f89921d52028c4c91585011e0028027008600740188aad052a011c3c087210e7e03c421382f5111e1b92023c4c900cd010e4d780510077095412e867a804f009c3a9802700620cfc4ca801d0e5a1bec34c874905c20d8c14a82ab0e1e20a43d984270412081c476402780620cfc4ca801d155a010c155800d004e1dfc01d8708804f0cfc006899505561ecc55b8aad008e2b2c013873f017e2a5a023c33f001a265415587b3156e022455683d110ca0f9409c89550a5a14bc13f8047016602b2023c6ef0af22432021c2950039009e19f8995008e0fb414e80430f5e1cdc3b680d105ea009a023c6f50e0e0bd420e84b70af2242a021c29d018e0b842a44031852e0072013c41d121500760018027003a00c414d403f86e2254a00ec0030ef200c4002801d00860aac0018703029e00fc0f8877a8087000c018895705561c0c3bc874b0ece053c194877b008e00fe3a5870308060fbc3b9829d10cd00c60188003004d00c6002803100860a4c19f8b3100061d2c3b3870306520fbc06c829d0ee500c600189570e061d9c3a583290ef20b84149833f0062011c01f40318652100c1f780fd0061011e510815d0dc2180410e89a8806300c439c403f8ed2180c3a686a70e7a0b844b140318bfe258c351401d921e00740188aad001a0aac1a1832b154202bc07b803b853a2192018c295003b000c5a54005800a13244f280050992001400e806913a9007601d803100be00742648004803b011c00287870f021d5400e870b007e021c3a240678e1600fe14e83ed0e8a2d6c394401d8e1619c45558089007e076414e8745064a019c0a6844f164e0074425847901921f4c2cf40678e8a10a445e8764807f1c2c1f6803f0c662c9c0588635013601fa023c005099600144dc803100be00142648005155600c44ea8299042200e4005848b0f0e182c3c0870b0ce2) (ReplayFast.packedGroup 6 0x148c0b3810f025a0aec20d86aa825b04b4161416989921a84263809106de044c01a89848187008433d84a502ce05a408786af137212cc28985df152a152c3508185018604bc34c817706de05fc5664177830a008433d84a502ce05a408784b30a26053c061c0210cf6177c0618176830b008433d84a502ce05a408784b30a2603040bbc91502ed01ee1fb807a83030a7403d417f865201ea0bcc32f00f502fe1ab80be82a70e2405f4137870e02fa08fc379017d032606480be81d3121c49140a586ce0292025c4870095029613089c68067129459d40218d5e008457186af014a1324149810f098e02440e4865f011200cc2ef86a1006a054a019c6af014a13240108293008a1a5426380910392026c14a8aaf019a1a64019807a80431abc26480bf00422a8c05f80210d2a0bdc35780a509921a841ad84c70122072404d8295019a22ec03d4021814a0a6435784c701221324350807b05c20724010869906520d6c1b883a50a96155404d899d019902960e4809b0d5e131c048868d13721a8416f80a5017e03a4010869906e222fa074c68d013602fc0748694814b047c35784c713721a8405289570d1a02440e4865f11ba26bc2c0411f8d1a072404d82bb017e26e435080a512ae1abc0bc84c70122197c46e83530bbe0dbc4d780bd824204da052c6af017a029404340bd8d1a072432f809b021e02f434a89b90d4203a405f88dd0bbe26bc08f40bd8d5e131c04881c90136008426486990d4202f403d417d8d1a131c04880590fa204a20bdc2e100f5048e14c8aa2821f27640488427084a1a34031c2950199001e031819b0d42043c0918006821f059c1ad8187017d001e087819b000e024433d8259094a1a842a8857300f62a4c544412380c6066c09183e5000e024433d8259094a1a8403d82e103b223bc087c95705320222031c19b14d6001c33d8259094a018c08780890b0e13a40bd410f8122066c535867b04b21294087817b90fa05da087c513021e05ea031c091033629ac33d86a1008a018c03d8003151215cc4d5867282f70a64066417986ca04a20bbc0030ce505d61af831e80c701ec14c83f3019900de2638bb1002e177c08d8121006e018c17787dc823b077c08e417380e205b6101808282d7030408840e78466039a0b3c167052605aa0b3c1670992182c1b6872882d7000c0b5816d06d627f20b6ca0102d7025c0b580010bbe0dac34a416b8ba60dac310416782ce1dc41b3860a82cf005c5298003046602b41b385e082cb025c30c4113870602fa05bc113016d057e34681490ca9057602d806e804f009c1e8415b812e18820acc2330d65055e46780be8137026c3c2415587d201ea0a9cb6100f5026e00b809b0d5505461a980be829f0d5405f4101820218ba083c107120607320a6c00314ad052e1018147899203620a2c32500f50506190889f00f504ee25182f9069a123c29f40cd819a1dea074c0e900f504e6245825d0b0d04be4bb80be825b0b6c03d40cd802e033202dc09700b5042e0fe810a824b0fcc03d40bf825a02fa08fc11f00f5042e47b8050820b0a9c03d40fd84320c42031c0630275038e09786a0814b005c032caad00d901863358050805700ac0b182c908d601840be403f831a06cc0148105018a0292004c4c90011007e00b80fc801300fc00482ad068e05140a08045002e022424c86bd00862d1c24a80870782128424b84990d820bd4246841d003e130c26f86b2807f08cc0a24009801201ec24b8145092a021c0a0801701121264246803f098e019201fca8505ce01141f6803f0e921b143b6829d03ea2eaa01fca8505ce00fc360875103ea038a01fc2e1017a1d0401f875e80cb1e0c3b786cd0ea61d8c1e081f50215002624a80870282125c004833f098e1d4c3b187090ede0a741b8812510d1002624b84950282051c032872d0e6a0dc422b833f0dea04e41708869001221920a3c497002e01fc00b80ad008a1254043807b07da08da0a2c141008a005c34a84c70122051424a8087092e005c34c86a50ff225520a2c017098e024434a84970d321a8424a8087008a0f441f282370d01010e02186ca803f1b0436585e105ea007a0a1c0170159050624b8994826f109c56d40f7899202b202dc001002e18c2013c2950006016c20084cb012e01b40638027002e08f40da81b3113203dc0e781830522186202dc4010996025c0368a8b002e08f444c8a4704fa016c34780f7102904d600b8082816f02dc028413186ca097c023412f80f619f4345412d802e1d92094c4c90d41049e0fa8506824b130420b411d802e01b202ec2cf00b9011e16f842707a20f94023411b8d1a177c011863c822b1074118410f890e269a084c3ed00f504160c6825104ea0292080c001012103f6263809081c70f042c880e2819f023403cc0cf00a201e406c40fb8bda048438c40cf965a0142066c0cd0d49023600180fb0392008202fc33900a10086010804191460142010c01700a203f4010833912f2010402f81e300d9017e19c808d0672125c18d838d0716017a046c497011a033c1158316819f09cc0c480ce808306d4010c29700a20ce41498041002e26bc4bc8a8509921cbc010801712ae1324263800d128a026207ec00301f7125c00b8200819f033c12840f9821203ca07bc5d30242189a078c21d052a2b2a076c4a31605)))) (q (q (ReplayFast.packedGroup 6 0x242441d809a8063228c0b38339005e0a5c4d780cf16d200e424d83170062044c06c4039819a021c20180e1098e289c3ce403196d226bc0b380cd094622542518b69135e059c066848702be03a44a285570236256c0a6402f852e03343da802f00a2228c19c8b2d167a059c437886702a2041408f87d90152226c57f881d010e26bc07d842b01c100be0288b3d10560a5c066802f02be0234394402f80a220ac14b80cd0856033c451833910de219c08287d912da1f940b387b5052e03342ea811b0292176401787eb01522bfc096402f81be036c40e880d02061922015c03b000a2aaa014c9af0bbe00941b780bc804f00e42458003012202b40738233029a048401880b503b21e2c37f8790803b02442138098803300040b2400b8012000c367823302161aba004c0bf000a131c00480a1052a002a004c005099204cc01784170836007400284c70992005c0138089008a128c099802b007e106c017841708620064125802900122c7414a80490946005c04480450aa2152c26382ab001a09ec1d28349100e0a24404404982f204d2014c4a3002e02242648045098e164c297858504fe105c22484310052073c03a8b9507260b24077806b001a0c042308742807f00142648133007e093c25e8416807f009c2648005026600245ce40198ede006433040318c821b3401f86c4805f001400b8aaa8057001400b8aab005600140138029094613240228017011204cc2c9854306a2030412884bd083100ae00280171556001401384a30992011400b80890266131c20b8431003a1614291829507a200341f2891905821c9a00ec431000a1324099818f0306009c01484a3005e021c02280170112000c26380cd00da00c4015805305d207cc4198491003a012c36640318946161413f8587010e131c00b80cd02fa0584320801d027e1b32017c4c9000a2bdc099402985ee04d2013c005099204cc57b8005004e0534013848b0992001409980bf0946005c5558003098e00a4066802f053200c4366803f82621ae2018c233004d00be245808709461dbc21481d902120a640068a6911dd00a60438005017e005c55584c7085a0524020802906b6034a014c3bd0916128c02585870d9a03b43a940278082132400b84c70d421a640488087052e0164201817b030201f44334005800600140148027049228fa013c02700521bf4032800504e6041a013c0290dfa046401780f5000a019425c84c904d2009c066803f083e128400b8021027a01dc0228485048e24fc0e789b680530194002804f009209d41398027007e005c01084c70062032409b8028809f019400b80c68093019400b80210296019401f80170042131c01381570063033404c80d30576024412e84a1090e1602002c027019a00fc20f8065002e00840028183031201240d584c900aa0174018836f0116013c06080c904ba298c0ba870c809f019400280490992060c0c481ab00aa0174018808b008a131c01380cd007e0efc20f80170042121c030805707160e3412e80af0bd20aec02780bb0c39022e01f8065002e008401380cd0082015c0648061826e03e202ec00503060624024805500ca009c01f80170042120c24b824f01160322018c00503060624024805500ca00c4262405580ca131c26481cf004e033401f83bf083e005c1498009008a01542628431082210f42b4809f0ae6049422f405580aa1bf426789f4809323cc0028189030600fc03280170042009c066803100ba022c064814f026e054c014c04900520184079408b819a060c0a5805794d209741df841f0942121c2c189930576015a02ec041099215f4022811304ba08cc4c982bb0d71015e35c808b0e1d00c601380cd007e107c1df8005030610c4208855f0942019400b8021099212ec02b8031029d015e03284c9004e033401f841f077e10442af84a1002e0084064803194d204e2002c1af049a120c12880c500ca00142c781c102e217a40b18a3f0366112c02b80eb016e1312002c065098e13240e7824d090607cc12880c9018a009c066803f077e107c25080170042121c08e80f10bd2078c00284c5089a162404389f514d20344393825d0061001606084c7002e0dbc02e8005045627d40438a6901a204ec38740f1898e1a2201fc065007e026a032c06501e207f406340f180ca0834063c14b004102be128897d0306237c010406582ba1332013c89900ca02fc0638027113200840e4809b052a03c40438b270e521284057835f0201031e0e480f11132009c04d8021099202fc14a8a690942031c0488099155a0aec04381011281048e0bc88bc817f032405f40d1891612845348123015e159c2b485850ae6027c31b80d0824710cc04841018abe04e2078c0f1004e2532072c14515a1025e04b86310002036205ac64100461ae2059c08702aa0332012c9b9012e04042ef80b30186009405a81230c7902d62518150804b177c35080c30c7a17540b3810f0d1a046c07284f109ea09fc25980970d5e184c263809103b20b7c05a803707ca00943c840b3818202cc251814e82ef00dc3d2897b0f2102ce05980c30c7a177c4ec80910247043c3508b070ae605ec44089a9024a048c066412d81c2021a059c0c30c7a043c04b81670baa161427380c10236053c0968183016604064ec8100825b1a8406185d502ce043c08d868d0b0a) (ReplayFast.packedGroup 5 0x1294013839b011201142c9854f00121a3434a812302d20542004c005002e022400e823f0076009c1cd8045003e131c00680090136026404184a50b0e13a42c1852b0b0a148c09181790f1204ac476899b0b020b144aa80ff009a0dbc03982b906ee15140a784dd018220bc00d4009802e026400b8089004e0e6c022801f000a08fc01d84a5008e0a6a002c017099202b400f8009007e007400b8005001617540b380310b0a139c2c984f3005201040a680e70046004a018c03f0016001400b848b0062177a014c4c7002e0244014868c80630e6c06a84c7002e122c31e80910236038c0ec8121006e00f2013c01701ed004e0ec8a590149002600b80390992002c00284c7002e002431e809102361a8407181d902ed002600580e7000a053400f8041001203340a480230942026c23d84ab03b205bc57b80128013128404d84c9001600142638017004d001600e80170012001436a867b021a005c01d867b0916131c04d84a10992029c1b2858504fe1bac16f8031010e04245c44031802e00ec26384c9014e1bac04d8aad019a0d94010c1251211001604d80310092000c0088017003e01fc00b8021000a0974245801d02ce12844fe85930a8608cc35c804b057621e426480d28097005c26480ad022202f4060836f029d0126018809b00d600440028017004209740b3848b0942007426385930a9e0104264804b009201fa025c6090ede05041834049800a005c010825d003a059c250848b0b2601042648543098e012402582bb05f221e438b80d70bf9012e0b3806b060e0c84006894501be17f403381508093001400b802104ba00740b384a10916164c2a78041099201ac05685f10e3500c6001801d0136012425080050992050c00b802104ba122c0b385930a5e13cc018817301cd00c600280170042280447c82330bc21b04495811300610126264801d0286005c010825d0246020a020c0170131002601f800912d500fe00b80398cf6000c0ac401d898e005c00e40318182053a017c6950002056a00ac05b00221a542ef810f011200941b786af06fe044c35084a302f22232008c05f052e033400881250006005401c809b0062000414b8011019a04940488297002202cc1f2802e807300e40678031000208cc31e40398062000414b80cd0022049404884c70082059c14b80cd077e107c25080cf006200045558227022d00c60088003052e02c404d80cd00f61854067860f060e01ac09380950c25004604a814700620044149800c8063131c03c402f88722d02008c095052600440a3806f0555004614980511146059c0178297019a00c400080cf1132102c03484070022)) (q (ReplayFast.packedGroup 4 0x1a5400a869901ca025c04d8007002e00242ef89af0d2a022406180150d320bd431e802506de059c08a85350a2e000c051800b159e003e0a280fc8017005c09081288013025c00b8083012e001c00b808901361284006800905ea0bdc264800b01ce01fc069816b025d002e003800e8013001c0078097002e003404d84a1000e059c4d78b3909920022003c003001600440ae800702961332008c00702ba27340038203010600440098007011e00342458203005612942c9852f12ca132405c4013800e004c1198042802700140318007011e080c015802080230564003c0070016006433d400780b6001c4dc8044800f19cc135802b011212940068587006613a4060887d0306001c35780050dfa24fc08c802c800f18f400384c9012d001e11f815d01b2001c002400f80e2039a006c097003e109c006801d0e51003621280628013005c05c40058012009c00b8005047e00ec00f80410022003434c800f02fe12940a8836f02560a5c4ab400f82fe0b7c0078b4506e20be4238809b130a153457b8537010e0604187400d804e007c02082df06ca005c002823f0076129400e848b010a15cc006809d08c20f940848431010e12541ed400d802e001411f803b004e1294020848b0012004400f807f02fe0a3c3c44009802e001411f803b003a) (q (ReplayFast.packedGroup 2 0x128c599852b0195002e0b68001805e001c00585df00020372005c05b000e004435780150d320bd4005800f0a1226e401a8092801f001c24480c3002a1a6417a863d004a0dbc28b8535159e000c00780a280231224003802506de005434c89b90d4200d44544009800e059c006809b0942025c00b89af0012) (ReplayFast.packedGroup 1 0x97000a0a4c0ae80ab0016001c000848b001210340b3800d000608cc07380810086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19397 : (runProg 6 (evenMask 217) (s19397,get4 s19397 0) p19397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h82 h94 h96 h97 h98 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s19397 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z7264,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1282 u73 73) u81 81),Z2705,(R (R Z5045 u60 60) u124 124)⟩,⟨(R (R Z490 u66 66) u73 73),(R Z1603 u96 96),(R u57 Z2948 57),(R (R (R Z5361 u60 60) u100 100) u124 124)⟩,⟨(R u7 Z720 7),(R Z2161 u34 34),Z3531,(R (R (R Z5691 u60 60) u100 100) u124 124)⟩,⟨(R (R Z1022 u82 82) u92 92),Z2434,Z3837,(R (R (R Z5868 u60 60) u63 63) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z7534 u82 82),Z247,Z247⟩,Z1360,(R u62 Z2780 62),(R (R Z5155 u60 60) u124 124)⟩,⟨(R u28 Z563 28),Z1824,(R u62 (R u57 Z3129 57) 62),(R (R Z5401 u60 60) u124 124)⟩,⟨(R u32 Z774 32),Z2242,Z3654,(R (R Z5745 u60 60) u124 124)⟩,⟨Z1089,Z2463,(R (R Z4041 u60 60) u124 124),Z6443⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7658,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1469,Z2862,(R (R Z5220 u60 60) u124 124)⟩,⟨Z599,(R Z1945 u34 34),Z3254,(R (R Z5479 u60 60) u124 124)⟩,⟨(R u1 Z817 1),(R (R Z2292 u100 100) u124 124),Z3738,(R (R Z5784 u60 60) u124 124)⟩,⟨(R u71 Z1161 71),(R u57 Z2518 57),(R (R Z4874 u60 60) u124 124),Z6789⟩⟩,⟨⟨⟨(R u71 Z367 71),Z7793,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u62 (R u32 Z1516 32) 62),(R Z2902 u64 64),(R (R Z5296 u60 60) u124 124)⟩,⟨Z664,Z2047,Z3382,Z5573⟩,⟨(R Z968 u67 67),(R u62 Z2358 62),Z3786,(R Z5834 u63 63)⟩,⟨Z1212,(R (R Z2663 u99 99) u113 113),(R (R Z4964 u60 60) u124 124),(R Z7018 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7365,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u28 Z1302 28),(R (R Z2717 u100 100) u124 124),(R (R Z5054 u60 60) u124 124)⟩,⟨Z518,(R u32 Z1614 32),(R u62 (R u57 Z2971 57) 62),Z5369⟩,⟨(R u71 Z740 71),Z2189,Z3589,(R (R (R Z5705 u60 60) u100 100) u124 124)⟩,⟨Z1051,Z2443,Z3854,Z6041⟩⟩,⟨⟨⟨Z287,(R Z7557 u82 82),Z287,Z287⟩,(R Z1389 u92 92),(R u62 Z2787 62),(R (R Z5181 u60 60) u124 124)⟩,⟨Z574,Z1828,(R u62 Z3182 62),(R (R Z5410 u60 60) u124 124)⟩,⟨Z785,Z2247,Z3708,(R (R (R Z5752 u60 60) u63 63) u124 124)⟩,⟨Z1102,(R Z2478 u64 64),Z4745,Z6527⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7714 u99 99),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1487,Z2866,(R Z5252 u100 100)⟩,⟨Z635,(R (R (R Z1974 u101 101) u110 110) u118 118),(R u128 (R u126 Z3293 126) 128),(R (R Z5501 u60 60) u124 124)⟩,⟨Z882,Z2310,Z3758,(R (R Z5800 u60 60) u124 124)⟩,⟨(R u71 Z1169 71),Z2582,(R (R Z4892 u60 60) u124 124),Z6852⟩⟩,⟨⟨⟨Z386,(R Z7827 u99 99),Z386,Z386⟩,Z1553,(R u128 Z2913 128),(R (R Z5305 u60 60) u124 124)⟩,⟨Z680,(R Z2077 u100 100),Z3425,(R Z5583 u63 63)⟩,⟨(R u28 Z978 28),(R u62 Z2365 62),Z3803,(R Z5842 u63 63)⟩,⟨(R Z1230 u96 96),Z2669,(R Z4995 u100 100),Z7163⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7440,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),Z2740,Z5074⟩,⟨(R (R Z540 u67 67) u73 73),(R (R u32 Z1630 32) u64 64),(R u57 Z3033 57),Z5375⟩,⟨(R u71 Z748 71),Z2212,Z3595,Z5725⟩,⟨(R (R Z1070 u69 69) u81 81),Z2449,Z3873,Z6059⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z7601,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1393,Z2825,(R (R (R Z5192 u60 60) u63 63) u124 124)⟩,⟨Z585,Z1838,(R u62 Z3193 62),Z5424⟩,⟨Z797,Z2255,Z3715,Z5763⟩,⟨(R (R Z1126 u94 94) u118 118),(R u128 Z2488 128),(R (R Z4797 u60 60) u124 124),Z6673⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7780 u99 99),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1497 u94 94) u125 125),Z2873,Z5264⟩,⟨(R (R Z650 u69 69) u73 73),(R u71 Z2013 71),Z3335,(R Z5529 u100 100)⟩,⟨Z926,Z2320,Z3763,(R (R Z5812 u60 60) u124 124)⟩,⟨(R u32 Z1184 32),(R (R (R (R Z2608 u82 82) u113 113) u118 118) u122 122),(R (R (R Z4903 u60 60) u63 63) u124 124),(R Z6864 u99 99)⟩⟩,⟨⟨Z459,Z1592,(R u57 Z2933 57),(R (R (R Z5312 u60 60) u63 63) u124 124)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z2081 u100 100),Z3455,(R (R Z5662 u63 63) u100 100)⟩,⟨Z1002,Z2402,Z3826,(R (R (R Z5852 u60 60) u63 63) u124 124)⟩,⟨(R Z1234 u96 96),Z2676,Z5014,Z7198⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z7458,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,(R u28 Z1347 28),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z5113 u60 60) u124 124)⟩,⟨Z546,(R u98 Z1755 98),(R u121 Z3057 121),(R (R Z5388 u60 60) u124 124)⟩,⟨Z758,(R (R Z2237 u99 99) u105 105),Z3616,(R (R Z5736 u60 60) u124 124)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2453,Z3877,Z6329⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7614 u99 99),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 (R u28 Z1405 28) 32),Z2852,Z5204⟩,⟨(R Z595 u92 92),Z1874,(R u128 Z3244 128),(R (R Z5462 u60 60) u124 124)⟩,⟨(R Z807 u96 96),Z2272,Z3722,Z5774⟩,⟨(R u7 Z1139 7),(R u128 Z2500 128),(R Z4825 u63 63),Z6749⟩⟩,⟨⟨⟨(R u71 Z363 71),Z7788,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u62 Z1509 62),Z2885,(R (R Z5275 u60 60) u124 124)⟩,⟨Z655,Z2036,Z3357,(R (R Z5557 u60 60) u124 124)⟩,⟨Z952,(R (R (R Z2347 u101 101) u105 105) u125 125),Z3780,(R (R Z5821 u60 60) u124 124)⟩,⟨(R u32 Z1197 32),Z2646,(R (R Z4935 u60 60) u124 124),Z6876⟩⟩,⟨⟨Z482,Z1598,(R u57 Z2939 57),Z5335⟩,⟨Z705,(R u57 Z2095 57),Z3495,(R Z5672 u100 100)⟩,⟨(R (R Z1017 u82 82) u92 92),Z2428,Z3830,(R (R Z5860 u60 60) u124 124)⟩,⟨(R u57 Z1248 57),Z2685,(R (R Z5034 u60 60) u124 124),(R Z7258 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7283,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1288,(R (R Z2713 u100 100) u124 124),(R Z5046 u63 63)⟩,⟨(R (R Z491 u66 66) u73 73),(R u32 (R u28 Z1607 28) 32),(R u121 Z2957 121),Z5363⟩,⟨(R u71 Z733 71),(R Z2162 u34 34),Z3534,(R (R (R Z5696 u60 60) u100 100) u124 124)⟩,⟨Z1023,Z2439,Z3839,(R (R Z5869 u60 60) u124 124)⟩⟩,⟨⟨⟨Z267,(R Z7538 u82 82),Z267,Z267⟩,Z1378,(R u62 Z2781 62),(R (R Z5163 u60 60) u124 124)⟩,⟨(R u28 Z565 28),Z1825,(R u62 (R u57 Z3130 57) 62),Z5403⟩,⟨(R u32 Z777 32),Z2243,Z3675,Z5747⟩,⟨Z1098,Z2472,(R (R Z4183 u60 60) u124 124),Z6513⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7659,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1470,Z2863,(R Z5221 u63 63)⟩,⟨Z609,Z1948,Z3256,(R (R Z5486 u60 60) u124 124)⟩,⟨Z875,(R (R Z2293 u100 100) u124 124),Z3739,(R (R Z5786 u60 60) u124 124)⟩,⟨(R u71 Z1163 71),(R u57 Z2522 57),(R (R Z4881 u60 60) u124 124),(R Z6802 u82 82)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z7796,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u62 Z1518 62),(R Z2904 u64 64),Z5299⟩,⟨Z675,Z2049,Z3384,(R (R Z5575 u60 60) u124 124)⟩,⟨(R (R Z969 u67 67) u81 81),(R u62 Z2360 62),Z3787,(R (R Z5835 u60 60) u124 124)⟩,⟨Z1220,(R (R Z2665 u99 99) u113 113),(R Z4967 u100 100),Z7027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7369,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1313,(R (R Z2718 u100 100) u124 124),(R (R (R Z5056 u60 60) u63 63) u124 124)⟩,⟨Z525,(R u32 (R u28 Z1617 28) 32),(R u62 (R u57 Z2972 57) 62),Z5370⟩,⟨(R u71 Z742 71),Z2194,Z3591,(R (R (R (R Z5707 u60 60) u63 63) u100 100) u124 124)⟩,⟨Z1053,Z2444,Z3861,Z6043⟩⟩,⟨⟨⟨Z288,(R Z7559 u82 82),Z288,Z288⟩,(R Z1390 u92 92),(R u62 Z2789 62),(R (R Z5185 u60 60) u124 124)⟩,⟨Z576,Z1835,(R u62 Z3183 62),(R (R Z5413 u60 60) u124 124)⟩,⟨Z788,Z2249,Z3710,Z5753⟩,⟨Z1105,(R Z2480 u64 64),(R (R Z4749 u60 60) u124 124),Z6585⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7717 u99 99),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1490,Z2868,(R (R (R Z5256 u60 60) u100 100) u124 124)⟩,⟨Z641,(R u7 Z1981 7),(R u128 (R u126 Z3304 126) 128),(R (R Z5504 u60 60) u124 124)⟩,⟨Z884,Z2316,Z3759,(R (R Z5805 u60 60) u124 124)⟩,⟨(R u71 Z1171 71),(R Z2584 u34 34),(R (R Z4896 u60 60) u124 124),Z6853⟩⟩,⟨⟨⟨Z440,(R Z7828 u99 99),Z440,Z440⟩,(R u32 Z1554 32),Z2914,Z5307⟩,⟨Z683,(R Z2078 u100 100),Z3428,(R (R Z5584 u60 60) u124 124)⟩,⟨(R u28 Z984 28),(R u62 Z2367 62),Z3805,(R (R Z5845 u60 60) u124 124)⟩,⟨Z1231,Z2670,(R (R (R Z5000 u60 60) u100 100) u124 124),Z7165⟩⟩⟩,⟨⟨⟨⟨Z162,Z7441,Z162,Z162⟩,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z2741,(R (R Z5086 u60 60) u124 124)⟩,⟨(R (R Z541 u67 67) u73 73),(R u98 (R u97 Z1743 97) 98),(R u57 Z3034 57),Z5378⟩,⟨(R u71 Z749 71),Z2213,Z3596,(R (R Z5730 u60 60) u124 124)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2450,Z3874,(R Z6075 u99 99)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z7602,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 (R u28 Z1395 28) 32),Z2826,Z5197⟩,⟨Z587,(R Z1839 u34 34),(R (R u62 Z3194 62) u64 64),(R (R Z5429 u60 60) u124 124)⟩,⟨Z799,Z2257,Z3716,Z5764⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z2489,(R (R Z4811 u60 60) u124 124),Z6675⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7783 u101 101),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1498 u94 94) u125 125),Z2875,Z5265⟩,⟨(R (R Z651 u69 69) u73 73),(R u71 Z2023 71),Z3341,(R (R (R Z5530 u60 60) u100 100) u124 124)⟩,⟨Z938,(R (R (R (R Z2342 u101 101) u105 105) u110 110) u125 125),Z3775,(R (R Z5814 u60 60) u124 124)⟩,⟨(R u32 Z1193 32),Z2613,(R (R Z4919 u60 60) u124 124),(R Z6865 u99 99)⟩⟩,⟨⟨Z460,Z1594,(R u57 Z2935 57),(R (R Z5325 u60 60) u124 124)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z2082 u100 100),Z3456,(R Z5666 u100 100)⟩,⟨Z1003,Z2406,Z3827,(R (R Z5855 u60 60) u124 124)⟩,⟨Z1235,Z2678,(R (R Z5019 u60 60) u124 124),(R Z7221 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7460,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u28 Z1348 28),(R (R (R (R Z2770 u101 101) u113 113) u118 118) u125 125),(R (R (R Z5136 u60 60) u100 100) u124 124)⟩,⟨(R u28 Z552 28),(R (R u98 (R Z1764 u66 66) 98) u100 100),(R u121 Z3058 121),Z5390⟩,⟨(R u32 Z768 32),(R Z2238 u105 105),Z3619,Z5739⟩,⟨Z1076,Z2454,Z3878,Z6341⟩⟩,⟨⟨⟨(R u7 Z317 7),Z7623,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u32 (R u28 Z1406 28) 32),Z2854,Z5205⟩,⟨(R Z596 u92 92),Z1879,(R u128 Z3245 128),Z5466⟩,⟨(R Z808 u96 96),Z2275,Z3733,(R (R Z5777 u60 60) u124 124)⟩,⟨(R u7 Z1145 7),(R Z2502 u110 110),(R (R (R Z4847 u60 60) u100 100) u124 124),Z6755⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7789,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u62 Z1510 62),Z2888,(R (R Z5283 u60 60) u124 124)⟩,⟨Z657,Z2041,Z3372,(R (R Z5564 u60 60) u124 124)⟩,⟨Z961,(R u62 Z2351 62),Z3782,(R (R Z5826 u60 60) u124 124)⟩,⟨(R u32 Z1200 32),(R (R Z2660 u99 99) u113 113),Z4938,Z6879⟩⟩,⟨⟨Z485,(R Z1600 u96 96),(R u57 Z2942 57),(R (R Z5338 u60 60) u124 124)⟩,⟨(R u7 Z707 7),(R Z2157 u34 34),Z3505,(R (R (R Z5678 u60 60) u100 100) u124 124)⟩,⟨(R (R Z1018 u82 82) u92 92),Z2429,Z3831,(R (R (R Z5862 u60 60) u63 63) u124 124)⟩,⟨(R u121 Z1265 121),Z2693,Z5036,(R Z7259 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7323,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u28 Z1290 28),(R Z2714 u124 124),(R (R Z5049 u60 60) u124 124)⟩,⟨Z503,(R u32 (R u28 Z1611 28) 32),(R (R (R u121 (R (R Z2964 u105 105) u113 113) 121) u122 122) u125 125),Z5365⟩,⟨(R u71 Z736 71),(R u98 Z2177 98),Z3566,(R (R (R Z5700 u60 60) u100 100) u124 124)⟩,⟨Z1032,Z2440,Z3840,(R (R (R Z5871 u60 60) u63 63) u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z7548 u82 82) u99 99),Z268,Z268⟩,Z1387,(R u62 Z2783 62),(R (R Z5170 u60 60) u124 124)⟩,⟨(R u28 Z566 28),Z1826,(R u62 (R u57 Z3131 57) 62),(R (R Z5406 u60 60) u124 124)⟩,⟨(R u32 Z778 32),Z2244,Z3677,(R (R Z5748 u60 60) u124 124)⟩,⟨Z1100,(R Z2475 u64 64),(R (R Z4721 u60 60) u124 124),Z6515⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7701,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1472,Z2864,(R (R Z5233 u60 60) u124 124)⟩,⟨Z628,(R Z1950 u34 34),(R Z3263 u125 125),(R (R Z5492 u60 60) u124 124)⟩,⟨Z877,(R (R Z2294 u100 100) u124 124),Z3752,(R (R (R Z5788 u60 60) u63 63) u124 124)⟩,⟨(R u71 Z1165 71),Z2560,Z4883,Z6814⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z7823 u99 99),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u62 Z1519 62),(R u128 Z2909 128),Z5300⟩,⟨Z676,Z2058,Z3385,(R (R Z5579 u60 60) u124 124)⟩,⟨Z970,(R u62 Z2362 62),Z3789,(R (R (R Z5837 u60 60) u63 63) u124 124)⟩,⟨Z1221,Z2666,Z4976,Z7029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7390,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z2719,Z5057⟩,⟨Z526,(R u32 (R u28 Z1618 28) 32),Z3018,(R (R Z5371 u60 60) u124 124)⟩,⟨(R u71 Z745 71),Z2196,Z3593,(R (R Z5715 u60 60) u124 124)⟩,⟨Z1058,Z2446,Z3866,(R Z6047 u82 82)⟩⟩,⟨⟨⟨Z289,(R Z7598 u99 99),Z289,Z289⟩,(R Z1391 u92 92),(R u62 Z2790 62),(R (R Z5188 u60 60) u124 124)⟩,⟨Z581,Z1836,(R u62 Z3191 62),(R (R Z5415 u60 60) u124 124)⟩,⟨Z791,Z2251,Z3712,(R (R Z5759 u60 60) u124 124)⟩,⟨(R (R Z1123 u82 82) u94 94),(R u128 Z2486 128),(R (R Z4766 u60 60) u124 124),Z6597⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7778 u99 99),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1495 u94 94) u125 125),Z2869,Z5261⟩,⟨(R (R Z646 u69 69) u73 73),(R u7 Z1996 7),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R Z5506 u60 60) u124 124)⟩,⟨Z886,Z2318,Z3760,(R Z5806 u63 63)⟩,⟨(R u71 Z1174 71),(R Z2585 u34 34),(R (R Z4899 u60 60) u124 124),Z6854⟩⟩,⟨⟨⟨Z450,(R Z7833 u101 101),Z450,Z450⟩,Z1590,(R u128 Z2921 128),(R (R Z5308 u60 60) u124 124)⟩,⟨Z689,(R Z2079 u100 100),Z3451,(R (R (R Z5586 u60 60) u63 63) u124 124)⟩,⟨(R u28 Z987 28),(R u62 Z2368 62),Z3806,(R (R Z5848 u60 60) u124 124)⟩,⟨(R Z1232 u96 96),Z2672,(R (R Z5010 u60 60) u124 124),Z7179⟩⟩⟩,⟨⟨⟨⟨Z184,Z7456,Z184,Z184⟩,(R u28 Z1342 28),Z2744,(R (R Z5100 u60 60) u124 124)⟩,⟨(R (R Z543 u67 67) u73 73),(R u98 (R u97 Z1744 97) 98),(R u121 Z3055 121),(R (R Z5380 u60 60) u124 124)⟩,⟨(R u71 Z751 71),Z2222,Z3614,Z5732⟩,⟨(R Z1073 u69 69),Z2451,Z3875,Z6151⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z7603,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 (R u28 Z1399 28) 32),Z2831,Z5200⟩,⟨Z590,Z1843,(R u128 Z3242 128),(R (R (R Z5452 u60 60) u100 100) u124 124)⟩,⟨Z802,Z2260,Z3718,(R (R Z5766 u60 60) u124 124)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R u128 Z2497 128),(R Z4812 u63 63),Z6683⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7785 u101 101),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u62 (R u32 Z1504 32) 62),Z2876,(R (R Z5266 u60 60) u124 124)⟩,⟨Z652,(R (R Z2024 u99 99) u101 101),Z3351,(R (R Z5540 u60 60) u124 124)⟩,⟨Z948,(R (R (R Z2344 u105 105) u110 110) u125 125),Z3776,(R (R (R Z5816 u60 60) u63 63) u124 124)⟩,⟨Z1195,Z2634,Z4921,(R Z6867 u99 99)⟩⟩,⟨⟨Z478,Z1595,(R u57 Z2936 57),(R Z5328 u100 100)⟩,⟨(R (R Z703 u94 94) u110 110),(R u57 Z2086 57),Z3458,(R (R (R Z5670 u60 60) u100 100) u124 124)⟩,⟨Z1006,Z2408,Z3828,Z5857⟩,⟨(R u57 Z1239 57),Z2679,(R (R Z5027 u60 60) u124 124),Z7223⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7481,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u28 Z1349 28),(R u62 Z2774 62),(R (R Z5146 u60 60) u124 124)⟩,⟨(R u28 Z554 28),Z1773,(R u121 Z3059 121),Z5393⟩,⟨(R u32 Z770 32),(R (R Z2239 u99 99) u105 105),Z3620,Z5740⟩,⟨Z1080,Z2459,Z3879,(R Z6383 u82 82)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7655,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 (R u28 Z1411 28) 32),Z2855,(R (R Z5206 u60 60) u124 124)⟩,⟨(R Z597 u92 92),Z1924,(R u128 Z3246 128),(R (R Z5471 u60 60) u124 124)⟩,⟨(R Z809 u96 96),Z2281,Z3735,(R Z5778 u63 63)⟩,⟨(R u7 Z1148 7),(R u57 Z2509 57),(R (R Z4857 u60 60) u124 124),Z6760⟩⟩,⟨⟨⟨(R u71 Z365 71),Z7791,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u62 (R u32 Z1513 32) 62),(R Z2899 u64 64),(R (R Z5290 u60 60) u124 124)⟩,⟨Z658,Z2042,Z3373,(R Z5565 u63 63)⟩,⟨(R (R Z964 u67 67) u81 81),(R u62 Z2354 62),Z3783,(R (R Z5830 u60 60) u124 124)⟩,⟨(R u32 Z1202 32),(R Z2661 u113 113),(R Z4940 u100 100),Z6941⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z1601 u96 96),(R u57 Z2943 57),(R Z5352 u100 100)⟩,⟨(R u7 Z710 7),Z2159,Z3519,(R Z5680 u100 100)⟩,⟨(R Z1019 u82 82),Z2432,Z3833,(R (R Z5864 u60 60) u124 124)⟩,⟨(R u121 Z1268 121),Z2696,(R (R Z5040 u60 60) u124 124),Z7261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z7348,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,(R u28 Z1299 28),(R (R Z2716 u100 100) u124 124),(R (R Z5052 u60 60) u124 124)⟩,⟨Z514,(R u32 (R u28 Z1612 28) 32),(R u62 (R u57 Z2970 57) 62),Z5366⟩,⟨(R u71 Z739 71),(R (R (R Z2185 u105 105) u110 110) u122 122),Z3568,(R (R (R Z5703 u60 60) u100 100) u124 124)⟩,⟨Z1046,Z2441,Z3841,(R (R (R Z5872 u60 60) u63 63) u124 124)⟩⟩,⟨⟨⟨Z269,(R (R Z7551 u82 82) u99 99),Z269,Z269⟩,(R Z1388 u92 92),(R u62 Z2786 62),(R (R Z5176 u60 60) u124 124)⟩,⟨Z573,Z1827,(R u62 Z3181 62),(R Z5407 u63 63)⟩,⟨Z780,Z2246,Z3707,(R (R Z5750 u60 60) u124 124)⟩,⟨Z1101,(R Z2477 u64 64),(R (R Z4723 u60 60) u124 124),Z6519⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7702,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1484,Z2865,(R Z5234 u63 63)⟩,⟨Z629,(R u98 Z1963 98),(R u128 (R u126 Z3292 126) 128),(R (R Z5497 u60 60) u124 124)⟩,⟨Z879,Z2295,Z3756,(R (R Z5794 u60 60) u124 124)⟩,⟨(R u71 Z1167 71),(R Z2581 u34 34),(R (R Z4887 u60 60) u124 124),Z6851⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z7825 u99 99),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u62 Z1520 62),(R u128 Z2912 128),(R (R Z5301 u60 60) u124 124)⟩,⟨Z678,Z2071,Z3422,(R (R Z5582 u60 60) u124 124)⟩,⟨Z973,(R u62 Z2364 62),Z3801,(R (R Z5841 u60 60) u124 124)⟩,⟨Z1224,Z2667,(R (R Z4977 u60 60) u124 124),(R Z7154 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7425,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2735,(R (R Z5071 u60 60) u124 124)⟩,⟨Z529,(R u32 (R u28 Z1623 28) 32),(R u57 Z3032 57),Z5374⟩,⟨(R u71 Z746 71),Z2210,Z3594,(R (R Z5723 u60 60) u124 124)⟩,⟨Z1064,Z2448,Z3868,Z6057⟩⟩,⟨⟨⟨Z293,(R Z7599 u101 101),Z293,Z293⟩,(R Z1392 u92 92),(R u62 Z2792 62),(R (R Z5190 u60 60) u124 124)⟩,⟨Z583,Z1837,(R u62 Z3192 62),(R (R (R Z5417 u60 60) u63 63) u124 124)⟩,⟨Z795,Z2253,Z3713,Z5761⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z2487,(R (R Z4782 u60 60) u124 124),(R Z6639 u99 99)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7779 u99 99),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1496 u94 94) u125 125),Z2872,Z5262⟩,⟨(R (R Z647 u69 69) u73 73),(R u71 Z2012 71),Z3319,(R (R (R Z5508 u60 60) u63 63) u124 124)⟩,⟨Z890,Z2319,Z3762,(R (R Z5809 u60 60) u124 124)⟩,⟨Z1182,(R Z2586 u34 34),(R (R Z4901 u60 60) u124 124),Z6855⟩⟩,⟨⟨⟨Z456,Z7844,Z456,Z456⟩,Z1591,(R u128 Z2924 128),(R (R Z5310 u60 60) u124 124)⟩,⟨(R Z699 u94 94),Z2080,Z3452,(R (R (R Z5661 u60 60) u100 100) u124 124)⟩,⟨(R u28 Z990 28),Z2401,Z3818,(R (R Z5850 u60 60) u124 124)⟩,⟨(R Z1233 u96 96),Z2673,Z5013,Z7193⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z7457,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,(R u28 Z1346 28),(R (R (R (R Z2766 u101 101) u113 113) u118 118) u125 125),Z5108⟩,⟨(R (R Z545 u67 67) u73 73),(R u98 (R u97 Z1746 97) 98),(R u121 Z3056 121),(R Z5381 u63 63)⟩,⟨Z754,(R (R Z2236 u99 99) u105 105),Z3615,Z5734⟩,⟨(R (R Z1074 u69 69) u81 81),Z2452,Z3876,Z6305⟩⟩,⟨⟨⟨(R Z297 u69 69),Z7604,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 (R u28 Z1400 28) 32),(R Z2851 u63 63),Z5201⟩,⟨(R Z593 u92 92),(R Z1844 u34 34),(R u128 Z3243 128),(R (R Z5453 u63 63) u100 100)⟩,⟨(R Z805 u96 96),Z2269,Z3719,(R (R Z5772 u60 60) u124 124)⟩,⟨(R u7 Z1135 7),(R u128 Z2499 128),(R (R Z4824 u60 60) u124 124),Z6727⟩⟩,⟨⟨⟨(R u71 Z362 71),Z7787,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u62 Z1507 62),Z2878,Z5273⟩,⟨Z653,Z2030,Z3353,(R (R Z5549 u60 60) u124 124)⟩,⟨Z950,(R (R (R (R Z2346 u101 101) u105 105) u110 110) u125 125),Z3778,Z5819⟩,⟨(R u32 Z1196 32),Z2637,Z4923,Z6874⟩⟩,⟨⟨Z479,Z1597,(R u57 Z2938 57),Z5333⟩,⟨(R (R Z704 u94 94) u110 110),(R u57 Z2089 57),Z3471,(R (R Z5671 u63 63) u100 100)⟩,⟨Z1015,(R Z2427 u63 63),Z3829,(R (R Z5858 u60 60) u124 124)⟩,⟨(R u57 Z1242 57),Z2682,Z5029,Z7225⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7520 u82 82),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1353,(R u62 Z2777 62),Z5150⟩,⟨(R u28 Z556 28),Z1823,(R u121 Z3060 121),(R (R Z5395 u60 60) u124 124)⟩,⟨Z771,(R (R Z2241 u99 99) u105 105),Z3653,(R (R Z5741 u60 60) u124 124)⟩,⟨Z1082,Z2461,Z3881,(R Z6395 u82 82)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7656,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1447,Z2858,(R Z5207 u63 63)⟩,⟨(R Z598 u92 92),Z1933,(R u128 Z3247 128),(R Z5472 u63 63)⟩,⟨(R Z810 u96 96),(R (R Z2289 u100 100) u124 124),Z3737,(R (R Z5781 u60 60) u124 124)⟩,⟨(R u71 Z1158 71),(R u57 Z2512 57),(R (R Z4866 u60 60) u124 124),Z6784⟩⟩,⟨⟨⟨(R u71 Z366 71),Z7792,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u62 (R u32 Z1515 32) 62),(R Z2900 u64 64),Z5294⟩,⟨Z663,Z2044,Z3375,(R (R Z5570 u60 60) u124 124)⟩,⟨(R (R Z966 u67 67) u81 81),(R u62 Z2356 62),Z3784,(R (R Z5833 u60 60) u124 124)⟩,⟨Z1209,(R (R Z2662 u99 99) u113 113),(R (R Z4950 u60 60) u124 124),Z7004⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z1602 u96 96),(R u57 Z2945 57),(R Z5353 u100 100)⟩,⟨(R u7 Z714 7),(R Z2160 u34 34),Z3530,(R (R (R Z5685 u60 60) u100 100) u124 124)⟩,⟨(R (R Z1020 u82 82) u92 92),Z2433,Z3835,(R (R Z5866 u60 60) u124 124)⟩,⟨(R u121 Z1274 121),Z2699,Z5042,Z7262⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19397 ok19397)
