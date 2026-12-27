import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30294 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128652189450304) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 125351036977180) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1117024657037197384) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772475599) (lf 7969849211738563002400) (lf 15772475599) (lf 15772475599))) (node (node (lf 106507) (lf 112161729380396) (lf 106507) (lf 106507)) (node (lf 1433767) (lf 1008898681950765096) (lf 1433767) (lf 1433767)) (node (lf 1744981) (lf 8855464095949909688410) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 8191327250706466537534) (lf 3162383) (lf 3162383))) (node (node (lf 82814444134824463330082835) (lf 15301640264) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362526761) (lf 8412679166894570913844) (lf 4362526761) (lf 4362526761)) (node (lf 122060489244826) (lf 7969849198544423469064) (lf 122060489244826) (lf 122060489244826)) (lf 3260743)) (node (node (lf 10625756967207516225552) (lf 837761893560287260) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530505183301) (lf 8855464078357723643962) (lf 55530505183301) (lf 55530505183301)) (node (lf 8634112179769926238370) (lf 6125012668180596998164) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3441023))) (node (node (node (lf 1204359) (lf 1008926172627337306) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 1008918473160097820) (lf 11879653541) (lf 11879653541)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 202317723467824) (lf 7305703376888051138596) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 918813498284261508) (lf 123157382692916) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030800529) (lf 9150566937645734903848) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641372183) (lf 9372063008604333998182) (lf 52232641372183) (lf 52232641372183)) (lf 3195163)) (node (node (lf 117110136283283) (lf 117661971955796) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325083) (lf 918834384642506806) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 6272559594774731063308) (lf 69825498701911) (lf 69825498701911)) (lf 3424599)) (node (node (lf 12013887651) (lf 94562295316508) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1008922871206674496) (lf 1630279) (lf 1630279)) (node (lf 1612353544697692198) (lf 7010528441314304147476) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 1138760))) (node (node (node (lf 4630618117) (lf 13690830876) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 981902372551442460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418185) (lf 9371927890719907987540) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 7305793449980110340134) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 126456051843126) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 1144008871808335916) (lf 12282388643) (lf 12282388643)) (node (lf 972895731106496662) (lf 7674521149379438624776) (lf 972895731106496662) (lf 972895731106496662)) (lf 3309863)) (node (node (lf 963870385950048390) (lf 139652339056726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96114251527134608856891422) (lf 8412670160794827784246) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1144037465621446862) (lf 7674539165976971395084) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3359079)) (node (node (lf 95119098552453) (lf 1008905279020367900) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 1080987063388209216) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504023721) (lf 7305766419586253045782) (lf 15504023721) (lf 15504023721)) (lf 16107266160))) (node (node (node (lf 1122439) (lf 11274879016) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 1144037459110920220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670224) (lf 9150566962934502342742) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17114579134) (lf 7231979457584931782704) (lf 17114579134) (lf 17114579134))) (node (node (lf 5436219409) (lf 13690830912) (lf 5436219409) (lf 5436219409)) (node (lf 4228309015) (lf 8486322028001467220020) (lf 4228309015) (lf 4228309015)) (node (lf 136904298930391) (lf 7010510420318724866056) (lf 136904298930391) (lf 136904298930391)) (lf 3277113)) (node (node (lf 2214830101) (lf 131956697071716) (lf 2214830101) (lf 2214830101)) (node (lf 5033730115) (lf 9371972910223507357750) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976446263456) (lf 7453250294686092181516) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3424627)) (node (node (lf 88859811120682653817520134) (lf 1080963973643681820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 1080980466318344264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 199018786078794) (lf 7010528444612839030810) (lf 199018786078794) (lf 199018786078794)) (lf 1035920282600914984)))) (node (node (node (node (lf 155659) (lf 119856096297032) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 139646432968732) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 8486457149184428113996) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114652879) (lf 7674737335355692335136) (lf 17114652879) (lf 17114652879))) (node (node (lf 1155211) (lf 123156845821996) (lf 1155211) (lf 1155211)) (node (lf 62125695672361) (lf 8265060171711282511912) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 9371981937213971415130) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293455) (lf 7969930296323065118788) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 16643981384) (lf 14161191059) (lf 14161191059)) (node (lf 8120705077) (lf 8265123228703135580212) (lf 8120705077) (lf 8120705077)) (node (lf 745557) (lf 8191237149027105013768) (lf 745557) (lf 745557)) (lf 3490121)) (node (node (lf 15033704592) (lf 954855485616750620) (lf 15033704592) (lf 15033704592)) (node (lf 125907840311491) (lf 119852807815232) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 7305604288900155785236) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 11275395112))) (node (node (node (lf 1597579) (lf 1117015862219309152) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1080976068271767580) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 9371981929517390020684) (lf 14027448519) (lf 14027448519)) (node (lf 16174948529) (lf 8191147092427720228900) (lf 16174948529) (lf 16174948529))) (node (node (lf 385041) (lf 131953475846196) (lf 385041) (lf 385041)) (node (lf 1080961229026328720) (lf 7822230229749414133804) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215052822) (lf 5903588682303826657288) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326235)) (node (node (lf 116560313360530) (lf 126458065109076) (lf 116560313360530) (lf 116560313360530)) (node (lf 855786745484361882) (lf 1026920777310011446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424395685918) (lf 7305577262904345001996) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244383)) (node (node (lf 55528894275619) (lf 981879282806915100) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 1117009263874179136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892579) (lf 7674701299961603538964) (lf 1892579) (lf 1892579)) (lf 14362402902))) (node (node (node (lf 13221568645) (lf 15033171996) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1008926169741606940) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 9150593983432754987092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798679) (lf 8191291208715307974694) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695879) (lf 139650191573046) (lf 1695879) (lf 1695879)) (node (lf 1482805) (lf 1026915279751938092) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 6493974564656153624584) (lf 53332287348821) (lf 53332287348821)) (lf 3244331)) (node (node (lf 50031738740763) (lf 128657491050586) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015844192430) (lf 9371900852629469298742) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690018385) (lf 6272613637970259607564) (lf 53332690018385) (lf 53332690018385)) (lf 3359083)) (node (node (lf 125905424130181) (lf 1116991671687872540) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933166964745) (lf 1117021358502264896) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081637) (lf 7674737329858134196246) (lf 16712081637) (lf 16712081637)) (lf 9328656412))) (node (node (node (lf 1122313) (lf 119858042454056) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 1080990361923141660) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 8855464093750886432854) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 7305793455477668479024) (lf 3252619) (lf 3252619))) (node (node (lf 14026940557) (lf 15033172032) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 1053941275965259828) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354006221012) (lf 8191102041038283653128) (lf 136354006221012) (lf 136354006221012)) (lf 3162431)) (node (node (lf 4228128799) (lf 131956831289446) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 918836583665762362) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 7305703363693911605260) (lf 7181475939) (lf 7181475939)) (lf 3252619)) (node (node (lf 100616656707747) (lf 918836583665713180) (lf 100616656707747) (lf 100616656707747)) (node (lf 120410282221763) (lf 1117010363385823304) (lf 120410282221763) (lf 120410282221763)) (node (lf 15772442795) (lf 7969849208440028119066) (lf 15772442795) (lf 15772442795)) (lf 1116987274916986924)))) (node (node (node (node (lf 548883) (lf 131950455947336) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 119852807815196) (lf 2751766537) (lf 2751766537)) (node (lf 936861435992506508) (lf 9371900864724097204300) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1080992568866095278) (lf 8191327234213792120864) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1155085) (lf 100067638165556) (lf 1155085) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 8634031081983163662376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 118761551708356) (lf 9371972933313251541088) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195157) (lf 7969930297422576746566) (lf 3195157) (lf 3195157))) (node (node (lf 12013756563) (lf 119860458373196) (lf 12013756563) (lf 12013756563)) (node (lf 11511308769138041061416) (lf 9371954894725486215220) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 794701) (lf 7969930263337716285448) (lf 794701) (lf 794701)) (lf 3342667)) (node (node (lf 2886000675) (lf 1035920280117379100) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 963882476215304256) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789605) (lf 6125039689778361270292) (lf 15369789605) (lf 15369789605)) (lf 12080701492))) (node (node (node (lf 7158066364012550996100) (lf 1144050654123114616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 981901273039798300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 8486466160781729382484) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 7453250308979743342630) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385031) (lf 12214337590) (lf 385031) (lf 385031)) (node (lf 3691421747) (lf 7822239236948668891180) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 7969624018563054534664) (lf 122610110881943) (lf 122610110881943)) (lf 3277089)) (node (node (lf 10256632915856606773254) (lf 139652204838996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12483723436) (lf 954863182198407222) (lf 12483723436) (lf 12483723436)) (node (lf 140202833862875) (lf 8191020978444014092300) (lf 140202833862875) (lf 140202833862875)) (lf 3490145)) (node (node (lf 55528894341157) (lf 1116987273641295900) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 1035945568885194816) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892519) (lf 7674737328758622568468) (lf 1892519) (lf 1892519)) (lf 15033491552))) (node (node (node (lf 11074183301) (lf 16107044892) (lf 11074183301) (lf 11074183301)) (node (lf 1351104630041640972) (lf 1080983764853276700) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353743) (lf 9150621005030519259220) (lf 132506252353743) (lf 132506252353743)) (node (lf 206716307161176) (lf 7969786166841337839658) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1140957193) (lf 117660227125306) (lf 1140957193) (lf 1140957193)) (node (lf 1387137825643986964) (lf 9150539918246993887276) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 8191075019440519381000) (lf 66526963769431) (lf 66526963769431)) (lf 3522861)) (node (node (lf 102264984453258) (lf 125359358771296) (lf 102264984453258) (lf 102264984453258)) (node (lf 1144019321196298414) (lf 8486466144289054965814) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 12986944728738332016672) (lf 7305631306099873546252) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 918834384642424860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852041) (lf 963882476215304264) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355549855972) (lf 6493974574551758274586) (lf 136355549855972) (lf 136355549855972)) (lf 119856096296988))) (node (node (node (lf 9740205152082650513412) (lf 128654135607336) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879702699) (lf 8264916056523206393896) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 9150666042126304673878) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 8191327243009885143088) (lf 3178761) (lf 3178761))) (node (node (lf 11879587985) (lf 16107044928) (lf 11879587985) (lf 11879587985)) (node (lf 104465887019174) (lf 7896161325630509187124) (lf 104465887019174) (lf 104465887019174)) (node (lf 6376087627) (lf 7674611221371986198536) (lf 6376087627) (lf 6376087627)) (lf 3350935)) (node (node (lf 6375596059) (lf 136355146301546) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1116994970222854202) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 7305766414088694906892) (lf 15772459235) (lf 15772459235)) (lf 3449251)) (node (node (lf 127005875314855) (lf 1116994970222805020) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768067) (lf 1117012562409111624) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175161575) (lf 6494019613846566944800) (lf 16175161575) (lf 16175161575)) (lf 102263910039610)))) (node (node (node (node (lf 1138821) (lf 1117004867103031372) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 131948912115740) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 9150566957436944203852) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7453250307880231714852) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 112162266251316) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524526761) (lf 8486466136592473571368) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (lf 3227927)) (node (node (lf 46732801187861) (lf 128656551526476) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 7822257256844736544822) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 630813) (lf 5682263784414951669772) (lf 630813) (lf 630813)) (lf 3342673)) (node (node (lf 15235063971) (lf 1144006672784883740) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 1080976068271767616) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 7231844334202947633172) (lf 1892455) (lf 1892455)) (lf 12483387450))) (node (node (node (lf 2483101701) (lf 12214255644) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 1053958868151468060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1827023) (lf 8412697198885266473044) (lf 1827023) (lf 1827023)) (node (lf 15168323762) (lf 8191147093527231856678) (lf 15168323762) (lf 15168323762))) (node (node (lf 81605370723245044590002182) (lf 117659958689846) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 7822257251347178405932) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 6493929528659879837704) (lf 118211661586583) (lf 118211661586583)) (lf 3162407)) (node (node (lf 84023517546408279781031942) (lf 126458199326806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 8265060179407863906358) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612375) (lf 6272586616372495335436) (lf 140202699612375) (lf 140202699612375)) (lf 3424613)) (node (node (lf 99517145063587) (lf 918833285130780700) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575395639430) (lf 1053962166686400576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127008828350631) (lf 7010483406417541988374) (lf 127008828350631) (lf 127008828350631)) (lf 15301959780))) (node (node (node (lf 73735) (lf 98967321215016) (lf 73735) (lf 73735)) (node (lf 11611234469) (lf 1035951066443415580) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353681) (lf 9372062998708729348180) (lf 132506252353681) (lf 132506252353681)) (node (lf 210015244697662) (lf 7674728333653995716650) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 3288473609) (lf 131953878499386) (lf 3288473609) (lf 3288473609)) (node (lf 99517749035156) (lf 8412724198492798189612) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426865737) (lf 7231862342004387381256) (lf 66526426865737) (lf 66526426865737)) (lf 3260721)) (node (node (lf 18143888236565) (lf 136354475212896) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362477601) (lf 8412697182392592056374) (lf 4362477601) (lf 4362477601)) (node (lf 123709622460577) (lf 7453223273088327909388) (lf 123709622460577) (lf 123709622460577)) (lf 3457393)) (node (node (lf 1368103) (lf 1008906378532012060) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1117004865827602504) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549855912) (lf 7674566195271317061658) (lf 136355549855912) (lf 136355549855912)) (lf 837761898996252712))) (node (node (node (lf 79174032212100) (lf 98967589650476) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 819747495990444072) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 8486511200076538052698) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 7674737351848366751806) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 14227767368) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 8634031088580233429044) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066907) (lf 8191147077034557440008) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 1318945) (lf 139654620758136) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 9371900854828492554298) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 7969885229540465754124) (lf 15504007363) (lf 15504007363)) (lf 3416479)) (node (node (lf 8486322021408760414342) (lf 116553870213148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058123378647646346) (lf 1080987063388209224) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17114734823) (lf 8191147090228696973344) (lf 17114734823) (lf 17114734823)) (lf 4832362507))))) (node (node (node (node (node (lf 155653) (lf 136348770959424) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 126450682822684) (lf 2751782949) (lf 2751782949)) (node (lf 5167996997) (lf 7896161338824648720460) (lf 5167996997) (lf 5167996997)) (node (lf 15772475567) (lf 8191210140623480274976) (lf 15772475567) (lf 15772475567))) (node (node (lf 221195) (lf 116559775957036) (lf 221195) (lf 221195)) (node (lf 1564847) (lf 1026913080728682536) (lf 1564847) (lf 1564847)) (node (lf 5704933445) (lf 9371972930014716657754) (lf 5704933445) (lf 5704933445)) (node (lf 3211535) (lf 7674737355146901635140) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 15435874376) (lf 10134659219) (lf 10134659219)) (node (lf 8120705079) (lf 8486466143189543338036) (lf 8120705079) (lf 8120705079)) (node (lf 122060489179290) (lf 7305793433487435923464) (lf 122060489179290) (lf 122060489179290)) (lf 3293511)) (node (node (lf 1319056) (lf 92363272028188) (lf 1319056) (lf 1319056)) (node (lf 55531042054213) (lf 9371972912422530613306) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 6272586620770541846548) (lf 1876069) (lf 1876069)) (lf 3473791))) (node (node (node (lf 1597575) (lf 1080983766665396314) (lf 1597575) (lf 1597575)) (node (lf 11342749833) (lf 1026932871938015260) (lf 11342749833) (lf 11342749833)) (node (lf 6375989323) (lf 9371954907919625748556) (lf 6375989323) (lf 6375989323)) (node (lf 1974481) (lf 7453277329477995986980) (lf 1974481) (lf 1974481))) (node (node (lf 918828891648401546) (lf 125356405981236) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 797232803100295312) (lf 8412724196293774934056) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038939215151174) (lf 9150666053121420951658) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244315)) (node (node (lf 117110136283269) (lf 119860995244116) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824091) (lf 954863182198341686) (lf 12550824091) (lf 12550824091)) (node (lf 69825364451415) (lf 6493920523659648335884) (lf 69825364451415) (lf 69825364451415)) (lf 3490135)) (node (node (lf 15235113123) (lf 94562832187420) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1026937269984591936) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 7305676346494193844244) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 13691347020))) (node (node (node (lf 9463472261) (lf 14227767324) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1026938369496236060) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8412724220483030745172) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 7674728331454972461094) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 128655075131446) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 954857684640268332) (lf 12282388627) (lf 12282388627)) (node (lf 999917878962077846) (lf 5903651732698609958920) (lf 999917878962077846) (lf 999917878962077846)) (lf 3326247)) (node (node (lf 117659959222406) (lf 123159932829786) (lf 117659959222406) (lf 117659959222406)) (node (lf 96114251527134608588390430) (lf 8486457137089800208438) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144036915530088654) (lf 7969687071156861091852) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3408231)) (node (node (lf 125905692598437) (lf 1026919677798285340) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 1144037459110920256) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081639) (lf 7969849206241004863510) (lf 16712081639) (lf 16712081639)) (lf 16644104312))) (node (node (node (lf 1237127) (lf 112161460944936) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1035953265466703900) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 8412724221582542372950) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3162371) (lf 7305766433879904206896) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 14227767360) (lf 9731940489) (lf 9731940489)) (node (lf 3691307031) (lf 8633895980591412068404) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930389) (lf 7231871349203642138632) (lf 136904298930389) (lf 136904298930389)) (lf 3359035)) (node (node (lf 2214830093) (lf 136354743648356) (lf 2214830093) (lf 2214830093)) (node (lf 5033746499) (lf 9371981917422762115126) (lf 5033746499) (lf 5033746499)) (node (lf 123709555343520) (lf 7674611223571009454092) (lf 123709555343520) (lf 123709555343520)) (lf 3473779)) (node (node (lf 88859811120685952419553286) (lf 1116992771199516700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113813212455107) (lf 981902372551442504) (lf 113813212455107) (lf 113813212455107)) (node (lf 199018786078762) (lf 7305676349792728727578) (lf 199018786078762) (lf 199018786078762)) (lf 1080956278606266408)))) (node (node (node (node (lf 286731) (lf 125353386082376) (lf 286731) (lf 286731)) (node (lf 2751782921) (lf 112155286896668) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 8634031101774372962380) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114652847) (lf 8191246169420499304480) (lf 17114652847) (lf 17114652847))) (node (node (lf 1269899) (lf 125355869110316) (lf 1269899) (lf 1269899)) (node (lf 62126769446957) (lf 8486421100596199784488) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 9150639022727563657306) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326223) (lf 8191291225207982391364) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 17046683720) (lf 10403111059) (lf 10403111059)) (node (lf 8120606761) (lf 8412724202890844700724) (lf 8120606761) (lf 8120606761)) (node (lf 745549) (lf 7674737322161552801800) (lf 745549) (lf 745549)) (lf 3162443)) (node (node (lf 1335331) (lf 981877083783626780) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 123151745351744) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 7674539170375017906196) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 11274616843))) (node (node (node (lf 1335443) (lf 1144039658738401380) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 1117004865827602460) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 9150666036628746534988) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 7231979450987862016036) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 136351522422836) (lf 647185) (lf 647185)) (node (lf 1080961229026295952) (lf 8264952087519248678956) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748167) (lf 6051162634893771505672) (lf 119311441748167) (lf 119311441748167)) (lf 3178785)) (node (node (lf 954862087049461892) (lf 128657088397396) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1532085) (lf 1053942375476887606) (lf 1532085) (lf 1532085)) (node (lf 105785658223678075989245982) (lf 7453151215494289850380) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277151)) (node (node (lf 29140078370853) (lf 1008900880973791260) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768226848774) (lf 1144030862041055296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007367) (lf 7969849205141493235732) (lf 15504007367) (lf 15504007367)) (lf 14362435670))) (node (node (node (lf 10000375941) (lf 15301640220) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1026940568519524380) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 8855464092651374805076) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 8191327237512327004198) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 12482773050) (lf 1695919) (lf 1695919)) (node (lf 3557187621) (lf 8043699245025388494892) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603593) (lf 7231844327605877866504) (lf 48934106603593) (lf 48934106603593)) (lf 3309867)) (node (node (lf 85232590831888008332066826) (lf 131956025983066) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139650796044470) (lf 8043744286519220420662) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332690018337) (lf 6493974566855176880140) (lf 53332690018337) (lf 53332690018337)) (lf 3391851)) (node (node (lf 125906229436549) (lf 1144013269854748700) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 1144042956669141056) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175112361) (lf 6051252716781923729434) (lf 16175112361) (lf 16175112361)) (lf 9328721948))) (node (node (node (lf 9740061023700435124228) (lf 123156577386536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 1117021358502264860) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 8855473100950141190230) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 7674728336952530599984) (lf 3318163) (lf 3318163))) (node (node (lf 10805715081) (lf 15301640256) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841239) (lf 1116991671687970868) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007638) (lf 6494019600652427411464) (lf 136354476007638) (lf 136354476007638)) (lf 3244351)) (node (node (lf 6375612447) (lf 136354877866086) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 954865381221597242) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 7674638245168773726220) (lf 6778806339) (lf 6778806339)) (lf 3375481)) (node (node (lf 127004935774371) (lf 954865381221548060) (lf 127004935774371) (lf 127004935774371)) (node (lf 129206375243971) (lf 1144031961552699464) (lf 129206375243971) (lf 129206375243971)) (node (lf 15772246187) (lf 6125057710773940551712) (lf 15772246187) (lf 15772246187)) (lf 1026919680415924276)))) (node (node (node (node (lf 548899) (lf 954875280517398604) (lf 548899) (lf 548899)) (node (lf 3288670217) (lf 123151745351708) (lf 3288670217) (lf 3288670217)) (node (lf 114362968260748) (lf 8043744298613848326220) (lf 114362968260748) (lf 114362968260748)) (node (lf 1144046262452601006) (lf 6494001601647080685604) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 42334217805837) (lf 102266661453876) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491191848) (lf 9150539916047970631720) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 118761551708308) (lf 9150621011627589025888) (lf 118761551708308) (lf 118761551708308)) (node (lf 3227925) (lf 8191291226307494019142) (lf 3227925) (lf 3227925))) (node (node (lf 14161240211) (lf 123158993305676) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 8486529193584326639668) (lf 1531963) (lf 1531963)) (node (lf 794653) (lf 8191291192222633558024) (lf 794653) (lf 794653)) (lf 3178833)) (node (node (lf 11208532131) (lf 1053934678895296540) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 981896874993221696) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 6272613642368306118676) (lf 125909316706469) (lf 125909316706469)) (lf 12080734260))) (node (node (node (lf 1089541) (lf 11274616860) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 1008922871206674460) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695947) (lf 8634040113371674230868) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 7231916401692590342182) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 12214403126) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 9150404810258172526636) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 5682263782215928414216) (lf 119311441649815) (lf 119311441649815)) (lf 3195173)) (node (node (lf 10256777031044682629126) (lf 119861129461846) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 1008906378532159542) (lf 1564735) (lf 1564735)) (node (lf 140202833862871) (lf 5682272791614206427148) (lf 140202833862871) (lf 140202833862871)) (lf 3514795)) (node (node (lf 55528894275589) (lf 819754091852234780) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023109831) (lf 1144031961552699456) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 7674755343157132083220) (lf 15503777959) (lf 15503777959)) (lf 15033171979))) (node (node (node (lf 13221666949) (lf 16643981340) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510409228) (lf 1117012562409111580) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132506252353741) (lf 9371981933915436531796) (lf 132506252353741) (lf 132506252353741)) (node (lf 2040024) (lf 7231979454286396899370) (lf 2040024) (lf 2040024))) (node (node (lf 2214731789) (lf 119859250413626) (lf 2214731789) (lf 2214731789)) (node (lf 12148170917) (lf 8265123224305089069100) (lf 12148170917) (lf 12148170917)) (node (lf 66526426882121) (lf 6125057697579801018376) (lf 66526426882121) (lf 66526426882121)) (lf 3178801)) (node (node (lf 119857170497674) (lf 126458870415456) (lf 119857170497674) (lf 119857170497674)) (node (lf 4362592305) (lf 8855401025763917086774) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179345) (lf 7674566187574735667212) (lf 123710025179345) (lf 123710025179345)) (lf 3375473)) (node (node (lf 8412526037914533249156) (lf 954863182198259740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101460473106039095364) (lf 981896874993221704) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1117024664420122792) (lf 7010483408616565243930) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 123154631229468))) (node (node (node (lf 9740205152083120300038) (lf 131952670539816) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879702695) (lf 9150359772062875484200) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 9372026971011221946454) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 7305793463174249873470) (lf 3211529) (lf 3211529))) (node (node (lf 14027071633) (lf 16643981376) (lf 14027071633) (lf 14027071633)) (node (lf 104465887019158) (lf 8265096207105371308084) (lf 104465887019158) (lf 104465887019158)) (node (lf 6107521051) (lf 7231916385199915925512) (lf 6107521051) (lf 6107521051)) (lf 3375425)) (node (node (lf 4228112407) (lf 139653681234026) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 8043699252721969889338) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 7674701295563557027852) (lf 15369789635) (lf 15369789635)) (lf 3473785)) (node (node (lf 127005875298467) (lf 1144016568389681180) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 1144034160575987784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114734827) (lf 7010528447911373914144) (lf 17114734827) (lf 17114734827)) (lf 102263910105146)))) (node (node (node (node (lf 1204357) (lf 1008922874092453972) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 136347495497756) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465227) (lf 9371927886321861476428) (lf 5436465227) (lf 5436465227)) (node (lf 24696987728) (lf 7969759141945038684196) (lf 24696987728) (lf 24696987728))) (node (node (lf 112711552868493) (lf 116560312827956) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849705) (lf 9150548923247225389096) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106488855) (lf 9372063005305799114848) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 10182836931262867980292) (lf 131955086458956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814629402) (lf 8264979114614571089974) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 5903624713299868942348) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 11476983971) (lf 810742494416699420) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 1144026463994478656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 56631493189671) (lf 7305631310497920057364) (lf 56631493189671) (lf 56631493189671)) (lf 1105984))) (node (node (node (lf 4630585349) (lf 12482723868) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 1080980466318344220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 8486484175180238897236) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 7231979452087373643814) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 119858981978166) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 9371783753541599313964) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 7010438362724686807048) (lf 122609976533143) (lf 122609976533143)) (lf 3211559)) (node (node (lf 118209782145171) (lf 128657222615126) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705591) (lf 7896161326730020814902) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708973774) (lf 7010456379322219577356) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457381)) (node (node (lf 125905424130211) (lf 954862082686615580) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575865442438) (lf 1117012562409111616) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15503777959) (lf 7969741119849947774998) (lf 15503777959) (lf 15503777959)) (lf 15436144742))) (node (node (node (lf 188423) (lf 100066832859176) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 1053965465221333020) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670284) (lf 8412697199984778100822) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1720444884563509310) (lf 7453376411968333201450) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5435957257) (lf 136351925076026) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 9150638997438796218412) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 7305649318299359805448) (lf 66526963769417) (lf 66526963769417)) (lf 3309873)) (node (node (lf 18143888236557) (lf 139653010145376) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 8412724203990356328502) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709958062288) (lf 7969732107153134878732) (lf 123709958062288) (lf 123709958062288)) (lf 3482023)) (node (node (lf 56628540153895) (lf 1026920777309929500) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 981901273039798344) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549839528) (lf 7969714100451206758426) (lf 136355549839528) (lf 136355549839528)) (lf 92368037019688))) (node (node (node (lf 756683911430455428) (lf 100067101294636) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12819226795) (lf 92363809095720) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 8855446081551400173658) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 7969885257028256448574) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 14362001480) (lf 1543675923) (lf 1543675923)) (node (lf 4362526773) (lf 9150539922645040398388) (lf 4362526773) (lf 4362526773)) (node (lf 122610245001371) (lf 7231979435594699227144) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 53330676293661) (lf 774711497837576220) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 8855401027962940342330) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 7969930265536739541004) (lf 15504007331) (lf 15504007331)) (lf 3359103)) (node (node (lf 8486322024707362447494) (lf 117653516058652) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8634058124478159274122) (lf 1117015860944044104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114734799) (lf 7231979448788838760480) (lf 17114734799) (lf 17114734799)) (lf 112159514787904))))) (node (node (node (node (node (lf 286725) (lf 112155286896647) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 128649974513692) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 8265096220299510841420) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114685647) (lf 7305793446681575456800) (lf 17114685647) (lf 17114685647))) (node (node (lf 352267) (lf 117659287601196) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1116985074618269736) (lf 1450033) (lf 1450033)) (node (lf 5973385285) (lf 8634112174264247173210) (lf 5973385285) (lf 5973385285)) (node (lf 3244303) (lf 7969885260326791331908) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 15704342600) (lf 10403094675) (lf 10403094675)) (node (lf 8120623145) (lf 8855401024664405458996) (lf 8120623145) (lf 8120623145)) (node (lf 120410617757850) (lf 7674728314962298044424) (lf 120410617757850) (lf 120410617757850)) (lf 3342663)) (node (node (lf 1835169) (lf 92363808899100) (lf 1835169) (lf 1835169)) (node (lf 55531042086981) (lf 9372062984415078187066) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542276) (lf 7010456383720266088468) (lf 195719848542276) (lf 195719848542276)) (lf 9060286475))) (node (node (node (lf 1204363) (lf 1117012563684425818) (lf 1204363) (lf 1204363)) (node (lf 11879653513) (lf 1035940071326973980) (lf 11879653513) (lf 11879653513)) (node (lf 6375989319) (lf 8855464088253328293964) (lf 6375989319) (lf 6375989319)) (node (lf 1974449) (lf 7674638258362913259556) (lf 1974449) (lf 1974449))) (node (node (lf 918828891447050372) (lf 126455917625396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961229026328744) (lf 8634085125178692206632) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038939215151126) (lf 5460866824533992112136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277083)) (node (node (lf 98966046916740) (lf 123159530176596) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911276699) (lf 981884780365217846) (lf 105015911276699) (lf 105015911276699)) (node (lf 105784551419033653416149022) (lf 7010429357724455305228) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162463)) (node (node (lf 8338730055520019054755) (lf 918828887084204060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 1035944469373550656) (lf 56630687948871) (lf 56630687948871)) (node (lf 1612353544697462822) (lf 7674611227969055965204) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 14228185172))) (node (node (node (lf 10000343173) (lf 14362001436) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 1035945568885194780) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 8486511196778003169364) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800663) (lf 7674737338654227218470) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 131953610063926) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 963864884029227052) (lf 12550824099) (lf 12550824099)) (node (lf 999917328870719638) (lf 6051252706886319079432) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162411)) (node (node (lf 1269787) (lf 125358956118106) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 8634031089679745056822) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 6051252709085342334988) (lf 1843297) (lf 1843297)) (lf 3424615)) (node (node (lf 99517145063557) (lf 1035926877187244060) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852103) (lf 1035953265466703936) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175128745) (lf 7305793441184017317910) (lf 16175128745) (lf 16175128745)) (lf 16644137080))) (node (node (node (lf 1368199) (lf 116559507521576) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 1080989262411497500) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 8486511197877514797142) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 7969849220534656024624) (lf 3187075) (lf 3187075))) (node (node (lf 10805715085) (lf 14362001472) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 954862082686713908) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570708) (lf 7305658325498614562824) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391803)) (node (node (lf 2214846491) (lf 139653278580836) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 9150639002936354357302) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 7969759128750899150860) (lf 1859683) (lf 1859683)) (lf 3506547)) (node (node (lf 88859811120685952352403462) (lf 1144014369366392860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 1008923970718318664) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630361895557480490) (lf 7231979445490303877146) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94567328645164)))) (node (node (node (node (lf 548875) (lf 126452897726536) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 116553870278684) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 8855392030659290234956) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262452797646) (lf 7969930276531855818784) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 1400971) (lf 131952938975276) (lf 1400971) (lf 1400971)) (node (lf 62125695672337) (lf 9150503887250951602216) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112149942421) (lf 9150666044325327929434) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522835) (lf 7674755370644922777670) (lf 3522835) (lf 3522835))) (node (node (lf 12013723795) (lf 116561923440716) (lf 12013723795) (lf 12013723795)) (node (lf 8120705065) (lf 8486511179185817124916) (lf 8120705065) (lf 8120705065)) (node (lf 745501) (lf 7969885227341442498568) (lf 745501) (lf 745501)) (lf 3195211)) (node (node (lf 2617548835) (lf 1008898681950502940) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 125351037042752) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848296484) (lf 7969687075554907602964) (lf 195719848296484) (lf 195719848296484)) (lf 11275427880))) (node (node (node (lf 1597587) (lf 1117021359509012586) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1144026463994478620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 8043744303011894837332) (lf 1712335) (lf 1712335)) (node (lf 974899) (lf 8191210142822503530532) (lf 974899) (lf 974899))) (node (node (lf 253963) (lf 139650057355316) (lf 253963) (lf 253963)) (node (lf 1080961228892078224) (lf 6863008545114027376684) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441748119) (lf 6272523563778688778248) (lf 119311441748119) (lf 119311441748119)) (lf 3211553)) (node (node (lf 116560313360516) (lf 131955623329876) (lf 116560313360516) (lf 116560313360516)) (node (lf 1532077) (lf 1116992771199598646) (lf 1532077) (lf 1532077)) (node (lf 123710025195735) (lf 7674512144379207122956) (lf 123710025195735) (lf 123710025195735)) (lf 3318163)) (node (node (lf 55528357437477) (lf 1026915279751708700) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 981902372551442496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007335) (lf 7305793440084505690132) (lf 15504007335) (lf 15504007335)) (lf 14630871130))) (node (node (node (lf 11074117765) (lf 15435874332) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458404) (lf 1035947767908483100) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709085573325) (lf 9150611997831264501844) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 7010555475006696325162) (lf 7986667575) (lf 7986667575))) (node (node (lf 927837190414745734) (lf 12482838586) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3557187605) (lf 7896161321232462676012) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882133) (lf 7305631303900850290696) (lf 66526426882133) (lf 66526426882133)) (lf 3375405)) (node (node (lf 85232590957989897410068490) (lf 136354072559706) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139650796044462) (lf 8265105215404137693238) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332689952801) (lf 7010483400919983849484) (lf 53332689952801) (lf 53332689952801)) (lf 3441003)) (node (node (lf 6641602578041397330052) (lf 837769590141796380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 1144050653250650176) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983273) (lf 6125039693076896153626) (lf 16711983273) (lf 16711983273)) (lf 112159514787868))) (node (node (node (lf 9740205138888510980100) (lf 125355600674856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 1144046255204073500) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 9371981935014948159574) (lf 14430150867) (lf 14430150867)) (node (lf 3326211) (lf 7674737344151785357360) (lf 3326211) (lf 3326211))) (node (node (lf 11879456905) (lf 15435874368) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 954862082686779444) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354476007636) (lf 7231889363602151653384) (lf 136354476007636) (lf 136354476007636)) (lf 3277119)) (node (node (lf 2080595991) (lf 139653412798566) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1026922976333267002) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7969786150348663422988) (lf 7181492323) (lf 7181492323)) (lf 3408249)) (node (node (lf 100617059377319) (lf 981886979388424220) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314784459) (lf 1008926169741606984) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 6493992592248802672672) (lf 129207851638955) (lf 129207851638955)) (lf 1053941277911760948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981896878281670732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 126450682888220) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713499443340) (lf 8412697194487219961932) (lf 112713499443340) (lf 112713499443340)) (node (lf 1144046262184165550) (lf 7674593222366639472676) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 80999653353768227677749252) (lf 12080119860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 9371900844932887904296) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112082825364) (lf 9371981940512506298464) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162391) (lf 8191327255104513048646) (lf 3162391) (lf 3162391))) (node (node (lf 7748434236364146507923) (lf 125358016593996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 9371972909123995729972) (lf 34638576115755) (lf 34638576115755)) (node (lf 696397) (lf 8191327221019652587528) (lf 696397) (lf 696397)) (lf 3211601)) (node (node (lf 11476967587) (lf 1080956277062172700) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839618) (lf 1008918473160097856) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 6493974571253223391252) (lf 15369543845) (lf 15369543845)) (lf 12214919222))) (node (node (node (lf 872488965) (lf 11543085084) (lf 872488965) (lf 872488965)) (node (lf 129204361715875) (lf 1026937269984591900) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972615) (lf 8855401042256591503444) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 7305703377987562766374) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 112162400469046) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 9371765739143089799212) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 5903624711100845686792) (lf 122609976631495) (lf 122609976631495)) (lf 3227941)) (node (node (lf 10256777044238822162438) (lf 123159664394326) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356244535) (lf 7822338321638029361206) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862863) (lf 6051225687487578062860) (lf 140202833862863) (lf 140202833862863)) (lf 3375461)) (node (node (lf 88253503491431971867082756) (lf 98960341893148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963883583311200390) (lf 1008926169741606976) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504007367) (lf 5903651740395191353366) (lf 15504007367) (lf 15504007367)) (lf 15033524320))) (node (node (node (lf 13221798021) (lf 17046683676) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1144034160575987740) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 9150639019429028773972) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089087) (lf 7453340383171314171946) (lf 2089087) (lf 2089087))) (node (node (lf 3288473613) (lf 123157785346106) (lf 3288473613) (lf 3288473613)) (node (lf 12148170901) (lf 8412697176895033917484) (lf 12148170901) (lf 12148170901)) (node (lf 53332287332425) (lf 6272631650169745866760) (lf 53332287332425) (lf 53332287332425)) (lf 3211569)) (node (node (lf 119859250946186) (lf 128657893703776) (lf 119859250946186) (lf 119859250946186)) (node (lf 4362592289) (lf 9150548930943806783542) (lf 4362592289) (lf 4362592289)) (node (lf 123710025179297) (lf 7969714092754625363980) (lf 123710025179297) (lf 123710025179297)) (lf 3408241)) (node (node (lf 8412526040113556504708) (lf 963870381587218460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039078920) (lf 1008918473160097864) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131956832239784) (lf 7231844337501482516506) (lf 131956832239784) (lf 131956832239784)) (lf 136348770959388))) (node (node (node (lf 92918464454789) (lf 136350717116456) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819243183) (lf 7822230227550390878248) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 9372062999808240975958) (lf 14698602707) (lf 14698602707)) (node (lf 3227913) (lf 7674728344649111994430) (lf 3227913) (lf 3227913))) (node (node (lf 14027202705) (lf 17046683712) (lf 14027202705) (lf 14027202705)) (node (lf 100617260679318) (lf 8412670159695316156468) (lf 100617260679318) (lf 100617260679318)) (node (lf 52232909840411) (lf 7305703361494888349704) (lf 52232909840411) (lf 52232909840411)) (lf 3408193)) (node (node (lf 6375596055) (lf 136355548954736) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8043735281518988918842) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 7969849200743446724620) (lf 15369789603) (lf 15369789603)) (lf 3187075)) (node (node (lf 6715398561535624495238) (lf 4832362524) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634004080183119200394) (lf 1035951066443415624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175161551) (lf 7305703374689027883040) (lf 16175161551) (lf 16175161551)) (lf 1053944576715079738)))) (node (node (node (node (lf 1335429) (lf 1080980468130512980) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 954875276826345500) (lf 11879653543) (lf 11879653543)) (node (lf 5436465223) (lf 8412724216084984234060) (lf 5436465223) (lf 5436465223)) (node (lf 24696987696) (lf 7010555471708161441828) (lf 24696987696) (lf 24696987696))) (node (node (lf 112711552835717) (lf 117659824472116) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390276241) (lf 8265123222106065813544) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641470535) (lf 8855473108646722584676) (lf 52232641470535) (lf 52232641470535)) (lf 3293463)) (node (node (lf 10182981059645083369476) (lf 136353133035596) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1414162721943142426) (lf 8412553067204515938358) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 6051198665889813790732) (lf 53332690034775) (lf 53332690034775)) (lf 3490133)) (node (node (lf 12013854883) (lf 819749693805658140) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 963886874261880896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65427854647335) (lf 7674566191972782178324) (lf 65427854647335) (lf 65427854647335)) (lf 1138752))) (node (node (node (lf 1409392645) (lf 524316) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695816810634) (lf 1117009263874179100) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192783) (lf 8855419056655101018196) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147495) (lf 7305766428382346068006) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 123157516910646) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 954857684640202796) (lf 12148170899) (lf 12148170899)) (node (lf 999917878962176198) (lf 7231799291609604079624) (lf 999917878962176198) (lf 999917878962176198)) (lf 3227943)) (node (node (lf 100065692762246) (lf 131955757547606) (lf 100065692762246) (lf 100065692762246)) (node (lf 96111964126363120197550110) (lf 8043735279319965663286) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621479638) (lf 7231817308207136849932) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3506533)) (node (node (lf 125905692565667) (lf 963869282075574300) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 1026943867054456896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175128805) (lf 7453250300183650320406) (lf 16175128805) (lf 16175128805)) (lf 15704612970))) (node (node (node (lf 319495) (lf 102265856147496) (lf 319495) (lf 319495)) (node (lf 11611234445) (lf 1080987063388209180) (lf 11611234445) (lf 11611234445)) (node (lf 1008921229322190992) (lf 8486484176279750525014) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 210015244501054) (lf 7674737340853250474026) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 3288604689) (lf 139650460008506) (lf 3288604689) (lf 3288604689)) (node (lf 3691405351) (lf 7822239241346715402292) (lf 3691405351) (lf 3691405351)) (node (lf 123709622509781) (lf 7674584199774221926408) (lf 123709622509781) (lf 123709622509781)) (lf 3391797)) (node (node (lf 15944730714125) (lf 126459138850916) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 8486511180285328752694) (lf 1597507) (lf 1597507)) (node (lf 123709958062240) (lf 7010528436916257636364) (lf 123709958062240) (lf 123709958062240)) (lf 3359091)) (node (node (lf 88858040197222780681601030) (lf 1035927976698888220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 1008922871206674504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 6272631660065350516762) (lf 1925227) (lf 1925227)) (lf 963862688294420520))) (node (node (node (lf 92368171745412) (lf 11543248940) (lf 92368171745412) (lf 92368171745412)) (node (lf 1433771) (lf 954855485616947240) (lf 1433771) (lf 1433771)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 7969930293024530235454) (lf 3195149) (lf 3195149))) (node (node (lf 1812111379) (lf 14630469704) (lf 1812111379) (lf 1812111379)) (node (lf 3691421737) (lf 9371900851529957670964) (lf 3691421737) (lf 3691421737)) (node (lf 120410684874907) (lf 7305766411889671651336) (lf 120410684874907) (lf 120410684874907)) (lf 3211591)) (node (node (lf 10625612834976808796176) (lf 810740295393411100) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530236715075) (lf 8265123232001670463546) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772442819) (lf 5682272796012252938260) (lf 15772442819) (lf 15772442819)) (lf 3383707)) (node (node (lf 8486322024707295297670) (lf 119852807749660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1144037459110920264) (lf 1679437) (lf 1679437)) (node (lf 17114734767) (lf 7305766425083811184672) (lf 17114734767) (lf 17114734767)) (lf 119856096297024))))) (node (node (node (node (node (lf 548869) (lf 112159514787912) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 136347495432220) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 8412670172889455689804) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114685615) (lf 7674728328156437577760) (lf 17114685615) (lf 17114685615))) (node (node (lf 614411) (lf 119858310889516) (lf 614411) (lf 614411)) (node (lf 35737416605737) (lf 7822338313941447966760) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544182333624451366932) (lf 9150621008329054142554) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260687) (lf 8191246189211708604484) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 16107044936) (lf 12013707411) (lf 12013707411)) (node (lf 4362510377) (lf 9371909858729212428340) (lf 4362510377) (lf 4362510377)) (node (lf 794715) (lf 7969876220142187741192) (lf 794715) (lf 794715)) (lf 3424585)) (node (node (lf 15033704592) (lf 918826688060915740) (lf 15033704592) (lf 15033704592)) (node (lf 117111747289283) (lf 116553870278720) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542244) (lf 7231817312605183361044) (lf 195719848542244) (lf 195719848542244)) (lf 1138716))) (node (node (node (lf 1335435) (lf 1026943869403299936) (lf 1335435) (lf 1335435)) (node (lf 792726454291169416) (lf 1053954470104891420) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027448523) (lf 9150611993433217990732) (lf 14027448523) (lf 14027448523)) (node (lf 16174948529) (lf 7969786163542802956324) (lf 16174948529) (lf 16174948529))) (node (node (lf 253969) (lf 128654940913716) (lf 253969) (lf 253969)) (node (lf 8855234388183685070992) (lf 9150620980841263448104) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511405016791359471638) (lf 5682227753418909384712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293467)) (node (node (lf 116558232961156) (lf 125358553464916) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 1008906378532094006) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658228184424664121374) (lf 7231790286609372577804) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211615)) (node (node (lf 1351717) (lf 954857684640038940) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1053958868151468096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 7231979442191768993812) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 14228217940))) (node (node (node (lf 11074084997) (lf 14630469660) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 1080981565829988380) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 8634085149367948017748) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 8191246172719034187814) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433735) (lf 136351656640566) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 1008900880974020652) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 6125039683181291503624) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 50031738724379) (lf 126458467762266) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551833775) (lf 8855392018564662329398) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510338129) (lf 6125039685380314759180) (lf 6510338129) (lf 6510338129)) (lf 3457383)) (node (node (lf 125906229469349) (lf 1053941275965161500) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 1144039658134208576) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999657) (lf 7674728322658879438870) (lf 16711999657) (lf 16711999657)) (lf 17046757502))) (node (node (node (lf 1630343) (lf 117659019165736) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 1144039658134208540) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 8191210149419573297200) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 14630469696) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1008905279020466228) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687700) (lf 7674593206973476683784) (lf 123159866687700) (lf 123159866687700)) (lf 3473723)) (node (node (lf 2214846487) (lf 128658296356966) (lf 2214846487) (lf 2214846487)) (node (lf 6644359235) (lf 9372062982216054931510) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 7010555458514021908492) (lf 6913040483) (lf 6913040483)) (lf 3539315)) (node (node (lf 96218610196643) (lf 102258876825628) (lf 96218610196643) (lf 96218610196643)) (node (lf 129206509478091) (lf 1053959967663112264) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772442827) (lf 7674701303260138422298) (lf 15772442827) (lf 15772442827)) (lf 94567328710700)))) (node (node (node (node (lf 286739) (lf 128652189450312) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 117653516124188) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968260804) (lf 9150539935839179931724) (lf 114362968260804) (lf 114362968260804)) (node (lf 1144046262452797614) (lf 8191291205416773091360) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 1663115) (lf 136350985551916) (lf 1663115) (lf 1663115)) (node (lf 62126769446953) (lf 8043735271623384268840) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 9372063002007264231514) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178773) (lf 8191264204709729747014) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 117661435084876) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271735988264) (lf 8634085131775761973300) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 794709) (lf 8191246156226359771144) (lf 794709) (lf 794709)) (lf 3244363)) (node (node (lf 2885984291) (lf 1026913080728420380) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 954875276826345536) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 6051252713483388846100) (lf 15369789637) (lf 15369789637)) (lf 11543863340))) (node (node (node (lf 1597603) (lf 1117021359777448042) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 963886874261880860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 8265105231896812109908) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7674728330355460833316) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 102266795671606) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 819749694476828716) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 6493884492663606050824) (lf 122610110881991) (lf 122610110881991)) (lf 3244321)) (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (node (lf 1482925) (lf 1144014369366474806) (lf 1482925) (lf 1482925)) (node (lf 123710025195727) (lf 7969660049559096819724) (lf 123710025195727) (lf 123710025195727)) (lf 3342687)) (node (node (lf 55528894308389) (lf 1035922479140667420) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393151171) (lf 1026938369496236096) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892551) (lf 7674728321559367811092) (lf 1892551) (lf 1892551)) (lf 15033171975))) (node (node (node (lf 13221601413) (lf 15704342556) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458380) (lf 1053962166686400540) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132505178595533) (lf 8634112170965712289876) (lf 132505178595533) (lf 132505178595533)) (node (lf 2039929) (lf 7305703380186586021930) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 116560715481146) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 8265096202707324796972) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348809) (lf 7674566185375712411656) (lf 53332287348809) (lf 53332287348809)) (lf 3391789)) (node (node (lf 120409073868947) (lf 139652607492186) (lf 120409073868947) (lf 120409073868947)) (node (lf 139650796011694) (lf 8412679167994082541622) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332287299617) (lf 7231844329804901122060) (lf 53332287299617) (lf 53332287299617)) (lf 3457387)) (node (node (lf 8412526040113757855906) (lf 100059853537308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166948361) (lf 954875276826345544) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081577) (lf 6272613645666841002010) (lf 16712081577) (lf 16712081577)) (lf 116557561364508))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 1144050653250650140) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 8855491115348650704982) (lf 14698586323) (lf 14698586323)) (node (lf 3482023) (lf 7969885249331675054128) (lf 3482023) (lf 3482023))) (node (node (lf 14026940553) (lf 15704342592) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 8265060178308352278580) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 7453250292487068925960) (lf 1794139) (lf 1794139)) (lf 3309887)) (node (node (lf 4228112411) (lf 131957099724906) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1053944574500143162) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 7231979437793722482700) (lf 15504023779) (lf 15504023779)) (lf 3424633)) (node (node (lf 127005338443943) (lf 1008908577555300380) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416439491) (lf 1035947767908483144) (lf 120410416439491) (lf 120410416439491)) (node (lf 129207784521898) (lf 6494001599448057430048) (lf 129207784521898) (lf 129207784521898)) (lf 1116992772475125814)))) (node (node (node (node (lf 1106053) (lf 1008918476045942860) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 128649974579228) (lf 92919941079177) (lf 92919941079177)) (node (lf 114362968211596) (lf 8486484170782192386124) (lf 114362968211596) (lf 114362968211596)) (node (lf 1144042963649282222) (lf 7010528450110397169700) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 81000833945388945089052676) (lf 12080185396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491159056) (lf 8043744278822639026216) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 118761551593620) (lf 9150639026026098540640) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211543) (lf 8191291228506517274698) (lf 3211543) (lf 3211543))) (node (node (lf 1220629) (lf 126457528238156) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 9150639001836842729524) (lf 34638576050203) (lf 34638576050203)) (node (lf 696349) (lf 5534689831825006821388) (lf 696349) (lf 696349)) (lf 3244369)) (node (node (lf 12013838499) (lf 1116985074618007580) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 1053954470104891456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 125909249589412) (lf 7010483405318030360596) (lf 125909249589412) (lf 125909249589412)) (lf 12214951990))) (node (node (node (lf 1409359877) (lf 12080021532) (lf 1409359877) (lf 1409359877)) (node (lf 129205167022243) (lf 1035944469373550620) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695943) (lf 8265123246295321624660) (lf 1695943) (lf 1695943)) (node (lf 1728691) (lf 7674638259462424887334) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 116560447045686) (lf 647215) (lf 647215)) (node (lf 12282405043) (lf 837764092986343468) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631447) (lf 6493920521460625080328) (lf 122609976631447) (lf 122609976631447)) (lf 3309861)) (node (node (lf 10256777044239291965446) (lf 125358687682646) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823350956091) (lf 8043699250522946633782) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245099727) (lf 6125012663782550487052) (lf 122610245099727) (lf 122610245099727)) (lf 3391845)) (node (node (lf 88255274378863047984037892) (lf 98960878764060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 1026940568519524416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007335) (lf 7010456384819777716246) (lf 15504007335) (lf 15504007335)) (lf 15301927012))) (node (node (node (lf 7231862348606289805445) (lf 94569274638376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879686315) (lf 1026943867054456860) (lf 11879686315) (lf 11879686315)) (node (lf 132505178579089) (lf 9150666041026793046100) (lf 132505178579089) (lf 132505178579089)) (node (lf 210015244697694) (lf 7674701312056231444522) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 2214731785) (lf 125356808634426) (lf 2214731785) (lf 2214731785)) (node (lf 12148056213) (lf 9150566939844758159404) (lf 12148056213) (lf 12148056213)) (node (lf 66526963769429) (lf 6493992579054663139336) (lf 66526963769429) (lf 66526963769429)) (lf 3244337)) (node (node (lf 981886983751221386) (lf 131956428636256) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356162593) (lf 9371909859828724056118) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 7010501415318493364236) (lf 123710025113761) (lf 123710025113761)) (lf 3441009)) (node (node (lf 8412526040113757855876) (lf 981884780365135900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 1080976068271767624) (lf 1663051) (lf 1663051)) (node (lf 136354878750888) (lf 7305631313796454940698) (lf 136354878750888) (lf 136354878750888)) (lf 810740301231980584))) (node (node (node (lf 756683911430455428) (lf 139649252048936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1450159) (lf 8264952085320225423400) (lf 1450159) (lf 1450159)) (node (lf 14430134467) (lf 8412724223781565628506) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 7969876249829001691198) (lf 3260681) (lf 3260681))) (node (node (lf 7674638256168252833928) (lf 13690830920) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104465886920854) (lf 8486457135990288580660) (lf 104465886920854) (lf 104465886920854)) (node (lf 122610245066955) (lf 7674638242969750470664) (lf 122610245066955) (lf 122610245066955)) (lf 3473729)) (node (node (lf 6375858207) (lf 139654083887216) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 8265096210403906191418) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 7674737324360576057356) (lf 15772475619) (lf 15772475619)) (lf 3219847)) (node (node (lf 8486285992611741450374) (lf 112155286831132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478226456714) (lf 1053965465221333064) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175161519) (lf 7969786161343779700768) (lf 16175161519) (lf 16175161519)) (lf 1116994971498381370)))) (node (node (node (node (lf 1597573) (lf 1026938371845161046) (lf 1597573) (lf 1597573)) (node (lf 11342766217) (lf 963882476215304220) (lf 11342766217) (lf 11342766217)) (node (lf 6376005711) (lf 8634085144969901506636) (lf 6376005711) (lf 6376005711)) (node (lf 202317723467824) (lf 7231916400593078714404) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 774698310208405636) (lf 119858847760436) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833321) (lf 8412697174696010661928) (lf 132503030833321) (lf 132503030833321)) (node (lf 65427317907527) (lf 9150639028225121796196) (lf 65427317907527) (lf 65427317907527)) (lf 3326231)) (node (node (lf 10182981059645553156100) (lf 139651667968076) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12819325099) (lf 9150422830154240180278) (lf 12819325099) (lf 12819325099)) (node (lf 69825498701915) (lf 6124985642184786214924) (lf 69825498701915) (lf 69825498701915)) (lf 3359063)) (node (node (lf 15235080355) (lf 837764092583575580) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839556) (lf 981901273039798336) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1612353544697692230) (lf 7969714097152671875092) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 1105992))) (node (node (node (lf 2483134469) (lf 589852) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 1144030862041055260) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 9150566961834990714964) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 7969849215037097885734) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 125356540198966) (lf 1433745) (lf 1433745)) (node (lf 12550856883) (lf 1008900880973955116) (lf 12550856883) (lf 12550856883)) (node (lf 999917878962176150) (lf 7305586267904576503816) (lf 999917878962176150) (lf 999917878962176150)) (lf 3260711)) (node (node (lf 117657878806662) (lf 136353804124246) (lf 117657878806662) (lf 117657878806662)) (node (lf 96114251527134608856891438) (lf 8265096208204882935862) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1144037465621479630) (lf 7305604284502109274124) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3539301)) (node (node (lf 125906229436579) (lf 981883680853491740) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 1053965465221333056) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999717) (lf 7231979443291280621590) (lf 16711999717) (lf 16711999717)) (lf 16107233392))) (node (node (node (lf 581639) (lf 11274813480) (lf 581639) (lf 581639)) (node (lf 11611185293) (lf 1117015860944044060) (lf 11611185293) (lf 11611185293)) (node (lf 1080978823360118928) (lf 8855419057754612645974) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114587327) (lf 8191327239711350259754) (lf 17114587327) (lf 17114587327))) (node (node (lf 5436088337) (lf 589888) (lf 5436088337) (lf 5436088337)) (node (lf 4228309031) (lf 8264961099116549947444) (lf 4228309031) (lf 4228309031)) (node (lf 136903762043093) (lf 6494001586253917896712) (lf 136903762043093) (lf 136903762043093)) (lf 3178809)) (node (node (lf 18143888187405) (lf 128658162139236) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 9371954895824997842998) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 7305676342096147333132) (lf 123709957996704) (lf 123709957996704)) (lf 3391859)) (node (node (lf 88859811084653856798556166) (lf 1053942375476805660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 1053958868151468104) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 6493992588950267789338) (lf 58830516477995) (lf 58830516477995)) (lf 1026913083346157608))) (node (node (node (lf 92368641532038) (lf 11543314476) (lf 92368641532038) (lf 92368641532038)) (node (lf 12819226791) (lf 981877083783888936) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 9371954915616207143002) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244301) (lf 8191291221909447508030) (lf 3244301) (lf 3244301))) (node (node (lf 1812127763) (lf 15033172040) (lf 1812127763) (lf 1812127763)) (node (lf 8120623157) (lf 8043744285419708792884) (lf 8120623157) (lf 8120623157)) (node (lf 122060489244874) (lf 7674701293364533772296) (lf 122060489244874) (lf 122060489244874)) (lf 3227975)) (node (node (lf 10625756950164884652048) (lf 819747494782369820) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734412161093) (lf 9150566947541339553850) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 6051225691885624573972) (lf 15772442787) (lf 15772442787)) (lf 3408255)) (node (node (lf 1384489) (lf 123151745286172) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 1117021358502264904) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114685671) (lf 7674701306558673305632) (lf 17114685671) (lf 17114685671)) (lf 128651921014848))))))
set_option maxRecDepth 524288 in
private def p30294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2341204239811a08e211dc08d047508f6046823c9d630234758423f811a08fa1dbc067076d050e031814280ff018403f40a18112028204fc089013d028e04480a28283018c0a0413f80c604fa753c08b1d4d054e045815282a3022c0a843b980ce0ee21ddc06707750ed603383b49dbb0dc476e4fd781de3b1a7eac0491da13a7e0328e9e9fa70a0c7bb46c58d8a08ba0bec17d00d53cee0318f3a9fa315f40184fcf81ca060a7e6c0e50112097c04f413d80c604f236ac26901ba0d5c14846c78daa1b1a7e5c0471da13f262aa8184877b019c1de4fc184123f027e3cf530dd53f1629f85411f8711d428246ef8e5a1bba7e0c0d90d813efe17186c08e231bc43884fbd805a0e727ddc08b13990c3e07d830e9e7f064c0e84eb39e7e08c2343c08d1d6502e634380b89f6f03d421480cc939b03d434cc42b01991a164e6833913cd01ee112807a80f3033400c80788d03016405c80590d021a143ba87690ce21a640358fb702613ee62aa84c09f6f07fc16d81f49f6b02147b44fb38df619c237ec6a10df93bae02c8eea9f0b01947c24f879f0e060278fcf1f01713c9e1358f269f6303d47d7470d8eee1c327d7c08d04e203321fbc08f07ed3d4605c8f5102651bfe05c86810d0a1dd43b486710dfe01b400383a69f5b13741cb43fb811e0fea7d5c06504e603327d2c16f01063e927d4c54508953e9e17386c09f4b03fc1738f689dd7082414b8eeb1e4d3e8620d805906c63e827d1c0591f430f1c1d44f9f9f3e02e2797cf2f01713e7e342867500dd1a2e34580b89f3b01640994f9b8d0202e2794cf2903bd1d7e3bc875f0c613e6602c8205007201aa7cbc6750dad3c8679080729f2b035c10482670d813ce62a6844a8d8301647ac872d0d82077400780051e713d6602c86790d3a3d6278fcf1f03c51bb63a886ec9f2718a41534f3d81723cf40c04f919ea61a8a365c72d0d953e3e06584609f1b018c258813e8e0b1bc43824f6b8c4a0aaa341c683017105f67b5817c845b0c5c1164ee980ca3ba27c5c27506993e26042822c8dcb1de43724f879ea61aba7c2c5b307753c6e13981f49dd309cc78d476f8ee21dba344c68901711c6e3bc871a8d8b1b1477482909f0707b41784f8183e20bc27bfc6450a42196a7bec04301c63b3a7bdc2b506760c6a7bcc0e50dbd1dee3be877b1e0d3dde21680cc9eeb10e429f4f73808a01f235cc0e30d713cfe05c8f3f0d8d3dc63ba86c49ddf011c7774f6f8aa613027b6c0b91e3e3c9a35ec7690d793dae35786758ed219d27b4c05b01723d4409c46e38efa1b8a33ec7770cf93c8e79182949ecf3aa439a4f318c623cc439a4f5f810a01740c88f5f045e1aec7a7c7770d8d3c7e7a786bc935f01747af46b98112010c04f466b935e27140d88a628ccb1ae436086650cd619c43818f1e9ecb1a1405c4f1f9e3e01ba7b1c7690dfd3d8621885429ebf06440ef4f5d86c612841d64f5b808a3b42334c05b01b2084c05c86810d0a199433486710d323d66035800302613b1e0238ec68dab1ddc36a4f57811e109c0664f559ea202e27a6cf4d01713d4e3b486989ea31a647a7c7690d093d363438ee502611b6e33586da9e3f001c1d446df81123c7a187c05b059e0c3c09886df0d2b1dd434a4f4b80b600e406b8f4980d63c8605c8f210ce11a963a886a49e6b3cd435c4f4782da04c27a2c35905213d0e3ba86b880ef018403b46a18eee1a8237dc7750df53d0605c86a11e7f1ddc3414f2f9e5e1a2279ecf210d55055604581549e77040c09e469b8d361d4435f4f39826201ac79bc6951e6b1dd43384f3382fa046c35686918eee1a42798c77d0eb9075e04681d69db7023c76d4f2f83ba3cb633586c09e571dfc3a5c7790e953ca636080b90cd61a220ebc27b0479073e0e7801d03ad3c9e0c881dc9e4b0a44791c0b90da63c863ba86809e3f012c04f4f1d80ca09fc78dc19303e901f6030807c9e33019413f819303ed3c5e3c187598c3a19be33787589e2b18ec32c8eab9d56194275ec0491d793c4e21d840e82af022c0ab4f11886a150a787c4350ab53c3626f86529e1706740cf86389e1318f43284f078c76196a36ec7790db9128e32483a309453c161a680cb0a813c0e0cb80309e0301340e847618ec218c238fc77d0e3d3bfe31c8efd805600b42c04efb834609f411d4ef984f608e277bc27904753bd61c6840e9de70fb420744638cae186c3bd877d0ea5116e22d80c108c53bc600d802d072d09660ca825904713bbe030822300f93b0e1b88ec29ddb023c217837107f53bae35c8ee98eea1b4a374c7750dd13b9e3808ee58ea21a6a771c3b71dc316ac31c4edf818a03240184197832e066431c4edd80ce10bc1da4edb88620fea76cc0eb03053b5e21c80cc9dab042423f4ed38c6612fa768c0eb1d9f018403c47258eea1c92766c103024d3b2e2ab8ec988561182763c061044601ea762c0f105513b0e047842f07e53ae6047836b1d713b062148ebf80ce0da41db4ebd80c203bc03d4ebb80c203bc03c4eb98812109c1f94eb788520ed275ac1cb037e00c2759c27d04793ac60cd82389d5f1db439bc7790e6d3ab62dd8e9e9d571dac754c77d0ef53a9e08981529d4b11c423980309d470a2c3104ea1856a0cd418c4e9f833609e40fe4e99899e10fc74c4e9d8516093274dc441088a308274cc3a307a5) (ReplayFast.packedGroup 6 0x224046808b1a72373c0af8d829a9b02240458d3b9a7642ac6cb815d1a9934ee69d8dd2a15f118420950ad9bd238040ad8d749b0b023c0458fc29a83057c0ac8d409a7736140af8d3aa15705640ad8d249aab05746aa50a984f2066c0fb50a79e6e04c2852c273032608540fb41a38342068c31c50a3810a099434450a1832608640fb509f8aaa1502331c05d031a198a84ec12d07f5426e04384230e15426613781771ec906d6102818d0369425e1938150a12b190c32c509381e20332848c4370775423e314842908bd423613882552117065411c5089805a41e475281268ef71dec3b544c380c6130a843c5690b15421602a8fe4a10710041ff8d26a10318743378772a03f407c1d340158e220052261c067098541fe07980e51a593ece20e83c71f660eaa2dac3750b6a0eda83ec5bb03f909ee046827b019903ee07d80ff1a313d4602d8f50a0f7015401850798af218e283bc0c1017e197c30946c784ca0a443638f88845f09940c78245045d41d60fb801d00ed41ce0858140a0e312bc21a83baa0cb10bc8324f5582ce3d5409b42ad864e09ec1a442a5855a02fc1524dbb85c236ea837c5670b0d41b62d0906b8e5a1cd2096c4750a0104a6096801b025141a62378490a0cf138c82f506586e20eda1cfc5850e661d321cac395003e0e7a831c04f081a0dac1cb50618706161282fc46f0925417631d8650a0b70fb480850598c9e174282bc46f09294156237838d0929414e2368492a0a30adc16c504f87da1412826c38d0b2d412e2298562a0930fb427f504784f60d32822c5750ae600c2821c46f09fd41062fe80cca07f0a0c308503d86f6103a81dc76f0e9940e62158459019940de2b485e4a06b10cc308503380ba1c0c7b18f2d1eca002c0ef503181120394066502f8b4240b63a0868c9ad70fdc1fd836b082d034606d80d101b235aa815c3a91f673ecc037502981e61a62813c05b09421d8c7738138a04b09a41ab833ca04709a41ab86890dde0cf2810c03b07860ea480fcfb300d9189e13b8627085a184280ec10b027914de29b901b88ea13fa753c10b02a113e627c8ea69f2708847c9501985c204c280bc6250551405608882b902a13ff607680491ff9404e2ca8398a02311d429684fea01f04140a84fd182a2055408984fe9e5f19c40374e9781060174137816f1e5d3a3e2bf8fd09d1b3a3c20f84251d193a3e74b841d1d1d40362c08638a01709d4154500986ea0dcc31c50078e0a0e9a759c08504da0c5c75950059e9e08c2801c20b1e4d400621483b69fff11b42484ffd844a01da7fdc18d1f323cd40ee4ff9886e0eda7afc26b1ebd3fde13a83489feb14cc3304ff3803201da7f8c27701993fbe16f8f269fdb018c0664feb81e2060a7f4c5770bdd3f9e1af83a68d6b00f435a46ad8bea033233ec499027d05fe0818140808f011c03e409782fe025c33e86ac8d6b092435a4fe59e520e6a7f1c4391fc53b5e1b483b48d270a0c76b467f886a3f9208dc5710bdd025604a811b0d2619fa7f2c4bb07751b8637086be9fc7197c7db4fe186d212bc1da4fdf805e0e627ecc70b0d1619c43828fd89fbb0f440394fdb832e07427ecc06f000e0e9a7e6c4a102713ede14186149f4b126429d4fa385b60d227afc1911e863dc40ee8f5f04613e7632f854283ab065c0ea4f9b8cea01ba7cac28306911d7632f8283069d1c8e391875c9ebf0b6c7aec31306913d2e33a80728d8b0214122818f0d893ce602380769e530dbc1b686389e3f01ac79b80e28d6b063c167822f036a1ad43644eeb8d7a3c9a771c04d1f991a0603286808d8b0994362477d80ba3ca23bcc05d1e3d1dde0338ee28eeb0114767477184ce3baa332c05f0cc91da60b38f4a845b02141164767883e3ce23b2c26f1f491d8e2118f5c80f7019c03d476180ce3eda3adc1671f391d460b38f948e9f10747d1474984d63d7a037c05900dd01ae02c806a80e30164038406d80b201b2039c05900e5077602e81dc845f0214117414b8106052a0a6c08302990ea602f83a8812b020404a43dd810e0f721d3c05f074d0eb602f83ac8757017c1d541e180ba07820f2c05d03c9077e02e81de83c701740f1413980b604e2099c05b026504d602d8134826f016c09b413180b604c21edc08707b50f7e04383de812f020404b4231810a08c21f0c08707c11d163b887608e731dc43a247218ee21c82383c7710e0d1cce3b887388d9f1de436746678ed2199a35ac7690d691a4e3b486928e171dd47cd46638eea198a37cc7750e15040637c81008da31be436847318e661cc2391c7330e451c76399871c8e131ccc38447478eb61d3a3a0c75b0e8d1cee3ad873a8cdb1df4336472f8efa1d22396c77d0e811bc6378872e8e331bc438c46b78e5a1ada395c7510e551b863a886e08d631d4435846b38eee1aca318c7670c611d763b286308d1b1d8c318466d8eba18c2080c68d0201005633680148ccf199c00a46638cc600520bec0d700b205f27a3c31702de09b419e4f2780ba3c9a071c0ff00b63d1a021c0e3008601da7c2c4291f093c6e0328f1a9df7023477d4ef7811a3bda77cc08d1df1096604682589d6f019c75b4ecb81e63b2a1f9c08f07e5029604480a49d5b019475641f580ca07d21fac08f07e90fe604783f883fb01940fe41f980ca07e20fbc06503ed07ee03281fa8483)) (q (ReplayFast.packedGroup 6 0x1dc2874c17121d106d601c81b4a11f03d4847514184ea424a7c9c0f51f2540660b99018845b09b4116476781be1d9a3b1c05f0ec544e602a914aa267106c8a0507d84e644e277dc28120f901ee076807a9d6316b489947dd89be1f7272ec5e91df5396613c8eb099e3397472c83c319e146062e283b6a2ff0fdc1fa846f22fb0dac24a517b887245e613e80cc9fc310d47f05177857e0bc28bac4e30ca545ce0d6906ea2e309cc0fd46ff8dfe0004006901ea2df064c0fc478984161e228b6c79b06121e42810d02103c145ae06c8664a2d30d7c01d820b05c601c433886fb1e860ea405b81e2a2cf18dc17a4ee9842a3ba28b2c0e90145458e12286d4a2c310cc13e85eb0c2119968108664a2bf063410181dca2bb10e432f853ea16706448594ddb8a7204b26aac3091125350e6a18d551bb53286324863f0c8a32828add1590a121454488515992461434421515791be0c2444b4f11896a3c428aac58d22a7430430e5151816e02d40ee914f8d3604da8a6c18d04de0772766c0451d9926b64d289ad070a269a8a5c22104aa16540ca81d0a29311bc28051478c723ca48a2c57b00613aae31d8eab0cad450e1b48eb6a2830d841ff83daa27f16bc7fc4ef783363bda89ec0eb00fd44ee06b806aa27308742d881faa26f10c427d853ea26b44d489b899b035e26b289bc1ab035a270a89ac97b131e06c44be460f832607f2306c60d0196183a836c56720da41ba899c633043a3c2c13981f69f233e440a65131809e027a897c0491d9d44b60769102a2570efc6894097807a025a707c18d1c1d44a6277853aa24f13ec0a9512582ce03747a850a39f121b2c851512385b60ab26a1c15f02b2350a890c0210642054204bc15f012d333e3198494999b11b424a4ccb9996333c1df8ccca23f031c05e8257055133061df8cc0a23b0b9c3a8511b8672425288cc0d90412099c3858f510ce2000c035511783221df24d7c26b135d3fee1028ffa9c1f080487f4e059c0a0f1c7034e0b9c1e0f1c70541338e023d8c7728f65001204ca889c633098144462ed85d91aa315bc2cb4d3f8ace1612661c26f1f4d32d665a8dd702ba354265ac15f02b234fa659c695026132a619b8f06994f329c65a8ca502b632ca653cca7195205746614ca782be0564653510983621632724cdc505c63902391c7231c924442251c4670ace128a815c3010f1140860098005205539262e78e470f3d36b61e383cd1b59391e3d884450f7d38e61af902099d30ccc17c47dd80ce018c23684c08e471c8c329413983ca1a6c09c47238e46137c8844723a232445c064806700ca01842a0911b0b9e1c8c7248ce91c8e18a471c82130fb91c8e88b91190192150488d85cf223a18a488987230f11447603380611a263a4c10587dca237166406480c70c29446688b80c9017a019403087bb0b8e170c3c4846122123c342a08d130416392288bd10922223c3406480bd00ce019403185c70b9e118488a8e931c8a372417187950cbe0bda88ac7bb22271e7c1d187a8a223442c886910f8f121e6c1808794a21b019403182b705e9442e3c88789060e1e6a884c7b10a1e1e923eec7dd07461f6a883c1d3220b0cbc0e8472380ce0184103820b19e9128e32487230945440e112807ea20319dc38083c7074e001c036502582d2409287fc2670ef9199633281dea1fb18cc31b81a4a1f70904196823aa1f30d7c1e083a69f373e6c38b50f7809201f287acedf076d43ce2d990a0a1e3214c41e8309106d43be06080bf0cbe185a876c36b07e543ae07e815d029543a627a814c81ff05b407f8138a1cf039404f50e588ee438e1bc8638a1c302f405d836b00a600c286fc4fb1d8542ce13581e498df014c1cc4c3582e604e229bc3e50a6d2dee61a88d916f63fd4320834513c22dec3208ff518be0d1461ec517168d30d65bd8ff5066614cc31e8c5f187a30d44b485ff12dd31ae21985e706f20fd262fc5331fea13746b390b30ab63cec175846d097a12447708ec0987b30f4284850d147530f661e851714a130d623a90e096f718f431f864116a631ac86f8c5f0a62198419983450bfe2dec63790e108de30d428b8a46a1c318b4315850109fe05141eb831b0dce178286fc63f0a1a291a86ec13f05f1436e031813f004a033286cc06503ee009c066487b90f6024c41c50d788da18e286ac38321a715a42c250d188ea13fc83284c4a19f0e042c250cd87da1052865c56921930e7c2f050c78e6a1cbc2f050c58ada17827dec01b1f79430e02780a49fd3023c0468fe8a1831ccc3ab50bf9c860b8c6e350bd835a163285dc4410c3542e6047808b0a0542de2738652a16b138432950b388da14cc25f50ab9d52196272ac08f011a046c044802900320e6c20a4e1d8a32143440a4d339a92353418b8d329acf13748294d579b1e056c68e4d338112022c6998d4c8fd709241228d668fbf355c1238e1c8faf1f5c0d581b10fbd1f5e3eb81ad0fd538c6047808908a6104a6efc5690b0d364e1158d489b07023c04585310a0535260468d831a92056c0ae8d929a93360c044808d1a4205646a44d7d811e022c6be4dbd84560f6472a8dbd05ce38c26eec089011a022c69a8ddd048e377a6bec46f0a0934ce85582e71afa36d40af8d32a16316a431c50ab8112022c6e68d8102be34da6e7c02502791b9e3a386e69b07) (ReplayFast.packedGroup 6 0x3082574cae90a22144c5114aef95da2e5428c89fe95db144428989f695d3307428c8a5695cb2b94611851914c12b962888513145926e64dc8aef0a3227024dcc5110a2626e24f1c46f12fb0154028849485cb0cb44f182e512fa28ca571d0c51e564252570c2bf0c7128ce57085070a1a28ca570cc370a2628c256ec32d18092aa62858c0e94eb0afc1944a4fa18a3cac8d34a49865a478a4efc51713bd280e2838a4e93c7145c172832d12fa277e284850f14911d164d9832d0e8926ce21389b28e8b157c21987449393142444f474587f61d146b549bd86122e524ddc1f122ed26de1848bb492fb10cc4be89b388a60fda4bec43307ee157c21983fb232e1d1600f90e68907383c68f42e59376474c172848312fa2d148e985f907ae1d144d98ba5170e2e742b6864b0e4126ce2fc91d305f61d161eb8b4316762cc42b686490e430e8c2f0874d0e72167a241c2e51376474c2fc83d715f22bdc56e856d0c9617843a6873915da25f48ca8af085cb26ec24182e50e42474c2e48b2a8e43474c57185c915510b964be91d30bf20f5c17287210a2e27ec50189cf08ce19342b68ae08e43474c28b85c913c5169e28789d8894f1cb43b542e592fa474c2fc83d70a2e27144d989b7137a15b432584670746132c2f0874d0e421ce43a284a705ca169a4cdc7730e82167a4becddb0e670c843304483a3ce26ec8e9832d0a2e120c4ef89c68907474c1eb897d0bf2266c2b485e10e9a1ccc4e489a11406273c0d8864b0562421c2418744939315a42f0874d0e66272417d899c939306c46ef499b93b60bec500497d8bf20f5c4e1899b138a26d42b485e10e9a1dbc399917312fa17e428789c108a6156c2638a750b9e2722570c2b123261782554cae906062c5a53ac30315c126ee8f98a75155226ec4fc85c923b92aa653a91f3065a0f5c4dd8aa9134e28e451a81b10ad2170c2c391f7146d2aa68f98a7513f247cc53a91dd137529d68f383e514ea46245544acf8ada4652554ca750b924672549c513189129d68f991e7065a0f5c5678a9314ea220c493892b0362377c39a85c30e5e43144944a7595522be457a8ae5035a173c53a4ae59bbe1cd42e1872f218a2bda549c4530ab6131c1eb8a9317562b9455e8ba303622e9c6ef873b0ee641745d44ad1836215a48634a9395e631545688309189a06c46ef87350e5e431462885c5060e2a4a579caf315522be457a8afb20ba1db439b874b1bbe43140d68af70b8a29d2579cafd06123162567d1f3065a0f5c8ce8af30a26311c6218acf036215a42e1858723ee31128ced1f3233a144c5d0519d95e6144c8ce4ad186122b42579c51315e547ce8f391f507ca462428b91f923ea17248f985170a1e0c2452f51f3a3ce47d428b83e523e64626229855f030602fc8c451ff857e0bd28fec475097947d628b832d23ea0f5c425884f0ad247f441a81b1218f431c6ef51fd939226dc8fe874d0e6643528fed0c50b8627128fbc7350e5e43128fac51723ea47dc1848a04a3ef47d428b91e7065a47dc8fe84530ab6131c50089a10362377c39d877320ba28228fed1f723f7145c8fcc50f13fd47de18491f58a2e271c28b91e7138647cc229855b098e47d486a89b6a3eb1cec3b9905d139547ce28789c0a3e3114c2af51ef88a6156a14dc2a1053603328f6c17b11412d165a282fb174d301e28c8c0693bf277c17d8a04a3d7145451151e98a2a27da8f3c43307ea0ddc1bc8501064618e28f2c04d0149438e1bb90e2a3c74764602c02f003e30128f0cf2b0bc130161bc836b0b2e172c0e64a21872e165a50eca21180a28742888a32980b144c28c8c049443145428785171441477e51e8519181d2e3e5c7851913f147761848a3c93c70c244f14ae19e122b8264bcc97177e0c245874bb38c7e2eca8edc3790b01476621983f4a3af11f40a78500a3ab109c1fa51d3868a19825f3c4cd09b22f9a8e8c2bf20f1473e1b8842f07e9473673e8e7b077e39da8e5c38313e9278e17d89e2a3931024213849108e211bc1fd51c7884e11828e2c17b12a140ee81d90c4a3870fec2138416a2fb023c018812522f9316e2908c5aa383007c1b587fea37f1d3439990d28fff125408281248fdb1ffc3f651bd8612238a8dac023236946ee23b8030a373165c0e185d8a36f191c19c8658a36b03241fd51b386f20fea8d8c43304fa090401783fa82a7042c0a951af81e611828c1d183140946b687283faa3571d2c8d4c7550c35469e3218656a34b41bc30e82010b41468e08c8854a3433b5431c519f88f218e28cec3091891382e2918c6499a3382c668519b88f204ec262519980aa0e6a8cbc4531ad546561d1859e96cb4174328863f160d2cae5b2830916552d965e482fb16c920b63a387830cb11ffe3ff83091059464e3a2874c954b0c1c5524f5580b63d5262ac30918a940ee81d8f08a3230c0c4d9518f833609e41204d979b2a0d4c6cb4be9823205ec6cf44c989aa135c2648be8a31b135426488faa3172ba458b830315c546262de8616a30f13444905185915622541818890a3070c245354b2b85fe2caa8b4c27d0c25404e02a90129d6705bc75940d3878645a204bc0d3012d4406321859e9f7f036c88047eb84163efa3efc7eb0fbd426602e90989f67036c7d94f4581ba3d12813c175204d3f061338fc0a29703bc3ba477181b2))) (q (q (ReplayFast.packedGroup 6 0x2b3626c8920958b2cec5784ac3958613642668ac495872b342698ac2973b2f9c5ef84d318652e1e5c384d317392f6e5ed84d9099a2f8a5edcc2d09a62f6a232c4650ebd132e48484cb127d32f66e38cbd078e37128c9c13d0981464682e865106122eca639c63b0c7e31ca8c5c64f139546264a6850b1239461605f834ea3070da41dc517d8ad21782097c645025d45161818bb8a103420482e4afd97562bf417d8b48a1931cdc8d44f01870645525aac6450c8e2d5260cc0c10a852aa660c85091551306661f85151831113622a844d019933a60ca8f008cb718e4252c579228904be38f8ea908d2148c252865b025e33a2863c387092942be236849500aa0e64855c02f03a1428e0d68e8aa10f04bc17b503d837207140184f2b88ee41e2631cc631d393c4e1818ba69d5f46fc6334e9384ca428a745c6511d5e377a5ebc38507062f5a3a9d0ab0ea538b605c872b0a49344e3308c290a751c26384873c992f319c795865c98df147c2908932905b20b463349d593aa0bec183885a98cf15a42f14c639bbe316e368873e98ab06b442c4c51a1821882624c2fb117130de17d88ba985310e43304c238e7a1c241ea4b3b85f62cea610d00907792d365a688f896bb2d7447f4c1f8182150237bc66f0ded30761eb90c4978711dc75a4bbf860a22c25d4c3d71e252d8e23b863887ef109c1fb4b5f87ae40f25aec4cb12692d3626789209667146c2624b3185161872595c72d0ea52c5e3238656962b10c41fa4b13803a00bc1cb4b118ade18e2587c4d709b223fa586c5750376165a57dcf3b097d2b9e8ab890886170c24185885e95bf256448484d5125d2b7618388749397272c8c24ad18862150255fc089011e02ec06290ae94e3111444b44c994e21324268892e94e32afc5528a70957f30bc62484d317b92a9626684d917c929c65fd84cb18cd299e31d86410c7a2d8a531c13f05ed29162b685e2948713ac24844d189a2136c47d4a0391fe134c49a49dd93ba39fc2a78e0293bb152c2a48dfe858f380473e854d1d010b1616282c70061275645882fd10bd272e4e58ba905f6231a4e5cba911e5271e2228ea29373470c20a49b7882a03a423049b5917a0bec47449b386d60fd2413c5750ade43d240fc46d09be12423ffc43707691fb601882c5228d1d161d191008e67144c2888a268cd70dac1fc462f88da207a172c2e50cd50c8e7458e930786344a17cc51314050b96172846f0c5e0be427190670ab612448e4874516610be6172862f08de14048eb82f9011e2bec58b84530abe1fb41918183017e039420b838f228e1ccc30b462f85f218bc4e38513161d18be31782f9109e144c5df85cf15491f7660f851914b51d162138add07e91cce8e98b2b231518be17c8c970c5e144c8c1462f8a26271a17cc2e50c5e0be4271855b084e47244d983f508de0dac24842f985f219ae33582e48e43147c62d466ba36a10cc1fd802f005a007c1bb917c85f30b9423785010e660b9423785012382476431785c305ca0be4317846f0b920f5c832881f0cd60dec8658b1516162c4c3a28b008cd70b94317846f20ca207c17c85010b920c8419683d70ffe00744f191db15c21c843ee8513136a19ac19c89b88fbb144c4e5472196222b9c56f882716190be631785c305ca18bc2379065103e475c28083230b9227541c787dd06420cb41eb863923b606640cf87210a2604fc17c8855137219ac19c8ad1134119ae5718a450cd61484716482b836206bc5384721827e0be4415872105f62b4455f482b96be0bec5e147dd88de023c3ee914708de0f5c832881f136e2542413c33915c5207e26f84bc8fbb1f74391882b104e148440f49d58b920c8c23787ff003a170c8ed8638937327743a289d48e432d745a68721166526de2898a631486299c3a2c521149d18be4dc8745136d0b4631782d0983715ec31c49b7936e26e44e04b098096039c04f4a538a46147c63349c1938231f42868a5e9383141c2898a52873f15a41cf90c4936f26dc4dc8745137f26fc4e0850d161126fe2838513137d2bce57985070a22306a5d4c30905fe22c2579cc230a1631fa4dbc9b9136e2bca5d1c587168b3abc3284af38e8a0c244ffc9fd0a0e27fa4dbc9b90e8a26e44db4a498a46318a4dbc50d0a2626da4e1c37b09291c8632285690e4126f62378b449373270c52482e51372270c19689c5071a11bc24a8af312b126e64e182e508de26e41c68495137a0cb4579830911d2271628990f0937b11bc1c68491098e16f424a83d7065a2bcc4de8513207627124decb0d174615b43b6874b0bc126e6172846f23ae2c5c4de89b897473c245864af388a6157c7bc841695db18ec31e8c28938743c417289c308de475c4b183d715da2bcc289895895e715a45d14aed962e2bca4e1c32d13860f5c57688eb15a221f2576c32d0612270a4dec9bd06122bb44ff49bd8a32144c4de49c39752270c4da8c1d186e272c2638c20986f474c8c84c21938615a41eb905d20761db44e287370b0e171489a4ba985ca11bc8eb89b90a262ea44514c1d85ca11bc2488c0586f615a41eb90c8975315a41eb88a11747114c2af818301ca105c1bd90c893732c5c4dc4b458922417c598c36b18dd2c5e57d83f5005e008c00f917c95f7030421381830abd045e1bd811709292be65798a2b0a22297a579c5190a26) (ReplayFast.packedGroup 6 0x11bc24992d3a01e14123d8c7b50f62212428c850d0a2e244c4a1892508de41a42498387071e0b148a38121259b4b3445052c7860223a2961d2c309b24b1a7efc01d1fbd4b4602580a4a59f4b3c2e18958a59f1714962886aa59b0c2447452cb8b8216fc43592c512b14b261c68490a58f12444924e719ce200c2962c30d11d148ae21c922aa5871364268846d12493146628858ca583016402d805f197d3e5e94a820f1f2d4afe6b384dd257b014c24852bb86760ad418c52b9854217c40fb52b78c4a458295ac10502121402959c64308c54ac6229840ea55f023413e922ea55b20f44298303107134de0af81591a6d30a63068c290c214aae13e82409bab10a41dd4d4f8ab603cc2ae4d3d9a7a05740ac8d4e9a7b34f40af8dd49b1336246944d819b02347a6c6cd2f1b1a056c6cf4d919b0e056c6cc4d899b36056c6c44d819b02056c6c8529580724a52954c03900d94a9e104901ea54b00ac09252a380520e62950c1a304714a7e1938fd0a53b10c4876529b9ace154c2498473027d4a662d881f6a52f068c77c4f979f2e0a426dbc1691b6d4a56107806a9367109c4d9529387ae13fa948c151251b006c946431b856a0c6a947c085010634e2363c18f048a1b1a362cd231a3a1b14690528d805a0e62945c9d70a1627427c3c1671f0e04c2944c08504ca0914792528784ca0a5a71ec2e31c794a16077807e93bb228444e852111590b1e4ee82c6a507066c13c81f4a503042c09f527f885e0dc41de5033a0660ea400680130ef949f6472817b108949ee47a895b02f6215293cceb1214a165a93bc36b162949d630d913322f949ce2988500a4e30a040fd526f8502183a936c41b089149ae31e865686f318cc280850506f22c52934c43107e52b0e561888ea4cf43246ef50c188820e04370c61b21821612188c2df24761b841884fc19f820b7c930502da05a167a932c41708c20f9c20a52638e821e0a5d4cba92075498684a8f6720dd497e0ff925d8c9e17628d5d1ab0bc1496e02a8d64a03714e480d516b84ce45aa92cc151004240c27cfc0591f3d495e2d98ebe839b07341958ef8a0070b8c8015255883a126c87c469981de018434c525381d6158a928c08d04f20332927c42106c60e9a8b4c10b224d3f360ba8fcc9c8f17ac8b440a181d2109c20580a1003e0fca3dfd10b0f521e443cd83090f86173c2e385cd0f7e44543dd87b70f3e19242b38e470c362cac2cf524d81b201ba925c3030f2949262ee86109c7b0b8471e52478c6a0bd2797d06b0b45198e01c86631e5d49162508fbea34b159c3bf87810f061cdc39c866f2349490e6678596a48309f491fc1a321f541b62dd91f89f83190c8364e8d85c63f02519c51b1d19277e4ef8a32a36317ac8d8523d820604fa844c02f21113d3602d8f4ca04705a4811501784ee405a099c05b026548ee16f914ca4730f3401d806ca03f1afc33b806b000a077a7dfcfbf078e3b943ad80110006407a91bc5330abd48d60298ef1024d48ce1418660a463014c1cb522f81e63dda916c28b06b541062fd9040a45709dc84952298a62157a3bdc77b20b9489e05f80c10c25486e044808f08294866045808f0a0947268329001081d463609d84c11c9612fa85cc1f11f8b04ec17a4e71a402467a732c08b011e3f1485c4e5186121e4a713d18d1cca0d6470049c99c460c244e4889a9c47238c28488e69c371ed426d87a098fb18d41794c6183da0d32457c337115d2f361a682f294a7294c6308c7c970b2e145e64c33994230ca56ecadd061739c418591c89c332efc42f424d8456093270bc52d025935b61c58471092935666ac8e23048e3862510c59700a628826aec7df1c9a35741258e169acb023c90d4a21a43228826adcd5b1ca235b41248e269ab7356c122824b1ac9356e6ad82471c352ab619c8337155948969009220a44710ac2a042a38176030c151522188ea18e290fc2710471487690582750545486e1b58030a4330dac2cb4e8d88463a3290bc13f05e92f0e68a919f1785485613f81f69ce30c2c44a4ad195a2141272fc2830c2d392e21a83b6970b2e1419a8b669a2b0adc31c4251845609423b8cd151cbe39c43b88e4aa4270c3443b4e6d99ee39ac1e18e6ca4232c542824b2da40218e258fcb1f1659280e1b4920689a31344501520f85ea48360878638a41702fc1a652098bde17dc11c520785760af40185201858248026e2c065018e3712902c4ad0c71480e05f80c10c2d48061618030997333d42508cb8a3f30a040fb51f791f2135c47f511980ba4462596cb7106762cb2630c52118c12e1e5c388f2992711e41618638990f197484a8c870a3e324a8fac8b309a622e28f9c4bd23cf18dc17851e391ea25e418488aca31b0d4c1aa8df691bb0cd446e4c6f98de250c2918934969b46345a651dd929e399e28e89409c07399c1a983591c05399e73383551bf11bfe02f86fe95bb22ac56e88f2a3930c3442c51c391e64706463830110e946fe181830d10b546d65b5833b16452c7e19c8337163d46a64ea8858820f041c084863896ab18ec5aa519d85860bc28cbc1911d65465619b909489ab10fc26a4dc580c60d3417b4c338c7a31b226ac37f09aa3a225c3cb87099a23925f3c47b07e9132e265892e87c7104c6b583e31db52f7e45b82fb11352cee44184d910fd2bc649584d91209)) (q (ReplayFast.packedGroup 6 0xe403786710df63d0c3d88d1f04ce06340ee82db087210cc6988d2b2136493c0ba81710932345c8398d188f633e9c69180e1041e00e403786710df610646e88599087210cc6988d2b010e493c24c84a11a2e1ec494082ef1a3234940b78d7e9d7b09146904dd19f4210cc6954d398282345a34cc20d0d311c062128dd11a611a6634c8d1f0e02445c13180a9016602dc1328269026e34846928ee5033619dc94a8ca51d7a34b41e2924f075634ac2cc85eb086607f472f8345231d1c0638087051dca19ec69c8135026e346c00180a700d641d465251178d32347c88b8ca501b20f2494a86710d2a04d409b8011016a0e9a88bd117083a0f1407083a7001a3d5483a8d1aa22f34b475e84251a620a046e84ebda1f2349c10f8ebc8d33099c171818d22be454435f86c31e863b94382867101fe34e409a81371a32346c0088003014e05cc0ba808b074e01ac6928d311f4e329414186991a5941d607582810b62087c83a51078bba08bc69050dba25a348a7eac421249e3b4624c8ed11faa436c68b4fd58932126c2508d2f1a623f542aa853b20ae139a86dc0eb027e4a040a190db0036346416d8277050609f41408ebb00ee348c6928d211a3e34b40ff80e103223a5a768c499087234c42508d17027e006c768506d81b601ba802c2691a493ee60c991069f4f0f1c1df8ca51faa349a746c5eb1d193e6e21883769d1b3bdc196918e9ccb021488b4e518fd6345c0f182df1a4a31bc04280831a423464085909698df1c2c3be8671000a44ea0f1c1e30ef23d0c0008c6e936710244d94e1d840209143a44dd1884210746958d2d011e1a626e5c2db069d34467468d169a0f3e9c68b4c8782ce05946434c1587fa3054692816f02e6321e68c91691a2d305621880a70166197c7f18e5f069a18642ee85eb0626112469090050e292e161078d1c9707050c09e84b1003634bc1e283c91a5a2d8675d8ca496533ee42624b0f961e341c1e38e88961f0efc1e18d1095bf2b7c8fb8b0f09b6249258ec4db25852b062868c149577196431d8c86956f2d845e3833517052ad655a8b2906762db255ac339066e2c72557c4ab0c712ab65568aaf156e0cec5604aad955a2ad419a8aba896b12d478548dd9036237447a481b9036232258fcb1f170936ce1818b609b1b159c2d14813902624c2203c883106a046443c4405923a226418488e087ff0ffc6d984051a590ffe20383ff1a5535fe1348f9e96f3036c7cd8b789a8710dc83685bb005e0ef269cc167093604da604c41d0a9e0f142254b7987fe49b25a4c04900ed2c6e1b5839a915f3d440998011074d208645888bd02f620e240dc8af1161204e8d188ac90030cdc19c8b1a8ffb143c28989888ff721ac42f817b10651fd629f8d7f01991fc608881508fcb2d245bc833517551f4e1cd836b08251f4628b851918111f263f287c910021ff43fd87f107b308ac0478089011a022c0498d611a720f640a387f48f9f350c6c647cd8f9e20843e8850b0a0e1f323e7cd7d0f9e145c28c8513102638c440d47cf8f9e145428787cd8f9a38c43e948218a26143470e8e311041205e1c6921a902b372c40b85071029372e28585111041363e728879c9b1304fc1794d7f818a39926a4cd490f0d352e6a5815d1ba1355e6ab8d7e9a8b35146e5815d1b1d351e0628d7d09c6137c29d4ccf82ba351a65accb51b1132ae66792c51956091465752c5848e092466b4d5d811202346ae500181860d22675c0bb1fe53356046808b068a29d23b1c08f011a17ba37ec7630dfa43a2667ccad19aa092c6754b77a0ca400420949ef871a333c82649eb96ee27bc28789ea96ef144c28b8b76a3bb00b423d8ba182a214124fccba10a2627e27c0cb4521a5297e51e850f14bd31fe289850f14692dd65ba850d0a1227aa5bac9ed0a2e2dd25becc7f16fa144c4f64c7f8a1a141c4f74c5b94aa144c63f4bb5882e301420949ff93fe144c2868bb48a5f0f9429784fe96170234047811a837b15d40de904c9557094c62d858a954741bc2d081a703b2089a53bc891116e046441c41e1831a08140f0482b94ee2c2c0d68aaa835720ac56c81ab1545102e20580e9084e117a798cf310b0931be338806a98c707f411347b1827a00ac0fe46cd98de47744ad416382c625642e3886b0d9a1bce450830711d11b360b189590b8e21ac9678957259625442ff895511d20cac19788d5111206b4316c22b18c513de963886a890b06b46ef437786ee13dc1fd416382c617fc4aa4403820e00c218ec2f5241e435c09f4163a59a058c1978888849f0adc7c041638f620dec96589510ad24b3c4ab92c511aa08ac24284030c5a190431f88bd126a0c7439a86cd0de6161c0d681b110d622840f882b705e223a44248333051648b40b1824e863b1b8c397831c890b0dec2638485124a41a496cc9430bcb1434424440386f64b2c4a88569259e255c328876d0ee61d2c33785e507ae100c489840f08763a8c47452c5a5962544424850d0a2e250c4929069098e4b1474581b106562282962c6410c7e22f449a83450a7219823d8d2cb12a215a486987350e761b8c39787730f62131c32892c50c5a190431f886b117a24d418e88d525af0d144dd431d84560c742f2814509e6376c4a147b1a596254486987350e5e15a43d888d5045617941eb88490a1a145c4a1892525ab) (ReplayFast.packedGroup 6 0x107406d805f019a1a4c13e8d251a420d5c94443ff810a0914791437382660e9a03dd2e1003e3aec00f807b1a46468c03c8d1b01ba0dc4695808706d2349c1b9802d1a5a10441ff841b25da34bc2a783cb088e201438a87130e1a1c2c899816702ca13bc68b8d190cfe12ec0a091d102ad4bb62d79070a5d716cc68f52e18b5e392a06fc3550301036e06d80df25c14ba603c8d1aa5cf082c3324fe7877e3f9a972c4251a52108c971cd2b06e244fa7c9c2551f25036606e80d925c3346c03c8ca4a5bf087c6524f4584ca09147a252af9a4e3b0469450ff81b20d4c1348f97067a090c1228d210626396283ac3bb1a5140668798d1c9da300e468e46ed8ce21a5480c42a784aa0a9a34ccd251dd2348c1ab82e11161178676b8d268a4b01dc652433f84ca348c2d88f88829713d4068c14b0a320f6a053c1ff050210ec10f821d043216c46528d2301a2347401c85251a520f1c20e906d0ce219dc33c8f710dd21bec37c86b10db6029c3d884391a3634c40b583590a9a0602053cca501a2348c14086150c2219542ee822f1a423a7c8b082db1a560d8c92783e109de029c68b82ef1a4a0d4c134833f05220c4c1218e58814f12646918065014e12846978d3124a214ec2aa80f68a4b00e42d8843b086e3afc2928d270bba0f3483686711ee21be41178d2122c234ac1ff841b06c20f72292c281086e1842149c2e11a2d029e24d869880f30a4c6948079014e34921b3c2771ed50a4e075913f003e3b3a053d0751a3e029c89e40798526347c89e8223044a34746918079085a3744696429381d60a4c10f80768527087c00e827f253103868328d2a814f03ac7638d1d03fe48ec35e86d70d861c1435f872b0dda1aec7a782251a460d4c16f826f014e348413e808d01d601849578d2d1ba20332053c0eb1d8e3474122822f05260a442ee8619014e02ac07083431da234b432a842d08c23b2c306861b0a8a34c42cc87550a4a0eb43a584f106ce178203cc0eb00c20a0c03c4f39862e053209cc009001604e2707c0850322383c87f8d1d03fe082479c8ca4a29f345c2cc84990322453c1418d24a29f098c0b982e7229e079296ec16702d24b6e68b92b985de3492954c2ef02824836086920c9f53063c135820503bd1ffe07a8d2d0836107420f8d2b1a5234c41b884bb0ffd3cd679a806e9f1303b4652803901e2346c07a8d2d019e02fc0b38f891a3e3ea420d841d233634ac69481f703fa49fc0ff82db093201ac79b81369f53033c0768ca501e2346c7c48d1f02ce00e404280c1017e3ea469492b903ee07f40ff82db00d61da4338826d0d2a349409b82e9093230827d4c0f11a3603b4652816700b203d469680cf01820f1c7df84a125521264698867b0cea1c648398d251fc6197c30c8fa90a814ae601780c1076d466e20d841d083e34ac6948d31096a49fa7c4c16704d61faa7aec265048a3d747c44d398932128469c4d7f82ea05c46bf4483822218e407c802d0056022c24c827f00ca16dc0fb81fd03fe0b6c96d8d21026a1a7434f86db0e0a3fe4694919b0d263f8c87780cf0c324ae42f38d231a56120c9278d1b1f4e41fa96dc2e904fe066c19382410bd248848cf8156a59f1a5496782db05de04dc68b52cf8b623a7a965c4bb1a614b1e32f85eb0a0a150a962c7eb1a3d4b0e2dc8638a50f1774120526d801e077a810c3c7204216643128614a25b018407680cc8683195416d8313068a34941aa8340a22f34641898150a0f717ac87d5073810a09b47b24ffd8bba1b127d8c26704d6348c7d88d209fab10b432f85530a813026794907a8ecf019494a806b1a3a00cc0c9803b00623ca4693448386b24a1a0a9c05f0836021c06f8153077e0f148b48d271a5e34c47fe8d2323461b4c7b2870b0d063d8c35e870d09051b4e0b381651a2e3464258928082a7037c1b1805f0836021c030912d1a46468c369870f0e2e3d940b4816b02ce05946928d311a2e3464085815318123e3469741538116106c30c869320ee17741f084ef02a51b4e20d83631ec60ea42cc924f0932037c02f808723461b4c698816b0a9a128438580b91a2e1c4c3958767222e4a0430c80bf0182346430a84f50caa149a369cf63249e126435e80610da605a40b381651a4a345c68c808b20e60b6c1778d1f040e3c9c690865f0d260c9c90546d38da63e967778d1c8da7468c02f80870836037c38586d30d7a49b41ac820d14f5120e20d80870da63bbc68e84831a523f5468d92c324da151487b807f1a4e03041df9133249e13bc7d24fd59f4e3f52241d0710b3216cc24152c39dde347420d80870e261b4c93690f71a4e420c1df8446a4db468c0ff821f1a3e0d6491d8e0f052e34942cc91f78c323f8a8b4c087077e349c7fe8d2323463e9c68d80df083a017c0b586890e163cb48b480c1225d468e131826504ce348468f819b043e4a628b4cfa71a3615340b58087077e349c7fe8d230092037c20e805f0da601f477781ff043e347468f818d06b248ec13390ff052e349405c8599074618647db872b0caa14a26e8c201031a099c20e805f01c2030421c84331a6234ac0438dd11a3605ac2a6870b0e26445c1df912f1a4d45461ac8180a22f1074223912f21053746043841d00be3e9c7ea87031ec63cb47b281dd02ea05c416d8d7f9a2e407468c47b19f4e017c69180e1041e)))) (q (q (q (ReplayFast.packedGroup 6 0x43405480f9005a00ac32a865f0c7234c40b88efb1a56108c27a80b90d121a2c352872b1e5a1c44874852b0626126477b82411a423e8c7934ef78bba15dc1f083b906c634a20a5c0d1021e0434016814b0eee34a20a5c02d0216043408780d1004a008406680af1a3e42c436c80cf067a349402e8d19010602a407c86391dee197c698817101721a2c3528711029634ac77dc5e71f393bde30a8625040e348a0a5c17106c6052a279c20b1949034606883a5886e34a2068c0af1a3e086c20c805d0216346404180a901f210e42198d311a5605c427a836301721a2c352871101a109b620c80f9005610dc21c84331a5234c469584f521d20d8c136433d815e347c02e810b1a32020c05480f9005605bc10d83a50d4a13cc20c8437087210cc3458d291a6234ac38884f521d20d8c18b833d07c113ce087810d2162009401080cd074a1a9410d810b1a3205bc0578d1f021e043407c802d00561b6480284f31a563bec87d8edb1a4213bc79c44f3805a086c0858d1902de02bc68f810d021e009401080cd0db20e9435280f900563bdc87d8d21062e13cc0a64ef780ba177431c85e91ded401610d810b1a3202bc68f802d021a043c0128021019a1b641d286a501f200ac69890051a5643a418b8d21220643ea802cd191df63e7628083fa9df701742ee85eb1def465c69046d98db234c421284231a5234ac773c3b9213a18e236cc5b91a52107469686d9084234aa36ccee708ae31ac31c45b989760ee21d2c21b021634640b780af1a3e0174041810f021a02a401680b90b7234c41d2841d083634a469584bb1dc249fa1d2c02d021a043c0858d1902de020c05480af1a3e017410d80b9004a008420c80cd0b7234c436c86bf005634b483f89cd01de346c6918ca506ae082414b8619074a34a42108d2b1dce16644d7907b1a413b9e3088a758bce18e22dcc4251a520e967708ff884370084012821a867b177487d8d20815f043c08685b700420094057821b819e036c066842d1a5902be01581f703fe16e4694805f0216346405782ef1a4a05bc086810f0c720b6c04180a9074a34b420e86890dde0cf41a983551a46346c852821b1f4e347465280391f3d0cf60b780a900563d1c19e8d21062617a495543a58216346405782ef1a4a16e4694802b03ee07fc02f816f0276020c0548021004a48bc2168d1b019a0d540778ca511da23941d283a31e4116e6057810d021e18e409d802d0b720ee2136c3e106264a1a057c10f021a00ac2db81fc8153098c01580af015216c40fe40a9815e16c416182db04da02bc0548263005607dc0ff821d1a4609941348d211a4a17a417786391a2e044c68c92df1e3e00e437ed0a11a391bc610e81f68c2f00b40158efb0b76179c161919f07710c7e1938d1884db02bc13180f900560c7c2168437087210cc6968d291a6234ac30b81fd05b61aa41368d1709423f34773924e84db00ac05782630c2e07f408782ef1a4a490413646a9878e45a465246178b6202ba18fc0af04c60084012802b019a0c7c1208d2104ca348c2d882a18c220a840fb431f804a098c01080cd015e00b400d802b058a0c7c2db81fd0c2207dc30b82a1068a401469145b78b6e18e218fc02d004a008400d82c5062602bc13180f90056043c23e811308f2345c1fd8d191a560c7c2cc85bb1a52199c37e8f9d1a61199e1968ef706510c7e0fe8617068a43ec53a40af9a3e09bc1358d251a420c7c05740b18cbe4b1c23e8542815f347c1338d23004a098c057912d194a09bc69280212282346c8998d2d04d6348405b80a9005a00ac12085e90692411c161919f0cbe440c2ff8d31021e0ee468b92451a5102be68f826f1a4a098c057834d04d63484137831f1a4902be2198d2b086e34a41b184391a6200848998d2d04d634841338d2304de349405b80b3016202bc13180f900561954302823b0482095418983271a3a34640c684f521d21a8c35486670de200e42938ca50a9a4ba2899c42d1f61440e2f48638a13b10cc2f3909ca133346c0678d2302ce0b6c14082131eb21bbc1a0909902623b9433b92951a3a16c4850509981f2054407d426d84da34827c9c28105de1d748c28d310caa107c0b5854d0a521264954819f0b6e07f2791c1730cea016c06d90731a4219c437d800900221c2c13782691a3e348c7c98ca51e4608748544fa58a2606027c9c21b0b6242a26a1c17300b6036c7bb8eb10ce219d437d8695026e04c424c80111a8634a420e874f20e616648548d209d63036c91c8d271e5201b41e383d11a5234bc75885b3155e0ee27bbc173000e000c01c81311a3a1a7c85287051e4716643a785bb1a513a5e02e8191010a036c10582df1d2e3c9c68c86bd213241cc69881731a2e042c7c68ebb9fba34ba759c2711f2533ae104924c900b03d4881471584ee3dda369c0d700d919fe3618f430e0a19c41d4800700e110462cc84111a3e09cc10e843921b110462088ca50b32107406d805f087209dc3088fe30bba349433f8faf019a348404581911d66346233fc26f00c6345c0b987ea882301e41128d1b19d6054c695843104ee44b21ffc3ff0c4a348a1ffc59907fe10441068d1c88233b1c05f90a1040e347a1ffc0791a361b4c7d291a30c3201e468d81531a56107406d805f00c210441ff8d2106ef02fc21885eb06ee48fa208c431011e) (ReplayFast.packedGroup 6 0x3484695832701a2463a10dc02b01b21a9c1208d228297042c68f802b1a4a052c10d80d91a4609cc35382418b321bc210dcd2500f634a407c80af1a2e052c7e6869f0e0a3d4c0858d1f02ea12840588d190222016c054802b1ed241cc0068d21075a09e42cc82f303f9042e0858d2304ee086c116c0b11a3200b40158085010e34841168d2a8437042c6918277043602bc68b817500f634a425080a901f23d42085c0af1a2e05d403d8d29094202a407c80d90216329403c8d1b1ea200ac04280871a4234ac120826d8bd64aaa120c0b11a3201ec69480af1a2e03e418983271a4a0b9c7e68fc72049042e06c810a845b10cc2f58241029e0fea085c0af1a2e02a40ba87ea816301ec69480af1a2e016c054808302da1a8c68f83171a4602c406c8599021634c425084250d161c141d6801306be1df469381ff041243dc652410b845a349401283171a46042c01080d904da03343518d1f015e01ec6948d170cbe0b1420e870120fe329468d8dcb0ea10b161168d250cbe009418b8d230216008406c826d019a02bc68b816d0106051402d80a901f200b400d86830d420d0c16d835106260b140a6811509de11e460c4343862e348c06c869a845b0c5c69186a31a3e02bc68b82e704590c5e3518d1f015e345c0b680a9004a09dc10d826d225a1fac652426d815e345c0b6808300f634a402d80a9083210cc21c842d0d1634ac6988d2d0e0a0d8c25086a9074d02c60578d170d46347c1718d2302161a8c68f807b1a5202bc68b8021004a02c420c841d0e02033483f8ca50ea2346a058cd23045a349406c86a31a3e02bc68b816d0106051403d8d2900b602a407c8021004a1a247b48f2d0932128424d8d311a5e10e43498fe30cbe43bc7ea909f016234b407b8d2107fe42ca116c10b01b21a8c68f80af1a2e05b4041807b1a52016c0548021004a00ac18b86830d121d9430b822d0d421c3437784990942126c69083131a6234bc1368241019a17742f58d2b06c60f842778c190a7619542aa834306ae346a18bc07b1a5202bc68b8021004a106420e80cd1a5a03bc83f8ca5223a346a085c0d90d46347c0578d1702da01ec69480a901f200b4065828304fa349469082e7062e042c30b814d084a108420e84ef1a6234ac69683fb0c0e150c7ba84791edd1a9e03d8d29015e345c07c8021004a033c06d80cd1a5a10ac2138d31204e34aa351c02b0b621a8c06c8d2304e61bc2352c42b0aa614ea351c083015e345c0b680a900b605142d886a301723b9407c802b050207f416d81308d4701ec69480af1a2e0084012802b0832109420e8d311a5a0a0491789cd03fa033416180ef022a329423e84792132306234dc0af1a2e05b404180a901f23d32116c07b1a5202bc68b808302da03e40548f69093634bc2508d3100b608b230bc07b1a5202bc68b808302da03e40548f69093634bc2508d3100b60c5c116d0231f92346a03dc07b015e345c09a85b3045917b61058d1e845b00b411683b68bd300ec06d8b79089234ac1fe90de8b730c9c690422d80f60b6c0578d170056032c0fe813585c6347a03dc07b086a34c40578d17083205d42148d2d01b603e4054842f1a56021c7a6407b803601ec6968b61045a348c06c802d076e16641da80a9026a3b9495392ea845b01ec6968021004a04e607a871480f700b41db8599076a02a406d81391a6212bc697807b194a16e409a83d11a461a74772822d1e5a19dc68f806d000a07922dcc02d076a04e469884af1a5e02a409a869d1dca3cb41e886770a56149468f413981b600b41db8599076a11e424c80af1a2e02a407c8175083e3da404181391a32347c08892c28a57036491c8293a4ae349a116c02500560a4c1398fab0ec208b469642a1854201ba292c20919d60a8600281dc826b02bc68b80f9093204d2149c0af1a2e03e4016829304e609d41388d1f1a4a34841da83b70932166461a869b21650a4e0578d17015203e40168021004a033406780f11a36059c7a680831a3204440898776845b106c69585bb0c2e0a820a5c0af0525043696183b681ff07f41de82db093203fa085c6a70dde1b2c35186bd03220b9c11681dd050e3d1a057c0a901f200b4085810d021e346404180af029609dc141827d0502348c6928d211a3e036418b805d0a56149469485b91a623b9c69590e908463d02292c0af04ee348c1408d1f040e0a0c692827d1a423fbc05782811a3e01740858d190506349413e8d21062e064413b8d2301b2052c0658083015203e401686bb0d7a3d3c3508f650462053421085dd0a4914ae087810d2161149627783fb1a550cf60ff82090a49052e05780bf02163464010802502e205bc69886931a4903462f68638815f052c012802101a20334067833d1a4a02bc68f805d02163464041810f021a02a4016852b0e22177453a8d2b0d4a1b6431c85e9069e348416d813b03223c9c35d86bd1e9e1c347b2823102923bda352c10d021e1c4453a8d2b0a56166477086a51a511c4629580d1067a3494087810d2162397a352c14b004a008406880cd019e0cf469280af1a3e042c68c80a901f210843528d310e22059468d807920fe3e9c3328ca48e23020c3bc903305b62e0a352c05d010605c43bc80b905b61a941a8831321d114ae0a580250042034406680cf067a34940578d1f00ba042c68c8083021e)) (q (ReplayFast.packedGroup 6 0x3e920a5c26701b20b6c7fd8d1d032a084c02c8359004201546b280311a560da40438d290842078c79286890b32090c3778615068208e209ccd231a36329468f80fb1a2e042e010813c81af01c4691843b00ba41fc68d80ef194a10b431180b11a3e03ec68b80d304ce084c02c80d901ad03ee171875081af02140108f8d027a34c416d92e502d63db2069c43b00ba41fc0778d2f085a188c65280b11a46346c1ac80d30b5e34a41e488de81a734bc6528d1b1a460d6432985d90ba2089c2ca8d27079e237a058cd230426346c1ac80bf01b216c485086150c2234742ee92950d8a19c474f86e905b64b7484c90ff25b501766918623085a017469780fb01ae03340468d2101a6347c2d886110ca602c206bcd2f00c2019c6528d2907921e7a069c2071a5e03ec06c8623085a042c7a180d70ce20d6468d807901a5042e4d78f270b320b8c3088d170ca602c47f640d7840e099c06c80d681f70364131828304fa0a046928d211a3e0b7c1a982071e4e035e35e8f430dae19c414882451a3a3f5c069cca500e60f3c1e48d271a5203461b4913e80bb188c216846108be348c06c85530ab234c468d92e502d60d640698d1f00ba081c068859901ae03ec141827d1a4a348416f8eeb20e503ee308814b0199035e03080631a223292069cd2301b2019414085b121b2494410c861103fe3ff2068c0d900ba099c1038e0f1ca23484652808d04fa018406640718c4610b407a80d10b3220142d885af194a347c694805908be118410580711a5e154c2ac8d311a364b940b580d71c72349c2048d2b01f6021c68b8c6f00c63ec2038c20b0792034c69384091a5610841b183a90cfe1c144d7867b1a4201c47598ed081a700ec1af820b01a601c468b867100c61bec09c80af0751034621680f504ee044c68f86270c46034422f84610aa615646988d1b02d6042c65280fb1a2e018c09c814b9616395427185d08227087486c410ba25a08947f940fb81ae1fac7d8826b223e3482068c65301a201840318065194a345c68f87c30f120b8c110879520a245b2068c6230ca6189c09c80b196161742055c0210cf902a6139929880f7329405580b5016e02a4057807b04ee2732057c021004e0064014808f1a56108469485af21e902a603292c480f7346c6528d2300f6106406680af1a3e02a469280d1213202c481c85b10c2902c616d8d1b06ae329403d80b50832150429f80b1093213bc23a80fb1a3204dc34b869d0d421bbc36d814d1e8e0c4c69092a10486084c36a40d19a4a0d5c65280ab016e1a6468e85b11f2e3a7c75e40b18832150429f91371a56108469485bb095e12d40fb80d10c2902a668d8ca5015e347c20c807b0cbe02c42a0915d015244dc69584211a5216ec25784b503ee3edc068cd2f20be173c56f40a98832197c2a0849900f602ac01080fb1a3202a4189875b06a23b94174867704261d9a058d0390b623f8a057c0ab016a02dc3f540a98cbe02d420c854122ba12642778f910eb501ee14082831a3e44746924021805a01ec69480b11a3204440898021083210942108d311a5613ec53a83fa804302c468c80af1a2e02a407c8021004a034469882c5062e08b421c80cd021634b483f8fbb1a364494691410b862e0344698822d02160b140578d17015203e40a58d1b02ce3d420a5c241062e0344698810b00f634a403c8fa7194a052c382867b00e5052e03d8d290296347c7d3802500420344698922b1a46090403c8ca522d616640578d170152016c1628317021608b47ec843901623464016924f074e34ac00984fb182a0fca120c14b1a3e03446988021004a07fc1208d1b00f248ac65282091a45090618b80d11a62042c162807b1a5202bc68b801b1f7e090218bc317058a052c68f80af1a2e02a407c828304fa3494690817305ce3ed218bc0d9062d0b160688d31058a0364085831784ee348a162c07b1a5202bc68b849b1a5e12640688d31058a059c0b98d1b04f23492162c0af1a2e052c68f82e3015e345c05480f9058a08b47a642c5858a021413e8d20858b09dc69180bf0296347c0578d1700b602a400d8f650d7a09f4690833d1e4d090603e8ca482970a040688d31016234640898111015e345c05480f900420094015810b029616dc116843903fa033416d8f6902e6349432f8483062e306210dc1ff00e5052e0a58ca501623464089802d00360084012802b043e07d40fb85ad1659052e03d8d29015e345c24c814b01a234c408580a901f200ac120821b02ce05cc68d82c51a490c5e0a7834c858b126403d8d29015e345c24d8d2f04f310e432f909e848301ec69483c701a234c40588d19005a021c0008d2b00da10c427d83f30cf614ec1fe87190a8a111a10dc05b1e9a1a2c34082db0e0a001c0fe85990e9d052e0688d31021602c468c807b1a5202bc68b805b015203e40168021004a00ac69690290856346c066816701de32940a58499093634bc2a9853b09de13ec695808706c61a0c340870d007600e41ed8d271a3a0ff4809414b81a234c40588d1900f634a40578d17015203e47a886ff010e0f0c6958d2709f63ae2085c021004a033c06d80cd085634b2068c0b11a32052c06882db0056042c68f827f03fa044c08885b681a3042c68f814b04fe02bc68b817500f634a425080b11a32044c08880a901f2086c7b48085010e) (ReplayFast.packedGroup 6 0x44e421786191a4e34ac01d83cd16f1036e02e8d2d1a4601c403381010022036c652415380ba34b4691807100ce04040088ca50442087468e8d1f01b7036c3388f431f52348421b8fae81b7004465280db1f3104d6204845e80e301740a98d290022329469680db078e01c4690808d1f56347c312813480e307ec6958d291a5a054c1008d1f043a01c2100c101002232947d087031e5a082c4d741fb9a5234b420e8011194a0f1c06d81530202023c7d58d1f0c4a04d40fd8d20826b04040088ca504e23ebc15482ab00c609540ff8d171a3a0b8c09a41fb84d64b9a0dbc271054d06d600884f282a734a4080836703fe088410e8d1d02a6347a0c6c3c720d9054e0088ca50072008402e84391a5a34c406d8fb3078e34e416d813482030044652802102a6347c1b381ff0442347401c81fb1a5216742cd805d0c4a405c696824301b60f1c20e8411031a41b469886710ce61bec7a186f90d6648ec0da8d25059608042198d2b010e0d8c9278663093a128469c868d0c620b6c3a381011e4e06da100c2770b3218442ee8f5f04ae34820fdc59903f634b48478ec120ca10520fdc437002232941b382211a3a00e40a98d1f03fe166475f8d27079a41b43388f432476349413a81e0836f319c27a83e0831b08140c6803920da06dc35b867883c3019c0668029076d054e10e82731ed504d60f080391e6904ce78581f680f34b2c68b405f848a0a5202dc31702a1004603c8d1b00be345c02d816700ba34b406d801103fe089410f82231a46347c68e91a306b20b8c8af86bf0d7a3cb477286b10dae04c41488297001210f43444011802234a489f801f00f9004602e8d2d00f2346c0a98d2b00be345c0108011094234c40998083224e3462099c0791a36017c68b805d1a5a036c0768d23234610740b3805b1eca3d8c099886105263bbc68f82011a3904ce02e83151a59004603c8d1b00be345c02e8d2d01b603b469191a3083a059c0998343115e44947aa83bf00220b6c69383ad1692166405f81fb02690d0e0768d232346017c68b805d1a5a107403c8d1b02ce036c0068373062b0efc87b8d2681db03b403f405f80be0a8602e8d2c852303648a8405f830201e468d805f02d634c425d8d2902a6321c695405f80be436a0c0c021027d017e14891a300f2346c02f8d2906b2346c06d843b004204fc25984bb1a62158420f87b30f5e3cf202fc0791a36054c69580210542349c03080491aca107402f80db06b206041e28d2f1dde43dc09f8d1d03fe12b494481a31a41060603c8d1b02a634ac1508d2706d60124047841d00be0a448d1806101b600840c0800d0e161c4c219844707fa04fc09e8c6b244a0fca148c0791a3600842a6854f0521060603c8d1b06b2008420e81811ec619f41d3418181b61abc0c042a1883a017c8d180791a36036c01083bf06be04fc24c83a71ec63d941ac87f88527107403f90f700fa02fc693801d077e0d7c0fb8599075102ae6948d1f01560a4c68e40ab84ce017c06d84190182008421984391a5634c404383630d5202ac344870b1eca3cb43388f63074e34e416d82a11d8e3292055c02102d605d468d8d1700f202ac652924f0e061c14796867b02960a82149c267050a10cc69584391a621aa404380db0832032c6e88ca500721ec47cf818b82d6346a089c4331a5610e469886a906c6021c0c5805f01b6106401081d90326066c68e8d2104ca091408986891eca3a4c3658f63045e0e9c1d485df1a72127c24e84a1205e345c18a92b8822735fc07fc17502ee4b6a07dc43701f501be21a806f04e603ee162811280df41c469783d1086a348c03783bd093212ec25a8d170a5619c433d86950e3203ec0ff828103fa03fc16d8d19026e02d40b98d2523ee17a414940fb83f207dc16d827f026e05cc692406f805e01bc0ff91f880df0da4693803b06e234ac8388d2f07a210d406d806f050203ea1a0cd1d0b62429218bc313204905e60f88d2302f20d644764179811a07a40f681f106b2084c06c81791a4a09a418b823904863e5c37e431785b603640108313057e409437586750ecd05e610992dd02f20b6c06c802105de0ba468b8f590db60c5c6908d490ece19c434a80e3067b425c68c43178b323d1437e42c5858a08748b842c5a14a347401c80f11a3603d46968059019e02fc96e821100d6087433a81f72152466c69090731f124b6a148cd2f1f1a34c20f1c3c9017e428468e822d0ce21bec0f183c9017e428468e822d0cf61c6433887250d2a3dc433a805d1a5a107402f80cf249e0e9c695835d0022090483e80f1256e346c690875b25ba41cc68b8f931a49090668e80c1017e348c120861122c2441a120cd231a3a033c0608619089611242a483fd1a620fd41bb9106845b00e406786d300de346c10780f11a45078e0108499093605f609f8d1682d3008424c849b1a2e0bbc0a0414d841203647a5414b85b604f2070cd2700760f4410491f716f2038209ccd1702e6341a07dc6710df2106c75f8d27210600ec5bc836107ba186492440d787920f3c95740d38ae2165a058c5af1d7e44fc2e883750b2d01c614085b121b101760388d230c4610b421d805d017602f405f907f01de346c65280b11a3e034c07d8d1701ae348409c814b02d605a46988d2509623f520a5c21306b203640a58d27007644ec0be86770d62))) (q (q (ReplayFast.packedGroup 6 0x34b40038d17019e004465280850012348409891391dca349c33b92388017001c0ec82f6800f02ac0068f4300e2001c07a8d2d0302033c06080bf0022329408582db0026347c05381ff053a3c9c03c8d21057e002c1378d251cba0d1431c9021097234a2005c0131a3e00347a1810b05b6029c0ff8f271a4201c40038079015603c468d80cf0022329402c81dd00161c2c8bb8165063d029e0098d1f0022329410580a6815701c43ff8006814f01e40c08071000e03c468d832b15ba42d43fd40798026347c0068f4302160b6c7938d210e4a01c400380f11a3603d469681810932033c0088ca5211a34747fd914d0ffe02cc692920b0cbe1954698854d0a51004e0388007002232942d882c4801b01c400380f51a5a06040678011194a19c40068d1f002634bc25984ad1a523c2c1e3807904363c6a03cc071000e03d469680f11a3606040098d2f096234c42a6800d1a3e1aac06782ef25ba037c692401380e200446528007001a347c33880f51a5a033c05e80bb00420f4411692391a3a349c774819305da3022006c671002232941058071000e03d46968181019e00446528fdd1a5e12cc69483c700e5001e0c080071a5212cc6978d23001a347c1338011194a082403880cf00f20f44696801301ae1ac42cc901e80f306040038d29097634c42598d2f00223294691800d1a3e01c4067814d0d5e1c5c0098d2d083e152422380d121064b8a009c181000e34a425d8d31096634bc691807101e6346c0b5854b0521001e02e80a71a5e060424c80070ce21bec03c924f1a56348c0068d1f04ce00446528071041219ec38c8f431ee202fc05e80211a5a107487c916b074e349c2cc859d0b360d74009836503ba090492d81951a420b7416f868d1a4a1d1c8628f5e814f01e400386711e861bec691800d1a3e099c0088ca50412060424c8021096234c421283a70026052c0ee4079802232941e382a0800f008409e8011194a348c0068d1f0412060424c8071019e0b6c0038d31096234bc1e48072800f099c0088ca5041201c4212807902d6346c83f8fa7031a149400390070d8501e603880cf0022329402c805d1a5a0f1c03c400d9a4601c406780bb00223294010813d05da084c00686710ecd01e67ec80010319003603c8d291a46008409e82ef1a4a09a417681810932029c2cc85ad001a18e425b8d30814f00446528021027a084c1778d2506a609a403880cf017e01648508d1d014e34bc7c68d31084a03fc944909b1a423a3469540a7802232940f1807080f3008409e82ed030201c406084b920120432006c4250df601c40678011194a01641d583ad078e003483f818b0e1501c601080ab1a52044c03884351a6205d468b813f022602ac6948071086a34c40ba8d17076602ba038c0ab1a52004465280a71a3e044c0388d1702e63494033827b1a4203643388f43200501c603c80ab1a52019c03880a71a3e004465282090042050416d80d90ce23d0c7938d21011a45e206cc07900ba34b40558d290022329403880a71a3e082408085e080f3017469680ab1a52019c0088ca500e2029c68f820901b201e4692827b1a4203842cc89af1e8619c409c84b31d7504e60538d1f015634a403380791a4a09ec69080e10226345c0b68d190116453c06640e180f23494089805d1a5a02ac6948011194a01c40538d1f015e345c0ba8d31095e34bc75f80e0815f017469680af015634a40538d1f00e203640088ca5096612ec6978d3107a21524832814d1a561c5c22380d1210501e608980ab1a5205cc0bb80788227044c690808d015634a4033917901560e92089c05d1a5a02bc0558d2900e2029c68f82670022329410480d900b202147328f650b3219d40808d2706d23fe2080c03b079a41b206dc1671a3502be0808d3100e2029c68f826701b20044652820901b604e469280ab1a52019c0578692820301c40538d1f04ce03640088ca50412036c09c8d25015634a4033841f084634b469582831ead03ee2d7909081b702ac6948021027e12ec9728d3081570a841d08071014e347c1338011194a082406c80ab078e107406d8d21011a09f406680631a2e04043c280fa820305cc0898d2481b7029c68f8011194a01c41048267083a03641e386650b320e84055819101b6349414181010226345c7f6808b011e3464695817106c634c432f8e5f029a1774364870f046205241f04113850605b468c808b22420332080c0a71a3e021420e8011194a0f1c03882670412036407dc0591e41036e0538d1f0322021420e8011194a0f1c03882670412036402c802101b63d947ec86bd09320774173817c81b710740088ca5078e01c40538d1f04ce082401081731a2e036c0ee86c31e8619c46758007027e126480340db814e0b7c68f40a785020a842d880db1a5201c405381f702264362053c0db1a5201c48508d1d002232941078039031a19e436d80d9014e186402f8d2101f63a7a02fc26500bd03ee0328071050a0044652925102f21ec468d40db8b6610dc0f0407180223294691807101b6347c13985b301f5036e0088ca50416348c038806703f6036c695808f1fe1036e06d8d1d036e34846918101135e3d0c33881fb02a60174696807100ce0044652841b1d2e349413a80cd0b5e1f820fdcd23086e01c20dbc15300ba34b4691807100ce00446528faf036e) (ReplayFast.packedGroup 6 0x17ba01cc0310afe08dc010c3ed0bdd004604f80bf01d23bcc11d400f94be145c549400d881e002e20a800981d2027a003c63505e1001640d88dd06720cec46540038c1a185421985ee8003001416d80091a3e001c68b800100e2000c7748d1d067e348410e928280070044001800b00e10016008800300e20014005c05d01ed00160048d1f0002001c68b8071000a348419f8340800b002c69280091a3e00140038d170022329403880cf0042066c84b8d191e3e00cc01c8d1d042a09540e6400b80e203d469680091a3e00140038d170022329400080b70166033c7bb806b0ce23c8c659400980020084137826b1a4a348419e80071a2e0b8c000826b1a4201c41338d23000a004465280cf1e3e00ec01c8d2722723472002c011194a17b400880091949000e0008071002232940788d2304ce347c002800100e203c469182691a4a099469082671a3e02cc0038d17000634a40058671259e12640b484a11a5e09e4698400b80e241fc0088ca501e2348c0018d29078e033c0394003800209a469282651a42099c68f80b300e2033c06080bb0022329401085bb1d5a0ba461084990ece4b3c3384001800e345c03880cf0022329400080b50016000c02f907e801701b46918011194a08240378d1e80070004008806d00e203dc0058d2b1a36003469480071a2e329402c8d1f000619c434a8f431dba419424c859924da1d6a005c0071a2e0044211800a8007346c02c8d1f000e345c0088ca500da01c407b8d230002003469480cf00d6003c0018d271d82450c2cc8499254e3b943ad4059800200346948071017e40640088ca500da348c02c8071019e02fc94a86710cf23dc436d80791a42458c02d8d2480f30164000800d1d5a34a2037c06d1a4600446528005800a2e12036c001016a001c68b8071019e004465280f51a5a017e02f92c480b300040068d2905b6016468f806d08364b8a036c0071a2e01c40088ca51a5a41fc07a8d1b0ea2348a02cc2db001a34a405a80071a2e01c40678011194a016468e805f1a5a03d469192950ce21a5409b84991f09017e0068d290022329420f8d310b7601ba02cc071017e00348798d28801b001c68b8071002210742128d2d20fe002e03d8d30800b064c0ff8011194a084c0548d228003004465280051a3e0004004c1ff042608446918d1d032602a2000c0071a2e016406d8059001619e436d86710df63dc40038d1702ea34c40b68d190002001468f800d0012348c010806d05d201e469480831a3a017c84b8d2080bf01c4067822f00be177430c9076810701c483f80071a2e02f405d8011194a00840098d27079a0d7c92a83a71a5e126413c407980e241fc0038d1702ea34c40b68d190022329403784f9258501b60388059001619c47b880071a2e05b468c8001000a347c00680091a4602fc1568d2100b6347410c8f1c80b7063c7ae40598002001468f800d000e345c03880cf0022329402c8f49000600e47a68d1d05b6016a006c021010a020c19e8d20800b06d400080071a2e01c405f800d000a05b40ba8d191a62002c3388f430eba197c16d834d1e4e16e2005c071000e345c0b38d1b20fe05d469880cf0022329491c80731a4e3e9c1e88d291fc234ba002c00b1a4606d40038d1700e2033c0608011194a01643858f651e92446433886bd000a126403981df0746166483a400d800e345c03880cf002232940428083015a348468c91230d81002e0038d1700e2033c0088ca501e2346c0b387ea8013001c68b807101e2346c0b380f51a5a033c0608011194a01643858f490ce2000c01d80731ea2349c1e384991dae34a2000c0071a2e01c406780c10022329402c8d2502e6000469180f51a5a002468f82e71ff6003468e4009800e345c0088ca500e2000469180f11a36002c69280cf1dd2347401c806d0ed201ac00486ec80db00446528ee91a3a00e403880071a2e03d46968173019e01640ff8f1b2506067469090730cea3ac2000c00b00223294000820f041201b468e81931a3d000603880cf002232940038d171a4a05cc0008cc31a3d00060058011194a000401c8d1d00b7064c03880bf043207d2000c0071a2e34940b98011194a016403880cf00023d22007c011194a00ec02d4001801634940038d17010a00040048d21001e34740ca806d0dda016a036c071017e004465281ff041207d468f405b80e2033c008806b1949003e6928011194a00240038d1702e601c406782e100f1002e692800b1a3e003c02d8d2700420214690819b010e34ac03880bd24b6347400482db000e345c0b980cf002232940368d2300f304c479b929480db01c40088ca5058a07c4108878a80b7003c004800105b6001c68b817300e2033c0088ca500b6348c07a8d2d079a429c036405b801e020c68c800905b6001c68b817300e2008403c907f1a3604c434e86ef00b501e616d80071a2e32cc0088ca50ce2084c080400f85b6001c68b817300e2033c0088ca500b23d947a9800f000e345c03880cf0022329402c80211a5a41fc07a8d1b1a46038c88b9022801f001c68b81730022329416d800f0cd2348a009c1931811003e03880cf0022329402c80071a2e05cc7b28f5305b6008416281f101c6350c68c82bf02a10036006870b1eca3d3433886bd0006003c91c806d03ca349c1e385991d7e34a2006c07101ea)) (q (ReplayFast.packedGroup 6 0x130e4a6850d10a512fe41b850d113d12f631a86330276045225dcd5511b512d6197809d216a12d225cca070a1a2eea25ad0f1095f1434473449f9c96444a13fc08304fe459a24ec685039b0734504833b139d126e6a781830ab9120e284894c87fb1434647409d865a0ff470b8ea70a5a027423a832f1396131486887f1083504664978853023222aa1fec3fd013a112e4ac851310a50ffe28989f487fb0ffc1fe843d8a2620f21ffc8e907fb0cbc18488a106120cbc1eec513106d0c6e19a831a839b0cdc19a89e4813b0cb40e683b30139073623a8e170a5a13841ee409d813a07067868a1c825b10bc19b89ea813b0cb41978653087a112c04e85bf0c1902761968475065e194c1d3843d089604b42e390d109c214dc28d872307fa111c7e181c106960f5c0c284df0252073404e80051a75070690c832d03820ffa04ec32d065e194c26f84e1087a10bc225812d0b8e0e9c868851b08f21c8c12f8f7d01390736426884f149e215204ec32d08ea111c7e183d70a6e0ff41b09219044e3c2c2088581013a489400282fb1192230c57188c0825b138426f83a70a6e0d8423a81cd0a3604b426287f10eed11263fe886a839b10bc224895b11aa255c43583370399112623c8449085d11e644d850f1141112e32984e109be0e9c23a85c90b9e170c868851b088e3f0c1eb842f0896229c4568a4f1149112e224895b12a6293c4aa4449860e1ff2223c7f11dfe054221ec4e109be14dc23a9219065a4124827851b0fe205443918639003615c47f290cd1de6026c06f8460839b0a3c0e64435a3c21972217d1fb13f1108e7be90f7250a105a1d4c3a911d510664788873060e22a20e0c32d1b8a0d841f69201083202740e082608843165c0698378876711d429c8ddb076613fc2198ea70b6a131220ec4750a720f746ed441ba5860bd220cd047231e0bda208c21d231e0982200d28d17410ffe17a82f318c208ca1fec299053a1fd21f0c95711e205ec42843df88ea04b41eecea7097d0f6e14081fc876711d46ed87f10c710eb61d390d08757054470b43a990da0c1c45143a789623a9c09643a592c60dce1b988a287432ad455b437781de089a1b9c30911d50446088815686e3190431d8b5686d32d543268b6686cf1c241e9436594a6323a1b1c0f31fa50bf617e81de86c30fa48ee435f8c7a36321aec41d1fcd02b62a280ac82e30bbc0b8425b84b633a21abc4331c8d0c7e327831e86a30204947434388da4afa1a0c02921110cfe161920e867b363c3e2431f8c7630ca121c24309950c668df91c0862f15cc41343158582306a189cbe317e614845f642ed80a23c0a174c04f06d610341cc4135884e04d203cc079161e0f241e283c11a0901e603c82e9079e0f2c68542e99d060f44681407980f23a12173c4e30ab50b862378a4285bb1c2474c42d1874207648f942c5a19e0e0461142ad89d6417a153c1f303490a868d291a6852f138c249429583da07c43084293809e439a148c4710156431a13dc56720c109e62b3859e84eb026c1f1407980f23a42139c46f13c63f6a138c39b009e104a137c5571bed038614480e084d70fb4969847d024e014c02590cc84d3159c8d38257a4c6440212ad0c921a5093e2f7827d0c2909163a9861a8487090c2698acc848723e426688fa84832d345ae8924847711bc6be8d6709ba14b470b9011257e041426184bf1e763a9c25e82bf228e419211bc4c10206464a119c2f305ea09fc099423184fe07f2117c48b0ca508b682192332069086e15b8bc2841f144c4d34209856a1d7a0fdc56703f5081629c820188ea41220fdc77f0f021cdc39c8aa283eb06c439b86dd05a2161a0f2c0210c66413a0f1ce8f0bdd078620d840107bd077e180889483bb2f5c5f083811819073678b865c836f12c40a1419588de0fb49698494802315c401080d3219a0654026825b002106d62d8927081af10c406b404180ce280a01fc8b30602237a01ac035007e010466c419da0120ed20c8c01d0056049a0c7c0bf0305062e0298fe4830f21344948119114906060278fe482fb2c5c0bccf6721a505de7ca866082e309fc1a441698176061a0a9c22b1489053608491ba8297134c1d1899b1e1105262f186e7063104e68078fc2826f40241dc413188fa11ec75a411394a6326a086cb450b19042e017810184fa08e207fc57f0041038e015801b03a103868a9917281bf17dc35640db8c66072c1c98596817b0e3c24a40af86560d32056c0ad015d02d6195920a815f18ec4a740ad816a02bc2fc80ad017a058a06cc261065a46c420940d786d60fea05ec949017a035c62f8b9f0a2e27f206bc0bd0c7e2eb205ec0bd0612227c19588d281a30a2c91686f70c3902f631580bd0876186c3aa874b0bc608ac184889f065e221a05ec0bd0a66197c320863f16960c241868aff049e2a5a05ec3130c1618fc330855b06920c24186889f126621a415b81f105ea02de25690b0816b18f44a340b38a2e2842057c63f0c7a17fc63c8c5d18be30ec28b8a4c815b2dec63d40ab805a007c09240a998ba148463c40a7814e2a9449240a789ae461a041c63705e501ee1d185a480f32c3c1e68d0c80e715dc2b885d080e3159c370401380ca004a037c0f51d9101b6237863b20be1254263805f86f63e0202ec46d2591016e11592ba80b313ac249403b8466) (ReplayFast.packedGroup 6 0x137c82885c3024204fc11946818c8e1bac37b89010e1e1c2c34046e1860e225a340c5c30be61b8446687130e22144c4d18a170d022852389ca810a262612388cac717ea1a045fb47058dee1c3c41f803f0e091c3e37585cf0c8d0cd619a81488e171bac323832f0b9e1a2a382c51315011a2e46f868b112d1bee29d81768def1a5c8ba86479212191c573883f0dee20fc19786fa8e031b6416c46fb8d2e317c3758901119a23ec43f863f0be624141158c670e9a14343b788fd0ca2131c37d46eb8dd6194c32387008e0711b432d46ff8dfe4142380c6970dd620fc37b86fb0a1a23f237fc1c503721abc24946fb88de417c80792728dd71a5c37d86470dd51bf62858a0a8dd71a5c37586fb89c61be2375c6eb0df320fc37bc51311fd1bae37584c7107e07ec57388df0d2e241c15b8c5f0dee143428c8bf117b214c423792292092410c31c843b17fe0f5c2b291aa8def23ec31f832f0ca221fc3b9828b0eb107ee0fd88de8de308ac81b46ef822a02f401843ad875a14642898bd4875b284c2888a0a853b14e41d6429985320a7406646eb830a1a5c37786eb0aaa063c378866106920cc415b85b10b520c72378c6970ba21bbe27181848ddb03040c146eb865e2b9a374c2ab04c11b9e44b82fb11651b865c5850717111b765fa850717dd178650d84cd141d039e07380a2802f005c2f0449d802e127206ac01701a9025600b80948b5f005c2d745df802e177a292c0170a490bb600b82ec86c7005c1b1429b802e0a6a098c0170261053600b814c894b005c252465b802e196a06fc01701bd1b6e00b8f568db3005c60446d7802e496a36ac01716591b4e00b90448d97005c82046c9802e359210dc01704351b1600b9206889b005c22646c3802e4802360c01720791afe00b91468d7b005c3f64341802e0d0235dc01721251ade00b90308d67005c81c46b1802e3ad2066c017019900c600b80308d5f005c75246ad8e961d0a355c3451fe9138600b853309c216ba354c38511ed1a9e94082f28d4714c4824469f8a1214545e9469d8a6249cc5f38502875b0eb420e469b97ba144c50646978d2e23e234cc5170a1e284a34bc517107d05262b4822b02911a567e885028d2714c40bb42ef8d260bbc5e746938a2e1454505468d856e067213ac0171c62114c2f9827520811a2e18388608d13114c8f7856307c60394873852b003e3b6a059c8f90a1202ca126c24d1bbd1a165af917c8d07069c16c4681a2e606b4143824d849a1cfa33fc5190a1a2f4a01cc387071e00e20f1c017209e053c82483ed064e078c34984570132104a33ec0a521860134069467b8cf20c9c8274679804215dc7f14677a09218cc338c3ed00424a7c28146698a6218cc2f384fe8cbb11bc33091492086179c19286388c8f0cac5734039802e0e64827814f007118c6271834e8abb005c747434f802e14c46c185ae84e3005c0dc903d0afa0352129c5310ab905961388ef281fb0e1c24840dd81fa03740b2815906b23cca0fdc909060622ca064c0f51f55031e906813e80cf0f0c7214065838e1742031c3c31c11018631b849480470a2c12940178f36005c030910d0045018692587c280471e443cd801706121f0a00bc017221a018c032916705ea0abc3cf86530c6242d4271910b0b9a171c3dd87b70f521e9423386490ace0e0c79840178f361e5400b85cf2055005e01187950f3601843348647002e204440591b70f0619bc30e8285051e1f6c2e381fb1019005e0638017069e1e543cd86690672019c32380c9060219742e383c7048a1f8a033c06700ca018c33140c9818e005c06486148cd3005c3e34023818e005c06485c90b7e185200bc795221e17343db8653221e17342e3879f00ce01940318023002e19a485a84e3222a0e6c3d283831c9119a63cd82fb0e46146c0bb832b0f21199619581768cc738f46e0465d80ca018c0308ce105c632ea318c06700c61efc59987228c57081c66b46278bde09f4950461798fe310c28b8a56835706ac41545e98bd2355a2f6c5ed02ba056c6ce45ed800205646a945e99a8a057c0ac8d34861f0834187424d8da209321b8c59d1a75085e10b8046810f0d647c340858c7e0dc2040c0850102021c6b045e3851e0a2c4bd45e19d4a12522efcb631ce1035631c809588fa11ec018403d81aa00f404a45bb8aee18e22dcc48d1da916be330855d06c6156a2d2c5c10ae246e20b9c8f1061222a20b7c4eb137905b60f4822682cf05bc0b6816702e6374a0b7c5a502ca05bc6dc45a59b6e36d22cec35506660d4c6a58d9683af39640eb82f08b371334496449d811a45ea192c3250fe1073624e81cd13e515865248c908aaf147c28e8bea85cb0b94821449f893e3b4a201c061008a100a177c5190a2a2832118c2ef0461153e28c890c8a9b477c2a5c5170a2a28aa2a4c46f08fa049a04ac0fd02ba02522a0c0f508c114de26889088a57104c898840e8a53159c86744f98a62198225ed2c90c66413225ac3a30c921cd4396827884bf055425e409d89f212d404e89c1096a027478689de84bb097412f859720c617ba27cc4b5013a0cbc27c89be8a4b4804018857f21ad13ee00c92a289f312d4184809d13fd13ce044826085070a0c1a6442988523c3a26bc533093512fe6a687d4896b12d4197809d216a12fa265c89b0a2e20da25fc4bf0612))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b94382868d1e2614248a28e17028a3dec1818b6e8e0b41743b58ea90c760c0c382482b929e232432086510eda1a341818bca8d1b1b9439b90d5119508de26c8b3b119a2bc445b88cf126208ac320833b1059010626e846d1ace0d0c2488121046e08ec02087870a1a1eb2020c0410cb505f6011817d0656193c56f85a70c8219443b58ea913be13b44f583df0a36297419d8f0682fb0cac0be8d7d151505f6011864f03f605f4346475198b6141c2868a608d1b11b4545868d0ea21db439b83b11336435c1b08aa28ea3194482e864114ae2cba346c3a11e2a253a20eceed01ae13121d8c5650af215ec2c28713138505f623684c71c36136c58e90530ea222f4444895512a2256c1bd8121046e432c0be8eaf094a0ec402084f104561d9435e88d28413131c26984d9069e28bc2868c2c8047082420e882b0c121a3415b81f105e20d1c17a86470c9e485c940802b004a006c0168103021e414493981a707f6008c2748fe5044601e4226915a8047124c00b84c706f60e6422684130122008c31f80ad0a1a2112011c651021a1db455886cf0046222a415c41d041207c415b82f50c8e193c90b80c7150213ac0158025020615943ae9051034e185c2c3873b0ee6058c32885130a1e20aa20ec209056e07c417a841d0a6602dc24d441d84120adc0f882f1068a193c54384ed08392a1e15b8f2b03e20bd409d89fb1afa058c502c5070f5927ee3608a8684130cac10449d793f6145c28489d693f72cf428689d28d7f18dc8638a9684132a4c35f8693041222ec286883893b7276c2868b5884132a4c35f86930c8e2a9450286410ca21db41818ab10ad2239c28689fb13ce11a41044a05860628142868bb8956328042868bb6954b134c45c830311c91afe32784eb14062a2c6be846f20be41a496a875102421afc1b586c4883b10744ef4a93941e0cac5494aa393362a5e15d8713017a1b12549cc5f07662a2e52b89fe950f11b486b8c1b05b215e43894a8189b6058a53fc30311dd232e18188ca94eb0cdc78a4a5f8606238a52ec931133b145c42a47dd9562145c4ce470587421c12399c7330fb9295e1818a4f9072144c45e4a4ba0d22054248849708e21c4a524c9510a26212a493c9270a2e212a522c4710d61289e01683f49323264428c8ac09437145442048cb91962eaa2cdc59b12791f463e8850f0a2e29623e8cc450a2628da3cdca1b0fa21e6a4c2c9851472145451349858a2e14646054721930a1c82521ca5d0a1a31ea516d03f1fe92456425851912291c8660685191475158639085609453360469b8ccf1b9927d64fa8a2893e718f44f940a98152147c7054a2b94260c0c4024a29980e28d250dc7d1146d266e4cd8aee942f232418188f480b7016c45849d183d643f24cdc30313a2144c4cd4a15942a28fc28a8a2c942b145c28c8c1094272e3c28b91e8941f283c1818a11916e145c41c4a0f8c9e4ab4505c51711c5281e4e785171645280e21783030b4f169c59f851313a527e62898511130d27d628b91ea919727d455e487b90f622d202dc8ef10fa016c46549f596d6016c5d349d996d2016c5cb49d193a214444ec4805900a2cd428c89d2900b145c28a89d08fff201428b87fe93e718fc3208b5093cb0c0c47646eb8a5a1baa4f1c8c5060623c24dfc531137d273660c855e937f0c9433049af87160aec38949a790be0c0c42d49a38a32143459b499b8a322ce24c8ca4b0a16288a3a3c74713b6144c5ad49858a2e145451445a78a2e169a4a7cdb3178d252618188ea8e8f0c0c3a348dd86fe309246acb410a2e276a466c4d9124d22be0c981f68f53164c3d44107820e049a43fc10f05e520ae31f8a2e904f18d4119481b8a724342408cc6b203520363578490837711cc0dd480b9016469a38ad011239e1c520e4c9570a1e24b20ddc1c9037600c2405d0c50a364a4a402ca870a3226223ffc515130d1fe62b985750e251fd631a8633247a08ca3f6c09f082d1fae376855e8fc746f444d47e18c9e1f6e20287c78a3243c23e1c50d0a32305a3dfc9910a322a2a3ddc13b04651ede18688328f6321340bd89528f53122431c47a58d6215cc10d449f8ae6127a227c457089e03323cfcefd020d1c3e38789368f37145451247959dfa324a3c8cc1f0a551e2e18488a48f130c245814785805e007c0e8477d88da13122b0c56118ed1de68a484310edd1dde82b929122911dbe23792d28ed31abc31c4767818214fa3b2c46f0c711d86071847e88fb11ec23e83f502a2140a1a0c01f06811d7631985790e26124a3adc9850a1a29fa3acc4d310cd1c4e09187128d4f104c27f80990129199e15f91770d4e199a0c0c40f0302104a3a7c3430e9d1d4695e84928d3f136434f474f87323ffa3a6c941099a24c23a3cbbd0a262802392cf3f067d1c8e08281568e33148c654471796f631ca38ac52d23f91c4e09080308e1f1334493470b8a2e142452547058cb22f1a19fc33f242d11de23b865a8dfb0414093469b8d321a6a33fc67f0dfa2842375c46d0dd51bde26e8ffe8dd7359c26e8afa8d030c4c28f852317c917862f08a0c8c03180430180cc847f068c11f46478c8e1bac34b86810e0a17e42f991751e1a0afc1a28d1308de2b8477e8d888d1740243bb46818d2e1bac323870f0e0a1a04237870b04e61bdc3454711a51a005a37bc653056e) (ReplayFast.packedGroup 6 0x222e65e888b198232fa4ecc0c3115d14de289883e899f133c29b420780ce081c4ec8cf51cda0efc67947598eb221d221fc43f088a246a268c387157e1c4a267c4d1099d27de1cd836b0afa17bc13e832b0471046e06986c90235135674d8c2b18ae135464c480f9a1244ac68748099066201e28b88648fe7014c08347e780a60e6a3e5c80f100e1fcc3f387cb07b220224f6c59513d50b7e4f682e305be370a4f6cdbb1c7d155e71983c31c69019e033855693d742ac1cd49e9805a007c09349e790722c5c42a49e3876a01e2340c2130422082c709455793c6339a189c6810626155c5fe49e399c60efc67249d98416019e03383cd078e3902033c0671c89268e67983bf19e9222e1e683c31b910da649f897906d20912267c959099e24fa356cbf90a262862162c4410589054e4d1888b12ba235c35681528d3f0e8c81644cd899a136426385150d3e1c545e847ab8da61b0c86b47a18f56134c3d047c38cfe27644f187c3159e304c2868a1e93cb4ac41fd8edb0dda47c20dec1bd13dd09d622982750abd278e285851914822b3c52647c38f8628920dec817071a35b44dc804d002e06f404f80c101d20fec77a49e1947e143462049a9a3de3d8495843e3a0963f3c1f1423b84761bda4d2c9a50a32142c4d449a5934a143456549db93b6146428589ec93b72dcc28689e893b318fc056850d0a16287a40dc81b172614344fb49cf937e14c434a843307ea1a744e1c02d02a126264c58509131126fe1a284f88d0b1cdc3a5868521a51c2e3858c390a1a28d24d1c56b12b90f8e22983e323dd263653281471901017e237805f06d614124b0ca890a3226324a8ca590a1a31e2488c98d0a1a2a7246ac63d0c7e2ec2461c1a70b1122d61a9861c91673de404f84550ac5018603082d882930524287851714b5206e28c850b13f920568258f790b7117860e580168adb35f440a44db8c9e28bc26985e0873f28bc51b83a314190c661bd9056846f1dd431c414b8a2e279a02fc46f2422452202dc23700be016c0a588b709b222ca0a5c05b00be131c18c814b00ba22d428c88388633016c458864f117e052c41c918b0632008c4608a570dee0dec1cf850d07ae404445d414b80b647d402f405b8606016c411805e80b70c0c02d883d2316052c0e387f90a32238217fc67f09a6243c285893280b70c0c02d417d82fa1464286891082fb211c285884080b715b4475817d09b61bdc62f837b11ea434c39a82ff0dc62254195805a82fb05f402f48058a26145c49244db80be166c46f417d91d2136c46f405f80be05f48df88b082fb017c0be47dd8ade435a3cfc92d0dd7145c42846e59306145c53e464187161b120bec64f0632052e182885e80bf017c461805f029619044a888050dd6462c01181c70f3e05f43b986e50cde1f723cfc81b0ff2281a375c05f100a2544320814b2316008c375817d0eda1dcc39b866f0f3e1f763ee8b31187a2782375c14b00be1bac32048058b96201240dc9cf0a322c82402c05f12a219040a5918b004605f43b687370f3e201446a89d70656434c29683ab06f647c400d90e70b711bae4e7850d140e1bac592479f8dee0dec869823b13b51b9626e86f700ba08ec469464180be295c5938513139d05f678488c080bf017c53f40b78f3e049a02fca0f0606052c02f918b038e15b43fc86410ca21db43728023103602dc78a832b02f9254604e814a9037317c40d89fe9233111430d405f9232297c181864102962524468894f00be1bda4a7c51311d1206e40d901d1bb5252e1eb901a9277145c50d49198a2e2342469c9a3251520b68f68836829720b44f986510ee61d0432781fb029627cc45c88c3159e23022b6c32f2315052e32781fb13e60c0c4f288ef11ca15b40a548d18c9e4ab23fcd04d102e1fe44f748cd9096471447545b5886e16d224fc56f093d09d629882748b4b17342d243698c7e0da2150c643054116e6229841686db0db42dc48cb88e2431a058c437016122162638b1c8623080c188456b8c922b3a1bec37d0ad61612416c023231520ae02589b89047238c26c88de903b233c26688d08f83246428c884e8823012c0228411044d1de63b783f5201e1de2011c32f00451dd631b89bf24e51d76029839c8e2f0e0c1c0890c8047170401147058c723ca424692308d8f18dc23984710d820b622cdc4d311c90ec62368d670686048432d417d816e2ab40e6851913b102de50485191735008e2e286c7056e07c417a8023016e04fc19f802b004a040c087856520a2069c0be81c90b361c5c5d1896082fb193c3ae84c709d61c5c328876d0e6e0ec44b040b78e0a07240be82b703e20bd429980b70b5e0d3c40e850910451c1615b81f105ea0c742bc813b0f8227ea363c02313c51a364a5850712ad0e8625287688083030c05740238082008c1d0417d86560adc0f882f11f16482c1a6817d01860a321d0c32b056e07c419dc28305e10ad632784c70926090a146c2b703e20bd409d8f2b0d8105f68288775044d052662385131471010602080230656193c0fd814903fe285c0be823794fe230a0a4c4d31282234445c8885126e24ec15a833b029105f682e876d0e9618ec78a908107422ab4633828d1d160a2c11586c6808305f432781fb004601041958237105641743b687370d1a22fc46190d5116d1a36415905d0eda)) (q (ReplayFast.packedGroup 6 0x183402d85c7001d0dd6197815b157e090416c86bf065618dc31a8ad10c4d02861f683e700ae02640508a0f019a09dc54942c7a38e1052120c241058e1c8c195832f09ce194c0684241858e1c8c0ad832b09ce090440042c78e460dd40ad832b065e048c090860d030a0d2c3bb80050ece1ae48a58ecf044a2a242098c1f091e0fb416386cd16711d9e11382a984ee2d7c154472386ea0b540ad832f0656290439185cd031627a40c887670b0218e4083847510551d9e54489e9239206441358a5d0ecd2a2635c914b082d1d9e3b38a8894bb2afc319814d158e012c05f92648e472904391815b14820cac197837514ba034c1c88acc95a30fb44ef47779d3e1dda566c571069606142768adf0322049c56383db020609dc58e4a5d86ea1742520c37502b61fe478685d08eef2a74140800286eb056c19585c706ea1ddc39184c909ca20063f2834b04d62b423bbc32b06960cbc27584cf000a2b443b783ed01a10dd619585c705aa0d2c0e087e506ea1c8e02d800e86eb15dc31c84750e4613b41ba43cb96120aa407a841686eb061456f810700962c8a0e0c2d514820dd20adc32f0656056c2e683cb03820b6431b82bd143a1254861857917422bea0e0c1c1143919ae50783bb0772032c060802f1599070637c815b0ca619ac0e083cb08b60cac1a58801005e1de43bb4801891619ac0e082d502b6171c1e585cd08b60cac1a5863923b61dbc3bbc53d162d19ae19581cc87970cbc0ad85c7065607041e582d90c6e18d415d82bd158e032c0a88a5314ba125450e43cb8cd628721e2d1cd079639d41e28e7287970f041e58e788cd70cac197815b0b9a171c0e081cd06960eb4091845b0cd600bc7ef83b9168a283a335c12102462a943b19091158e1c4c05f80cb07e23b3c52e8a0e838307040ad45798cd649dc3bb44438b82034c1ed8b4d158e01241d7c277044d07360e68aef15ca144c400415b86560cbc22d815b05b218dc0fd8005143a0d2c24a90c3030a10fc6d48dff1ae605860b0815f10a505860b088d082b7056c593437585aa435c09181210af612942bc8edf0186184a0adc2d502b60dd42b8870501a50dd650e832b09d626f457f415b86560cbc5b7815b0ba215c40698053072e2c4c1b58b60833741947fc8375075e093a0adcb6f16d2116c195834b065e048c0c280a50ba2034c585838b091e1c4c0cd900f088637fc6b9815b1bcd110e2218e9b12e9066e2e88ff901a615c40cd8b4596be3b3a0cdc45b0696066c52e83df0a362d140fd843f1cf20f2467f419b8196030400182a90336089a5b7c2d5148228725b4c32b00092d9e28a892e9567394c71582491add23765af88dc94130b7c6ad8ab291bb2d645668281044d15868a58562810b021450441dd83ba2372054c0a924c215822cfc5670b3e41ac2c34b63838e034a1f5c57d0217042c1f54b61849e032c5634b5f817e030430a4aa58c1a15740618aa496bb15f49044b5984ee0aa2533c223141d0436533810c96ab088c03c43658606275a054c0a906c927ee4fd806696332d545ac8c4c8fcb073428b87e4947b120c61f850d14791f963f291b5066e0ce458c4b5b820217ba5acc37f0706309a5aac3810706303a5a6c0d30d92189a1f7c8cb161e2e841f7917e897f05a425f49e78a0234ec28d89e696972d142254b498a1e210a5a2c77b142d1d9e29f876701962b3259fc6330ec61aba59ec55d0c712cee2b08c830a0e324259cce0311d1056e0ad92ac8f6b35f43da4b379a764ab20a9c153126d2cd673e8d01078e39ea599c05b23112cbe8c48085021a2642502c5430abd1ed650287b4965b022404580051a761e1a4dec9bd0edd2c9e02d8af882f73c3457c40d1800a016c447885312ea2564479817b01a12c9605f81fc962f1b3458b4a7d94fa3402565c5cf09d90ae615c86c502162b2a591d0ad255925264b18949117d2c863649208963b389c16f88b0962f10fc73f4b0f805a2b0257fc34b099e13ac0028ad095f700141a5818502ae34ec424851110812bc61a58a4d039a283a570cd01078639ea568c53d0d9a3a02566c2a918c50fc61f8876e959718d41f586c4958f08e40014ac187e22e8255bcc590a2e29ba55ac9f50f36498450a4ab1a2b2145c2848846955b1d8c2ef4aa58afa3b7c30a43eb87d617ba529cad10a010da61b489748a3b185c7458148815302a4644851d18d90d960548c948227294c08983650a3a31d2551c4ad05e91546222855091bb2374625474f89ba1bdc794874e95433fa45354a9d957e157254bc0e908292a4e2d9822695032a04108820b1c292a2679d84c4950f329c1058a28950333741018ce6940f281c6bd4a7f954214344cb4a7d9cfa0f3473b45ab8b562aba4f5c05513d5283e53e8a0f07860f3473c4a7d9cea33ec1e38e72945b10b45164a6b8aee297a530c1bf0ade297a526ccb5194e0f0c69e8001149a056c6c34a5fa33e11dc0184a5da1da093a52dcdad1b5e0f0c6d84a59884a107c6854a57879a0f1c7344a4d9b320f0c6cd4a418aee435a51cc4d910c9289659d888e943f15bc3fa444398022f642218bfa8bc306fc2ca85e0943703042954a198aea165a440c8810a3220d247bc90711ee110c47f4a0f99fa0efc67f4a0d8b62089a504c10d0ef62592503c3d1078e35e221fc43f12ae110448949fd94d6143464549fb85c6) (ReplayFast.packedGroup 6 0xc30640dd9ce633ec1e48e768007034402b90b50b9a00b4195834b065e0b240ff85dd00060b6403086370c6a0aec3f28653158e02fc13b8183202a237435c8ecf1a7600cc0bf85530a02212c07380dd1bf5039e1c180e7147e28c42918a2e82ff1f941a580bf0306098c20b827d02fd039e1c180e681bb369c6f280dd1cc105fe69d817f135a1f7c6d08e4d1bc203746f9417f9b4e38ac6b786b51ca5039e51b8a3f073e09a2039ca6914ca28ec2518a468007034402b802d06560cbc16a9175000601145a24003a16a1f941a5866b00062374216857f049d000e2f3800311b9015e016805700e61832058c3930c8101ce197832b016215c403982d90c6e0aec15e844280e702c42b880730fe5000e1ab800303ce0692058c02d0ba101ce01680730ba21d8c050c39307161b1416c8075891a18e202bc02d0c1a00b45b185d0805b171c0fd807500b6171c1958057038e07140588369005a0f041cd402d865e171c03a805701620da40e2800d06560d2c06880750b8e016c58f8057038202c416981c5038e06e40bf802d012a0d940508edd08aa039a1b2c52d1c2e3a9c77084c4805b109c77683f707f61154016847701cd070653391cf1dda3b7420b852d1dc6157a058c32b01a2171c03a805705ae359c02d8b1f01620cac2e38075065e05fc02b82d70372071c0e286c70382005c1b28ba1251a489c295436581a2171c03a832f02fe015c16b81b9038e07140e080171ace0d9494684130a563b8c4e6436585ae1b1c24984c7038a06e400b837b038e069c36088cb165d070600b837b00b60f5c4b190cb12e1035e1b589b301ae1fac1fd417f81860314309405781a2171c195807500b62c7c1a585c102fe015c0e08365072a0cac3f383c186c228f20e0c36b0fce0e6c16c801b009218dc4d981c11dba13a41218b3483830eac09e841c80af171c0bf832b00ea016c02b81c106cb0b6431b82bd174228f20e0c05702fe01d402d82d50b8e070402584150a99070609381092161015e02b832b065e03442e3807500b605fc35c81c105b20d9407784270c6e08fc15e834b1d9e007c1fd83c109d2090c0a08225043e28221e0d0151c2d0d9602d84170a99070619780570d7205fc06880751eb6452c20b855f13d22c5202bc08f01a2171c0bf832b00ea016c58f834b03820b6415e83650816015c362836907d228f21b2ca0f1dda0eac76e41c182fe03442e3832b00ea016c58f834b065e0d940e0436980b615321b2c4270876016c58f89e907f60da40f5d00f1c2d070650791cf15262c2420b417f80ea03442e3832b02fe07ac0e0426d891e3d6c2b041c18656016c0e082d90c6e0af45d091890f8a1afa0e0c32b00b62c7c19781c102461dbc2478b33116602c420941eb8b82023c4d9836b04da123c0f58f5b0ac509b604782d90d7e15e20f5c48f0e26158c0f58feb044d05fe03a80d10b8e05fc03086f70656016c58f876f0162016c207918882ff034437b85c7065601d402d8b1f0696023c76e817f04da0ae6363849484db048c9138ece82ff1bdc50780b188760da203ac32b0b8e1704058807505a606e47f481c514d60cbc050817f07da28f40f7c3651c4504061e783c119f9039e27482430e463b1c57040a18fca0e540fd834b02b61c8a03ac5c101620cac2e385771fd20cbc0f782d90c6e0aec31380e705720fb408880750b621f941a580a105d2012411382771d8a2cda050c1fb0fca3fa42ee8599069607fc0508e3b0d7204043a4407583f61f947f4834b06f6028403a8fe90c01039e195832f0aee07bc16c86370c4e170405880d10b8e07fc1ca81fb0bba0d2c0ad87e50e4616c415e82bb0b3238ec136801f01ce08e406583ab07e5039e7158e530e9238740738e6084db38ec15d8599014a09b43a441ef8b8202c41958577065e1d9c08587e703dd1da66fe83591cc507be544876903de0f2c506476995120ebc0b447678b8202c42e38a2b0a991d2655987491ca51c8e27482431ced056e38b89f481633fa405886c702b60b4c85841a3831e28120bfc5770c06422c2f7415b81623fa436384950656171c2bb834b065e0b6415d82bd0d7e189c86186c9009228343018ec5202a001459b40b1865e0b5416b81c10656048c0ad860303d61c8c0bf834b01622da40d1472382d2123485842418a86156a0d1c0a51fbe35bc6df8e3b05c621ea058c2d702460cac19782d502b607ac2bb81a50c06171c0e081fb06f605a40bf834b000a068c237848b11a602c433183c105bd05a61e58a89044d056e7f486af216103460ad80d10b8e1832068c32f02b60cac068415b82d2056c16981c5038e0cbc19582410e463f9434d87e503360d2c5338009219a277a391c32b065e056c0dc8169048207140e3834b167e00142e88f0d077a14f40e38185034e08843a889ff0152380a1dec3ed2092488c3c8424183720cac197857716b60fb44ef8abf05a607140dc876882d32874195832f02b6071c12082d703720714169872302d23ca41cc4169a3ca116c24a9057002e11c4239846d02ae03140b487cb077a088c578472380b6171c57c4241865e056c0e381c503720b5c195824104b20dd450e419b833642421bacb3f092909661cc928d0d9215f45b04241838e07140dc82d706563fa42bb8a1d002e4a3436485ef0c0609620adc37504820b640ad8abf0d7e))) (q (q (ReplayFast.packedGroup 6 0xa04598814a8347278428b81a28297052c5b54281933e145c55c427d812a0ef2136c61b049710ec342423789f214c41a390350d29089694b867883df000c02d823703de2344112850d11ce0c0c45d41ef846e07bc001805b03f628aa11bc2371405051618d81451d4108de545805b0656000c6be846f133608141f685ff13e61dbc01e905f0d7e2e841bd84c705b200ac0d38b5b0ca215943b687370b121d1a02cc46f161e35f42bb876505761c4c02c42258cd211bc11b41fb8a6219a4338866083cb22242898834828b08a40a281e4839b15743b24063999638141e680628347142452a419b891e05fa0b0c0d70a56104c07289cc82bb0ff4537415b88be04020acc4d516323a220a9c579080104365038cb081ff114c20b8b1b0a5502164d8850d15ad013e8328ff9005e2d7201ed21b0571000e00185cf010a000c2e58153007a0cbc0868453009e1ae402487d2809f000c07f85cb02a604342298e3106560cbc0d18085007a013c0c786ed0526104c1b5839b003a07140fe829b044d013e002834b209647c4274852d02aa2cdc027809f0736480c1b7810a821b0cac042800301fe172c002803d069606145658adf1b563804956815f02b235d46f4804f0fe23f92042c0030b9e00f400180ff0b96054c1c788cb06f6068c195834b03f604346b38e3108a6460c0a186c70d8a18e424982d90332160426381a70bee179c30784131dc600148f8851b010a231c4b5893f0746198a086c32b0346000c07f85cb007a0dec0a9838f11961ed436386c509260b6426381a7000a25245a5851b021a13fc82483d700b609f2086c10d1381054e01e80ff00060cac1a5832f0b9e172c27d8fdf251a0e5400286c702a61c0424990c30c6a056c2aa86ed02a2452459990ed0c4d056e95690151a75054e00185cf01fe00f42e5839509f61b1c24984eb098e0cac19781a3000a4a347ef8b271696146c0a982d9038a157459041538c6a189c832813d0ef900f600185cb0b9e00f206ec8f90d52240201ec1530346000c195834b065e07ec0cd8005007a037422992b120ca0f1206ec0050336037435c834b044608940ad8e771ade38ac730824b144903760fd8005069603748328429076e00bc5ae8368807b0cac19781a302a6001400180ff03360d2c164815d0d72088c11285b905b2056c15e8da71ade38ac7308151049600f46f2415d83f600141a5815d08a64ac48328a0e82bb07ec002834b02b6369c0e681611ade4ab42ac855502ba283c6f290651fa107368b280a5141e007c7fc415b82b607ea0b0cd6f1b4e05846fd419b83f60d2c0c28acb000a2b7c73b8e01119a4ab41c185131249054e07f832b0696034415c805b0116022405d8b1f0faa060c69d40ff8006173c0a980030b9605fc0cd826d0006068c16b81530b96066c16a832f0656123c0fd8053069600140e68027005e3f7c229856311662ddc0808413166a063c37686bb255a480c2f580ff050232ac3ef83d11cad0a062868886839b04840298f29073238c4018419b82a605fc0a9805305aa068c090848d03363b3c05d8b3d2405066e0a9848f065607ec0d1834b000a066c8c184cf15fe2cd44de84090edd066e195832f0346054c090800303363f7c311848d091e04f4260906514363afa0cdc7b50242014c38986c9070e2d7459341538006173c0cd8153039a01147ad914b0dfa158c27481e79c2e2ac20e6c32b0006054c4f481a306961f940fd8ff90c46283a0cdc1530006068c19589e906962b2c2e7800503f63fe406e914b0789054e0e681a322ea0cac00182d70b9607ec091834b065e079c02d8b1f05d2054c40a90692311054e37b819b0916283c11f84530012054a0f3c1cd0246048416a81e71eb6452c76785630176122c59e41e7834607348ba832b00060b5c0fd82d5069600140f3849101ba11c47fc41e7898e079a0e6c1230346073414082e9a4063b3a140c32b0006173c0e6805b05ae0d2c58f826303f60b540d181e684fb25c44b58ae312f1079e31281e7044e0a040cf81fc839b000c2e7832f039a09f45448af884fb000c2e7832b039a2c7c13181fb0246048416a81a306961ed42ae81e684c7131c7ff84ce839b000c2e7832b03f60cbc44282631512073478a8a1684c70cac00185cf03f62214091812105aa068c1a587b50aba2da40f3c623141e29f45579090834717140014153911e258c48e8381156504060c1856281a3018424a81b9038a2cfa016c1231019000e0688003005a194c2718696805b07ec001c32b0006071c0e28153005a0e541cd8361156100b6195802d0006071c0a980d10ba242d43f2834b0202088c06e8429077504060168003038e03442e890b50202066e8388dd50fd60eea080c32b005a000c0e3819b01a2054c3f282d3038a06e416b834b14ce154c2ac8b2d1562025406a91db09fd037606e810115c1066e195834b00060cbc016819b038e071416981531fca1f940e28a670012071c0d381a2838324dc1d1895c83472ac48668ab482a7000c0e3802d01a2015e8ba85d080070cac197802d00ae173406890b503820b6431b82970fca000c31a82bb072a194c0d1834b06f6054c22380e70e6a3aa455885050a020ba42aa89e68347189c563840907ce0fb40d141c181a2015c00185cd22ea05fe4f487e682a7054c4af40e7a1a634fc4b34003805a) (ReplayFast.packedGroup 6 0x1cdc32784e9004600b428e814913be185c34d81a721a60d84022905106f60ee40ec8a8900f218a4113422b83de001c15b864705de0764022c0450ee61d043b687370292185c3e890d506be0e7c1d18513185d03fe056920301fd02b6901809e808b1944784863f18ca143c618402d800e07bc15b864f008a02b4115846d0e9e0a0426384931c36131c0168fdf04c50a0623682b715ca2ba4399863b1d16069c828812102a218e41bc817c845708ac02284c70f420b840dc81c50d5e0a0424942e1845607bc02284c720a20a064de82fe845702b400380450456069c0e2828107ae0b844c8876f079d0b8618f8e8b0f8108ae0f78007008a02b418f822b0ca21dcc3a0905105020f5c3b787c30f810a0618f86510eda1d2c48a917d0f8108ae18f86510eda1cdc3278ae90e66434c1bd82e10cd502b6056829d02f902b60f78007056e011417781e9015a0fc426381ef03d20adc82887a1005902b60f782b7000e0bbc0f48045015a069c1e0899106ae15a42b38966815b001c0f782b7008a4144090838f02f901160568007008a069c11584c7143a1c5450e822b099a4562115c98513ea0a043cd42098c9e131c5c38ac3103a2e743a6870f0ab60cdc115851b192d02b6056831f000e01140d3864f0486261474589f4834729343c340ad873a191c32780ad04121322056c1ef000e01140d180ac85df485c77e833e815b069c50e82ef0c7e18f4056850918610bbe1b2870a8347273c50e404586ea07bc82882b7000e193c02284a303d207b409c89e90b0234540d184c715be126c1a684b705e5068e5ba8e2303460cdc78a81a2827348848ed8138808b008c1ca800706ea07bc828864f143a129c4f4824309d20ee417785f507ae4b4c2a484a3003201140f6807908b2114406644a7894e2f6c17784d90a1a136a253c31f130a1f0c25386508beb261481d879a86eb0dd41cec3b315610dd60f782b720a2001c3278191016e27a4274801b0b0218e423f834f143902ce2c091a0800f0cac059860f03de001c15ac21908ad001e1ba80b3038a06e430781ef073a0ad40908006856b13540854007816608640f7860f0166069c0dc81c5073a2cfc0118375056a00f41bd85f70472001c18f86510eda1dac39b8ea90b1a259449b88d7128a1c64475400780420d34003439d8c1e0dd4059802303de013c3278023038a0adc7f284e90bce06e41ce45e788a63bcc4d4439d8446088410c864f09d2090c16d8619030a17dc311823900f2105c7798313013e14f43b8920b1c4d0dd619580b3037207141ce837500450e760f7860f0166179c22b832b0739115e0e281b9056e2ab417a82f10afa04ec02086c0873b008c059804f0046193c0dc84e9038a0e7411186230c250dd616b837507324a3422b45e7843202ca292c399251a1b245ae439d9f7a0e7422bc6d716b909061bf8383144502ce01181ef056e414405982410506048c09083bb0a4a0224047862308250a0e15b90510c460644141808f0bce177c3f9804b082d0fde22b86da848302cc0f782b70656414430782410246048426a810b0aba07a419f4241816607bc15b832b20a2008c12085e70c460a0e209840f00963f92120c9e9046b09ac8d040b383de414415b8023048202cc091812121ae1f342ae40b383de090415b832b20a2183c01184a3046a188c2fa81d913d21d740c883f705060bcc76691810cc6131c03c80b28cc727a43ae86630c7a18ec576851518a508d60f6834d05e63a9c70b8a1c834b414409081230aba0adc195846f161e1c4c0f481a5046a19e2120c1ef0c1e0adc19580230bee09040f486788d070cdc40d4679869a0bc2120c1ef20a2090409081230c1e13542ae82b7167e18e2335c31f0c9e19443b58ea916fa2bcc40d83371575198e33f92d1141e189432887730e82264440d89a513b60d4c655833712da39b41e3835e848307bc828802313d21d7412080450c46198a260c34d0981198e32783b909d2184e03c82ee8483183c01186130c46193c2fa84e904822872309c1ef20a2049c95a851b0c1e193c12186128c8300a41cd921a8217157408580308c273aac50a43f79cb23be490f83f705ed183e2f980228c07048c09083688b3300a42b0c58121ad13560208763098304fc63e43f1838a0fc431c87a10d5d0fc677e83f0805b048409180311e5200b21f8c219242d02be6be905f07e21c4a011c1ef056e41640f8802305e217fc30180ae89470adc178905106563e2c1fe447786c216049104443868e3e0a214c4b70935109e084918c883b06e404a8ac10d81100626b89de87fb0bd41fbcecd044d0fbe2ae803121c617bc1f4c60704710f9e31c849506de16021e8c25f19250f3e82b846f07324a341f743c9877616040188639091a486a1e2c6c7002e18e477e8700878311bc3b283bd23b64b4a1decd7d0eca415c77e86d887770e1c871800c871f0a743b2876f242e07a48ed43578b0e1cec3b983570ca10da62ae8639063a07a435741cd9afa07321b2c6511d161db439b906f190a142462743578c7a18fc49c4225856e09ac1f682d903722d6c319904f20923a9c1128c7c82971e7c3b9866f14ea052a1a5c56516b50c6e5d4861a85d30ba430b81fb13e90ba615b82e90cd207ec19f879b03b20c0e2b385a085d31f4450e906f04d61a0a149c4e9069d0a0631e8e8a8297)) (q (ReplayFast.packedGroup 6 0xcc15b89cf0046017c85b802d000200cc4e7805680bf1de4871876e8047000401982b7004500ce01680010066017c329869309ce1de43b782d521c5017e0038af9006600b400082df04a613a4298900f229100ce016800100661734329869309ce415c948805e8067001c57c802d00021dd416f82d904a6071c11884e8805b00040198185005a0cbc15b806b25a201242e685cf0ca64244177845b043e087432384e7091e018c07b843f00d227fa039c82f0faa1fdc3f4881907b22092035c02d056e0004011d051038e008a016c03313be00b401981850246015c2e685cf0ca6424422d8647091e0e647678063087e27fc197806986b20d54736900b141d015e0038af8805b00cc016832f0066061402485cd0b9e42440a1864708b605541cc80a300ae06e410c822305d24a3427d82d30db1015e2e7832f05b20aec1ed8061225e089c8058d128093001c8c4403380662ac2022c9e9016500ce00391752311008e10c82ee8003011416a8001008a17cc0118775006642dc2e84033800e173457c40238002008c016d0b7071d008e0228111065e000415e82b702820aec1ed8023038e47941c786532122088c1ca86470472015c1744023808a0aec15b83db065e04442f98001057a050431a82af0c6e001c1648627005a023c76180d30c0e181405080a51552194c32384c7047205dc02b851b1fc60ba48968069004600cc2f48a2906e20c4469d40339096213442085670589008e03981dd06c9000602282bd056e0aec31b81ff059212040118775161e35f40578185065e0b4c16a80610062131c1ed85f306f6430c05880330092191c22d8227087e0544142921f16b20e5c067861f0eae0704383888107aa01ac3398691023e00041248da4823f047c6a082768733030437d4397830a0f8413b885083831d543ab87370e0e16340e083d285d329344fd88388047011416a80450c6a18dc19782d30c4e008c0304045808a0e5c1cc839d0b9e194c273853102ee191c39082e9088224ec48642e98c361d543ab87370e7227d4174879b0c9214a469f838318050e762f983970ba20e660e38b63246a0b621cbc045072e048409181cc872f0e5c022846f161e0b6482b81c507310e5e02280070b9a071c2e5909116c60b64247834f030a25d4267845b12123a6c7488e0d127e23cc1d187b080af154c0bb4045a2b6015c0038121024601141b483970ca6138c2b643978faa146440c404580ae048c09080450ca6122c27186390aba400468940458be617440228057a2b6015c16c81c70432485c012928d0571015e19782d923ca07140e3822300ae0e3c32990911fca139c323815504722934423850910850e3e0038aa880af0b6410c81c700ae06140a18155022a40043cb87871a661e6208ac2d9038a06e419786c7022a0fba02bc5f300ad0e1e6e790010faa1fdc69987ee86eb06dc0bb43659a7a364400042df8a621bb423e869d09fe289c0a842778bda376211cc55502ed08c682b85310af2410a0a6c3491851046e7ca8ff48143007c00e86070c0a08e41f985ee800f0cbc003400b887e23da003c0070b82001c0e3864f00160adc828832b0142046c3fc814d04ee172c2cb921b0c6615cc14d92d309460f940f69279069a0bcc75381030a021b4c02584c11f1a105c70b91af15be389c217414d800e071c08d87f90142002c15b832b20a2110c0eb82770b96165c58683cb185218cc2b983fd2392087c118829b046e4b4c327814d09d2090c0f28d5b081601e434d429b9372012c004809f081e03048d942778016001c08d817d838e41443fc858f0fe5046e00381c700160cac08d9051201e10840be414d8c66053424f41ef8c66040c8c6814d89da16d45168b29246d046e00582b7000e3ca40e3905100a60e5c053c48d0b1e18e2050c007038e002c8288b630ae201d43fc87f280eb0adc0e39051008b2d8c2b887048017001c02d8b0b16c6002c1c483910d8a071c3fc85710fe60b62005c32b001500b631b86270eea4a740bb400b800e016c2b881c716c62c2c001800b005a01144d78074808b014c2b88b0b16263bc40a68b4c805b0b6431b83b30c4e008e30290ec8017001c0e3805b0ae22d8c58580a1000e071c02d8b6300062c4c778800b05b2014c1f4811a8017016c00381c716c62c4c1ed8ef10cfa172c2b880030c9e18dc3138b4d06d6014c024822702a205040bb82771d8a49a41a48693014e13ac16f87cf1071001e01185c50656001c0f782b7004600b4022800b0536009c2cc429b85360484091816d056e0bfc017820886bf482c17842ff856e00c40f4833a8537232c1ab416d856e17f42fd829d0f2a46b4066829b089e104c20786b901320e1c01886c102d9002e01181ef000e00b402282ff1c62114c15b800b06be066c4f4819108ee279217fc045004600b400381ef15960bfc005c2b706ca41441ab835f038a4394794800a86cb27a40c8817f08ee109c4dc804b024d0d7e15b835721ca06021abd0510f2a1b0218fc2b70bfa17ec1d991ad0302113c17fc0190c810b86227840e808b00b40f78045000e08aa140c1e9242d08ae15b82ef03d2082410c90508413048c09083c8808b008c01680070c9e011426384c908a608ac1044045804600b4003864f09d20114229822b04c7480c080422b869e1a22022c1ef000e08ac18f86510eda) (ReplayFast.packedGroup 6 0x110c8ba8e55089a07ec2e6864721220cbc0dc81c50442088c4fb80b1082e439c03183591c4502c673680af94ae268a051c32f00020fac05186370c6a0b54313808f07da1afc55840a3809e173c00085cd0146006490d8abf22ea0e6a051c04f0ca6173c00080a309ce02bc090812309162a7431c40af809e000c32984e70286173c00085cd007a0b6408a837b034e055432380af11d623b445888e50c960252057ca490b1a1cd439b86e30eaa293c0f2814516622362051c003009e00040fd8073a2ea2ac2027c32b009d0196226841280af0a2c479404f80020194001832f056e02c402b804f00e6172c05181b9038a1e54320800c8147000c15b800120a2128c0f48139016e27a408d407380ca000c0278057016200040bd82b50505013e02780570162001c039800f065e028c00040738b9602c2027c04f00ae0004058806500060cbc00390510b96071407f800e809f015c0278001000e01ca051c4e902fe2052027c057000202c40328003056e0cbc00390510b9606e40e28fe50c82013c27485e704fa061427482430a7a044c74a8e1111e61ec449f83a31211015e03280570146048c09080010006042c19782b704120eec01380ae8147015c09181210002019400180b1056e001c1b481111c622094283882880af028c236806500060adc00390510166359c66680570372115c1e88155030a1c0410a808900821f54401859d097d028e06a82d700ca000c06a80a3043200040dc810b1196160415b833e81ab028c0328003065e035482840a380ca000c15b80a30242048c26a836881470194051411f93e214345bf411b80a620aa02bc0010216015a058c06501621832085c1c70ff102c6000817b0ba101d600182b720a202c40dc81c5155a097c552407384d628f2032c32f000201940398075023617cc08f810b063d047e00082b70be6435c09182d707761fe42c0802702d9046e03a8073056e110c00080650be6035408580b700a6012c20b83f70829042e2e5806481ab0adc000812105ae485c3fc80d183d2082204fd23d05e901d603982b70002019482885cb0372071404f80750be61e5400680290ac2190204fc5f306c20ef42c0864101a901d60399051038a01942e582b7000217cc04f807509ca3f94323813716aa00244dc90e3082901d603a8000813f172c00085f3045501ce003806500e6047c007806500e617ec000829d08da027c090812305aa0eec31c91810be60a6c2479192813f01940398001023e06142e5846d000e17cc04f803380660b6204fc2bb013e1afa039c00700e6112a04fc3db070d01ce032800100e60a4c274811a80e7019400084530b96001c323809f0be614c49149149031e1bb492c841706f601ca04fc00101a20b5c08d848f0b72042c017809e823717cc344410b8be62792068ce310d7e0b640dc815880cb0cbc032400d8bbe00c408591db06de0032032c001023601940be81dd042e08141b08d8501a20d5a10bc1dd03df001c51e41dd800e0774032417d80ca046c00081c70ff205ec82883b313d205f414d859682fb27a41c887f303de049a032c0650ba2000400387f9001e046c15b800102f641443fc89e9046e3b5431c817d0535077662f829d1381070678583da834b0fec76d87ea813f1ae4584804b044e2c9404f41598d8e1afc465814302aa1bba08dc5d10002001c0e387f902b2046c007417b838e1fe45b1857116160e241c88107034a0b620acc001038e1fe40ac817a834b18d436283910b2d05ee003800e82b300040e387f909d2001c1a78a3c823f3fd42fe834880eb13a41f1407392c625ac49f84b501cd01a610b835f1d9d0126919861080470e54323845b15be13b40ac40018656008c0008003056e01cc0348049016600b40f6806b8ca60d341d382f280d3000400180730b9a008c15b806900d6017c03a81c5016d01d60118001000601cc15b806900d6017c2e684a303d207b44f485810c720d34063808280d7000c15b90510372071410c807505ea18e4753837880d30004039802300d20b5c08880030b9e0adc19784a303da01ac1a682f302061302088c00308de35f458781210d820692034c00100060adc03985cd20a201a40d3821905e20ccc55a40d1856e064409c40b380060adc910847520a206e40e380b10f2a476c5d040b18006361482881c5056e115c13881ed02762f3204ac3a30b3d01d604a804123cd01ce003854d0093012401180010242048c0398003056e017a039cd7d000610740d24049804611bc000800320a201a424a81c702a500b600182d70945008e0168049004642d450e4023804600b60248f0d00ea00040018049065e0adc0038073005a1d3c57c40af85fe000a016c46d005a3452050c2b720a206e40e381c5078901d6000800300920adc003807500d21d3c86b8121024615f42bf90f51dbe14fc3178af8808b173415b81910089012600080490142173c30640a1815e0b5c0008003015e028415b84a303da48f45e640af8002028e0019051056e086419d40a18142001c2e791888143000403481230006048426a855d00060adc197833f00d707a40f68ac680d3000c197807520a206e40e280d10a4a096202bc2b720a200ce0dc83e6805b071c2b985750e264142000c02d143a00b4000800702f500b60038001216a317c2a64023800e1532000c001005a)))) (q (q (q (ReplayFast.packedGroup 6 0x406b863908e2044435889d9067d04460348023056e035c31c836d0b2d035e01180d700d1043e03a806900460adc01680a5069e2c441b6856f05ae165a07bcb0b0d62034a06dc0011fb5035e00087f4814b008c15b8069091600040528b110bb5029603480010242008c09f848b056e08ca034c32b00d217e408740698002176c07b80a501ae035406d802d01ae02942ff806913bd036e55f813081af03dc06b80a5069e126c29a802d0bfe182c7cd807500d2036c012802908fd036e22680650d6e158a052c32f014a036c50e80d701ee00041a7811081b7008c07b80a501ae18cc82882b700020cfc79f8055092d029608a8a1d01ee036c052846f08e6055c2388023022a061406b90510d62133c08dc7cf0f0d045608a80d7069e2ac208ac10f0b7a182406b80f708e211cc06a86b10176056a087c02301ee18cc15b8001021e17f408a80d4821f043c0034115915e0cfa087c0f70c66008c15b800101aa06fc19f81151e32043c6c4411181aa1e143b040d789d60cbc00080d7022217e42ed40d7822217fc06b8023022217fc4e780010b7a0a9430480d5056e3bbc2ca84e9033a178405d87cb0f92060c22f803c8223035407b811109d1045631982b700020cfc13f81f68223008c15b800108e6175c2ec81bf0bfa07dc90b410b8aa611341a3866081ef0cbc07b80230216035415b800101c6485c08881711b11044e4f1864682230adc31c85ad05e9042e07b80d5065e008c15b800101c6174c2fe80ff915e485a07cc0010b6e47e207bc023056e18e42c880d481af01a427440d5a0a2008a068c0c50c2102de4cb8a8d012629ca059c62301ee1b2a054d1c3014746fc70c40a1832e4032048c6070c0a0332043c087061a2efa043c001134d021632581db1e5e45ca011c0012386016c2ff802280eb00042ed406b93f22582034d055037901661b591d8809f00042eb40458a0e262a01bc9890a1a145c54740338bc6260a016c0010bb1008e001800100b6470a003c0010ba5000e00085f30bb1000619580010b8e000c019802d000e1f1400082b703e20bd409d85c1065e001c1468037094607c41fe84430c121714066817f1d8a03d41e59237004500de0918702806700040168003056e0cbc0039051037207141468aa101761f543f487f7105e060c6c94003800600b41d98037000e00cc0074037800600b40038c5f147900ce001802d000e317c4e0402d8002171c003804f065e011401b82ad008a11bc02c823f1afa00b401b812102461dbc01986c506c205ba02cc045006e0164000404f806e003a022c007138200de0278045000200dc15b81f105e20bd41998007067e4a0431985650aee49cc282850107ae146c55b843512e1013e0f78045806e0adc00081f105ea17040038ea7008a1d942378d7d229215dc1bc8505247a0ae494d840d12e22ed44b14045800e00dc00082b703e20bd42e0832f067e485c91e86330aca15ec2bb80250036414437f84950e22069c263837b01ae01140b08453023e12e40ae808513fa258c2c5862d0e6a31c40978c8c808b110c2e280650122047c25c804512c6162c39f86d104a20212022cc9f15b6328c1458aaa806f000c3498007098500ce00084a5074218e40dc89d0805b1704000400d807a0032000c32b000100364fd88b08003013c000803700060adc0068033005a07b485a806b13bd00360278f0d0065000601b8003056e0cbc02780330b9e42d42e6800100ea41440dc81c50f2a2afc006403d81620d640314037809e00cc85a8f0d0766277a019c32b006e00cc0348087008a00f2043c04f056e0cbc2e680010242034490b4069808a013c01985cf006e000455f80a10079011601b804f0b9e183402785cd0066173c32984e3056e00dc1778237043201148284033809e194c01984e7000605dc2988ab1006700dc001804f0ca601a4019804f0ca6122c2e6819b0246000419791750b9e2a2416b82d5041218e41dd819f053605a4113822d017e01bc3f640699a8e05da019c001009e173435f86c7006500de01b8087007b42dc02740378002021c02780a30b9e0adc55f8603009e028c2e78001010e2afc19783eb077200dc15b85cd20a200f437f86c7034e06e40e2837b098e18e413e80690aca088410c853d05e20ccc905834d0196118405486ad062602cc2c4873516fa27fc3a886dd1d524652059c185119a2b245c6828b1bf102a605989ff0b121cf439887351d5202a45218513148e29b40978a5081532df43a880a9232a25443d88550816714f40c288cd16763342043c00101460cbc02785cf0ca6138c1128ab0806f013c329808709ce021c02780a30b9e0adc0008abf0c06013c05185cf0002021c55f84810b9a191c84882b708860cbc1f585dd03fe0b24828803d0d8e069c110821904461b04845837b0c720bd417880f90aca3a9c82789ff0166061405b803722aa0f8205bc5890e6e1d54346828b0c3611144d5850d15a502ce0c288cd016e00dc06a8bb714022db45d78bc5028e02ca01bcdef1be233246ca8f5f006e1a3c08e40d585162b542838ad8816f2e0464e898d18d202ce1d18dd6810f013c2e686472122028c15b84430b9e0cbc16d80010a8a45d472a844d030210cc06680cf016641440c58191247a2a241e58417111602c47bc809900c60fbc07c80868167000402780a3056e) (ReplayFast.packedGroup 6 0x159c042411583424aaa03ac57b00e9044e2e585a481fb11c407e411180a21042087c0bb0d4d043606d81d4821315c412e410183c619ec33b408793864752027c46f009e054c04340a7a44211d405340f9914e0c2447740d58a2a1012069c519080903463c588ec8167034c2b8839307161b0c1b484730c7102b6269859b06122272055c3a31af1029e17584c4814b18fc31e878911a902863198826813311b41c5918d07260e2c3d54087809e415a03ac2c1054d01ae6b3834308da1374055918d0249016641a85171105013e055877880770fb401d824f08721a5201ec3ed049e2d7c216852a800f0cbc0438007007a0474828403d865600f400380590c9e000402785970ae6034c0038075222200bc03580a10c9e000c04c84ed05360f7c28d812d0ef502662dc89e5015a006c1d54075809e165c003806b00ea127c753842122b501d60358007009e034c32785970ae613b48ec901122b501ae02780870002165c3fa80a080b30c34411404f80d6021c0278099000e0adc327800300b20e241c880a1024e04248c6807509d90166778805922b611d45d0406b810e013c04c864f007a001c27480a50c9e000c035811e814341440434099a4be00f203ac39108a602b42c7841324420692035c45304c5013e003806b010d00f61958007000200f451c8860807b001c3278003000200f4069804f00ea0284224803708a616e4056801b01320eac2748100814300043ff403d800e021c01e80a1014a193c15b80030002112401b84530b1e48842748262814b48d482840a18002497203ac00120ba052c372403d8c9e00042ec832b007a188c3278001000e112401b905b07da13a4209852b01ca412a035c10f20a1013e327800300022a5428b8998807b021c2b88007162648245109050800f00f46a88007007a490c091812101a61fe42cb86d3065635f418687c8800f00f43278087005e490c091812101a61fe4001800100fa165c2b985750da60c5c0038edf01760cac0208d7d0f921f2c3ec86f708ba0cdc507403d865600f4043856f0ff20adc3829050807b021c1c5802f0ff20adc03590510ef200f4027830d1035013e000864f009e1d6433f404f800241743b58ea90f7e49ac84a91d90a36410c027406b810e000487b87f921860e2c01782b70c9e15c47fc90d70bb24144247862300d60c3446f883d10fa23842cd8093021901ae000864f00d61d64430406b80023aac28d855b00d5013e34189da800f0adc00086d3000e010486e403d8b1e435a017c64f0006000490988f4804721b418688ea801f1ffc1868a12800f067c36980c303ed000e19580070b62000a003c32f000617e403a80070006003c0178023056e072c2b78a61020e022c04480bb030600f456f84ed023500f60118003000e15bc15b806909ad00be01182b700021f7423680db024600ba007c0030bf200042ed800700460adc00187dd0ade045406a40038002000c007819323f1003e007800300020354016c19123f1003e001800700460adc86b846d033e03e2001c00f05ae003c01e80030046001c01685fb0bfa0adc02783b3235a0adc17a813b024e006402982e0809f00f40078a1d000e403c0f3403d865e013c011800718be0614001829d001e048c09082b721ae00b42fd80010ff21b4c05d82a30f923dcc18b87cb08ba029c01e4069a40a0bd2007c32f001e001c03483b313be135c003406980d203540038001014a1e1401182b70be62a8c05040a5801e13b400383b301aa0004003804700d217cc0df81cb0046055405280250052022405d8e310f9643d47d68183034501a6007800700d20ecc20040698002174c06a802300d2001a052c7a504be086a034c2b705e20bd41a3813b240a1e942b880d0801f0cbc003846d00460adc86b800101aa066400781d1005f02f4857400f800e11b401182b721ae164c24a4007865601a416b8023000e17f403482b70002003c4f48191022207dc2de85ad0b6618e40838f7309d2191c76a8019069e28743f9844f00f1003e003800f0ff217e4027400f800e17e403480070bfa000400781f7004e00bc785848b091a0cbc50c92d1014a06147b98625016502962fe80010bf63dcc24d86b30225003e01182b700d2048490b400780d20b5c1978007000202940078449023f0c3421740a5800e0a4c0348023023e0adc00380a5025e04744f48ed50c7205fc14d412f93d215dc11a411f800e287401182b7014a04442ff8069000e27a44e78ed50b6d04762b781158fe6165a088c02300d20adc04f410f8ae21fcc06940a5804601a40038191056e0004052921501af48f417940a580d2000401182b7014a04240818232814b008c15b9216800f0cbc003405f811a022405d80c30dd1001e034812300460adc00080a5021e017c00380d7022218cc3928023056e01a40038341021e035c08a8687014a04442468633054e486c38941158bfe001a088c023056e124460d84d081af008c15b8069000e043c05280d70c66123452581f3067d035e003810f004601a40918121056e15b432d4007800e017e01180a500d2048415b80d700be0d04588846f091a03dc08886b10f461e3c3de87870f5a0f643cc411180d2048401182b7014a035c02f8b11091a354206bd2c9097a205c522405f80d2048c0908023056e035c0e6805e81af01a40908023056e)) (q (ReplayFast.packedGroup 6 0x5164a98507128d04be47c8929124a2484496816d1261046e02785c70b9e160c06f811b075a04bc28885290e6e1d540a290bb178105164ad817b12ad04be0978b9517322e6c0b68b90825f246c487811f123d046e4a98511122d037e23781452092413c31a8c1f25023b2417980391e09032632490d520d62b3a063c2930905013e0078001009e01ae497851721e1013e0078001009e0694063823b129a25c462f91e30dee0dec1a18d6700d625ac69f90cb0e6a13c408d406b800201aa063c1a5009e1bdc1bd800118be478c26e800f018e25ac2b386431a7e1cd4754872d212a469c88083030666146c16840c7801e000402781a5068611b426e812f047603f40be894c809f013c15f80c9068a0cb41799281018e397419440c9809e003c00081a523c6032406f8179000225c44b5893f038e191400082e50a36195c3c08739159e2b9a0bcc0010b0643c42868519129a1014229803881bf013c00091e303620326007893f0c8a0afc0f889bb23fe0c74199923d0c6615dc24a897106f605e432c404f801e00040d28583009e037c4b581c5038e11bc06489ce838b003c0e285f312e907162b38001001e071c000846f0d46073206fc00f01be00040e340df83e211bc27c927325020c9417a404f801e000449f81a523c607144b580df12e206c4027894d0a46142c8d38405033f1dfc2298684809f00044b886450b062b9c0278acf08a6067a06fc001001e07444ba81c70002074c06f833083a70004202851910a5074600091e3001e07444a6852304d20e8c57341d18002159c0e881cd839a10120e8c46f23c64124573851b074609a20e2c5c5001e00040e289710ad225d40e884050002478c007897112ea07c449f864503a60ccc0ad41d3a33a298a0e8c001039b430457341c7929a143487841c58aee07c406382f7241618020dec4bb16e106e61c082dd0a5106c62c185d0834b003c225406b824a0b0c081806a82f71cd439b8ea90eaa05ea0d0c2cb1e61067e3428742831f063c39e41998e6e1c6c2c682cf090d065e3a98b30823f047c0cac7410e721e0c3ab817a82ff05fc48c4193859a19b20c7c71d090d06061b38d3e82ff2cac2b5417b916a42520b6c4450a424aca0acc44524cd05168248021183e1272098c001066104b62378a52817b02f4086406586aa3dfa007c5830c9e019400780270032009409681d102622b7409bc12720a104c6007812d0b06193c09b81311c62176a09bc7b5001d04b6007864f00020cf208bc1b118a904062378116815b141c289884680d707c417a402f8a1e083a007c12d00d6000409b8101001e282c11d84ae801f01940008137005e18ec3278145001e2e1c056414591ca000415b814509a6237a0a2c87d10be18ec82e90a30eda23bc286873711ce04e423785ba825b01ac000813702020c340a28807000208ec096414580020c3409b8807061a0004433814509a621820a2c06500020c3409b802f0b0641743b685190a1a1cdc3a5814510d209cc00088570656414442e81590ede21c41eb86f0827321f442f917311d904060358001026e253c186851310d501b61a2866680d705b4036864f21e22b7428c8517080a1f8c26e83431ace01ac07e81250d8642e2036c06d0c9e43c40b68add00ca160c28c85170a1a10143f188e708de032409c817b08de21f4328876d022e2252036c3090c9e43c40b68add0b06146428b850d080a1f8c44f846f019204e403640c98a5e1dd44df81fb24e6111c75385f9052a0bd2036c309113a18fc32887730e82193c87885170fc6143444f8519080a05b456e858323c629d444982bf019203e40369157159e03440f8809e81930afc237852f1e2a4124080803906aa0d4c1788553019209ba0bec50b0809045e39b81f5022e4422056c0010dca19443b6873700ca388c05685171342472c85e40ad8ca21db439b800100ca160c55e9173214642f45d280ad06f615dc8668ef302fa03a436f905082fb433412d802082f718ec5d941718a2644d20b7c1d905e905a62d18333095207648434065865e01920a9c2b7004a01046c4406580ca0c2a056cba7061a2a42052c0270032074a032c09d0002193c2c18ae721e20cf405680a50b8a07c401581730fc205bc03291e302d21db43b9876b0cde3aa413680f902a6145c3f141538c76193c57380ad21e215dc18e86370cb23aac30e851b06a641242574065a5ae182430585ff25560a64066844d0136019420b82611ad60dac8cc846f0eea42c2052c0010c9e2b9c05685830ba20294068829f0ace04c40b7817123c6417478a8eab0eda1dcc199851b0e6e1d048f791f10b4213a40ec82f723ce3b6491e849502a6089a0b8c64f067a17f42fd82750be61adc07c8065180a16e20b7c00102db193c8788513259905a68c88b6481070d340414165868a45da0b0c42f061211e20aec08d09e500ae01582c10501056e32c824504961dfa06fce3108a60fb4209809b01bd00e623780391de5056623783ed032a2e841bd802b069616120aac3ed02c9054e1bd88c2808b2444289804482970a8c6ae4147813a0cc2098c1310fc200040a2c8e1061a218a09fc1ed075d04e60568ae6826304c40008519026f1edc41e400f8002003a098c64f0f8d04be2bb86d4825b1434434411f8ace1d1208ec93b0a9e210a06ec71701b9046e75491a6810b) (ReplayFast.packedGroup 6 0x4142010c02f0066038401088e911fe255c492828f1e01008621781c90042143c47c4021851e160c2228c510c4203741c1875511061cdc36784850b0e3a740a485650452141c010892281c300cc0058448806700e4017800b0b0600cc2ea81630b06191c15b843d01be1d542898851138e20d2019c00b005e00e401982b70b0604044248957111203844a9850d128609cc2379051062a41e43894101801600cc15b843d0a6e079414380df0dea1d544e3897707c20d6c19b832b11b1037e39b85870a0e144c2b28765108d00ce43585830a2601144ca8273006500e6017800b0072040406f812c8273160c32388e5027223b432487350ace06e41d1872d11c2168c105842319b5051643e830710f1037e00580df024104c647288f5027223b432285210e6a159c1d18ea90e3e1cb40b48f7e825b3c342c1812d0c8e170c005886710de02563248094825b3c342e1800b10ce218443b886f0c8a025201cc00b00720406080842f060e11e2080c7fd024100e600581210072037e28980b4807300e400584190242160c32380df088a216442b85071d4621a4080875481bf002c42f4039805e3c340058419054a04842c181cf01be00e4147830713ba225c7148445183e3b247124039801600e420c40df8016048428885070b0604b443180df10d10486379886a816b20f41838836814f1b8446f4033830a0a943fd8ded0a2600ca017c00b034e029c32985c3016a414407384df005e11240d68888805f11240d6802e81cf0adc32984e701af035c090822f1e16485a05ac00b01cd029e05a865300160a940d385830c8e175405382b7065641447b9819b068204c42738145076616ac30483470bfe46b40ac80cd152e116a097c19101af035c90a809e816b002c0d38583025e02d40d5412f8016069c2c1812f016b0adc8288653033617541a0813109ce051405a86df02ba105c50e415d858e116a0acc1850162018c10687fa828b0bcc17885ad240904c6389822f062904be2c18170825b21cc435886102b221c208fce1f04263362087c0e9021d045e6f5820b1989043e340862b19a503a610682030422337a073c11710ae06bc43c40a78b0605c40d5400b8002002c19e85c70016030c2e780c50c22002c0478025011a0004053832d0bde18d40738147242d039e10c821d02b9029e2e3800b0b9e04c406280c319aa1852027c2c31f8900561f690490a0618cc31b92810ce20bca005c04f002a42d400585cf0b06029c7868647039205242b480e7124a14241c189431296432a073c50f0a0e1114491901b07ae46aa053c04f001600542e390b50b9e039c0e4869b021e0e0c05340e7a16a173c236881f06f6039c39a8ea90e5e03a40878179120a242c4058902821f039c39b87550e6a3aa4087811f02f6469c038854711d1047e48c895a821f254c4b3844504a903a64bb868d12de202c4b440a7900a210a00ac0a7009e005400591750b06191c2e38653098e01b40008145023e159c087889b1242233c0748922823f173c03685c7046d03a623482b30c921a7a064c7390ad5005602780a70b9e002c2e385830c8e000409780c901d2047c0d8800102fe0054450411f926a141c499401582fe179400a40e985f22552064c4ef019206c407488a102fe2272074c015126a144c42240158ad219240bf856b012a1ecc3d787430e720b2c0d481b30e6e1d2c3af875701ce0df4235801524e903264aa8513109d029e005804f0b9e029c32985c709c603a447188ef11be239406488ec81d303a4096811f12720684490411f828a047c34b4145828a24a2096c907127a24b44b780c912d103a64b9890b12ee24c44b680e921a9046e940812c814f013c2e7812f014e00e646f88e911ea00e447240a78df2171c053811b0a2605f44ad411b90aa047c42240e98e6a05ec39689730ad62502053c96d12a624e401cc521088a1914231400b809e046c0058f0d0b8e2ac429c8205203619844089065014d002e027802b0b06046c32385c70ca6131c2e780010016120427380910dd600e4074810f870634fc28487350ace24cc44f84670c92064c0c740e9890207ec08e403987060004452893908ce14240cc89470eaa14c485d861b122e10ec01c400b809e00ac2c1811b0c8e171c329816d001645d404889290ace01cc29890c1121a042c01cc3ed021d002e027811b0ca6139c2e384c70b9e06c40e292d90b06191c49a83a30c92194c27384c700160dec1c0891301d21972005c46f0ace160c69f81810e6a10ec005872d0072413c2d192810fe205ba0e2c5830c8e111428885130a0e211c2c18647038a0dec0c083a31089071632e884101d33bcc86680e91d9106c64a98513109905b602785cf125a45d4097c9570a26214208dc04f0b9e046c85a85c71e1a1f440b681c9025e06c41c18698836334fc287817b11d105b649288f9125a24c422280712566141c38b851b0402248a08dc04f0b9e000408d85c702d9063e0c78d3e82db0514375899d034205b444a811f112d068647288fb02f609ea0b6c6430ace119c28b816d11be0e0c0d0809482db047c41f41458a2e2132097c50f12b5046e02785cf0236194c2e384e311f224a4490892d11c6047c498411b809e171c2e7812f023605b40a2417d823e24d20b6c16d02f323f428388fe82db1a34366875104d24acc1d184451269))) (q (q (ReplayFast.packedGroup 6 0x362a00ac015064500c60088058805718cc2b986c30f7600c200ac80f078e0f3474340118022027400a401984fe020a00ac0150b96006200ac019007a005400c85cd00222b9c0e1805709d200ec19685af005614d414c80692556098404d8f7d027e0332034c34f0122042422a80d88077170430685c10ae200ec4e48a3c80bb21fc31c4057802a173400885c100ba070c148838d00d227bc8268113098e18d402b833300d6478c196810b046e105c2078fcf07f610c42af40578cce015a035d0951e2a1e0449f80c912e10176068896a80af0bc4179821d020604440924019801600541d29175124d005600a8019007b17343ed4019802a002c5744015802a173427584cf00d20584094818512b2046403a8d9f105a2baa008c0190022015c01e864f0032002c1b9801115ba01b43f184e9069e14240444011807a193c87880d3007a193c005837315ba00442e581728023017401e800b06e6193c87891e30c762b74286851701121f8c1c6801101f2025403b405d807a002c1b9864f15ba131c03487e309b22b9a01ec03d00322b7402291750097145c025403d813e170401e40578d56051a01ec019013e173401e8057080a2d9c26e80990ded015e03584dd00b900f604f85cb013e170400c809f0b9a00f402b80c7125d015e04f85cd007a24fc4478975125e25ac57384e904860e8c06a807b0552015c737407ba4fe3754047403d813e172c04f85c1007a027c036c33100da059410c80b2807b00648ba893f15ce478c4ba888f12d6328401e8b31032e1d5c19983370e7206f403d81d922ed00f600c9175013e2b9c49f896b1942478c878850d0a322534202803d17922b3c04687430a361d2c60e9042813f027c0058926813f002c00c917512c500f62b8803c812b19443b9866f0635023e8c1840e811b19148d39263159d01d656f84ed125e0614878812917d223ca00cc01900ea4b3200cc07500322562044c8e70612227a03bc5c101a101d600c89c480d303f425e81bb2591017e7108211040633d471a8043215235a41248e4e8033006402cc0950241012e0508864804f002c2e785c907510086034833e8033173400ac00b1491004e08b82030422331a007ca83149a263a005c583001e002c00a80210026009c00c910506561fdc001883110060104197833702961fa2009c021065e004c02f805900420adc00a800b001e160c03a832b1e56012c03b8089009a015404784750a5a385c753841b0989022615b8fb9021a01cc17a407780420adc00780150aee488451e404b801e005401082b700b2017c00980751e56414404480770096014c047832b03d501de02f8021056e0164009807520a2064452f812700ee04ec92340898b06002c010805900be004c03a90510322003c00a82b7111e3cac19580030aee2a849108d1508061fcc0258a7f00e606b449782f30112487448e8385023d01d615b83b0802700841978015001e008402f8059056e002c2c18075125e0234071921700263cfc02680890a95023e49789b90a9502360078015001600842c182b720a2027c03b804b00a61534044c5b90bb501de01090510b5a041a03ac015001e002c03b805f00420adc2c1832b03ae01d4071878504e6485c0098f3f009a26e48c44075856e414403a83410e2501de2c1800b002a017c2f885da80e718cc15b92050851017e0058583002a175a02cc015034900a623680bd215d00860058add002b00540128019004e002c2c180210052441409b40299e1a009c15b80c3004a4a6490b4021802a02ec005801900ee0314061808900520094013808b0b0602940108059216a194c27183b5073604ac3d380a70706017c2e181f7021e3fac0d1405f814a02ec00c80770186017c15581450fae047a02cc0210b06002c00a80a50176006403b8089004a022c02c812b031202d42f48211194d0166786800b002a35f405680210b06029405d801900ee031406180270a7601642e181f70c4a043a02cc0a5018602ec0478089011a017c20c82ab028a1f5c6ee82891ab213d47144021802a002c3c640158016160c01090b50ca6138c03980dd01fe00e42e18015065e0cac28b8059035a038200ac02100e642d42c1800b0ca6138c07f80390b860374496832f0656160c44188e3119e06b4316892b002a047207fc0210ca6037427180a10a2e02d2070c583023a20d441d8851002a0a24126884e81bb002c01090b50ca6138c06e85c310ca218443783831a7e1cd439688670746192413c401586c2005206ec021216a002c2c185d501ba037e15b85a90b620cfa06ec0210ca6002c27188650a2e011200ac0150aa60552039c073004100e619780388143226c18388e28043008419780a100160482056c869113e0c1c47340a1801602562898045816a20ca01cc2b7025e0b64019c0e3005f485c78c8d88804300bc0058039056e008432985c30066011427389250a12250c91080a100cb0cac1d340458b863c3447f8935012a254a019c0330a262d22019c02f00720084022800b0b063c34019806501ba0ffa019c5c3056e17f401980e301fd019615b80df0efe079414380ad24f6019493e40ad856e037c37a835b06660adc179811b015903760108039005e01147868653098e170c00585830262424409c850704e6239a022c00b08923c342e1800b0b060114139803381ce) (ReplayFast.packedGroup 6 0x11c7b99050802b008c00380150c12360c270802f0eea067430580cd01d614c43308363005a18c434985bf065616c42e390b10c8e11ec01a919900ed00d610391a8805f360c00a86090c1614c42ff86612452113434e8321010500b607880f5245100560118531002a48a46c19233089a18c408e4015802a00b401185310c6201740bb402d8eea14c400a92b523a6403c1d5914900ae04a200ac0070a62005403d8176802b13e4017805b1b0614c432a85450306030406780f301d6039400b877523ae04f4011863109c242440248647258217740fd8669065a0e5431c80b1111600542ea832b03fe00b419385eb0a0500b60ba84ef006a13f41a88067005a296420f8a5b1aee33c41238406805b0d4429387270e561a8405c82651bc600b48758da280cf05d421284a10a4e38b439482651ec633c41ae83c719d900d60408a330a4e1ca4393872b0cea1c3405c826704ca019c0168cf124de078401a8e5b031a33ba02dc0f116b213e41968ff6805f14c401181770656173401740538b9a00aa007c06d15ba132c78680691152021c0078a711141003e03488a900da216404488a3010e10ec45684cb09c60b9c28d82a1114a225c0078441113203f403c837b00b6150c833846f00a6141482783d72196229a02dc8ad114601a4454806d10b2146c15088a50f260304300805b114d01e603c849120d23c42044c0870876132c03488a90b7e225c22284411142226427182e70ac60e3425e80fd1c963f2c03c408780d222a4456889d0c8a021c046406d80da02242e388a4811301b42658f0d115a190c44b8069115202244508445011b2774231406d80da22aa045c08907ba2282044c06d1156021e8ba84ca8107021c7e8407b865601d40154077821e46a203ac5cf004501ce271802280db193c011402b800e00ba011c02b004501ae46082fb11d9010602088c480b7001c41b85131142177426588370a1a227c44a823b113a224402d864d115618c4456833907ba22840ad8659033e22a2034c0071122008c17e85cf10b1019619782a4805f2754017405f8872197c72f405d865604a2029c0530116041435e900e80b312ac345404f885e001c2d3804f05f611e2027c0070b4e00041808448804b1734012404d800e22e4433830111c9012e2048eb9026a116c7ef8395251a4384833402b800200aa020c8a905f623c201fc01d254900ce01988df000e1b9a019c007000200cc01f8a7880670004019830110c100ce0038001007e29ea017c89103be2162016ccad1abe0f1c6b1402b800e02a2014c07d003604f2013c32b00060cbc2df82d9055e009c2ff885b10e2217c42e8857066a21b2013c003036a0cbc2e182a5021e009c00182d90c6e0a5c3ba8ab0804f18242ff82d9057a18dc195807d21ee108c00f806107ea2e844ef40258002008e00389ca8033470c00089ca802f02fc1a44013802621f414782871119004e144828711e100463528176801f01fc07792528017264c4c0898b12f6261c6de897e800f001c05d800b001e0cbc00082a30022004c0018041056e054c3ee856f16220cac00c92050f3a01cc0c48adf1c4d004e00885bf0015004615b8001000e002c58580c5018602ec01290d905e201040018653242e172417a84b10091003e003800b067a16fc003833d004e002c58580c501861842005c00700161ee2003c007002e004415b800f0b7a15bc3ee821b20a216fc3f9802e801f003c00880070016000401185c3002e42d415b8f2b065e23340c280e31e1a194c0238901233216ac031845b0b620bd403292050aee012c252400f8022001c0058001004641443298f730b62004a003c0110002003c00b804d000e00cc2e48003065600a415b8f7300560bc47c5810f10e900ae0088017001e00a4000802d00520adc000846d21ae048c785802a809b00a40008051009900ce00880010bb200441958017001e0cbc00082a500520adc85a8f0d0ca606147b989e90066013c17a810f024e481425983a70ff6014c2b8829b08b6018c3ad40338022005c00780291e1a00ca026c1bf0056086a014c2b700020b640df81cb0056177a007c0110002002c00780230ca63dcc026832f002e004415b82f5095a013c00080130f0a0bb2009c01700220adc17a800b0002008c85a88cd030a01940098028809b004400b800b0002003c0118f0d002200ce000802c8053263c2868a9e801f005c00882b70002002c19582d9065e008c0148785216a194c0c28047233200cc17a8ea7095a12cc086804d001e2a1c42540338016004400082b712020b640238017004642d40c2865306563ee478c804d05e63a9c2598a4d109500be0009110802f004406f802f00220b5c01780110066016400b80070a9a0cbc96880070656000c0008a1f111e165c247918300ba24744798287121225e449f896b10a6236c1d183370126017c90e8d7080bb2a145538a9b016e1d640554059802200cc01787f9056e015e000812e802f00cc008802f0002005c15b812e805f00cc00882b700020b642c8802f067e3c6402e4017800245d407382b705b206fc0e580170f52194a025c04d137100ce0198010808b00042ea40338002002c01880238046258a018c2b7000200e406b82b700020b6419780328023004456e803122ea00440258044807b0d9465a83bf007717b46ec85ed1a82)) (q (ReplayFast.packedGroup 6 0xac2e380390116014c01388ed00ca238c034c01d00e1019601180010056171c476804511ca010400388b10c96022c02980270ace0ac484881431b920b8c2d18e450e8611940e04053804600040294027800e009a02bc0c1019610ac02b406391c6018c17d8af715ea010488d856704ad018e4718b4716862d040208567032a4402030d0b50045017e01188e3000e000485a8ac480bb00040038afc80ab181402a40598c86191400c40578db600b202ac9b708b501260248e6712b501262918048809b011402740498a3e24d2023c03d005900ce0208032808b3c340114043885644a2016c02f005900ce1e9803280830e8c01940118a0a004201ec3ed002100ee0a780108073001c020403785f6004a01ac4450065003601185cf0019000e0018022805f11bc008402d89fe0042014d149002100561678fc08007194c00a80030021009e45f82fb11d5000e28484e30006238a010c97d0219004e009807a80230004008808a8003000400fc01300d100761c180328007000c0038bde80371da41a983551be9006600d8bb100020064581401b80262a6200cc00705f62d4200bc51f2565004e00b8013060220f400c851322ea23a200cc0130602282c41e401780260c1400c40138046004c32984e3000e2842009c013000e00c2009c007117900464738007186d0036001802a8017016c0454009817e3e3a001c00700120b5c197800100123dcc00d800b054a043c0068001000645d400a80368013006c00580010012009c16c85d50c6a0cbc00f82a500d90026001800d22ea002c00081a71dde01a4019832f054a004c01a8008801b000403480010016019419580070006007400d802d01d2005c2df8001001600a4017803911d6013c005800d065e004a006c003001a137c00b801d0b7e191c2228007003600b4000802118a20c640084039860200c62898838805f001c00e802d00360b5c087402d80023bbc7b98026805321cc462830111e100760058001003a1752010c08919ed0076003800124e2002c00e8635003e01e4169800100ca043a00fc00121ee3bbc2cb401d800600040039271001a002c19782a5003a139c848801f06560b643fc8f73091e116c087805910c1007e00580030b2a06fc0e585910c7211c423986af1dbe03dc6a38048803b000c040800c803700040da401780160004032801700f20034001800100360adc2df801d05b2007c7b9810e803f00048fc8f0b0916064200ec0030b7e0adc00081bf0b2247e4010401b800601dc00bc16300160112006c6530005002e0068eef007210ec001800d0b860074016832b0be600040148043227a00bc87b8f7300fa01fc16c801b003e030400b832f084618dc08a9015076e476401e88391742015c005402d800200b200ec00123f2007403e400d800617242e18001001a00ec01892710c4a011c8ba804d00d9011e00185c9001a194c0008625009e12241978069021e0154086403b8006172400685c30ca6000426f8046801b0cac01c843b0006170c329802f000200ec00392710c4a0dd4006823900b3001c3298375030a003201dc03b0006170c3298001212216d425584df1a2a01a44718301116d00ee00186530b86000401d909120e210dc2558059246604cc312806905a6043a01dc481000617242e180010076011e0238625009a49c4036404d800617240008082808f0adc0c5908520a100ee00080030b8600e421d802f000e49c4240803b002a42d40a189fb13ad00ee00080030b8600e421d802f000e49c40c280630ff6189410340398c46000c32985c300be41c40178039000e06dc0009271007627ec02384df0b92013201dc05f008e14e400186530b86001c0db800124e244f47b9807d00fe010c195801b003e02fc00b85f3065e108c0ab83f9047a00ec005883900af0c0441e4047800600bc32980390b86017c00381b7000249c42e4805d227a3dcc03e807f0086011c076832b0036007c05f80c1002e0b642f9832f0846054411e81670c6e01841fa803b1742002c02b8e6b1c0e42fc6e38daf1c5e0d64187405d800600bc32980390b86017c8388007036e000493885c913f601748ba804d916e22fc4588383009901760c2882100c5016602c909080af09044d68a35073e274c0428a368073017c01c80030ca6017402b84e70a7227fa041c32f13d5017600380390006194c000805709ce14e402e8301117a141c45d40578006194c00090f70b86001c93885c909120cbc02b8a8100aa036a01cc0030b92170c00091750a6643dc01c832f24e227ac5408068809b013402fc0070cc9013600185c30be6017c3128e7506a639aa004c653216a00040418009009a387c71283c31c423e14036404d800201340588007010e022671b820b00d1021e2d9916e809b42d4003800100d2082c02687851d6e06d42ab404d800206fc2df81f91baa155a004c08309c642d42a2800119ee335c67985590aa6332467c816b009a072c2c88107001232dc657809702be0dfc421404d800e1e140718eb7028232e40264083a16a03ec057408189be013a03dc08b00f300040344077917a173427b406d821e01a202ec865009e142402e40699012015e02b88751066144c8ba886a80cf194c011405d802a21a2018c5c30061016e00389b480af001c0514019800e006201ac05513d900be2e48646805b) (q (ReplayFast.packedGroup 4 0x125401f812503fa0144025400f8116016c32a8049002e017c476400d808a0164122400b801e0004010800b008a3124045400b804e00340018001002a009c00680190006116c0048011085a184402780010016011a008c003004e0034004801909324244009804100423b2c021806f00360d24007802f00220072013c021006e2322009c0210032004c17d88c08043000c010804d11c9008647a801911da00340018067098e013c47488f111d600d4018802106f6141c00e402180661c2469f401d8006007c0068009003200bc02b801d03820534025832d00410076006845b007a015200cc053003d00560328030801f013c001c0010006014c015400380ce01cc00180010056006400780251026061c53b8015004d0066000802b004a01d4033807300c2000c26380010032003c02e802708ce00740c7806a8023008c190801080bf00dc46492b31181006600c8071003a017a00cc8e5003201a40388d3f02f601b202ec06300b901c64728b4f05f62c02034c8e500d22d4a036cb5705f62c1a034c2fb1609019601c808b006a016a005c5070015012e230854106ed008e025802280a7171c01140318046000401585cf0046194c01180010056001c2e3808b00ca0bec460803900a6009c03484e30062016a034c00700d222da032c0230002) (ReplayFast.packedGroup 1 0x1c00f80250006013c00f80750002000c022800b0caa006400f8065007200c40049223001a0014007802f005200b402b803b0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30294 : (runProg 6 (evenMask 217) (s30294,get4 s30294 0) p30294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h78 h79 h94 h96 h100 h116 h119 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s30294 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4456 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,(R (R Z4985 u78 78) u96 96),Z971,Z971⟩,⟨Z1928,(R Z5705 u100 100),Z1928,Z1928⟩,⟨(R u119 Z2863 119),Z7457,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4773 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5131 u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2136,Z5825,Z2136,Z2136⟩,⟨Z3382,Z7791,Z3382,Z3382⟩⟩,⟨⟨Z410,(R (R (R Z4843 u12 12) u76 76) u100 100),Z410,Z410⟩,⟨(R u28 Z1399 28),Z5384,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6852,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3647⟩,⟨⟨(R Z783 u12 12),(R Z4907 u78 78),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1724,Z5574,Z1724,Z1724⟩,⟨Z2556,Z7055,Z2556,Z2556⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4624,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1009 116),(R Z5005 u78 78),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7515,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4792 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1227,Z5170,Z1227,Z1227⟩,⟨Z2207,Z5868,Z2207,Z2207⟩,Z3443⟩,⟨⟨Z476,(R (R Z4859 u12 12) u76 76),Z476,Z476⟩,⟨(R u94 Z1476 94),(R Z5432 u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2407,Z6889,Z2407,Z2407⟩,Z3719⟩,⟨⟨(R u65 Z854 65),(R (R Z4924 u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5610 u96 96),Z1765,Z1765⟩,⟨(R (R Z2635 u52 52) u55 55),Z7109,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4740 u12 12) u76 76) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R Z5021 u78 78),Z1075,Z1075⟩,⟨Z2042,Z5767,Z2042,Z2042⟩,⟨(R u57 Z3022 57),Z7605,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4808 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5246 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2239 u123 123),Z6759,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3505⟩,⟨⟨(R Z543 u76 76),(R (R Z4875 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1576,Z5467,Z1576,Z1576⟩,⟨(R Z2452 u79 79),Z6927,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3784⟩,⟨⟨Z902,(R Z4945 u78 78),Z902,Z902⟩,⟨Z1820,(R Z5635 u96 96),Z1820,Z1820⟩,⟨(R u116 Z2696 116),Z7258,(R u116 Z2696 116),(R u116 Z2696 116)⟩,(R (R Z4040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5041 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2081 u100 100),Z5794,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7697,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4827 u12 12) u76 76) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1347 28),Z5322,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2274,Z6809,Z2274,Z2274⟩,Z3585⟩,⟨⟨(R u46 Z665 46),(R (R Z4891 u12 12) u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1666 1),Z5498,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u128 128),Z6976,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3837⟩,⟨⟨Z941,(R Z4963 u78 78),Z941,Z941⟩,⟨Z1897,(R Z5669 u100 100),Z1897,Z1897⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7334,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4484 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R (R Z4990 u78 78) u96 96),Z976,Z976⟩,⟨Z1951,Z5712,Z1951,Z1951⟩,⟨(R u119 Z2868 119),Z7469,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4777 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1195,Z5141,Z1195,Z1195⟩,⟨Z2164,Z5831,Z2164,Z2164⟩,⟨Z3388,Z7808,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1407 28),Z5390,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6860,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3658⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R Z4911 u78 78),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1744,(R (R Z5590 u96 96) u100 100),Z1744,Z1744⟩,⟨(R (R Z2584 u52 52) u58 58),Z7061,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R Z3978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5009 u78 78),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z5746,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2923 116),Z7519,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4796 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1232 u96 96),Z5198,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2214,Z6716,Z2214,Z2214⟩,Z3449⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z4863 u12 12) u76 76),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R Z1499 u125 125),(R Z5437 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2426,Z6894,Z2426,Z2426⟩,Z3753⟩,⟨⟨Z873,(R Z4929 u78 78),Z873,Z873⟩,⟨Z1788,(R Z5615 u96 96),Z1788,Z1788⟩,⟨(R u119 (R u116 Z2640 116) 119),Z7140,(R u119 (R u116 Z2640 116) 119),(R u119 (R u116 Z2640 116) 119)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4744 u12 12) u76 76) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5029 u78 78),Z1082,Z1082⟩,⟨Z2053,Z5772,Z2053,Z2053⟩,⟨(R u57 Z3032 57),Z7624,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4812 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1288,(R Z5252 u100 100),Z1288,Z1288⟩,⟨Z2243,Z6782,Z2243,Z2243⟩,Z3521⟩,⟨⟨Z615,(R (R Z4879 u12 12) u76 76),Z615,Z615⟩,⟨(R (R Z1600 u79 79) u96 96),Z5472,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2459,Z6934,Z2459,Z2459⟩,Z3801⟩,⟨⟨Z906,(R Z4950 u78 78),Z906,Z906⟩,⟨Z1827,(R Z5648 u96 96),Z1827,Z1827⟩,⟨(R u116 Z2703 116),Z7273,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4072 u78 78) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4760 u12 12) u76 76),Z141,Z141⟩,⟨(R u7 Z1137 7),(R Z5048 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z5804,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z7705,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,(R Z5348 u96 96),Z1378,Z1378⟩,⟨(R (R Z2292 u76 76) u100 100),Z6815,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3606⟩,⟨⟨(R u7 Z713 7),(R (R Z4895 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5510 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6985,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3854⟩,⟨⟨Z945,(R Z4968 u78 78),Z945,Z945⟩,⟨Z1902,(R Z5678 u100 100),Z1902,Z1902⟩,⟨(R u119 Z2758 119),Z7366,(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4502 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z984 28),(R (R Z4994 u78 78) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1973 u118 118),Z5716,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 Z2874 119),Z7483,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z247,(R (R Z4784 u12 12) u76 76),Z247,Z247⟩,⟨Z1203,Z5153,Z1203,Z1203⟩,⟨(R (R Z2183 u110 110) u122 122),Z5842,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3413,Z7823,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4851 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1416 28),Z5402,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6874,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3670⟩,⟨⟨(R u1 Z823 1),(R Z4916 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z5599 u96 96),Z1757,Z1757⟩,⟨(R u116 Z2590 116),Z7069,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,(R Z5013 u78 78),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z5756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7572,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1239 57),Z5212,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,Z6727,Z2222,Z2222⟩,Z3472⟩,⟨⟨(R Z514 u12 12),(R (R Z4867 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),(R Z5444 u100 100),(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨Z2430,Z6898,Z2430,Z2430⟩,Z3762⟩,⟨⟨Z882,(R Z4935 u78 78),Z882,Z882⟩,⟨Z1805,(R Z5620 u96 96),Z1805,Z1805⟩,⟨(R u119 (R u116 Z2646 116) 119),Z7153,(R u119 (R u116 Z2646 116) 119),(R u119 (R u116 Z2646 116) 119)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4748 u12 12) u76 76) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5033 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2064,Z5781,Z2064,Z2064⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7639,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4817 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5275,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2248,Z6790,Z2248,Z2248⟩,Z3534⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4883 u12 12) u76 76),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1605 u79 79),Z5476,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2479 u64 64),Z6939,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3823⟩,⟨⟨Z913,(R Z4955 u78 78),Z913,Z913⟩,⟨Z1836,(R Z5654 u100 100),Z1836,Z1836⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7296,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4764 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1158 71),Z5066,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5814,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z7727,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4835 u12 12) u76 76) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1389 u92 92) u123 123),Z5373,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u46 Z2297 46),Z6824,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R (R Z4899 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5519 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z7002,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3861⟩,⟨⟨Z952,(R Z4977 u78 78),Z952,Z952⟩,⟨Z1914,(R Z5685 u100 100),Z1914,Z1914⟩,⟨(R u119 Z2852 119),Z7423,(R u119 Z2852 119),(R u119 Z2852 119)⟩,(R Z4372 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4548,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1000 116),(R (R Z4999 u78 78) u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1977,Z5730,Z1977,Z1977⟩,⟨Z2878,Z7506,Z2878,Z2878⟩⟩,⟨⟨Z286,(R (R Z4788 u12 12) u76 76),Z286,Z286⟩,⟨Z1209,Z5160,Z1209,Z1209⟩,⟨Z2189,Z5850,Z2189,Z2189⟩,Z3425⟩,⟨⟨Z459,(R (R Z4855 u12 12) u76 76),Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),Z5421,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6885,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3696⟩,⟨⟨(R u65 Z847 65),(R Z4920 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u100 100),(R Z5605 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2613,Z7074,Z2613,Z2613⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4736 u12 12) u76 76) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R Z5017 u78 78),Z1070,Z1070⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5762,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7585,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4804 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),Z5225,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z6753,Z2230,Z2230⟩,Z3498⟩,⟨⟨Z519,(R (R Z4871 u12 12) u76 76),Z519,Z519⟩,⟨Z1560,Z5457,Z1560,Z1560⟩,⟨Z2439,Z6920,Z2439,Z2439⟩,Z3778⟩,⟨⟨Z892,(R Z4941 u78 78),Z892,Z892⟩,⟨(R Z1815 u100 100),(R Z5628 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,Z7193,Z2655,Z2655⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4752 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u94 Z1107 94),(R Z5037 u78 78),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2076,Z5788,Z2076,Z2076⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z7662,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4823 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5292,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2256,Z6798,Z2256,Z2256⟩,Z3548⟩,⟨⟨Z653,(R (R Z4887 u12 12) u76 76),Z653,Z653⟩,⟨(R u28 Z1623 28),Z5482,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2498,Z6953,Z2498,Z2498⟩,Z3829⟩,⟨⟨Z917,(R Z4959 u78 78),Z917,Z917⟩,⟨Z1879,(R Z5661 u100 100),Z1879,Z1879⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7302,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,Z4136⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4768 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1167 71),(R Z5090 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z5818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,Z7777,Z3357,Z3357⟩⟩,⟨⟨Z387,(R (R (R Z4839 u12 12) u76 76) u100 100),Z387,Z387⟩,⟨(R Z1393 u123 123),Z5378,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2334,Z6836,Z2334,Z2334⟩,Z3620⟩,⟨⟨Z758,(R (R Z4903 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5550,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z7018,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3875⟩,⟨⟨Z967,(R (R Z4981 u78 78) u96 96),Z967,Z967⟩,⟨Z1922,(R Z5690 u100 100),Z1922,Z1922⟩,⟨(R u119 Z2856 119),Z7441,(R u119 Z2856 119),(R u119 Z2856 119)⟩,(R (R Z4423 u96 96) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4464 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z972 28),(R (R Z4986 u78 78) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u46 Z1929 46),Z5708,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u119 Z2864 119),Z7458,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4774 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5132 u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u46 Z2141 46),Z5827,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3384,Z7798,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1401 28),Z5385,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6856,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96),(R (R Z4908 u78 78) u96 96),(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96),(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96)⟩,⟨Z1726,Z5576,Z1726,Z1726⟩,⟨Z2560,Z7056,Z2560,Z2560⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4640,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1012 116),(R Z5006 u78 78),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u7 Z1992 7),Z5737,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 (R u116 Z2910 116) 119),Z7516,(R u119 (R u116 Z2910 116) 119),(R u119 (R u116 Z2910 116) 119)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4793 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1229 u96 96),Z5172,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2210,Z5869,Z2210,Z2210⟩,Z3445⟩,⟨⟨Z486,(R (R Z4860 u12 12) u76 76),Z486,Z486⟩,⟨(R u94 Z1479 94),(R Z5433 u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2413,Z6890,Z2413,Z2413⟩,Z3722⟩,⟨⟨(R u65 Z856 65),(R (R Z4925 u78 78) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5611 u96 96),Z1773,Z1773⟩,⟨(R Z2637 u52 52),Z7111,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4741 u12 12) u76 76) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5023 u78 78),Z1076,Z1076⟩,⟨Z2044,Z5768,Z2044,Z2044⟩,⟨(R u57 Z3029 57),Z7607,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4809 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z5248 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2240 u123 123),Z6764,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3506⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4876 u12 12) u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1578,Z5468,Z1578,Z1578⟩,⟨(R Z2453 u79 79),Z6928,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3786⟩,⟨⟨Z903,(R Z4946 u78 78),Z903,Z903⟩,⟨Z1822,(R Z5637 u96 96),Z1822,Z1822⟩,⟨(R u116 Z2697 116),Z7261,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4757 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z5042 u78 78),Z1129,Z1129⟩,⟨(R Z2082 u100 100),Z5796,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3317,Z7698,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1349 28),Z5323,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2280,Z6810,Z2280,Z2280⟩,Z3589⟩,⟨⟨(R u46 Z667 46),(R (R Z4892 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u1 Z1672 1),Z5502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6977,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3839⟩,⟨⟨Z942,(R Z4964 u78 78),Z942,Z942⟩,⟨Z1898,(R Z5672 u100 100),Z1898,Z1898⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7336,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4490 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z978 28),(R (R Z4991 u78 78) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1954,Z5713,Z1954,Z1954⟩,⟨(R u119 Z2869 119),Z7471,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4778 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,Z5143,Z1197,Z1197⟩,⟨Z2166,Z5833,Z2166,Z2166⟩,⟨Z3390,Z7809,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1409 28),Z5397,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6864,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3661⟩,⟨⟨Z811,(R Z4913 u78 78),Z811,Z811⟩,⟨Z1746,(R (R Z5591 u96 96) u100 100),Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z7063,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z3979 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z5010 u78 78),Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z5750,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7531,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4797 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1233 u96 96),Z5201,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2217,Z6717,Z2217,Z2217⟩,Z3469⟩,⟨⟨(R Z490 u76 76),(R (R Z4864 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5439 u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2427,Z6895,Z2427,Z2427⟩,Z3754⟩,⟨⟨Z875,(R Z4930 u78 78),Z875,Z875⟩,⟨Z1790,(R Z5616 u96 96),Z1790,Z1790⟩,⟨(R u116 Z2642 116),Z7141,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4016 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4745 u12 12) u76 76) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5030 u78 78),Z1088,Z1088⟩,⟨Z2055,Z5776,Z2055,Z2055⟩,⟨(R u57 Z3033 57),Z7627,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4813 u12 12) u76 76) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1290 28),Z5260,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2244,Z6785,Z2244,Z2244⟩,Z3524⟩,⟨⟨Z621,(R (R Z4880 u12 12) u76 76),Z621,Z621⟩,⟨(R (R Z1602 u79 79) u96 96),Z5473,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2461,Z6935,Z2461,Z2461⟩,Z3803⟩,⟨⟨Z910,(R Z4951 u78 78),Z910,Z910⟩,⟨Z1829,(R Z5649 u96 96),Z1829,Z1829⟩,⟨(R u116 Z2705 116),Z7293,(R u116 Z2705 116),(R u116 Z2705 116)⟩,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4761 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5052 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),Z5808,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z7707,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1379,(R Z5350 u96 96),Z1379,Z1379⟩,⟨(R (R Z2293 u76 76) u100 100),Z6818,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3609⟩,⟨⟨(R u7 Z714 7),(R (R Z4896 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5511 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),Z6987,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3858⟩,⟨⟨Z947,(R Z4969 u78 78),Z947,Z947⟩,⟨Z1903,(R Z5679 u100 100),Z1903,Z1903⟩,⟨(R u119 Z2761 119),Z7398,(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4516,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z987 28),(R (R Z4995 u78 78) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5717,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u119 Z2875 119),Z7490,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z267,(R (R Z4785 u12 12) u76 76),Z267,Z267⟩,⟨Z1204,Z5155,Z1204,Z1204⟩,⟨(R (R Z2185 u110 110) u122 122),Z5845,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3415,Z7824,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4852 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6875,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3689⟩,⟨⟨(R u65 Z840 65),(R Z4917 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z5600 u96 96),Z1758,Z1758⟩,⟨Z2596,Z7070,Z2596,Z2596⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4733 u12 12) u76 76) u78 78),Z35,Z35⟩,⟨Z1058,(R Z5014 u78 78),Z1058,Z1058⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5757,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u121 Z2961 121),Z7580,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),Z5220,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6732,Z2224,Z2224⟩,Z3489⟩,⟨⟨(R Z515 u12 12),(R (R Z4868 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,(R Z5447 u100 100),Z1553,Z1553⟩,⟨Z2433,Z6901,Z2433,Z2433⟩,Z3763⟩,⟨⟨Z884,(R Z4937 u78 78),Z884,Z884⟩,⟨Z1808,(R Z5624 u96 96),Z1808,Z1808⟩,⟨(R u116 Z2649 116),Z7158,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4749 u12 12) u76 76) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5034 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2070,Z5782,Z2070,Z2070⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z7652,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4818 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1319 94),Z5285,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2250,Z6793,Z2250,Z2250⟩,Z3545⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4884 u12 12) u76 76),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u28 Z1611 28),Z5478,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2485,Z6941,Z2485,Z2485⟩,Z3826⟩,⟨⟨Z914,(R Z4956 u78 78),Z914,Z914⟩,⟨(R Z1839 u52 52),(R Z5655 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2714 116),Z7298,(R u116 Z2714 116),(R u116 Z2714 116)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4765 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1161 71),Z5071,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5815,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,Z7769,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1390 u92 92) u123 123),Z5375,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u46 Z2304 46),Z6831,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3614⟩,⟨⟨(R u7 Z722 7),(R (R Z4900 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5534,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z7004,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3862⟩,⟨⟨Z958,(R Z4978 u78 78),Z958,Z958⟩,⟨Z1919,(R Z5686 u100 100),Z1919,Z1919⟩,⟨(R u119 Z2853 119),Z7425,(R u119 Z2853 119),(R u119 Z2853 119)⟩,(R Z4376 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R (R Z5000 u78 78) u100 100),Z1002,Z1002⟩,⟨(R u7 Z1981 7),Z5731,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z7508,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4789 u12 12) u76 76),Z289,Z289⟩,⟨Z1215,Z5163,Z1215,Z1215⟩,⟨Z2198,Z5852,Z2198,Z2198⟩,Z3427⟩,⟨⟨(R Z461 u12 12),(R (R Z4856 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5424,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6886,Z2401,Z2401⟩,Z3708⟩,⟨⟨(R u65 Z849 65),(R Z4921 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),(R Z5607 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2629,Z7075,Z2629,Z2629⟩,(R (R (R Z3998 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4737 u12 12) u76 76) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,(R Z5018 u78 78),Z1072,Z1072⟩,⟨Z2030,Z5763,Z2030,Z2030⟩,⟨(R u57 Z3019 57),Z7597,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4805 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),Z5234,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z6755,Z2233,Z2233⟩,Z3500⟩,⟨⟨Z535,(R (R Z4872 u12 12) u76 76),Z535,Z535⟩,⟨Z1566,Z5464,Z1566,Z1566⟩,⟨(R Z2449 u79 79),Z6923,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3780⟩,⟨⟨Z894,(R Z4942 u78 78),Z894,Z894⟩,⟨(R Z1816 u100 100),(R Z5630 u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u119 Z2658 119),Z7223,(R u119 Z2658 119),(R u119 Z2658 119)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4753 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5038 u78 78),Z1108,Z1108⟩,⟨(R Z2077 u100 100),Z5790,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7667,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4824 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z5308,Z1341,Z1341⟩,⟨Z2259,Z6799,Z2259,Z2259⟩,Z3550⟩,⟨⟨Z654,(R (R Z4888 u12 12) u76 76),Z654,Z654⟩,⟨(R (R Z1630 u30 30) u64 64),Z5488,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6955,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3830⟩,⟨⟨Z926,(R Z4960 u78 78),Z926,Z926⟩,⟨Z1893,(R Z5664 u100 100),Z1893,Z1893⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7303,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4769 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u71 Z1169 71),(R (R Z5115 u96 96) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5820,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z7778,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1395 28),Z5380,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2336,Z6848,Z2336,Z2336⟩,Z3642⟩,⟨⟨Z774,(R Z4904 u78 78),Z774,Z774⟩,⟨Z1712,Z5556,Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z7027,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3880⟩,⟨⟨Z968,(R (R Z4982 u78 78) u96 96),Z968,Z968⟩,⟨Z1923,(R Z5691 u100 100),Z1923,Z1923⟩,⟨(R u119 Z2859 119),Z7453,(R u119 Z2859 119),(R u119 Z2859 119)⟩,(R Z4428 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4469 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R (R Z4987 u78 78) u96 96),Z973,Z973⟩,⟨Z1931,Z5710,Z1931,Z1931⟩,⟨(R u119 Z2865 119),Z7461,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4775 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5136 u100 100),Z1182,Z1182⟩,⟨(R u46 Z2147 46),Z5828,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3385,Z7799,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1403 28),Z5387,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6858,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3651⟩,⟨⟨(R (R (R (R Z807 u76 76) u78 78) u79 79) u96 96),(R (R Z4909 u78 78) u100 100),(R (R (R (R Z807 u76 76) u78 78) u79 79) u96 96),(R (R (R (R Z807 u76 76) u78 78) u79 79) u96 96)⟩,⟨Z1729,Z5586,Z1729,Z1729⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7059,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1015 116),(R Z5007 u78 78),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u7 Z1995 7),Z5740,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 (R u116 Z2911 116) 119),Z7517,(R u119 (R u116 Z2911 116) 119),(R u119 (R u116 Z2911 116) 119)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4794 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1230 u96 96),Z5174,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2212,Z6713,Z2212,Z2212⟩,Z3446⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4861 u12 12) u76 76),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1485,(R Z5435 u96 96),Z1485,Z1485⟩,⟨Z2423,Z6892,Z2423,Z2423⟩,Z3750⟩,⟨⟨Z859,(R Z4926 u78 78),Z859,Z859⟩,⟨Z1782,(R Z5612 u96 96),Z1782,Z1782⟩,⟨(R (R Z2638 u52 52) u55 55),Z7113,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4742 u12 12) u76 76) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R Z5024 u78 78),Z1077,Z1077⟩,⟨Z2047,Z5769,Z2047,Z2047⟩,⟨(R u57 Z3030 57),Z7613,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4810 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z5249 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u123 123),Z6779,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3517⟩,⟨⟨Z599,(R (R Z4877 u12 12) u76 76),Z599,Z599⟩,⟨Z1592,Z5469,Z1592,Z1592⟩,⟨Z2454,Z6932,Z2454,Z2454⟩,Z3787⟩,⟨⟨Z904,(R Z4947 u78 78),Z904,Z904⟩,⟨Z1823,(R Z5638 u96 96),Z1823,Z1823⟩,⟨(R u116 Z2699 116),Z7265,(R u116 Z2699 116),(R u116 Z2699 116)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4758 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5044 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5797,Z2083,Z2083⟩,⟨Z3318,Z7701,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4829 u12 12) u76 76) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,(R Z5342 u96 96),Z1355,Z1355⟩,⟨(R Z2289 u100 100),Z6811,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3591⟩,⟨⟨(R u7 Z707 7),(R (R Z4893 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z5504,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z6978,Z2507,Z2507⟩,Z3840⟩,⟨⟨Z943,(R Z4965 u78 78),Z943,Z943⟩,⟨Z1899,(R Z5673 u100 100),Z1899,Z1899⟩,⟨(R (R Z2744 u54 54) u61 61),Z7362,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4494 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z981 28),(R (R Z4992 u78 78) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1957,Z5714,Z1957,Z1957⟩,⟨(R u119 Z2872 119),Z7479,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4781 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1198,Z5146,Z1198,Z1198⟩,⟨Z2171,Z5835,Z2171,Z2171⟩,⟨Z3410,Z7818,Z3410,Z3410⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4849 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1412 28),Z5398,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6865,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3663⟩,⟨⟨(R u1 Z814 1),(R Z4914 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R (R Z5592 u96 96) u100 100),Z1755,Z1755⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7064,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z3980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4714,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5011 u78 78),Z1044,Z1044⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5753,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z2941 57),Z7536,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4798 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1234 u96 96),Z5208,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2219,Z6719,Z2219,Z2219⟩,Z3470⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z4865 u12 12) u76 76),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5441 u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2428,Z6896,Z2428,Z2428⟩,Z3756⟩,⟨⟨Z877,(R Z4931 u78 78),Z877,Z877⟩,⟨Z1791,(R Z5617 u96 96),Z1791,Z1791⟩,⟨(R u116 Z2643 116),Z7145,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4746 u12 12) u76 76) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5031 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2058,Z5777,Z2058,Z2058⟩,⟨(R u57 Z3034 57),Z7634,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4814 u12 12) u76 76) u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u28 Z1291 28),Z5268,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2245,Z6786,Z2245,Z2245⟩,Z3527⟩,⟨⟨Z625,(R (R Z4881 u12 12) u76 76),Z625,Z625⟩,⟨(R (R Z1603 u79 79) u96 96),Z5474,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2463,Z6937,Z2463,Z2463⟩,Z3805⟩,⟨⟨Z911,(R Z4952 u78 78),Z911,Z911⟩,⟨Z1831,(R Z5652 u96 96),Z1831,Z1831⟩,⟨(R u116 Z2707 116),Z7294,(R u116 Z2707 116),(R u116 Z2707 116)⟩,(R Z4080 u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4762 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5055 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z5810,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3327,Z7713,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,(R Z5353 u100 100),Z1381,Z1381⟩,⟨(R (R Z2294 u76 76) u100 100),Z6821,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3610⟩,⟨⟨(R u7 Z716 7),(R (R Z4897 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5515 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6988,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3859⟩,⟨⟨Z948,(R Z4971 u78 78),Z948,Z948⟩,⟨Z1905,(R Z5680 u100 100),Z1905,Z1905⟩,⟨Z2764,Z7400,Z2764,Z2764⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,(R (R Z4997 u78 78) u100 100),Z997,Z997⟩,⟨(R (R Z1975 u110 110) u118 118),Z5726,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u119 Z2876 119),Z7496,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z268,(R (R (R Z4786 u12 12) u76 76) u96 96),Z268,Z268⟩,⟨Z1205,Z5156,Z1205,Z1205⟩,⟨(R (R Z2187 u110 110) u122 122),Z5846,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3422,Z7827,Z3422,Z3422⟩⟩,⟨⟨Z436,(R (R Z4853 u12 12) u76 76),Z436,Z436⟩,⟨Z1458,Z5407,Z1458,Z1458⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6878,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3690⟩,⟨⟨(R u65 Z843 65),(R Z4918 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u100 100),(R Z5601 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2602 116),Z7071,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4734 u12 12) u76 76) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1062,(R Z5015 u78 78),Z1062,Z1062⟩,⟨(R u71 Z2021 71),Z5758,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z7581,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4802 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z5221,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z6733,Z2226,Z2226⟩,Z3491⟩,⟨⟨(R Z517 u12 12),(R (R Z4869 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1554,Z5454,Z1554,Z1554⟩,⟨Z2435,Z6918,Z2435,Z2435⟩,Z3775⟩,⟨⟨Z885,(R (R Z4939 u78 78) u96 96),Z885,Z885⟩,⟨(R Z1813 u100 100),(R Z5625 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u119 Z2651 119),Z7173,(R u119 Z2651 119),(R u119 Z2651 119)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4750 u12 12) u76 76) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5035 u78 78),Z1103,Z1103⟩,⟨Z2071,Z5784,Z2071,Z2071⟩,⟨Z3211,Z7654,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4819 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1320 94),Z5286,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2253,Z6794,Z2253,Z2253⟩,Z3546⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4885 u12 12) u76 76),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u28 Z1612 28),Z5479,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2487,Z6942,Z2487,Z2487⟩,Z3827⟩,⟨⟨Z915,(R Z4957 u78 78),Z915,Z915⟩,⟨(R Z1844 u52 52),(R Z5656 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7299,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨Z179,(R (R Z4766 u12 12) u76 76),Z179,Z179⟩,⟨(R u71 Z1163 71),Z5078,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z5816,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3353,Z7771,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4837 u12 12) u76 76) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5376,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2310,Z6832,Z2310,Z2310⟩,Z3615⟩,⟨⟨(R u7 Z723 7),(R (R Z4901 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5543,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z7005,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3866⟩,⟨⟨Z964,(R (R (R Z4979 u78 78) u96 96) u100 100),Z964,Z964⟩,⟨Z1920,(R Z5688 u100 100),Z1920,Z1920⟩,⟨(R u119 Z2854 119),Z7437,(R u119 Z2854 119),(R u119 Z2854 119)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4580,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1003 116),(R Z5002 u78 78),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u7 Z1984 7),Z5732,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z7513,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z292,(R (R Z4790 u12 12) u76 76),Z292,Z292⟩,⟨Z1220,Z5165,Z1220,Z1220⟩,⟨Z2200,Z5854,Z2200,Z2200⟩,Z3428⟩,⟨⟨(R Z464 u12 12),(R (R Z4857 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5425,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,Z6887,Z2402,Z2402⟩,Z3713⟩,⟨⟨(R u65 Z851 65),(R Z4922 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,(R Z5608 u96 96),Z1763,Z1763⟩,⟨Z2633,Z7077,Z2633,Z2633⟩,(R (R (R Z4000 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4738 u12 12) u76 76) u78 78) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1073,(R Z5019 u78 78),Z1073,Z1073⟩,⟨Z2038,Z5765,Z2038,Z2038⟩,⟨(R u57 Z3020 57),Z7598,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4806 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),(R Z5237 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2236 u123 123),Z6756,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3501⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4873 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1574,Z5465,Z1574,Z1574⟩,⟨(R Z2450 u79 79),Z6924,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3782⟩,⟨⟨Z897,(R Z4943 u78 78),Z897,Z897⟩,⟨Z1817,(R Z5632 u96 96),Z1817,Z1817⟩,⟨(R u116 Z2693 116),Z7232,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4754 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u94 Z1110 94),(R Z5039 u78 78),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2078 u100 100),Z5791,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z7668,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4825 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1343 28),Z5317,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2269,Z6801,Z2269,Z2269⟩,Z3564⟩,⟨⟨Z657,(R (R Z4889 u12 12) u76 76),Z657,Z657⟩,⟨Z1659,Z5489,Z1659,Z1659⟩,⟨(R (R Z2503 u110 110) u128 128),Z6973,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3833⟩,⟨⟨Z938,(R Z4961 u78 78),Z938,Z938⟩,⟨Z1894,(R Z5665 u100 100),Z1894,Z1894⟩,⟨Z2719,Z7308,Z2719,Z2719⟩,Z4154⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4771 u12 12) u76 76) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5117 u96 96),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z7787,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1396 28),Z5381,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2339,Z6849,Z2339,Z2339⟩,Z3644⟩,⟨⟨(R Z779 u12 12),(R Z4905 u78 78),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1715,Z5559,Z1715,Z1715⟩,⟨(R u121 Z2550 121),Z7037,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3881⟩,⟨⟨Z969,(R (R Z4983 u78 78) u96 96),Z969,Z969⟩,⟨Z1924,(R Z5692 u100 100),Z1924,Z1924⟩,⟨(R u119 Z2860 119),Z7454,(R u119 Z2860 119),(R u119 Z2860 119)⟩,(R Z4440 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4472 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z975 28),(R (R Z4989 u78 78) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,Z5711,Z1937,Z1937⟩,⟨(R u119 Z2866 119),Z7463,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4776 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,Z5138,Z1193,Z1193⟩,⟨(R Z2160 u58 58),Z5830,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3386,Z7800,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1405 28),Z5389,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6859,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3654⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4910 u78 78),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1743,(R (R Z5588 u96 96) u100 100),Z1743,Z1743⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7060,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R (R Z3976 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4650,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1017 u92 92),(R Z5008 u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2007 71),Z5741,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2914 119),Z7518,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4795 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1231,Z5185,Z1231,Z1231⟩,⟨Z2213,Z6715,Z2213,Z2213⟩,Z3447⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4862 u12 12) u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1487,(R Z5436 u96 96),Z1487,Z1487⟩,⟨Z2425,Z6893,Z2425,Z2425⟩,Z3752⟩,⟨⟨Z864,(R Z4927 u78 78),Z864,Z864⟩,⟨Z1787,(R Z5613 u96 96),Z1787,Z1787⟩,⟨(R Z2639 u55 55),Z7137,(R Z2639 u55 55),(R Z2639 u55 55)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4743 u12 12) u76 76) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,(R Z5026 u78 78),Z1079,Z1079⟩,⟨Z2052,Z5770,Z2052,Z2052⟩,⟨(R u57 Z3031 57),Z7615,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4811 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z5251 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6780,Z2242,Z2242⟩,Z3519⟩,⟨⟨Z609,(R (R Z4878 u12 12) u76 76),Z609,Z609⟩,⟨Z1597,Z5470,Z1597,Z1597⟩,⟨(R u46 Z2456 46),Z6933,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3789⟩,⟨⟨Z905,(R Z4948 u78 78),Z905,Z905⟩,⟨Z1825,(R Z5642 u96 96),Z1825,Z1825⟩,⟨(R u116 Z2701 116),Z7267,(R u116 Z2701 116),(R u116 Z2701 116)⟩,(R (R Z4046 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4759 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5046 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z7702,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4830 u12 12) u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R Z5345 u96 96),Z1358,Z1358⟩,⟨(R (R Z2290 u76 76) u100 100),Z6813,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3594⟩,⟨⟨(R u7 Z710 7),(R (R Z4894 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1675 1),Z5508,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z6983,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3841⟩,⟨⟨Z944,(R (R Z4966 u78 78) u96 96),Z944,Z944⟩,⟨Z1900,(R Z5676 u100 100),Z1900,Z1900⟩,⟨(R u119 Z2757 119),Z7365,(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4500 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R (R Z4993 u78 78) u100 100),Z982,Z982⟩,⟨(R (R Z1971 u110 110) u118 118),Z5715,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u119 Z2873 119),Z7480,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4782 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1200,Z5149,Z1200,Z1200⟩,⟨Z2177,Z5837,Z2177,Z2177⟩,⟨Z3412,Z7820,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4850 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5399,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6866,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3665⟩,⟨⟨(R u1 Z817 1),(R Z4915 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5598 u96 96),Z1756,Z1756⟩,⟨(R u116 Z2589 116),Z7068,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z5012 u78 78),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z5754,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7541,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4799 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R Z5209 u96 96),Z1235,Z1235⟩,⟨Z2220,Z6720,Z2220,Z2220⟩,Z3471⟩,⟨⟨Z493,(R (R Z4866 u12 12) u76 76),Z493,Z493⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5442 u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2429,Z6897,Z2429,Z2429⟩,Z3757⟩,⟨⟨Z879,(R Z4932 u78 78),Z879,Z879⟩,⟨Z1802,(R Z5619 u96 96),Z1802,Z1802⟩,⟨(R u119 (R u116 Z2645 116) 119),Z7147,(R u119 (R u116 Z2645 116) 119),(R u119 (R u116 Z2645 116) 119)⟩,(R (R Z4021 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4747 u12 12) u76 76) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5032 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2059,Z5779,Z2059,Z2059⟩,⟨Z3071,Z7636,Z3071,Z3071⟩⟩,⟨⟨Z334,(R (R Z4816 u12 12) u76 76),Z334,Z334⟩,⟨(R u28 Z1302 28),Z5270,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2247,Z6788,Z2247,Z2247⟩,Z3528⟩,⟨⟨Z644,(R (R Z4882 u12 12) u76 76),Z644,Z644⟩,⟨(R (R Z1604 u79 79) u96 96),Z5475,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2472,Z6938,Z2472,Z2472⟩,Z3806⟩,⟨⟨Z912,(R (R Z4953 u78 78) u96 96),Z912,Z912⟩,⟨Z1833,(R Z5653 u100 100),Z1833,Z1833⟩,⟨(R u116 Z2710 116),Z7295,(R u116 Z2710 116),(R u116 Z2710 116)⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z4763 u12 12) u76 76),Z164,Z164⟩,⟨(R u7 Z1146 7),(R Z5056 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z5811,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3335,Z7714,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4834 u12 12) u76 76) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,Z5366,Z1384,Z1384⟩,⟨Z2295,Z6823,Z2295,Z2295⟩,Z3611⟩,⟨⟨(R u7 Z719 7),(R (R Z4898 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5517 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z7001,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3860⟩,⟨⟨Z950,(R Z4972 u78 78),Z950,Z950⟩,⟨Z1908,(R Z5682 u100 100),Z1908,Z1908⟩,⟨(R (R Z2770 u118 118) u125 125),Z7412,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R (R Z4998 u78 78) u100 100),Z999,Z999⟩,⟨(R (R Z1976 u110 110) u118 118),Z5727,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u119 Z2877 119),Z7503,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨Z269,(R (R (R Z4787 u12 12) u76 76) u100 100),Z269,Z269⟩,⟨Z1207,Z5157,Z1207,Z1207⟩,⟨(R (R Z2188 u110 110) u122 122),Z5848,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3424,Z7834,Z3424,Z3424⟩⟩,⟨⟨Z440,(R (R Z4854 u12 12) u76 76),Z440,Z440⟩,⟨Z1461,Z5413,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6884,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3691⟩,⟨⟨(R u65 Z845 65),(R Z4919 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),(R Z5604 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7073,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4735 u12 12) u76 76) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,(R Z5016 u78 78),Z1067,Z1067⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5761,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u121 Z2963 121),Z7583,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4803 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1265 121),(R Z5222 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2228,Z6737,Z2228,Z2228⟩,Z3495⟩,⟨⟨(R Z518 u12 12),(R (R Z4870 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1557,Z5456,Z1557,Z1557⟩,⟨Z2438,Z6919,Z2438,Z2438⟩,Z3776⟩,⟨⟨Z887,(R (R Z4940 u78 78) u100 100),Z887,Z887⟩,⟨(R Z1814 u100 100),(R Z5626 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u119 Z2652 119),Z7179,(R u119 Z2652 119),(R u119 Z2652 119)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4751 u12 12) u76 76),Z87,Z87⟩,⟨(R u94 Z1104 94),(R Z5036 u78 78),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2072,Z5786,Z2072,Z2072⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z7655,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4820 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 Z1331 94),Z5290,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2254,Z6795,Z2254,Z2254⟩,Z3547⟩,⟨⟨(R Z651 u79 79),(R (R Z4886 u12 12) u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1614,Z5480,Z1614,Z1614⟩,⟨Z2489,Z6950,Z2489,Z2489⟩,Z3828⟩,⟨⟨Z916,(R Z4958 u78 78),Z916,Z916⟩,⟨Z1871,(R Z5660 u100 100),Z1871,Z1871⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7300,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,Z4128⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4767 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5081,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u121 Z2123 121),Z5817,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,Z7772,Z3355,Z3355⟩⟩,⟨⟨Z386,(R (R (R Z4838 u12 12) u76 76) u100 100),Z386,Z386⟩,⟨(R (R Z1392 u92 92) u123 123),Z5377,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2332,Z6834,Z2332,Z2332⟩,Z3617⟩,⟨⟨(R u7 Z725 7),(R (R Z4902 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5544,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z7017,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3868⟩,⟨⟨Z966,(R (R Z4980 u78 78) u96 96),Z966,Z966⟩,⟨Z1921,(R Z5689 u100 100),Z1921,Z1921⟩,⟨(R u119 Z2855 119),Z7440,(R u119 Z2855 119),(R u119 Z2855 119)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4598,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1006 116),(R Z5003 u78 78),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u7 Z1986 7),Z5734,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),Z7514,(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4791 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1221,Z5166,Z1221,Z1221⟩,⟨Z2206,Z5858,Z2206,Z2206⟩,Z3430⟩,⟨⟨(R Z466 u12 12),(R (R Z4858 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u94 Z1475 94),Z5429,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2404,Z6888,Z2404,Z2404⟩,Z3716⟩,⟨⟨(R u65 Z853 65),(R Z4923 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u100 100),(R Z5609 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2634 u52 52) u55 55),Z7078,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4739 u12 12) u76 76) u78 78) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,(R Z5020 u78 78),Z1074,Z1074⟩,⟨Z2041,Z5766,Z2041,Z2041⟩,⟨(R u57 Z3021 57),Z7601,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4807 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),(R Z5240 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2238 u123 123),Z6757,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3503⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4874 u12 12) u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1575,Z5466,Z1575,Z1575⟩,⟨(R Z2451 u79 79),Z6925,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3783⟩,⟨⟨Z899,(R Z4944 u78 78),Z899,Z899⟩,⟨Z1819,(R Z5634 u96 96),Z1819,Z1819⟩,⟨(R u116 Z2694 116),Z7257,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4755 u12 12) u76 76) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 Z1119 94),(R Z5040 u78 78),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2079 u100 100),Z5793,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u119 Z3257 119),Z7682,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1346 28),Z5320,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2271,Z6807,Z2271,Z2271⟩,Z3581⟩,⟨⟨Z663,(R (R Z4890 u12 12) u76 76),Z663,Z663⟩,⟨(R u1 Z1663 1),Z5493,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6975,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3835⟩,⟨⟨Z940,(R Z4962 u78 78),Z940,Z940⟩,⟨Z1895,(R Z5668 u100 100),Z1895,Z1895⟩,⟨Z2738,Z7309,Z2738,Z2738⟩,Z4168⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4772 u12 12) u76 76) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u71 Z1172 71),(R Z5130 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2131,Z5822,Z2131,Z2131⟩,⟨Z3375,Z7788,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1398 28),Z5382,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6851,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R Z780 u12 12),(R Z4906 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1723,Z5564,Z1723,Z1723⟩,⟨(R u121 Z2551 121),Z7054,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3882⟩,⟨⟨Z970,(R (R Z4984 u78 78) u96 96),Z970,Z970⟩,⟨Z1925,(R Z5703 u100 100),Z1925,Z1925⟩,⟨(R u119 Z2862 119),Z7456,(R u119 Z2862 119),(R u119 Z2862 119)⟩,(R Z4454 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30294 ok30294)
