import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39734 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 8781587002582412951560) (lf 90117)) (node (lf 29140078370853) (lf 8412670146501176623132) (lf 8191264189316566958122) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 963875880890449984) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764496) (lf 134701314785312) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 109960357789828) (lf 954848888546885643) (lf 82465519747092) (lf 109960357789828)) (node (lf 1351104630041640972) (lf 102263037575208) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13691871370) (lf 9150611997831264501844) (lf 13691871370) (lf 13691871370)) (node (lf 15906676909) (lf 1103478677137915946) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 102263910547514) (lf 909835981346619412) (lf 5436219409)) (node (lf 1482805) (lf 837764095804915756) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 136347898544234) (lf 6107586627) (lf 6107586627)) (node (lf 2023639) (lf 1103500669249847366) (lf 2023639) (lf 2023639))) (node (node (lf 85232590831888008332066826) (lf 126452293746699) (lf 891803990382395424) (lf 85232590831888008332066826)) (node (lf 96114251527134608856825886) (lf 954862084565925940) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510288981) (lf 137999044263956) (lf 6510288981) (lf 6510288981)) (node (lf 3522845) (lf 6789095448238279049224) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138823) (lf 3391835) (lf 972854491231715340) (lf 1138823)) (node (lf 56628003282983) (lf 85770363420700) (lf 7305766438277950718008) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 105561572900928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 195719848542276) (lf 134704670638112) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 80999653353768227677749252) (lf 112155286634507) (lf 855768595756695572) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 109958679560232) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1035945570495938646) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958118) (lf 1130511270421233712) (lf 1958118) (lf 1958118))) (node (node (lf 12013723795) (lf 963882479503720524) (lf 936831191234117654) (lf 12013723795)) (node (lf 12819308695) (lf 954857687458938924) (lf 12819308695) (lf 12819308695)) (node (lf 119311307530437) (lf 1130496974085505032) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735103) (lf 1130534362850115672) (lf 8523735103) (lf 8523735103))) (node (node (lf 1279038238836817932) (lf 963856087935942684) (lf 909835981346619424) (lf 1279038238836817932)) (node (lf 4362477601) (lf 9150611980239078457396) (lf 4362477601) (lf 4362477601)) (node (lf 136904298930377) (lf 134703462531092) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195179) (lf 1071931485487104008) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 747674506507845644) (lf 1409392645)) (node (lf 31339370061861) (lf 864785690750451752) (lf 8781587028970692018232) (lf 31339370061861)) (node (lf 12101460473106039078920) (lf 9150593976835685220424) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13208400242012121219142) (lf 1130511269615927332) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 139275) (lf 9329164328) (lf 130849265942548) (lf 139275)) (node (lf 12819226795) (lf 117656200593448) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 7517061210) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 1130514569493037112) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429642899) (lf 116556688949259) (lf 7305739397988488773654) (lf 14429642899)) (node (lf 1515577) (lf 1035922480751755308) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 1130522262853320712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 74768938336264) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 6862999529118679597084) (lf 6789194542823244169252) (lf 6375858207)) (node (lf 14161600707) (lf 864793391492759610) (lf 14161600707) (lf 14161600707)) (node (lf 14832803997) (lf 1103478675795738646) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 6494019600652427411464) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3391859) (lf 7010591487311040937996) (lf 319495)) (node (lf 90068884532267569981440010) (lf 98962086723624) (lf 7969930297422576746566) (lf 90068884532267569981440010)) (node (lf 119311039013001) (lf 9150611993433217990732) (lf 119311039013001) (lf 119311039013001)) (node (lf 16711999717) (lf 1130504672680280102) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302667) (lf 98962086723595) (lf 936845484885409812) (lf 1302667)) (node (lf 106114751766673) (lf 7517061160) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298487312) (lf 1035953266137808996) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9224480056518695862450) (lf 1130525565012131902) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825377289) (lf 9329049690) (lf 8781623039076013375510) (lf 3825377289)) (node (lf 1414164371814629418) (lf 9150449850652492824628) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8191327264458147414166) (lf 1130500272888872972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 6124994647185017716744) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 7822284264148849655836) (lf 7231952430489609371686) (lf 2885984291)) (node (lf 117111478853827) (lf 1008908578629353530) (lf 117111478853827) (lf 117111478853827)) (node (lf 15034212566) (lf 137999044313114) (lf 15034212566) (lf 15034212566)) (node (lf 3178821) (lf 8191183105831576469512) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 693631310173995020) (lf 155659)) (node (lf 88255274378863047984037892) (lf 9150539909450900865052) (lf 7305739412282139934768) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 105561572720704) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709823844560) (lf 138000520839200) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 106507) (lf 1008892087498440732) (lf 828744798566531092) (lf 106507)) (node (lf 130304007577771) (lf 105559156588584) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921925) (lf 116556689178708) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 1130511270018580522) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 105560632983563) (lf 936859778536783892) (lf 11879456905)) (node (lf 1387139475112869908) (lf 864785692495446060) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 134699301371912) (lf 14295916691) (lf 14295916691)) (node (lf 16712130745) (lf 1130534361642156102) (lf 16712130745) (lf 16712130745))) (node (node (lf 102814874558611) (lf 136348502524016) (lf 972874282441244704) (lf 102814874558611)) (node (lf 106115691405471) (lf 963869283820683316) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510288969) (lf 137999715434516) (lf 6510288969) (lf 6510288969)) (node (lf 3277089) (lf 7674539163777948139528) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3539291) (lf 7231799293808627335180) (lf 1204363)) (node (lf 10847144907794660253702) (lf 9150593952646429409308) (lf 7305793459875714990136) (lf 10847144907794660253702)) (node (lf 44535120453701) (lf 8265096218100487585864) (lf 44535120453701) (lf 44535120453701)) (node (lf 195719848296484) (lf 134706147213344) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 95118293082253) (lf 123154631229480) (lf 999883785980035092) (lf 95118293082253)) (node (lf 7449485359) (lf 1117004865827602472) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323533) (lf 117656200806486) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902830) (lf 1130514568956166192) (lf 16040902830) (lf 16040902830))) (node (node (lf 945853788618670227) (lf 1026932871938015243) (lf 6493992586751244533782) (lf 945853788618670227)) (node (lf 12819259559) (lf 963864885774172204) (lf 12819259559) (lf 12819259559)) (node (lf 1098999269854716114) (lf 1130504670667014152) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1040497) (lf 5682227753418909384712) (lf 1040497) (lf 1040497))) (node (node (lf 120956816408716) (lf 85769020833820) (lf 936859778536783904) (lf 120956816408716)) (node (lf 12953567408) (lf 98963563561012) (lf 12953567408) (lf 12953567408)) (node (lf 1117012018962530504) (lf 138002668584980) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3391789) (lf 6789140484234552836104) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3424615) (lf 936825693675978764) (lf 4630683653)) (node (lf 10920724715757726105608) (lf 1008900880973791272) (lf 7969876249829001691198) (lf 10920724715757726105608)) (node (lf 119311039013063) (lf 109959619362888) (lf 119311039013063) (lf 119311039013063)) (node (lf 15504007335) (lf 1130514568150859812) (lf 15504007335) (lf 15504007335))) (node (node (lf 647185) (lf 918828887084204043) (lf 855774093314916372) (lf 647185)) (node (lf 16040583343) (lf 7516930088) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 8456634458) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1103503966845255736) (lf 2007251) (lf 2007251))) (node (node (lf 1543675913) (lf 1008923970718318603) (lf 7305766419586253045782) (lf 1543675913)) (node (lf 66524279119913) (lf 1116987274044571692) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110881991) (lf 1130534357481406472) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 828737101985120264) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 8486313007608072929308) (lf 7674674287159932289060) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 900822188511789114) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701915) (lf 1130507970141470742) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 8191120055436793167880) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3449251) (lf 7674674273965792755724) (lf 1368199)) (node (lf 6862972516324592599178) (lf 98963160465448) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 112158642667596) (lf 1663051) (lf 1663051)) (node (lf 16644882660) (lf 1103490771497566246) (lf 16644882660) (lf 16644882660))) (node (node (lf 1433759) (lf 1116991672963498036) (lf 891813885987192852) (lf 1433759)) (node (lf 105564995960976) (lf 8456634408) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724066449) (lf 125352782151780) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007221) (lf 1103492972534120516) (lf 2007221) (lf 2007221))) (node (node (lf 5972959241) (lf 123152819290123) (lf 855768595756744730) (lf 5972959241)) (node (lf 105015911276699) (lf 900818889037381684) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798001593970114710) (lf 1130507969470382092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 7010438362724686807048) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 864776898818342940) (lf 7969822193439333613606) (lf 11208532131)) (node (lf 117111747322053) (lf 1035930177333149754) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967029918) (lf 1130500273828397082) (lf 14967029918) (lf 14967029918)) (node (lf 3211591) (lf 7305793433487435923464) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 765688905285664780) (lf 548883)) (node (lf 810742502000967812) (lf 963856089681149980) (lf 7674701315354766327856) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 1026926275673751616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492323) (lf 138001460477984) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155211) (lf 94560953106439) (lf 936831191234035732) (lf 1155211)) (node (lf 97318390243469) (lf 105560230330408) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920104516) (lf 1117010363385856086) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574799) (lf 1130522265135022122) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 105561572507659) (lf 999917870841004052) (lf 1204243)) (node (lf 101716973740197) (lf 864785694911365164) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1130488177992351752) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 1130522267282505802) (lf 2056429) (lf 2056429))) (node (node (lf 837755303000948874) (lf 9329164400) (lf 936849882931986464) (lf 837755303000948874)) (node (lf 864796144299262110) (lf 98963563429940) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 119311441764553) (lf 134701985955860) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211559) (lf 792708304429383688) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3342687) (lf 6051225687487578062860) (lf 1597587)) (node (lf 15503581351) (lf 1035913684658733084) (lf 8781532985775163473976) (lf 15503581351)) (node (lf 44535120453641) (lf 8265105225299742343240) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909316706469) (lf 1130496975964553252) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479093893) (lf 126453166161960) (lf 96760244731924) (lf 112710479093893)) (node (lf 4228243495) (lf 1026937269984591912) (lf 4228243495) (lf 4228243495)) (node (lf 8117504253868195217548) (lf 123152819290202) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856716849) (lf 1130522265537675312) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704491029) (lf 1117004867103031372) (lf 7010510428015306260502) (lf 5704491029)) (node (lf 16577454231) (lf 94565516918828) (lf 16577454231) (lf 16577454231)) (node (lf 1761367) (lf 1130511267736879112) (lf 1761367) (lf 1761367)) (node (lf 991329) (lf 6493884492663606050824) (lf 991329) (lf 991329))) (node (node (lf 2214846487) (lf 6862963500321660567580) (lf 1071975465952673824) (lf 2214846487)) (node (lf 4765294659) (lf 1116991672091082804) (lf 4765294659) (lf 4765294659)) (node (lf 1558297154224275530) (lf 138004682096660) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522861) (lf 6272640657369000624136) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 7969732107153134878732) (lf 13221568645)) (node (lf 32438747504683) (lf 94565516541992) (lf 7969930293024530235454) (lf 32438747504683)) (node (lf 119310502125705) (lf 954875278705459276) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 1130525563267301412) (lf 16577781959) (lf 16577781959))) (node (node (lf 385055) (lf 94565113888779) (lf 972867685371379732) (lf 385055)) (node (lf 62125695672361) (lf 1117015860944044072) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 1035951067114553440) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 1130511271360757822) (lf 2023635) (lf 2023635))) (node (node (lf 3825475607) (lf 117656200593419) (lf 7674728322658879438870) (lf 3825475607)) (node (lf 8120639529) (lf 7822284277342989189172) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 1130485979237498892) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 909801896485748744) (lf 3227913) (lf 3227913))) (node (node (lf 4362346525) (lf 810733703289798684) (lf 7969849213937586257956) (lf 4362346525)) (node (lf 46734412161093) (lf 954865383100809274) (lf 46734412161093) (lf 46734412161093)) (node (lf 52232909938719) (lf 1130512368188047382) (lf 52232909938719) (lf 52232909938719)) (node (lf 3506491) (lf 7305703361494888349704) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134925950981) (lf 3416479) (lf 7674701295563557027852) (lf 40134925950981)) (node (lf 837765199679471754) (lf 864793387331960872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979639883) (lf 9150548947436481200212) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 1103496269055787046) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 954865381221548043) (lf 882809985133166612) (lf 2214731789)) (node (lf 12550840499) (lf 810742498443296812) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229187940496) (lf 126451354255462) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800679) (lf 1103500669115629636) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028833030733832) (lf 123153758814219) (lf 7305739400187512029210) (lf 10330573028833030733832)) (node (lf 1126004372998078618) (lf 9150503893848021368884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66526426882133) (lf 1130514566540247052) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 7674521149379438624776) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 8486403079600620503068) (lf 7305766428382346068006) (lf 11476983971)) (node (lf 125907571875973) (lf 102263038017594) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510338129) (lf 1130512368456482842) (lf 6510338129) (lf 6510338129)) (node (lf 3342663) (lf 7453376393276635529224) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 882782497342128140) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1035913683048022044) (lf 7969885249331675054128) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 1035933475868033088) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007363) (lf 138001997414432) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 102263909990440) (lf 747682203089190932) (lf 1155085)) (node (lf 1062946280693907620) (lf 918844280247222312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082885) (lf 9150593984532266614870) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324271) (lf 1130504673351368752) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812127763) (lf 109957203165195) (lf 828744798566613014) (lf 1812127763)) (node (lf 12819308723) (lf 7896161321232462676012) (lf 12819308723) (lf 12819308723)) (node (lf 1531272257522515988) (lf 1130493675550572552) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941725) (lf 1130525566220091472) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236557) (lf 774704900767809564) (lf 999903577189629984) (lf 18143888236557)) (node (lf 35738356162593) (lf 1008905280094470196) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762043081) (lf 134702925594644) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326247) (lf 909801896485847048) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3514795) (lf 7305604284502109274124) (lf 872488965)) (node (lf 22542605918217) (lf 85770363600924) (lf 8781541992974418231352) (lf 22542605918217)) (node (lf 48933166948361) (lf 109958277054536) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307497435301) (lf 1130504672546062372) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7526974222789667537028) (lf 9329049640) (lf 108856349032468) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 117653784674344) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 125352782102618) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 1130507972423172152) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 1008922873824018516) (lf 7010555464011580047382) (lf 1237015)) (node (lf 1107989974287270038) (lf 9150611975841031946284) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 47834326425623) (lf 1130514566271811592) (lf 47834326425623) (lf 47834326425623)) (node (lf 794689) (lf 7453115184498247565320) (lf 794689) (lf 794689))) (node (node (lf 4228112411) (lf 774704903854850076) (lf 7969741127546529169444) (lf 4228112411)) (node (lf 13624713411) (lf 864793389076840506) (lf 13624713411) (lf 13624713411)) (node (lf 15101305045) (lf 1103472078725873686) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 7305658325498614562824) (lf 3260721) (lf 3260721)))) (node (node (node (lf 882795696314450053) (lf 3285391) (lf 7453250294686092181516) (lf 882795696314450053)) (node (lf 58827831861283) (lf 900818886352863272) (lf 7674737355146901635140) (lf 58827831861283)) (node (lf 14564270277) (lf 1117004865827717196) (lf 14564270277) (lf 14564270277)) (node (lf 127008828350631) (lf 1130496976098770982) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187979) (lf 954862086109429812) (lf 936839987327189012) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 125352782102568) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192777) (lf 1117015860944175200) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056371) (lf 1103496270666399806) (lf 2056371) (lf 2056371))) (node (node (lf 5973155863) (lf 126453166162010) (lf 7674755344256643710998) (lf 5973155863)) (node (lf 136902151184565) (lf 8412580087702768582708) (lf 136902151184565) (lf 136902151184565)) (node (lf 118211661586583) (lf 1103473177566429196) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 1071931485487005704) (lf 3195149) (lf 3195149))) (node (node (lf 6510092321) (lf 837755299711893532) (lf 6789167522324991524902) (lf 6510092321)) (node (lf 55531042086981) (lf 1035930175722438714) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658228184424664121374) (lf 1103500666028621846) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277119) (lf 7231952413996934955016) (lf 3277119) (lf 3277119)))) (node (node (node (lf 110510650499205) (lf 774704900767711243) (lf 7969903243938975268876) (lf 110510650499205)) (node (lf 24741897609229) (lf 102260621656104) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385855918090) (lf 8412724220483030745172) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545428901930) (lf 1103503965637296166) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473609) (lf 102263910252602) (lf 891820483057057812) (lf 3288473609)) (node (lf 1466531) (lf 7379535393577343860780) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 126452293828710) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1130534361507938372) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738724379) (lf 1117018060974129252) (lf 792723697592205344) (lf 50031738724379)) (node (lf 1564735) (lf 8265096207105371308084) (lf 1564735) (lf 1564735)) (node (lf 5973401673) (lf 1103512759985618956) (lf 5973401673) (lf 5973401673)) (node (lf 3195163) (lf 693629111553441800) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 8486421093999130017820) (lf 7453277332776530870314) (lf 15235113123)) (node (lf 125908377182341) (lf 900825487046672448) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738332016672) (lf 1130525562596212762) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195211) (lf 7674755336560062316552) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 8191327221019652587528) (lf 155653)) (node (lf 55528357437477) (lf 8486457122796149047324) (lf 8781587021274110623786) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 1008911876090445888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095064) (lf 137999849668640) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 109960827576454) (lf 963856087935844363) (lf 738672804676943892) (lf 109960827576454)) (node (lf 1351106279510409228) (lf 900825483422728232) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112163810721930) (lf 1026937271729553492) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906480301) (lf 1130500274902138922) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 900825487650652224) (lf 936857579513495572) (lf 9731940489)) (node (lf 29140480991253) (lf 837764097147093036) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586579) (lf 136347898544240) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 1130522267014070342) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 7517061131) (lf 972868784883023904) (lf 85232590957989897477251082)) (node (lf 11732696719620923834398) (lf 9150539922645040398388) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 66526426865737) (lf 16441933844) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 7010456377123196321800) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3440987) (lf 999876089398591500) (lf 1204359)) (node (lf 10846892702916925472774) (lf 8412724189696705167388) (lf 7674701319752812838968) (lf 10846892702916925472774)) (node (lf 1035945575462789254) (lf 1116998269160849472) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 195719848542244) (lf 138003205521440) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 81000833945388945089052676) (lf 116557292929064) (lf 891797393312530452) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 109959619084328) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301381) (lf 1117010363385987158) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040902830) (lf 1103490772168654896) (lf 16040902830) (lf 16040902830))) (node (node (lf 14161207443) (lf 963882476215304203) (lf 972859988789952534) (lf 14161207443)) (node (lf 16577454265) (lf 963864884297777196) (lf 16577454265) (lf 16577454265)) (node (lf 121510330785989) (lf 1103478674856214536) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523604031) (lf 1130534363252768862) (lf 8523604031) (lf 8523604031))) (node (node (lf 10537353356) (lf 85767947091996) (lf 936857579513495584) (lf 10537353356)) (node (lf 106115691389105) (lf 1026919679543509044) (lf 106115691389105) (lf 106115691389105)) (node (lf 9150593986187843240136) (lf 138001997414420) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3244331) (lf 6125057697579801018376) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 828739301008474124) (lf 2483134469)) (node (lf 26940786647049) (lf 954857684640038952) (lf 8191327247407931654200) (lf 26940786647049)) (node (lf 114912455614661) (lf 1008916276150272072) (lf 114912455614661) (lf 114912455614661)) (node (lf 13208400238163494748198) (lf 1103490771363348516) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 139271) (lf 810742499986800684) (lf 747687700647411732) (lf 139271)) (node (lf 16040452267) (lf 123151745499176) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 136347495776346) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1103496270263746616) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 117656804606038) (lf 7674674279463350894614) (lf 14429708439)) (node (lf 35737953542185) (lf 94565517049900) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511405016791359471638) (lf 1103503963624030216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3252619) (lf 738665108095533064) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 7084360458003596869660) (lf 7969786163542802956324) (lf 10671579287)) (node (lf 15235342531) (lf 900822186095870010) (lf 15235342531) (lf 15235342531)) (node (lf 14832738461) (lf 1130500273559961622) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 6789167505832317108232) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3252619) (lf 7231952416195958210572) (lf 581639)) (node (lf 102816082665643) (lf 1008905279020367912) (lf 8781587036667273412678) (lf 102816082665643)) (node (lf 14027399305) (lf 1117004865827848268) (lf 14027399305) (lf 14027399305)) (node (lf 15504023753) (lf 1130507971215212582) (lf 15504023753) (lf 15504023753))) (node (node (lf 1433739) (lf 1008905281637974068) (lf 972874282441244692) (lf 1433739)) (node (lf 864788446912544912) (lf 136347495776296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901350691461298454544) (lf 1035953267077333092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040053) (lf 1130534361105285182) (lf 2040053) (lf 2040053))) (node (node (lf 5972860937) (lf 9060728922) (lf 738675003700281370) (lf 5972860937)) (node (lf 1414164371814629402) (lf 864790092957876276) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076798002144061571222) (lf 1103483073171226636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 6272568599774962565128) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 864776896402423836) (lf 7305739406784581795878) (lf 2886000675)) (node (lf 125907571876035) (lf 1008908579568877626) (lf 125907571876035) (lf 125907571876035)) (node (lf 123160269340830) (lf 1130493676758532122) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195205) (lf 8781478916191355863048) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 76967961591820) (lf 286731)) (node (lf 125905692565667) (lf 954848891365916700) (lf 7674674293757002055728) (lf 125905692565667)) (node (lf 56630687899719) (lf 1008911876761583680) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040483) (lf 134702522892320) (lf 6913040483) (lf 6913040483))) (node (node (lf 221195) (lf 1035913685531148316) (lf 855766396733407252) (lf 221195)) (node (lf 95119232770189) (lf 1008911876090232872) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1117009264277127252) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574827) (lf 1130512369530224682) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940553) (lf 1116998270033264704) (lf 1071967769371164692) (lf 14026940553)) (node (lf 11363446580124630417428) (lf 8412580083304722071596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14430134467) (lf 137997836255240) (lf 14430134467) (lf 14430134467)) (node (lf 16711884985) (lf 1103496271471706186) (lf 16711884985) (lf 16711884985))) (node (node (lf 6862900449933387776138) (lf 136347495825419) (lf 855785088431357984) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 9150548929844295155764) (lf 12953575599) (lf 12953575599)) (node (lf 8120967257) (lf 134701314785300) (lf 8120967257) (lf 8120967257)) (node (lf 3293473) (lf 8191047997842755108872) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335435) (lf 3162463) (lf 7453160222693544607756) (lf 1335435)) (node (lf 10847144907794593103878) (lf 1008892086894460956) (lf 7453367412465659838520) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 954873079682203720) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676963) (lf 138004682096672) (lf 15906676963) (lf 15906676963))) (node (node (lf 112710479126669) (lf 125351036780555) (lf 1071941381091704852) (lf 112710479126669)) (node (lf 3154468903) (lf 963886874261880872) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 1117010363788755030) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040902830) (lf 1103496269726875696) (lf 16040902830) (lf 16040902830))) (node (node (lf 3556941843) (lf 112157300195339) (lf 7010501420816051503126) (lf 3556941843)) (node (lf 12819259543) (lf 963864886713696300) (lf 12819259543) (lf 12819259543)) (node (lf 1098997070630109380) (lf 1103486371437723656) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1040481) (lf 630578716770140168) (lf 1040481) (lf 1040481))) (node (node (lf 14765236364) (lf 85769423487004) (lf 972891874627551264) (lf 14765236364)) (node (lf 106115624272048) (lf 98964503085108) (lf 106115624272048) (lf 106115624272048)) (node (lf 1117015867454570696) (lf 134704670638100) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3440941) (lf 7674584199774221926408) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 972854491231813644) (lf 4630814725)) (node (lf 10920724719606218129416) (lf 1026915279751708712) (lf 7674737351848366751806) (lf 10920724719606218129416)) (node (lf 14027399367) (lf 1117002666804641864) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 1103496268921569316) (lf 16577847527) (lf 16577847527))) (node (node (lf 253963) (lf 963864884028997643) (lf 882795691481792532) (lf 253963)) (node (lf 8781505959783715651750) (lf 8456454184) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731143) (lf 136347898544218) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1130525564609478712) (lf 2007219) (lf 2007219))) (node (node (lf 3825393685) (lf 117656804786262) (lf 7674701301061115166742) (lf 3825393685)) (node (lf 8120639541) (lf 837768493851426868) (lf 8120639541) (lf 8120639541)) (node (lf 135804653084887) (lf 134699569807372) (lf 135804653084887) (lf 135804653084887)) (node (lf 3350935) (lf 855758700151996424) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 810733701947621404) (lf 7231979450987862016036) (lf 14966579351)) (node (lf 1613893) (lf 918836584605384762) (lf 1613893) (lf 1613893)) (node (lf 69825498701911) (lf 1103489670912180246) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359035) (lf 8781415865796572561416) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3506553) (lf 7231979437793722482700) (lf 1630343)) (node (lf 783720904639398026) (lf 98963563118632) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 50033081294923) (lf 1117004866230616140) (lf 50033081294923) (lf 50033081294923)) (node (lf 15436906696) (lf 1130512369261789222) (lf 15436906696) (lf 15436906696))) (node (node (lf 783713206245867654) (lf 98964502642699) (lf 909828284765110292) (lf 783713206245867654)) (node (lf 105564995944592) (lf 136347898544168) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 1117018059967430756) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523817079) (lf 1130514570298343492) (lf 8523817079) (lf 8523817079))) (node (node (lf 5973155873) (lf 1117015861950873696) (lf 891797393312579610) (lf 5973155873)) (node (lf 105015911211163) (lf 900818889976905780) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 1130511268005314572) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 7231799291609604079624) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 7527172387765978988572) (lf 8191183122324250886182) (lf 11476967587)) (node (lf 125907840344261) (lf 102262098444346) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1130504671874973722) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 7453367386077380771848) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 792710503452540940) (lf 548899)) (node (lf 1026919682631049378) (lf 9150548916650155622428) (lf 7969849220534656024624) (lf 1026919682631049378)) (node (lf 98531217821732469624815622) (lf 1026926276613275712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023779) (lf 134703328296992) (lf 15504023779) (lf 15504023779))) (node (node (lf 1269899) (lf 94560953106443) (lf 972859988789870612) (lf 1269899)) (node (lf 130304007577741) (lf 105560632983592) (lf 130304007577741) (lf 130304007577741)) (node (lf 12248998395249496195084) (lf 117656200626262) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574767) (lf 1130525563669954602) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 954873081225707592) (lf 1071975465952673812) (lf 1543675923)) (node (lf 134152768102578) (lf 7822320301741961707564) (lf 134152768102578) (lf 134152768102578)) (node (lf 46734814781461) (lf 134699301470216) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056413) (lf 1130525565817438282) (lf 2056413) (lf 2056413))) (node (node (lf 837756402512576650) (lf 136347898544135) (lf 882809985133166624) (lf 837756402512576650)) (node (lf 1581121) (lf 1116991671688183860) (lf 1581121) (lf 1581121)) (node (lf 136903762043093) (lf 138000520839188) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 828737101985218568) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3375457) (lf 6125012663782550487052) (lf 1597603)) (node (lf 1035923583015338118) (lf 85769424027676) (lf 7453376419664914595896) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 963880278936961096) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 1103478676735262756) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 9060565032) (lf 101158828113940) (lf 112711552835717)) (node (lf 7449468967) (lf 116555749425192) (lf 7449468967) (lf 7449468967)) (node (lf 8707800064226900869260) (lf 123153758814298) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7583965233) (lf 1130525564072607792) (lf 7583965233) (lf 7583965233))) (node (node (lf 5704687637) (lf 112158642372619) (lf 7305658333195195957270) (lf 5704687637)) (node (lf 16577257623) (lf 1116987273641672748) (lf 16577257623) (lf 16577257623)) (node (lf 52232775721031) (lf 1103490769484300296) (lf 52232775721031) (lf 52232775721031)) (node (lf 991297) (lf 6789032397843495747592) (lf 991297) (lf 991297))) (node (node (lf 4228128799) (lf 7084324429206577840156) (lf 6494001601647080685604) (lf 4228128799)) (node (lf 5033730115) (lf 7379562422871689527354) (lf 5033730115) (lf 5033730115)) (node (lf 1558297154224275482) (lf 1130488178931875862) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 6494001586253917896712) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 6789149493632830849036) (lf 11074117765)) (node (lf 58827831877675) (lf 1116987273641295912) (lf 8191291221909447508030) (lf 58827831877675)) (node (lf 13490512009) (lf 9150539935839179931724) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 1103512761596231716) (lf 16577781927) (lf 16577781927))) (node (node (lf 647199) (lf 94565516541963) (lf 1071946878649925652) (lf 647199)) (node (lf 62126769446957) (lf 123153758814248) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 1035951068054077536) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 1103490773108179006) (lf 2023603) (lf 2023603))) (node (node (lf 5972959255) (lf 123151745499147) (lf 7674737329858134196246) (lf 5972959255)) (node (lf 12953526453) (lf 7896071253637961613364) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415255) (lf 1130488178260787212) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293449) (lf 936823494652624904) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 7379535384781250838556) (lf 7969876235535350530084) (lf 6509830173)) (node (lf 55530505183301) (lf 9150539925943575281722) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364451407) (lf 1130514567211335702) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522875) (lf 7969786148149640167432) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2751602697) (lf 3383707) (lf 7969849200743446724620) (lf 2751602697)) (node (lf 1417261) (lf 900822184887795752) (lf 1417261) (lf 1417261)) (node (lf 58829979607107) (lf 963886876946251860) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 1130517866820010022) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 963872580610506763) (lf 891817184522125332) (lf 3288473613)) (node (lf 12148170915) (lf 9150395803058917769260) (lf 12148170915) (lf 12148170915)) (node (lf 114912656949392) (lf 1117019159479009382) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800663) (lf 1130522266879852612) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 125351439925259) (lf 7674674281662374150170) (lf 1269787)) (node (lf 1126004372998013082) (lf 918833288486420532) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973401685) (lf 1103496267310956556) (lf 5973401685) (lf 5973401685)) (node (lf 3408153) (lf 7969669054559328321544) (lf 3408153) (lf 3408153))) (node (node (lf 12013854883) (lf 9150485866255372320796) (lf 7674701309857208188966) (lf 12013854883)) (node (lf 125908377247941) (lf 1116994970625966138) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 1130514567479771162) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424585) (lf 7674737322161552801800) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 891789696731086860) (lf 1204357)) (node (lf 1026919682631049348) (lf 85769021243420) (lf 8781587024572645507120) (lf 1026919682631049348)) (node (lf 127008023044291) (lf 105560633327680) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007331) (lf 138002265882656) (lf 15504007331) (lf 15504007331))) (node (node (lf 42333143965709) (lf 105562176487464) (lf 765696601867108372) (lf 42333143965709)) (node (lf 1062946280693907596) (lf 954873077803057192) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323595) (lf 1008923972731666518) (lf 130306155323595) (lf 130306155323595)) (node (lf 110620845065368920025317422) (lf 1103486374122078256) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422773267) (lf 1008916276754251848) (lf 855766396733489174) (lf 3422773267)) (node (lf 12416606375) (lf 8412670155297269645356) (lf 12416606375) (lf 12416606375)) (node (lf 1531270608053633044) (lf 1103473177297993736) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 137455329968348) (lf 1103512764549021776) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 15944730714125) (lf 810733698323644444) (lf 909834881834975264) (lf 15944730714125)) (node (lf 4362592305) (lf 9150593965840568942644) (lf 4362592305) (lf 4362592305)) (node (lf 123709622493385) (lf 138001460477972) (lf 123709622493385) (lf 123709622493385)) (node (lf 3408169) (lf 936823494652723208) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 7453178237092054122508) (lf 1409359877)) (node (lf 31339370061863) (lf 1116978477951549468) (lf 7674755362948341383224) (lf 31339370061863)) (node (lf 48933703852041) (lf 109958679707720) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074083391570215076) (lf 1103486373316771876) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046280383705464964) (lf 136348502523944) (lf 114354578259988) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1008923970718318632) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 126450951569498) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 1103489673193881656) (lf 811091) (lf 811091))) (node (node (lf 5838659603) (lf 1026937272333533268) (lf 7969786155846221561878) (lf 5838659603)) (node (lf 1107986675349635222) (lf 1026915281496997932) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232641372183) (lf 1103496267042521096) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 7674476113383164837896) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 8412490002516081475612) (lf 8191102056431446442020) (lf 6375596059)) (node (lf 14161584323) (lf 8265006138411358617658) (lf 14161584323) (lf 14161584323)) (node (lf 15101305037) (lf 1130493676490096662) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 7674593206973476683784) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3309935) (lf 7969759128750899150860) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 918833285130780712) (lf 7969885260326791331908) (lf 90067113590792198824411146)) (node (lf 119310502109321) (lf 112158642487372) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941351) (lf 1103478676869480486) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 954862082686615563) (lf 972868784883023892) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 126450951569448) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843385361) (lf 123153758945376) (lf 62127843385361) (lf 62127843385361)) (node (lf 1859795) (lf 1130517868430622782) (lf 1859795) (lf 1859795))) (node (node (lf 2214764553) (lf 7114276875) (lf 7969930271034297679894) (lf 2214764553)) (node (lf 136352328261812) (lf 8486367063997741006900) (lf 136352328261812) (lf 136352328261812)) (node (lf 122609976533143) (lf 1130494775330652172) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 5682272789415183171592) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919820304) (lf 837755300114546716) (lf 6789194543922755797030) (lf 87046201075363972919820304)) (node (lf 55531042021381) (lf 102261695660090) (lf 55531042021381) (lf 55531042021381)) (node (lf 105785658228184424395685918) (lf 1130522263792844822) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309887) (lf 7305739390291907379208) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79174032212100) (lf 837755296490422283) (lf 8191264172823892541452) (lf 79174032212100)) (node (lf 26941055082509) (lf 1035930175722176552) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 1008922872280514644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630361895557480490) (lf 1130525563401519142) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957257) (lf 102263910383674) (lf 909834881834975252) (lf 5435957257)) (node (lf 1466515) (lf 7822257251347178405932) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 1117019159881777254) (lf 5839167571) (lf 5839167571)) (node (lf 2040055) (lf 1130514570432561222) (lf 2040055) (lf 2040055))) (node (node (lf 50031738740763) (lf 125352782102539) (lf 972867685371379744) (lf 50031738740763)) (node (lf 69823350956091) (lf 8412670159695316156468) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901719) (lf 1130534357749841932) (lf 8120901719) (lf 8120901719)) (node (lf 3293467) (lf 6051225685288554807304) (lf 3293467) (lf 3293467))) (node (node (lf 8338730055520019054755) (lf 918820093004709916) (lf 7305739408983605051434) (lf 8338730055520019054755)) (node (lf 8412670172896167502018) (lf 8265060184905422045248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025212121) (lf 1130534358689366042) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244363) (lf 8191264170624869285896) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 8781623031379431981064) (lf 286725)) (node (lf 55528894308389) (lf 954848890023739420) (lf 7010591507102250238000) (lf 55528894308389)) (node (lf 8412670172896167501956) (lf 105560230543424) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123709958095056) (lf 138000118136864) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 109960827576452) (lf 85767946993675) (lf 747680004065902612) (lf 109960827576452)) (node (lf 97318390292645) (lf 954868679756480552) (lf 97318390292645) (lf 97318390292645)) (node (lf 13624688778) (lf 1117009263874359380) (lf 13624688778) (lf 13624688778)) (node (lf 130307430383788) (lf 1130504672948715562) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11879456909) (lf 1026926277485690944) (lf 972886377069330452) (lf 11879456909)) (node (lf 31339638464533) (lf 7822284272944942678060) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1103458883646619656) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264353848) (lf 1130525565549002822) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 85232590957989897410068490) (lf 8456585227) (lf 1071950177184858144) (lf 85232590957989897410068490)) (node (lf 11732696719070832476190) (lf 954862085505450036) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 5973385289) (lf 16844587028) (lf 5973385289) (lf 5973385289)) (node (lf 3211553) (lf 7305604282303086018568) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335431) (lf 3473755) (lf 1071933684510261260) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1008892085552283676) (lf 7969849224932702535736) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 918844282663174216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1603336999258325028) (lf 134705073340448) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017446539126980612) (lf 117656804573224) (lf 936833390257324052) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 954875276826345512) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323589) (lf 117656200757334) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902830) (lf 1130512369932877872) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013756563) (lf 112156226453515) (lf 999881586956828694) (lf 12013756563)) (node (lf 12416508055) (lf 8265105209906579554348) (lf 12416508055) (lf 12416508055)) (node (lf 121510599237829) (lf 1130500272620437512) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438225983) (lf 630578715964833800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14765236378) (lf 1008892084880736284) (lf 972886377069330464) (lf 14765236378)) (node (lf 106115624272048) (lf 1035926877858742324) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008925627905638600) (lf 138002265882644) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3309867) (lf 6272631650169745866760) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 855760899175350284) (lf 4630618117)) (node (lf 31338833158153) (lf 963864884028997672) (lf 7305793463174249873470) (lf 31338833158153)) (node (lf 119310502125765) (lf 1035937872572366920) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911075) (lf 1130512369127571492) (lf 16040911075) (lf 16040911075))) (node (node (lf 253969) (lf 864785690750451719) (lf 792723697592205332) (lf 253969)) (node (lf 12819226791) (lf 126450683035688) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 8456585306) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 1130517868027969592) (lf 2056437) (lf 2056437))) (node (node (lf 963857191810515078) (lf 117653784674315) (lf 8191183113528157863958) (lf 963857191810515078)) (node (lf 4362543157) (lf 1116987273641852972) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748167) (lf 1130525561388253192) (lf 119311441748167) (lf 119311441748167)) (node (lf 3285391) (lf 747672307484491784) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 810733700873879580) (lf 7010591500505180471332) (lf 12819095707)) (node (lf 14161633475) (lf 900822187169611834) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 1103483073842315286) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 7305676339897124077576) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3375481) (lf 7305739392490930634764) (lf 1122439)) (node (lf 102815948431523) (lf 1026919677798285352) (lf 8191327255104513048646) (lf 102815948431523)) (node (lf 14564270217) (lf 112158642618444) (lf 14564270217) (lf 14564270217)) (node (lf 16711999689) (lf 1103489671985922086) (lf 16711999689) (lf 16711999689))) (node (node (lf 1302663) (lf 1026919677798285323) (lf 855785088431357972) (lf 1302663)) (node (lf 105564995961004) (lf 8456585256) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553901350691461164236816) (lf 125351842627684) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007269) (lf 1103490773510832196) (lf 2007269) (lf 2007269))) (node (node (lf 5973155861) (lf 9329164378) (lf 747682203089240090) (lf 5973155861)) (node (lf 1414162721943142426) (lf 7527172400960118521908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076770979996205891734) (lf 1130504670935449612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 6493929528659879837704) (lf 3260687) (lf 3260687))) (node (node (lf 3422871587) (lf 864776897476165660) (lf 7453313359374526644262) (lf 3422871587)) (node (lf 125907840311491) (lf 1035930175990972474) (lf 125907840311491) (lf 125907840311491)) (node (lf 15034212510) (lf 1130494776270176282) (lf 15034212510) (lf 15034212510)) (node (lf 3227973) (lf 7453340364479616499720) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 738667307118788620) (lf 548875)) (node (lf 125906229502117) (lf 963856088204754972) (lf 7231979457584931782704) (lf 125906229502117)) (node (lf 56630687883331) (lf 1008911877164236864) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181475939) (lf 138001057775648) (lf 7181475939) (lf 7181475939))) (node (node (lf 352267) (lf 85771235967004) (lf 882787994900283412) (lf 352267)) (node (lf 130303739125925) (lf 1026926274868150312) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 117654858448982) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929871) (lf 1130514568553513002) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027202705) (lf 105561572507655) (lf 972891874627551252) (lf 14027202705)) (node (lf 1387137825643986964) (lf 8486367059599694495788) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 1103464381204840456) (lf 14430134419) (lf 14430134419)) (node (lf 1121531563521802424) (lf 1130517869235929162) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 711654513434574986) (lf 9060728944) (lf 882806686598234144) (lf 711654513434574986)) (node (lf 12953575583) (lf 963869284760207412) (lf 12953575583) (lf 12953575583)) (node (lf 8120901705) (lf 137999849668628) (lf 8120901705) (lf 8120901705)) (node (lf 3178789) (lf 738665108095631368) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3277151) (lf 7674521151578461880332) (lf 1597579)) (node (lf 11745419427) (lf 1026906485403975708) (lf 7674728341350577111096) (lf 11745419427)) (node (lf 40136939708425) (lf 9150539933640156676168) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789637) (lf 1103473179177041956) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552868493) (lf 125353654517800) (lf 90162369658900) (lf 112711552868493)) (node (lf 4228243499) (lf 116554273030184) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 1035951066443415642) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211025) (lf 1130517867491098672) (lf 7584211025) (lf 7584211025))) (node (node (lf 5704425491) (lf 112159246647372) (lf 7969732112650693017622) (lf 5704425491)) (node (lf 12013854871) (lf 1035922479141044268) (lf 12013854871) (lf 12013854871)) (node (lf 1098999269653364932) (lf 1130507969201946632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1040449) (lf 6051162634893771505672) (lf 1040449) (lf 1040449))) (node (node (lf 1302559) (lf 85770363011100) (lf 1071971067906097184) (lf 1302559)) (node (lf 12953518256) (lf 1116991671688364084) (lf 12953518256) (lf 12953518256)) (node (lf 1117015867454554312) (lf 138003608223764) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3457325) (lf 7969732104954111623176) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 7010501415318493364236) (lf 9463472261)) (node (lf 1400875) (lf 1035922479140667432) (lf 7969885257028256448574) (lf 1400875)) (node (lf 114912455614601) (lf 109959619412040) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1103500666968145956) (lf 16040911047) (lf 16040911047))) (node (node (lf 385035) (lf 1008900883591462956) (lf 891802890870751252) (lf 385035)) (node (lf 1450033) (lf 1026943867054456872) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 1026943867859796064) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1130534360702631992) (lf 2056439) (lf 2056439))) (node (node (lf 5972877333) (lf 1117010364392734806) (lf 7969849206241004863510) (lf 5972877333)) (node (lf 4362543145) (lf 837768494254080052) (lf 4362543145) (lf 4362543145)) (node (lf 122610110881943) (lf 137998104690700) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 882780298318872584) (lf 3178761) (lf 3178761))) (node (node (lf 14966841503) (lf 810733702350274588) (lf 7305766427282834440228) (lf 14966841503)) (node (lf 42336097181763) (lf 918836585679126586) (lf 42336097181763) (lf 42336097181763)) (node (lf 52232909938767) (lf 1130511268676403222) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391803) (lf 6789194527430081380360) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3187075) (lf 7305766414088694906892) (lf 1122313)) (node (lf 837765199746654346) (lf 1116991671687872552) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50032947060803) (lf 8265105231896812109908) (lf 50032947060803) (lf 50032947060803)) (node (lf 16644882632) (lf 1103492970520854566) (lf 16644882632) (lf 16644882632))) (node (node (lf 1187857) (lf 864793387331960839) (lf 936849882931986452) (lf 1187857)) (node (lf 3959857203) (lf 7084360466799689891884) (lf 3959857203) (lf 3959857203)) (node (lf 123709085524113) (lf 125352782200932) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147495) (lf 1103496271069052996) (lf 8121147495) (lf 8121147495))) (node (node (lf 5973155849) (lf 1117015860944044043) (lf 936833390257373210) (lf 5973155849)) (node (lf 102816351084699) (lf 7822338320538517733428) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348821) (lf 1103490769752735756) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 7305586267904576503816) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 7896107269240841109532) (lf 8781478932684030279718) (lf 12013838499)) (node (lf 125908377215173) (lf 102263037968442) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018385) (lf 1130507970409906202) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260743) (lf 7674728314962298044424) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 828739301008375820) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 963856090620674076) (lf 7305793455477668479024) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 1035933474525855808) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789635) (lf 138001863180320) (lf 15369789635) (lf 15369789635))) (node (node (lf 1400971) (lf 94567328481320) (lf 999881586956746772) (lf 1400971)) (node (lf 130303739076749) (lf 1116998268757737512) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920104460) (lf 8412724221582542372950) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324327) (lf 1130534359763107882) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 954873077803057163) (lf 738672804677025814) (lf 1812111379)) (node (lf 134152566751396) (lf 7896107278036934131756) (lf 134152566751396) (lf 134152566751396)) (node (lf 48933972254741) (lf 137997836353544) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 1103512764146368586) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 136348502573176) (lf 936853181466918944) (lf 1286173)) (node (lf 35738356228145) (lf 98964502954036) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709622509769) (lf 134702522892308) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260711) (lf 882780298318970888) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 6789095450437302304780) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 85770363551772) (lf 7674737348549831868472) (lf 26940786663461)) (node (lf 48933703852101) (lf 9150548940839411433544) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 1130500274499485732) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 9329000488) (lf 104457765650452) (lf 112711552966797)) (node (lf 7449600047) (lf 1117009263874179112) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898132620) (lf 125351842578522) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 1103512762401538096) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 963886874261880843) (lf 7969741119849947774998) (lf 46732801187861)) (node (lf 855785096216887446) (lf 8412724198492798189612) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232775720983) (lf 1130512367248523272) (lf 52232775720983) (lf 52232775720983)) (node (lf 925793) (lf 7231754255613330292744) (lf 925793) (lf 925793))) (node (node (lf 6375612447) (lf 7379472334386467536924) (lf 6789149506826970382372) (lf 6375612447)) (node (lf 5033746499) (lf 7527136375461634375738) (lf 5033746499) (lf 5033746499)) (node (lf 1558297154224209946) (lf 134700240994326) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 6789149491433807593480) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3539307) (lf 7010510422517748121612) (lf 13221601413)) (node (lf 32438747488291) (lf 94566456066088) (lf 8191327250706466537534) (lf 32438747488291)) (node (lf 14027399365) (lf 9150548943038434689100) (lf 14027399365) (lf 14027399365)) (node (lf 15503777959) (lf 1130534359360454692) (lf 15503777959) (lf 15503777959))) (node (node (lf 647215) (lf 94566456066059) (lf 828753594659684372) (lf 647215)) (node (lf 62126769446953) (lf 125351842578472) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535388905489) (lf 123152819372128) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056419) (lf 1130512370872401982) (lf 2056419) (lf 2056419))) (node (node (lf 3825393673) (lf 125351037190155) (lf 7969885235038023893014) (lf 3825393673)) (node (lf 16711622837) (lf 864790090541957172) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 137998104789004) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326217) (lf 972852292208459784) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293661) (lf 7527109337371195686940) (lf 7969885242734605287460) (lf 53330676293661)) (node (lf 42336097181701) (lf 963872582355566650) (lf 42336097181701) (lf 42336097181701)) (node (lf 69825364451359) (lf 1103496267982045206) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211583) (lf 8191147077034557440008) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4899282953) (lf 9060024331) (lf 8191210129628363997196) (lf 4899282953)) (node (lf 26941055131685) (lf 954865381221548072) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1117009263874228308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 1103500667102363686) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957261) (lf 102263641817146) (lf 936853181466918932) (lf 5435957261)) (node (lf 12148170899) (lf 810742499382820908) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734800) (lf 126452293779558) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986798679) (lf 1130525565414785092) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029859676187) (lf 125353386180708) (lf 8781587012478017601562) (lf 50029859676187)) (node (lf 1126002723126591642) (lf 7896161325630509187124) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288983) (lf 1130517865075179532) (lf 6510288983) (lf 6510288983)) (node (lf 3522841) (lf 8191029983444245594120) (lf 3522841) (lf 3522841))) (node (node (lf 15235080355) (lf 900805695837372444) (lf 7969849215037097885734) (lf 15235080355)) (node (lf 117111747289221) (lf 8265042170506912530496) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338081) (lf 1130517866014703642) (lf 6510338081) (lf 6510338081)) (node (lf 3457353) (lf 7969885227341442498568) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 909804095509004300) (lf 1335429)) (node (lf 1368103) (lf 85769423896604) (lf 8781623053369664536624) (lf 1368103)) (node (lf 963880284776317062) (lf 105561572851776) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1035953273856082082) (lf 134704133701664) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 42333143932933) (lf 109955994943499) (lf 792718200033984532) (lf 42333143932933)) (node (lf 1062944631225090188) (lf 963880277192015912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082829) (lf 1026938370301657174) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332567638062) (lf 1130507971886301232) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5570256915) (lf 109958679560203) (lf 882787994900365334) (lf 5570256915)) (node (lf 12416606359) (lf 954857686519414828) (lf 12416606359) (lf 12416606359)) (node (lf 1531272257522401300) (lf 1130494775062216712) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800671) (lf 1130534362313244752) (lf 8523800671) (lf 8523800671))) (node (node (lf 18143888187405) (lf 900805692213231644) (lf 972885277557686304) (lf 18143888187405)) (node (lf 4362592289) (lf 1008905281033994292) (lf 4362592289) (lf 4362592289)) (node (lf 136904298930389) (lf 134703328296980) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457321) (lf 972852292208558088) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 7674539165976971395084) (lf 2483101701)) (node (lf 26940786663433) (lf 810742494416699432) (lf 7969930289725995352120) (lf 26940786663433)) (node (lf 12101460469257547055112) (lf 109959619231816) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1892455) (lf 1130507971080994852) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 136348770959400) (lf 118753161642004) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 117654858416168) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 126451354222682) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 1103490772705525816) (lf 811059) (lf 811059))) (node (node (lf 5838725143) (lf 1026937269984591883) (lf 7010591492808599076886) (lf 5838725143)) (node (lf 1107989974287171734) (lf 1035922479409578028) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 65426780905495) (lf 1130517864806744072) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 675614712372822024) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 774704904928591900) (lf 7453250307880231714852) (lf 4228112407)) (node (lf 15235326147) (lf 864793390150582330) (lf 15235326147) (lf 15235326147)) (node (lf 15101304989) (lf 1130494776001740822) (lf 15101304989) (lf 15101304989)) (node (lf 3326257) (lf 7969741112153366380552) (lf 3326257) (lf 3326257)))) (node (node (node (lf 73735) (lf 3482023) (lf 7010555458514021908492) (lf 73735)) (node (lf 90068884478223274941366282) (lf 954862082686615592) (lf 7969930296323065118788) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 9150593979034708475980) (lf 13490495625) (lf 13490495625)) (node (lf 131407143297191) (lf 1130500274633703462) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 963869285364187188) (lf 828759092217905172) (lf 1302673)) (node (lf 91882494649641645491159056) (lf 126451354222632) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 101553310987325458780586000) (lf 1117015861346893920) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 1103500668712976446) (lf 1859763) (lf 1859763))) (node (node (lf 3825475605) (lf 9329000538) (lf 8191291199919214952470) (lf 3825475605)) (node (lf 1531963) (lf 864790091615698996) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 1130496974353940492) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326221) (lf 675614713043927048) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 837755301054070812) (lf 7969786164642314584102) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 102262098313274) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 105785658223678075989245982) (lf 1130525562327777302) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 7453313342881852227592) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900799099506311300) (lf 864776894657298439) (lf 8781587004781436207116) (lf 900799099506311300)) (node (lf 1351106279510458404) (lf 102261695397928) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13691871426) (lf 9150593983432754987092) (lf 13691871426) (lf 13691871426)) (node (lf 13355938164155175485482) (lf 1103512761730449446) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288604689) (lf 102262098051083) (lf 936856480001851412) (lf 3288604689)) (node (lf 12550824099) (lf 7896044227642150830124) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 136347495825514) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 1103496271203270726) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707987) (lf 126451354222603) (lf 792724797103849504) (lf 50031738707987)) (node (lf 69823216705583) (lf 8486457135990288580660) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287332425) (lf 134700240912404) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440925) (lf 6125012661583527231496) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 954848888949997596) (lf 7969849217236121141290) (lf 1351717)) (node (lf 7822338331541218279556) (lf 954868681635692608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025179345) (lf 134701180551200) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375437) (lf 7969930263337716285448) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 675616911396077580) (lf 548869)) (node (lf 55528894341157) (lf 954848890426392604) (lf 7231952435987167510576) (lf 55528894341157)) (node (lf 1630279) (lf 105560633196608) (lf 1630279) (lf 1630279)) (node (lf 123709958062288) (lf 134701985955872) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1138699) (lf 85771235835932) (lf 792716001010696212) (lf 1138699)) (node (lf 97318390292621) (lf 963875879145439272) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1117009263874408532) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1130507971483648042) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 105562176880704) (lf 999907975236206612) (lf 14026940557)) (node (lf 1387139475112869924) (lf 7896071249239915102252) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 1130480481410842632) (lf 14295916739) (lf 14295916739)) (node (lf 16712130777) (lf 1103512763877933126) (lf 16712130777) (lf 16712130777))) (node (node (lf 102815008792731) (lf 9329164394) (lf 855780690384781344) (lf 102815008792731)) (node (lf 12953575611) (lf 963869282344288308) (lf 12953575611) (lf 12953575611)) (node (lf 8120901717) (lf 134701180551188) (lf 8120901717) (lf 8120901717)) (node (lf 3244321) (lf 7453178234893030866952) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597575) (lf 3490139) (lf 7010438364923710062604) (lf 1597575)) (node (lf 10847144904496058220550) (lf 1008892085954936860) (lf 8781505964177399201848) (lf 10847144904496058220550)) (node (lf 1646665) (lf 9150503904843137646664) (lf 1646665) (lf 1646665)) (node (lf 1603336999258325028) (lf 138003608223776) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017453136398098442) (lf 123154362794024) (lf 972862187813158932) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 1026932871938015272) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 1117010363386036310) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958062) (lf 1103492971191943216) (lf 1958062) (lf 1958062))) (node (node (lf 14161240211) (lf 1026932874287022156) (lf 1071939182068498454) (lf 14161240211)) (node (lf 16577405079) (lf 8412679162496524402732) (lf 16577405079) (lf 16577405079)) (node (lf 9003002018649834406084) (lf 1103483072902791176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040505) (lf 5534653800828964536328) (lf 1040505) (lf 1040505))) (node (node (lf 120956816408716) (lf 1026906483658653724) (lf 999907975236206624) (lf 120956816408716)) (node (lf 12953567416) (lf 1035926878798266420) (lf 12953567416) (lf 12953567416)) (node (lf 1117015867454570708) (lf 134704133701652) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375405) (lf 6493992579054663139336) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 891789696731185164) (lf 2483200005)) (node (lf 31339370061833) (lf 94564040146984) (lf 7674728344649111994430) (lf 31339370061833)) (node (lf 13490512069) (lf 1035937873914544200) (lf 13490512069) (lf 13490512069)) (node (lf 15504007367) (lf 1103492970386636836) (lf 15504007367) (lf 15504007367))) (node (node (lf 385041) (lf 918828891043889196) (lf 828752495148040212) (lf 385041)) (node (lf 16040452263) (lf 7114276904) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 136347495825498) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1103500668310323256) (lf 2007267) (lf 2007267))) (node (node (lf 2214780949) (lf 1008923973335646294) (lf 7231979443291280621590) (lf 2214780949)) (node (lf 3825639465) (lf 94566456623148) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 1103512759717183496) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293443) (lf 792708304429285384) (lf 3293443) (lf 3293443))) (node (node (lf 14966579355) (lf 8412526031313100505116) (lf 7231952429390097743908) (lf 14966579355)) (node (lf 15235375299) (lf 900822187572265018) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034775) (lf 1130504671606538262) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 7453250292487068925960) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3408249) (lf 7453313345080875483148) (lf 1237127)) (node (lf 102816082649251) (lf 1035926877187244072) (lf 8781650087062056714310) (lf 102816082649251)) (node (lf 7969930299079227113608) (lf 1117004865827897420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16711983305) (lf 1130511269750145062) (lf 16711983305) (lf 16711983305))) (node (node (lf 1433735) (lf 98963563118603) (lf 882806686598234132) (lf 1433735)) (node (lf 97318457409680) (lf 136347495825448) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556937) (lf 1117018059967381604) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 1130512371275055172) (lf 2007253) (lf 2007253))) (node (node (lf 3825475593) (lf 1026943869403299936) (lf 828746997589868570) (lf 3825475593)) (node (lf 105015911276715) (lf 7822320306140008218676) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002144061472918) (lf 1103486371706159116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293455) (lf 6789077433839769534472) (lf 3293455) (lf 3293455))) (node (node (lf 6644097059) (lf 864776897878818844) (lf 7674674288259443916838) (lf 6644097059)) (node (lf 125908377182403) (lf 1035930176393625658) (lf 125908377182403) (lf 125908377182403)) (node (lf 123160269340830) (lf 1130496975293464602) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162439) (lf 7674701293364533772296) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 747674506507747340) (lf 286739)) (node (lf 125905692565637) (lf 8265105201110486532124) (lf 7305766433879904206896) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 1008911878103760960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806339) (lf 134702925594656) (lf 6778806339) (lf 6778806339))) (node (node (lf 614411) (lf 1116978477548142599) (lf 891795194289242132) (lf 614411)) (node (lf 130303739125901) (lf 1035933474257109032) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 117655261102166) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 1130517867088445482) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 936845489248239752) (lf 105562176995392) (lf 1071971067906097172) (lf 936845489248239752)) (node (lf 1387139475112755220) (lf 864785693971841068) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 963886882651390098) (lf 1130485978969063432) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056379) (lf 1103500669518282826) (lf 2056379) (lf 2056379))) (node (node (lf 837756402579759242) (lf 8456634379) (lf 891813885987192864) (lf 837756402579759242)) (node (lf 12819325087) (lf 1008905279020679220) (lf 12819325087) (lf 12819325087)) (node (lf 123709622509781) (lf 138000118136852) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162407) (lf 747672307484590088) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7969669056758351577100) (lf 1335443)) (node (lf 15503515811) (lf 1035913683316555804) (lf 8191237175415384080440) (lf 15503515811)) (node (lf 48933703852103) (lf 954873080621727816) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789605) (lf 1130494776941264932) (lf 15369789605) (lf 15369789605))) (node (node (lf 95118293049477) (lf 126450682626059) (lf 91262015504404) (lf 95118293049477)) (node (lf 7449468971) (lf 1008922871206674472) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132676) (lf 123152416637018) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210993) (lf 1103500667773452336) (lf 7584210993) (lf 7584210993))) (node (node (lf 3557007381) (lf 112157702848523) (lf 6789149499130388987926) (lf 3557007381)) (node (lf 12819161239) (lf 94565114265644) (lf 12819161239) (lf 12819161239)) (node (lf 1098999269854716100) (lf 1103489669972656136) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 991345) (lf 6272523563778688778248) (lf 991345) (lf 991345))) (node (node (lf 2214846491) (lf 6641602571436743295004) (lf 999917870841004064) (lf 2214846491)) (node (lf 1597507) (lf 98964503134260) (lf 1597507) (lf 1597507)) (node (lf 52232909840411) (lf 134706147213332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506477) (lf 8191093033839028895752) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 7453223273088327909388) (lf 11074084997)) (node (lf 25841543503907) (lf 94565113888808) (lf 7969903271426765963326) (lf 25841543503907)) (node (lf 14564270279) (lf 1117002667207360584) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 1103503965503078436) (lf 16040911015) (lf 16040911015))) (node (node (lf 647179) (lf 1026915279751708683) (lf 936838887815544852) (lf 647179)) (node (lf 35737416605737) (lf 123152819290152) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 1026943868799320160) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1103489673596534846) (lf 2023651) (lf 2023651))) (node (node (lf 2214780937) (lf 117656804900950) (lf 7453367393773962166294) (lf 2214780937)) (node (lf 8120705081) (lf 7379562419573154644020) (lf 8120705081) (lf 8120705081)) (node (lf 135804250415303) (lf 1103464381473275916) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 891787497707831304) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459926) (lf 9150395794262824747036) (lf 7674701308757696561188) (lf 999903581552459926)) (node (lf 55531042021443) (lf 918836586081779770) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364451415) (lf 1103490770423824406) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 7231916385199915925512) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1140924421) (lf 3219847) (lf 7453340366678639755276) (lf 1140924421)) (node (lf 837764100167843978) (lf 98964502642728) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 58829979623499) (lf 963886876006727764) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644866248) (lf 1130514568285077542) (lf 16644866248) (lf 16644866248))) (node (node (lf 1140957193) (lf 900822184887795723) (lf 999900278654697492) (lf 1140957193)) (node (lf 1482931) (lf 8264952087519248678956) (lf 1482931) (lf 1482931)) (node (lf 123159329734856) (lf 1117018060370149476) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121147479) (lf 1130517868833275972) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573028833030750228) (lf 123153758814215) (lf 7231952423892539605018) (lf 10330573028833030750228)) (node (lf 1126004372998078634) (lf 8265060178308352278580) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 48934106603593) (lf 1130512367516958732) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 7453160220494521352200) (lf 3277079) (lf 3277079))) (node (node (lf 15235063971) (lf 900805693421453340) (lf 7231979452087373643814) (lf 15235063971)) (node (lf 117111478853765) (lf 1116994970223247418) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690018337) (lf 1130511268944838682) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 7969876220142187741192) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 855760899175251980) (lf 1106053)) (node (lf 1026919682161262724) (lf 1008892084881145884) (lf 7969876242132420296752) (lf 1026919682161262724)) (node (lf 98531217821735768159698950) (lf 1035933474928508992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 134703462531104) (lf 15369789603) (lf 15369789603))) (node (node (lf 1663115) (lf 98965375057960) (lf 738675003700232212) (lf 1663115)) (node (lf 792728653582860428) (lf 105561572507688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495237412451287052) (lf 1008923971792142422) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324303) (lf 1103483075587145776) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422724115) (lf 963880280480464968) (lf 792716001010778134) (lf 3422724115)) (node (lf 134152768102564) (lf 900814490990870572) (lf 134152768102564) (lf 134152768102564)) (node (lf 1531272257522516036) (lf 1103472077786349576) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007261) (lf 1130534361910591562) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236565) (lf 136347898544139) (lf 972881979022753824) (lf 18143888236565)) (node (lf 35738356228129) (lf 8412724202890844700724) (lf 35738356228129) (lf 35738356228129)) (node (lf 136904298930391) (lf 138001057775636) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309863) (lf 891787497707929608) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3440993) (lf 7010456379322219577356) (lf 1089541)) (node (lf 31338833174565) (lf 1116978477548830748) (lf 8191246182614638837816) (lf 31338833174565)) (node (lf 44535120437257) (lf 963880279876485192) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1103483074781839396) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 7516520459) (lf 107756703186964) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 116556688949288) (lf 11879702699) (lf 11879702699)) (node (lf 8707854107422429315212) (lf 1117018059967332442) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 1130534360165761072) (lf 974931) (lf 974931))) (node (node (lf 83418980840616371454885892) (lf 116554273030155) (lf 8781415873493153955862) (lf 83418980840616371454885892)) (node (lf 1107989974287270054) (lf 1026915280557473836) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 48934106488855) (lf 1103492968507588616) (lf 48934106488855) (lf 48934106488855)) (node (lf 925761) (lf 7305541231908302716936) (lf 925761) (lf 925761))) (node (node (lf 2080595991) (lf 7895981168451274506268) (lf 7674593222366639472676) (lf 2080595991)) (node (lf 13356277955) (lf 7896071256936496496698) (lf 13356277955) (lf 13356277955)) (node (lf 1558295504352788506) (lf 137998775877654) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 7231871349203642138632) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3260783) (lf 7453232280287582666764) (lf 13221798021)) (node (lf 58827831894059) (lf 864790088797028392) (lf 8781623061066245931070) (lf 58827831894059)) (node (lf 114912455598217) (lf 963882478899740748) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143526567) (lf 1103475378334548006) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 864790093830291508) (lf 855775192826560532) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 1117018059967332392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62128917192781) (lf 123153758896224) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 1130514569895690302) (lf 2056403) (lf 2056403))) (node (node (lf 5972877321) (lf 126452897726554) (lf 8191246163922941165590) (lf 5972877321)) (node (lf 16711688377) (lf 8265006135112823734324) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631447) (lf 1130493675819008012) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178765) (lf 999873890375335944) (lf 3178765) (lf 3178765))) (node (node (lf 4362346513) (lf 837755298638151708) (lf 7969930278730879074340) (lf 4362346513)) (node (lf 55531042054213) (lf 1008908577555562554) (lf 55531042054213) (lf 55531042054213)) (node (lf 105784551419033653416149022) (lf 1130517865746268182) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 7010591485112017682440) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362793995) (lf 7674737324360576057356) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 963872580610506792) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 116556688998484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098538) (lf 1130522264866586662) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731785) (lf 102260621656075) (lf 972881979022753812) (lf 2214731785)) (node (lf 1532083) (lf 7084387488397454164012) (lf 1532083) (lf 1532083)) (node (lf 123159329702032) (lf 1117019159479058534) (lf 123159329702032) (lf 123159329702032)) (node (lf 16712130791) (lf 1103512763743715396) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 125351842578443) (lf 747687700647411744) (lf 50029725442067)) (node (lf 9224227823600260169882) (lf 954862083089530932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882121) (lf 1130525561656688652) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 8781325793804024987656) (lf 3162395) (lf 3162395))) (node (node (lf 12013887651) (lf 7822338307344378200092) (lf 8781587019075087368230) (lf 12013887651)) (node (lf 125907840311429) (lf 900825486107148352) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332287299617) (lf 1130522264061280282) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490121) (lf 8191246156226359771144) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 936825693675880460) (lf 1597573)) (node (lf 56627600613411) (lf 1116978477548650524) (lf 7231979461982978293816) (lf 56627600613411)) (node (lf 1035937878814244998) (lf 1116998268758130752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 138002668584992) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 109960491499560) (lf 828746997589819412) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 1026930672914726952) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871749) (lf 9150611998930776129622) (lf 130305886871749) (lf 130305886871749)) (node (lf 110621361578709332299202606) (lf 1103489672657010736) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403111059) (lf 954875276826345483) (lf 891795194289324054) (lf 10403111059)) (node (lf 12819308711) (lf 9150539918246993887276) (lf 12819308711) (lf 12819308711)) (node (lf 121510599237843) (lf 1103475376321282056) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523735135) (lf 1103512765085892696) (lf 8523735135) (lf 8523735135))) (node (node (lf 1279039888305635348) (lf 918820090991149084) (lf 999906875724562464) (lf 1279039888305635348)) (node (lf 35737953509409) (lf 1026919678603984948) (lf 35737953509409) (lf 35737953509409)) (node (lf 136903762026697) (lf 138001863180308) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162411) (lf 999873890375434248) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 738667307118886924) (lf 4630585349)) (node (lf 31338833174537) (lf 837764092583575592) (lf 8191291218610912624696) (lf 31338833174537)) (node (lf 12101460473106039095304) (lf 1008916275210747976) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 61029808136231) (lf 1103489671851704356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980775231620) (lf 8456044555) (lf 122052099178516) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 117655261069352) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 126452293746778) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 1130512370469748792) (lf 679987) (lf 679987))) (node (node (lf 10256777031044682629126) (lf 116555749425163) (lf 7231952421693516349462) (lf 10256777031044682629126)) (node (lf 1107989973884518550) (lf 1035922479812231212) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038939215151174) (lf 1103500665089097736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 693629111150739464) (lf 3219847) (lf 3219847))) (node (node (lf 6375596055) (lf 774704906270769180) (lf 7969759141945038684196) (lf 6375596055)) (node (lf 13624729795) (lf 864793390553235514) (lf 13624729795) (lf 13624729795)) (node (lf 14832804045) (lf 1130496975025029142) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 8191102041038283653128) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3359091) (lf 7453277316283856453644) (lf 188423)) (node (lf 90068884532267570048622602) (lf 963869282075574312) (lf 8781560015069509140550) (lf 90068884532267570048622602)) (node (lf 14564335817) (lf 1008918475173527628) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 1103483074916057126) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 963869282075574283) (lf 855780690384781332) (lf 1433745)) (node (lf 106114751783085) (lf 126452293746728) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901283135817486237712) (lf 1035953265735155812) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 1130522266477199422) (lf 1728691) (lf 1728691))) (node (node (lf 5972959253) (lf 7516930059) (lf 8191327228716233981974) (lf 5972959253)) (node (lf 34638576050203) (lf 864790092018352180) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571270) (lf 1103478675124649996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 6051207670890045292552) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 7379562406379015110684) (lf 8191147093527231856678) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 102263037837370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025162911) (lf 1130534358420930582) (lf 123710025162911) (lf 123710025162911)) (node (lf 3547567) (lf 7674674271766769500168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900799099506311300) (lf 918820090991050763) (lf 693636807732150292) (lf 900799099506311300)) (node (lf 1351106279510458380) (lf 102262098051112) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112163810721930) (lf 1008922873220038740) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906676941) (lf 1130534359494672422) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 102263642112058) (lf 972885277557686292) (lf 5436088337)) (node (lf 12550824083) (lf 837764094731173932) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 8456634474) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 1130517868967493702) (lf 2023655) (lf 2023655))) (node (node (lf 85231410240267290920763402) (lf 126452897923174) (lf 828753594659684384) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 954862084163272756) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526963769429) (lf 137998775795732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 6272586614173472079880) (lf 3490077) (lf 3490077))) (node (node (lf 29140078338083) (lf 8265096193911231774748) (lf 7969903260431649685546) (lf 29140078338083)) (node (lf 8412634141899923931268) (lf 954868682575216704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961617) (lf 137999715434528) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440973) (lf 8191291192222633558024) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p39734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6407b93479a92013494a53459646395473f81df266602443a287110e1e0b3414c82c104e200bc95f8dfb01164d1499680fd1c554d1638782c126660244138802526324c1c07581cd1e454cb61528b2b80c2291e52380d696474ccc98c874505160a440298e951d6e02341518b2b01ca06b40e681c91e46377c715930700be03f406b87630e861e4c9968e7f262a08f4591532d965607246ef8e2b063e054476648c391861e3a595ce2b265a039c5958d492666014c98c807aa5470b5c9518222a68721b43c7532da6661d14148805326321c3c1c883ad265a4a546a453339c564ccc0e48ddf028e36c2999c745267e38ac15d870f07220e8c999534190de1de299fc7110e1e0a6c14f809505824cf298cc7450e221c3c06c80dd01be0e44170931905360a7c99ec1eb04e14c663a2870f01ba037c1c882e11d6e0e4c06c8273015a041c08184811e3a38ac1d68d491e2e4c6418f805d011e39fc152823d0f714a1624392a7094212747848ef91e3a018c25e83b108524ce479185e50bd217ac2989284a67721b43f35339897a018c0dd80d70ebe1d8c39d8743100a1fac26e85c7081d4cde06b8779266b21bc3b047458e8a38ac999cecd02ba36c2523ca470ecd4bfe38792fea61b035c9868782a6631c3c997c093031d4aae36c86cd00ce01a419d47458e8a01946a4932d1c551d1638792ab0e8a3adc1d1839101ba0b8a3a2d2e51d2a1d1413a8e5504ee35ec71593291a924cb6190932b829e377a994c0532617040c03d52bf838a4bb2955c74525ca3a5406f82bb1d6e09d413b8e551af6014c7158b231657056c6d84b2380f6352251ec76f0f2b21643ca48c390da1d323a2ca3d11860d4c51e88c307463adc3a292ab0426395411a831f1cfd230e3a292ab257e3b3459582131caa081412282411186352475b8b2325dd2cae36c86c506252c8e3a280df261528f651e870f26520e4251ecb23147a2caa994c74501be039c985c2c5057639fc75b823d046a352472a804f00f52c8e36b86cd039a07240e28f231bbe4c2c78b92a716454c9e243847496473c242b4853b16454c7e439885e96571b5c36681cd039207147918ddf1bf616bc78b92a71e1215a429d8b2aa5cb1c3c10dc09504352c9624e8480948f088c51fc7490f2d28f638986d70d9a03840e681c9038a3c8c6fd8e2b0b9e17242d793091e2e4a9c2408569136e2c940d3849d0c091d1636b86cd14aa291c9938745039a07147918dfb0b9e16bc5228f17254e15a23a2ca550e8a1cb45204891809a01ea426c87110991d16448870f112a4aac36c86c50e8a3b341d682bb147e064c00d802f042a36c41898e55060a28f251fc7132646069a448c8950e1e28fc5238999031e4b923a2c393149e1c3c51f8895263e3a5412b889111264c6c1d18e2b0e8a3ada993c70f147e2254523871303924c4c6fd8179034a2662992c2bb2647041417353218f2e035c3a48766a6271c3c989531f8e1e086e160826c8427084c00e821aa63b116c97c531b9c564c660d6870f035e06c46fd8ddf262f024c989531583c6088a989c11f03254c4616b930f81ae1ecc986c86d0ebd1ee608082d70f661cec3af80d7097612f498147458e1e03f416b87b30f721cec3a2875f0f12035c9838f230bca17ac0ed81952612063c6fd530b9bf638ac98487130b5e06944dc5309832e36c2983c4c9098a4c0e78492a71e2d4be60328080a5574be49818d4900ca4bec9555303a5e24be438586611d9a4c0c982ca510e522952981c23f048a39fc72a930180d20b140f48232a5ff037c08492fd875a0e4297dc7110daa1b1402780510c754be69788f210d9a1b1438683211bbe054c71552f7803e00cc10852f1a5d24bc297ac05108ad4bce081807ea5e32d243948b44a5df042417352ed8e1e4bae0498192a5d31c9c973c72f168d4b960bc8dfaa5c71b9c1f485bf0a4d4b3e96787ca83eb1b9c2c9870c83e707cc0fa86e0a5c302ac25c52df82f2067a96ec8670f8321c43e052d98dd24b6296dc6f5081614fa96cc2ef06254b5e37d86e306ae1c3296ac1ed00694b4e16a8b36a5a31b8c28285930a514b3e43987bea59b13f428c52cb8efa20464348810a593203440fc873103d4b1e2de81a6903321cc40c52c58e1e0dc41b982fd04d54b0e3be87c390d21f0a960c4ff0b654afe59d8729166d4af601780310c394aee36a86c724e94ae61608268a56f0afc13552b58b7e19fc1f984aea56715bc958c4fb0a2d155600d803107f904a62ad855502514abe032810900f54ab603292ab88ca0202954c3bf08fd4a9e04b83bf09094a9616c92a38f1e21b43d943758e1e0dd2328c41f03df191c32886e083db07b40f786e0a54301ac20f529f80d6107294ec09709094a6e38585aca533118403e52978b7612d294ac06500f520ae436882aa52716ec25c52918e1e2fca947c065251b118c03f528b8d061c6a944c065021201fa943c06508ba01fa942c40f25071374940c7e710da20122b3c2bd0d5111fe04b847e8ac3159c3688560a4ff13dc06e85e4a4fb34e42d78d44a4f3025c1dc9278a4f701ac22183b7083d115e032810b08ae01f293cc49908fd49de36b86c924eb170c38d5273858609b241ec871107949c62dd871aa4df11bc2db44ed89da03aa936c127031949ae2838509006949a62e384ff0b61317626984d918b9) (ReplayFast.packedGroup 6 0x4e5c6b88f0d089a0134979473fa7ae4c649e8832127d21cfc26384cb27a51cfe98c93d106424f5c9f48d0f01fa018415480c3265a348404680d7269a1d843b187670e7e1d0c3a487a10f26216c9ef82a9167a0b3c1688cf11a7219c434d863d0c7e34d49ad835702a619b42278d4099e31b543668469254e4f4c32f863f19e12cf60f1808d0daa1b3412e86711a724f4c953863f0cbe2cf29efc1e3011a0184154827304ba19c49ef93d2a65b1c3c04a82c104da09c499f828b005e07749ec92bf265a022c68853e981fa1c3c11e93e9012a0b041368271267e00940178033257e4fac9f3808b029e36ca9f5c4c1098e13342428f0d1e26041c0e680eaa7d34fac9f484c709964fc49f9c14f1ba54fc695393ef829e37429f6ce8d254e3a2a9f5c08d27c94fa611e80fd269a4f960a78dbea69b0184154934ca7af4f4403093190552030c36a86cd27ae4f0c68a823d27ca386c953865f1c32132c31f88af15b62b7c9f3868b1c0a4d1c98753e580c20aa404784c701ae1d8c3a1879327ca38149f3c09505821c3c13881dd26594f9603082a926294f8e240849d090e00e405153e183c64f7e31f822aa7bb018498a82290c7e3a2a9edc8630f254f169e28e48a7b308d411e8d189c6309ec13b8e30a7af019403082a90e1e4f5c03d80dd01be040c0858391267e355470f839325ca02249af82771c094f5e389801b009a013c95f933f1aaa069c6ff8d851bc2066c13d823513314f564318750a7a734e49538d34a7a30c8406193cf9b7a380c0a38d8ca79b19c473753cb898e132c9e4ce6f254e39aa9b1c05f01ae4d8c09f53c790e61f2a9e2c27304ea4b94746449d812e4a9c2408d6f093a3bfa9e1c0fd01f2345260acc1526b61a3c60e53c1836206dc6f053bf84ea355a9dece6f0c7e3bea3dac7b501494eee4378758a7731c3c6648bf104a605ec987d30f05b14ede7398b251ab54ed66f28df30c7e4a9c6f853b39dfe4dc478c53b19ade4dc46bb531f8c461b0498f883a8e3f1c7c66253af8d1e1a2466253ad820e4eae02980b6a74b023c9d2806103924dc474981bb27534ea406b53a580ce03b408080f901e63a3c69093a51ab94ea63b187430f2608a29d3c86f0f414e96026844d00f94de6030938099e31c3c9bc8cf0a54b1a2c65f4b419cde34e49c080f925492cf659e8b410d162af29d1c1af0332035c05193a18ebe21b43ab539f8122013405b539d8e1e2fa43458be4a737019c03e93998e2601340d45397898e132c77d53958fe21d2e06b874b0ed14d663c787970e761d243a687ef26b14e4e3a193918ec6035a9c7c0d70ebe1d8c39d87430e9a1fac9acd35900ed4e361d8938b81ae10443b1938990c61faa9c3c797105e1fba9c2c06100c639aa9c1c1dd04e14e060f18224a6ff3a949bec63f26f70ed420b4b2581222c929bcc25317cd4dde1da853b082d4dd631f8410a6e70b0413853718ab617a29b7c4c709964db675492a71d494c4e33883b50b5e11ea5a1c09326252af659f8b430d2a2d1a4d9d2a71e09030e061933f25ca0c7c4d98abc9acb044408c92bf1bcd2af67428e05065e05446df49b381860c7c99f82c50e261c3c55e83ad07220cbc0e281a71aca26cc6e38e0d26d7051c6cb49b384ee4dac6db8db3073e06644d9536b829605446c253699be24a9c6f94d659aca35540a88d50a6c32b841298a7ea51f013c947535f820213049af535da6ba035a97ec07b009e362274cca4f14aa1a2c52847b58eb221bc3da4abd863e3a64704832f02a2370a061c31f01860b1498c934925fa07340e48abca6b7308460d8695182d2af69ad83ad03d201a411993610caa2af29b3c0fd073e4c4255ec6d70d9a15a49b28abd26ce4da429d8db7073e371a9b4ce19073e3afa9b3ce27073e3b2a55ecabd15821a2c55f536595222a5c3458a92a6c71db44318762a6b7014c034936100f64d6c9b18d1502a234a29b1c247029e38329b0ce091b86054474c52fd858a1c3c97e535f81ae1ac49aec76705b61eee3a487baa6b7371c1238d0ea6b3001c20853578ce2374a9a9c08b011a379a061c2c50e1e030c1c8831f07594c6e6f481b71b851e7e6f381b71b7d030e03480dd03921e7c061831f11224d4a3cfcdbb1bfe051c6c440c3839203740618e091b86053c692804d00d201ea061d319058a024498d935703c207140e481cd035a1c4414c8275063e030c1d6879e8187024406180fd02024d5470f8b251c351e7e157808d0f3e37846db8e270232017c266935501ae386c3b192a70e8638643b688c58a7604fa3cfc2af011a4d643d9873b0ebe1e7c12e935b073e2314588869701ad4d6e6e38ecb00be133406b5359855e024416b82d9073e1ac46e38ec500be4d545928ec0a6af07246df8e05063e05447425355855e02342638671165e09743d0873f0ec2035c07e8de10b5e389a9a9d3531a4a091474c53538486090469453498e1e037497e53478e1e094c540869514f54cce5278a550d2a293298dc70f03e209c298cc745063e3b341978ddf02a238aa64ac04d00fd2c8e1028c948e8b2c8c72a9333263239fc3a28239268d1d1698d8744a68b0e4c95147459cfe4ccc04893190e1e4d1475b82bb26921d141c8935187464d3e95580ea8e8b1d1499982871d2a0aac0468061039a3c8c983934d81ae1d8c9a5c7430f264c529a4d3331c56)) (q (ReplayFast.packedGroup 6 0x4ffc7118dff168650840d28de11c0a22cc1af8d55277e274c22c845f1c2a12e4a268e1e9aff36146c494210e261c3c0a78d7f1b1e2d0c6c081a506be22cc9df872713b9513ea278dfaa84307aca104d89a87e08e46c45453856e1a9aa28c067039615340a2544f86be3a52a26c48f13a91f9643187e4a89707ac14d5449856e39623f8c7dd0fe1511e0a78e02a88b06bc701544387460ba2a20c0910e1e0a1c136543f9b1a056c70149f58e4e27d29d0d3a101ad50f6029828b03d60842a1dc76101ad50e6741835f1d3950de04a9412a8431c3c04a828504dd4ffe0a494209bb74ffc6ed54358e4e33b2a19c35f02fd50c607b80ef1c1237fc4598d54a85f4f543ad542d8e1e071415d8390a857023412d5429a802035aa13c2cf05a2306aa12c2b704e1504e3879412a8471a9c71547cd90e21f32a10c15b1b6d507e0c7941d968650645a18e38a837506471cce391b6d50660ad9417829e35fa351c64f058e1a8aa0acdb302ae37da0c7c18f1b01503e1d18deb281b059c6f053ab864a0e9a5aec80b0fba1d725a5c2b905d128163948c1c9167024408282912755063e0c78de311661c3ca088d1100ca2d74027930b00f64efc06f80dd13ca28d44ec839106f637b23a5c74b1015063e459818f0d8a1b640fe831516960c146f5835b140a344411c8de5064a05246d94a058e261b1436b806516ba2814294852d0b3e01440404b5d80ca1c4c0d4939926152d2e36286d903fa0c54459870f16962eac5ae940d06f60d6c6f683211b6605343858df69167063ca0694111a2201944598de3281e04246f0808302be11946fb540f9bd208d46f2940b863e0ea2459d4111a225034a0588b3281d504e0f882bf04e1503ea0792af075150460ad8de0a81f1c4c36286d700ae014c29681a916ff28145bf8131139528160978133140950366f5815d1bc1502e36286d906a60c4aa04c7a5002a20bc3a354078f8a1e7642e879ca80b006c02681ab03214c3698681daa80321643b253ffa7fe36dc0b48d0ea7ff055c0a98d149bb7376c711814f1a814ff615e86a6a7d71a9c6ef536b846a38f2410c87110412ea63948ba894d34fac68048b39b0237840a383211b651f2e3b380d6843b37b45a18dc8831f1c3c53e8ae5031e0de41bd8a91074e0d5c534418f8e1e22d438993ff043a37845a181c5257e063c6db8d85003606ac459930b0292345210ec7cb043a05749b5421d8f964ffc45988b50e261c3c571936b02b60c846d98d0f038a4afc0c7801b04394dae6bf8b431b012b8e6e38b431bd51f2e572872d0f95203e438880e8f972a443e5815126d529a63938ae28f971c3c53e834127fa1f2ca00887315c61efc1ac8a69028e500e1768308a7ff37b47088b4327fe37221b1c2ed06c550063938ae4a7ff051c6cd53fd8e1e29f41b182ed06a629a29fdc2711d0d4fe639b8cfea7ef09843d188630f264fd69c093f18c7a1a829f5c72f19fd4fa61768306a7bf3b5c2638ee2a7b3024c387826f04da00bc07492ec9d3307741374b4383862d0a71cc1491b09032e597931901963a6255ecde70ce237ca065c2cd165e030c98c80cb25561b543668e39047609041238e2f1a3a013c97f928f00fe2af47394e39859a2cbc061931901964aac7308235047a38e469493d925ff037497f53d9809e1b54366928f00fe3b1455ec4530d62197c55e53d7a4fa34422eac17b0baa37e29e7c64f0d454f2629d93c182324d8a6b2c2a3054a3962462c05f1d263a2c6b281bf1189032e06593c0a78b132426293c8a7830c8418f93cea77f4efc9e08d4d032e354a9e0c19d033236029dfcd851bc2066c6aa535f9a2a343c0a38d0aa6ab4f9470240cb81962cbe16486a681971cec0658b2f035a4bb400d80930e1e063c032871304394cce70d81b11ba52cbe1908e40843b4c2c0d540cb8e76032c0d682a500c24b94387821d165e293c580823d27b205ec6908d1103c64bb412e802f003600c408887a3042a4a7468588630c6e34e43a08d310766012400a421d8e764c649728cf106423904049821c9c834f046d981af1b6d33c60d68e05035e06c46f38b431b7d0876152821d00c21b54366867119e208f49998a550c7a197c34592a7168133c60d68d0f1a7206dc2428d1100624bb239dc2cd0e751d0e12e873f81ae4cd43d0473ba6324f4419080610552030c36a86cd27ae03f439f8cf126be023c06b875f0e761d5c9e2865f0e8600dc026804f00a24cfc9728e31266608d46ab8e41091a0292718ce31277e35723a1c0c30d9a1b549eb873f26324f441908cf126be018407e82a9011e035c9e2865f0ec61d0c3c980650e221c3c36b86c500f6020406e80df02060e4499f835706a64b94232866908ba159431d85e9042200bc0ee92bf045618fc7458d6f04ee4d529e2c065278a114c04053c588a64bec032870f0106037406f839106ae19ba9afc73f00ca4f5c98c93d106420184154870f27be4a9c59e84530106020406e80df0206013c1c88d71278a0e4c044935ea7bf01949e880c326321c4c38886d50d9a197c97993df012e1214240801f07724c2c25c53df9ba63c349de86b115ba08d40a98e491e224cb602792aca5e701940858463010533c636b86cd0982131c26684cb167a3c1477f81cd0bd217942fe8564967b01949538f0d0216113404147498996131c2608065093a) (q (ReplayFast.packedGroup 6 0x1bc0e49481283a06b407480e100ba1c3c0388e7f1bf638ac7718f23260e022c06b876310c61e4c3ca8e9504e207740f58e5526eb08e41114795a83a37ec04581ad00ba4c1c06b876110de1de4070835f261205fc0c18011000616bc78b92a709021214784848707724e8c77c8d7b085a2c9499c8f1c80e336ec03781c9290250740388e7b1dc237e43ca8e9306be4dd426384cb136726cc78953758f2a3a4c0f1941d1bf2022c0d680e100ba035c3b0876310de218c3d087eb04c219c478992a7090a3c141d783b90c7e518c77a4795a83a37e404581ad01d20394070805d0e1e09c401981dd03d612147288f13047200f4263948301ae18f431f875f1e0a21b43b840719b7601bc0e481ad00ba13349c183a900e21e5404580d70ec6218c3f5937528ea380c7318e6f1cba1c94a3f548787323022a3ac0e9290e51d411e82391b09521e0e483a901d2038438781dd03be4fec1388d850e4a3814746947f873216bc6045475899a06b402e808b148d1e5603781c907521334a0e81ad01d203843878de51bda37846f48de70e4a08f41cc8271122207743ca407180de07249c183a9099a50740d6808d00e237946f68de11bd2078c11e83990f294e0e2668dbb283a06b4070805d2706507c6f2947526a6379c55e80d70ce24a9c2428763276a37c41d783b910c637bc3f59462a8eb50740d680e901ca038402e870f04e25104a10803303ba354c6f18089007208e406b94830ebe18f431f886d1be21dc63a68770a70713346dd81ad00ba022c06b876310c61e4c03894751c0637fc11c9382a8eb13346dd81ad00ba022c06b876310c61fac03893750eca2164416875f10da1d5c03781c901d20384387948729121c94a3f85af1d1a09b4a20827328ea35c2a44c08b01d203843878e8704da510413994751ad151fe0d680dd0bb217ac2f785f329123a2c748947f1d1d5226a0e80e90e2651040d381d31441521e2668dbb035a017404580d70ec6218c3f5807126ea1d9442c882d00de072436a86cd080e197ca438e631cde17d639285af0bea1762a43c4cd035a017404580d70ec6218c3c9875f10da1d5c07480e10e1e18fca11827104da5104a1081dd04e6089411c94751aad508e7438e8d0e4a16bc65f537581d2038402e870f08d2121401983af077209c47448e5927d64fb2038c4cd1b7606b402e808b01ae1d9442c87d90ec6218c3c987eb0ebe21b43ab806f0392038436a86cd267a4a9c24084850cbe121c1d793750772133c5929423290a01c46b7819927c552160458e671ab600fc0cc80a280e3022c02e863f27021044038842d274635aaa11c05d1c06386470a93eb8c7e518a9bac0e100de072426681ad00ba022c06b876510b21f6499e8485075e4a9c3b188630fd64fac7018e1f1c3210c49ba53eba90201bc389860501c2072426681ad00ba022c06b876510b21f6499e8481090e4a9c3af886d100a1d5c38793eb0e4a0d7c1c08be917c607542f993e30c7e39ca9f5cedb1daa17cc21884dca67b06b42b1839d290a3b5a1cec72506be0e741c045638e1e158c70853358ce22f6a6ddc06f03925204a0e80e90e1e03dc07c80ef01f637847088e271c5638246aa8e1f28822c9470285639c360d7c33885af17b501bea40806f283a06b407480e100ba1c3c6d98dbd1bba022ca11933527d636fc138803303d636ec11c947b1bbe0acc2b1948301f203bc99e8dc28ac7039436686d70c7a18fc6e88425083e113c2b15483a64208929f5c06f01d24fac0378dbd055652046ee9335283a36cca418dd3290b16bc38fc6710e3d520ea0e8db3011606b4070805d254e12146e883af077218fc6e6842d08221fac431876301ae03dc6db54818db21b340e6945583960cfaa11c0e901c21c3c0ee81e304e236fa037c6d90d9a04e4a40806e982b131c265945480df053c0378e1090c319c474347958566017407c80d70ebe1d8c43688630f661e4c16e82250d1218f460a406f829e1dec7139447283a378403780dd01d208fc11e8e0d288638223bdc1cd1c211dc620f842700ed1dbe438874790c21b02037d447029e03a403782b3284501be02e81190ede386c2d784c5011604e40d680e500da4e0c3cb882f0ece1d1c3b8877b01ae04fc0c093c301f601bc6ed85310a76065470f8e19286211240ef841d075e00523b7c1ad01d2038438792a7090a3864019853b04e204fc702876f05561e5498a548186f20cfaa3fc44909ed51f61af837ea8f703a435353fb81d2038438781dd03c64feaa3cc5310bd61782a3ac03928e951de31e86aaa8eb066405054739d2a508472a5471829e3812a37c2ad05463a72a36c0e90986131c7828f230cbb1974355546b8ce23c4aa34c2b51d29519e1cc82dca8cb053c70d5463885a1042a30c63d0465517e2f984e2a8bb0e4c174545b81d24f3a9c1c0e901c21c3c98a822327063812a2cc14f1c4d515e2669306a8ab386c9538e18a89b21643ec4dff9c0a50846ff543f81ba03a4174541987264ffe13982e2a67b51046a85335898a13246e992a71ba138d60a78e109b13131406b4d7f86a235fc6c48e0c9c47005406b93350e791e9641787a49b13056c6cb4d858e1e38d47418095267935fea1f823d1afe38240ad8d929aff35fc6c2815b28320c846cd4d859c220c8471c4d7fa87e08e403a87130e221c3c6bf816302b6) (ReplayFast.packedGroup 6 0x50749a981ad00ba07246e3835f055a035c6d6876110de1de43d0948902fe003c12d826104e61a347828f23254e51aa346d41d00de50dc9a981ad00ba035c3b288590fb202dc34680dd01d216bc9818725292e0e026e6c0e90d4e515c782946d0f7136b60379437016e17d40e48dc7055a50749a981ad00ba035c3b288590fb252246e68e27032e36b26e6cdc7055a0d7c2d793030e4a0e040e88e19254e158a6e3ced51dc24a9c2d78ed68beb4fb42d78e92816f5074037943726a606b402e9489271e02dc6fd8de70bea0abc06b4d9b8d162f7205bcd9b262602dc9c79489283a01bca1b9353035a01746e68dc701ae529420386cd0dae15a40e794192631371e98980b7283a01bca1b9353035a1d844378779030204646e48db7063e371a6e6d313016e4e3ca44941d00de50dc9a981ad00ba373406b94a1294b0734a51ce87055e3b8aa50c06f286e50740e7949fa6320abc9aa4dcd816e37342e281cd0ef652760a7948e9b9b4c4c037941d039e0c7c6cf814f26264e3c03780e901ca03846ee85af1ba61214a0d83b91b994c4e05b938f29125074037943726a606b402e81390392523c7438ee3055e035c3b0886f0ff252749898ed6a93b5074037943726a64e3c0d6805d016e52247718e87055e035c07480e501c2526e242941b07723b42a0cc2af1b7e3a4c29d8c8d0d32324a6cdcd9b039201bc18f8e399b3e053c6e3c1671b8d367e70681551b6d366e05b8d8f9c22065c6cd40b7a71e5224a0e806f286e4d4c0d6805d28b6035c05b85f5a71e5224037941d01d203940709495090a506c1dc8dee816f17d4a0e806f286e4d4c9c781ad00ba5224a2d80d70eca216441680b71d2a3a3c7028d8f27ca3a4c39285f30bb102de05b941d00de50dc9a9938f035a0174a44945b01ae1d8443787a10ef21a3406e80e906be05fc007825b04e60b9a6c7c5f5283a01bca1b9353271e06b402e948928b6035c3af886d100a03847478e0508624f9474985af0be63a3426e8d6b890e120205bd41d00de50dc9a9938f035a0174a44945b01ae1d8443787a10ef21a3406e80e901ca03840ca8d6b277e363c1af9419030a003c08a825b1b3e09cc02a80b69b1f38140cb8d8e9ad717d43898d6b1c721812a2ec48709b935ae6b58e39839638e4a0bc197282d35aea4485f502f235ac0cb870f1b5236c46d685f30e4a2f8a6b5c06f286e5224a2d8379271e1a34a0e9353035a037407480e501c238ac7028e272832158c70a83b9090917d6a0e806f286e4d4c9c781ad00ba5224a2d80d70eca21644168d6b292a517474a8e8d0bea3812a2ed4891ad652541af941d00de50dc9a9938f035a0174a2d80d70eca21643ec868d01ba03a4a1b945b28ba0dfaa4cc0dd01d20b9aa0cc05d01ae1d9442c87d90ec6218c3f5876110de1e8421683b1082218f411981dd04b650641bf549787260b8aa4ac06f286e5074a49d41f29032af46fd54698ce211ea2fad3e50bea3a4a9f2c06f286e4f92a30c7250b5e2882a2dc2ad28d135ae9c79489283a01bca1b9353035a03a407280e100ba12042428499164a121c6b58e951d120ad4a0d80d69ad74e3ca0e806f286e4d4c0d680e901ca017415680d7283637bc6b5803927463852a0dc76310c61fac1d7803300ba10b4a308410a71f522426584c91e46072c995d32b1c554d962428e8ca6bb1dec713468d80de1a349ae8e9d28b6030a9aec06f0d1a4d749b7945b1d6d274e0cc89d2a6c319c43908bec88e70ab41af8011002606142398260a6bb5074037943726a61a3474182ad035a017406b876510b21f64a0e868d1bd201bc0d6945b1d6e38249ae8eb30396053c6e1535da86e3a0c156835f1d9b1c941c2468d80de516c3464c1d80ba4e3a346c68d00de030c7088ecd00de50dc061947f0d1a50749a981ad00ba1c3c7158c1501ae1d8c6f08e050752218c1af8bc1177a1fac3388c1c9d9b01bc34680c30736384260ecc1501c2017434a8e1b254e121470c83af077210442168e148f734a9c78946918e5a3312346c06f01d21a9c061949300de03a435380c307524d749b0943728fe50749a981ad00ba1c4438786910d1a37ec74a944f15ee2ee45de829b183a4c443dc84711e3a2c9478b4c1d80de091c766832526551a36a0e806f286e4d4c0d6805d0d1a4c44a0e806f286e4d4c0d6805d0d1a035c3b288590fb2091c1c1837f0d16063c1af8e85064a506a348d41d00de50dc9a981ad00ba3b8c3469311048e5202346c68d0d2230729b0c0e90d4e0b4c168936126ca3b8a9b0c2d105a61c3c53882d105a603a4353941d00de50dc9b2944ea6bb01bc07486a701860ea4a1b870f26ba4d846108bbf1836094c74a8e870e4a3a4c9f2c1cb27c94d86a1b870f07320b3c9b08e86a6bb01bca1b80e90d4e030ca3f83a9283a06b402e949326a61c3c9ae8c21177e306c34b944f1dc5524e1cf839900de5206a409491829e37229cbd3971e12130c78b548f9dc2072c6e4548d8ebe035aa45cb251dad2bde1cc835f15ed5226a2d806ea9030c9475c547fa8de0a9c743547581ae4c3c3af886d0f66519c74382751c7901be07486a700dd518e1af85f317754e0e9a98de703c6520a9b4c4c509924da2983c64d1d4936ee1af8bd680e313142648ed7254e3b52037c06f039201c43cac79505660ad473147959cfe0ac477140719b76)))) (q (q (ReplayFast.packedGroup 6 0xb1c15e82a101c616bc0dd8021011652d49538481164a126424283af297652fc02e86a10c7a530473585d31d49530602e84c9272652f2a5fc0f901de3582a5ec05d0fd61e4c208842d1cce3a840f1823d044952ee2d781bb011601740638e8327da396474480ef0072132411e94baa96b0b0c16382bd054201747468ea91cde03e42e9c23d03c61c3c350863d044a520c3c985d310c62fc43d187d704b60b4c1c042558d4e0b2415080e30b5e09546e38ed71db652ce2408485090e0ebca1842558d4e0b1c15e82a101c616bc0dd808b04aa52cc9538481090a121c1d783b927e252d2a5dc42d016f02dc06b54b9900a137aa5ac1bb011652d47398ead1dfe3bbc11e80f9099252de2168c1ca96b06ec045805d01f612fca188e6b1d4a078c11e9482a96701747868ea91cde03ec25f81e3047a52c69f89482a95f0e6c16e42558d4e0b0c07385af03760952a52c70f012a09c401294a4a95b3aa474683790e221c3c0838e1b075252ae6b8829b294f09dc57b54a58e221c3c04a826d04e203ac0f594a4a83312fc07d805d0862138c2e38414a7cb103c99cc531028909569f293ec80430954a0c817902f6022c02e80212672133c35382a1057a0b24161825f1d0e01c474e80ef007209dc9d080a0a6cb009c07553398042022c389871126ca025c2408485090e0ebc1dc84b901321a9c15082c904be4ce46e3548b84ea032a9b2c5af04aa5194a2c475982aa3b02010c5af0e1e0d7ca4580250042009c073827126c9095612a8759165e3b823acc35f28123a4a12ac067291609545978dc684ab019ca4585af02fa05e40bd808b00ba1324a5394ab099e2cbc12f8ed701de00e404b8481090a121c1d780a30eb61d64431886f0e821d8400a825501ad52ae0bd85af00ce522c26494a701161c4c38894ab012e12042428487075e0ee425c80990d4e0a84164943104bd52ae02e8ed71e1a0c8407d8ec1065e39bc15594a983c608fc52354a7a8122cbc743548b86be522ca0485f4a94b041c14f54a38e1e0254161949584e200cc242548b86be05ec9f2c4c90b5e022c02e93e5099e50247468e05018e025c24080f70072121c9d1948985421a9aa04c2c30d4d4f9626485af011601bc38987110e1e4f9404b8481090a121c01983af077212e404c94092862031c1618270a863022c99cc0fb08624ce2a04c70f05420a9c0758271020a3a0a9f2c05d0e1e386c7468f0d01ee0254a0982c304e210c473781eb05623924989c0d7047200f405bc76327aa01da037c0e9283a02dc07780fb00de354c6fa8b250d4e525270ac6550845367e36b86cd080e15a47438dbf1d263a5429d872519252f366bb8b251e31158e6bd8b251e39097e7708edb1ad216bca4540c79d26357474785af164a3a32037c0b701ee01bc063831f0392367a063c0b701ee03bc6aa80fb1c3e2c9470d806f286e3814a3d8e2b0ce21c3c70880c706be0ecc5ed8e1508da129c5e640c7816e03dc0778d5501f6387c5928e1b00de50dc702947b1c5619c407c80c7283a4d4c3898e110ac60d7c71381cb1b6e046412f81a52861097e02e803d03c2502413040b780de507407480b704be37c4953865d2929373638f8ed69b47377c77181191b1f0d7c0c2425f84be02dca0e806f286e4d4c0d680e900ba1c3c6c781cd03964d5ca448da326264a9c9f28dcd0ef221bc3b094a301ad37360c0818302320d7c6e44da3a912363c0e581cd04be02dc3878dcd1b464c2495394a3a8664f7c1af8bdf17b61a5ca50c14f1c554c267848e19272e13040cc849c9b473734a4480e900de02dc6c781cd26ae072c12f941d286e4d4c0d6805d01ae1d8443787790f421fe49848da3254e527c08c818506be38d2a4fcdc91ba611cca344dcda7ca363e05b806f286e03a4a448d8f26ae0724a4f4d8fa91201bc05b8dcd04be5074a1b9353035a017406b8d8f063e072471c4d8f8eca2164416876110de1fe43bc9353035a03746c7818303020044a4e835f1daa3b8c95394691dad52763b28859105a1d8443787f91d0e3a2c9f68e051d263a5423a8725090e17642f585f30bde3a3c748844909e1363e0d694972612363c387835f1b462f7c5ed92a728d71c94a355309a61238aaa4bce871c0a3a4c74a872503a61762a36c76901ad4d861af870f26c151666ee85af1ba51a3679185af2605097e05b806f01d21a340e681cb26ae097c98992a70cba50cc0a79458a867377c2638dd2a627072c98953f3a86e3a2c32e9416a6af4d5c15682af1daa19747715357a86e3a1c745865d28b5097e12f868d0396073405b941d00de50dc9a981ad01d2017406b876110de1de43d093f3254e19749f2943302fe003c08c826126ae377aa19c68d27ca07342e2835f293a38429f2c06f286e4f9470253f39ba23a2c76a81192865097e34681cb04be52249f99459982a38aa9f9c0b703324c2426084c7093a4fcaa0bd3ed098e3a5212fc68d039a01bca1b948904be4fbea2d94a284bf1a340e5948902f2065405b941d00de50dc9a981ad01ba038402e80d70ec221bc3bc87a10ff24fbc6d192a7282e38ac3bd8e1b08e619c423b825f090e027c13980bd1aa9505e0e594169b4738640cb8da2a7df01bca1b93548d1b1a349f79419a8b237729f7c68d0b5e4c4c953938fa7e6386a989c0b71b5b4fbc70c468d80de02dc6e694370bea) (q (ReplayFast.packedGroup 6 0x3b8c1cd82af00ba035c3b188630f261fac3af886d100a1b340be92a70daa197c03787130e1e2314a5d94bf29662fa45f68689298e1e8e70c86050f45531e218863f28be380aa59c08b03760abc02e80d702f252cca5b54bfa54e01bc38782551daa0e441d18e1902ce3afaa5dd4311dfd52ce3af886d0f0601bca599393a72617cc70c54b780de1c3c73183910746380c0b38e60a9671d9c417885b055e18fca6348c5812e2312a18c2af00ba4f8473953938e1e3b541c8839303b63862771c0210d9a05f495386d50cbe031c0dd808b0e1e0d7c7718e558e4a39529b2c3b9020a12e2771cee301de03ec2b14ee39cfe078c15692a7012e515c02e80d70ebe1d843b1876510da21bc43188590e9a20143d087eb0fb2096c7718eb7283609dc1dc8d7b0942120a771d2a71e12025ca2b806f070a095478e88c5821a1d669b2848484ab017421880970b9e172420784dd075e121c24140c7818e0954a1b8e87065e4d5212ac021018e0e6c0be809728ae06ec04582550eb20a8416082b7090a371c7318e9d077218fc07c823d296e3b423acc25502fa025c38794948beb1a2c347939d02f228ba1cdd3191dc50956063817d254e0084a2b81bb0116017474a8e591d0e0acc1cd94af272609521cdc0211d2a396415980c71d0e17d40be8097057612042428487075e0ee4a1894ba84ab1e4c3b682b327ba231411f8dbf06423a12063c17d012e0084a2b81bb0116017438882550542120424284870066007c1d783b9073650dc15c85f51d123a0ca18803f085a03e406380d701321d7c14d886d0eae1f8405283df1c62187c10a439b82fa025c12a848500660a84387839b056e09bc3ac94ad81f203ec3ebd4bf164a3ab23acc27300421b340be92a70daa197c04b848507721204a2b81bb0116017438780d70ebe21b43a6941b0e4a1f5c2678b251caa022c02e80d70ebe21b43ab80970902121c0bc80a727c6356c6b0863f0eb11f5e38987110e1e12e405a94ad0fad506e02e8e7f1e123adc77c823d007e10b403b439b82fa025c12a8485075e120424382a1004217d474a9431073603bc063425582fa025c01094570376022c02e94af04aa01a4a1b85f528b6035ca5992791d12506c24254b3a86e516c04b94b31d1d531e356869ea95f025c037870f01da03bc07d80c704e20094075425580420de43ca817d012e515c0dd808b00ba1c3c06b875f10da1d5c12a9495073552b60bc8e5597da2fa43448bf09b4b00e405247d7947228d43448a3087371c940109457011606ec1bc879500ba035c3b3882f10b61d7c43687570d9a05f495386d50cbe025c38785f51cb218fc5f4869f02f21ab406380391ad6028a12ac097011601bc3878e9504da09c4139803303d6120c72a8487250a00f40528d7a82fb16bc01094570376022c78b825502fa3a341cd8ed7058a0aeca6694ca873716bc0be8e8d04aa0a840108f1728ae06ec045805d06be1c943eb82b91d5203e406b876510b21f641cd83808faf00842d78f170e4a05f4746835f04aa0a84a2b81bb0116017473781e311fe1f5c06b49019e22058c6d247d780ba0e143eb88630f2601cc11148ff8e4a0d7c0dd8765073b21643ec838482fb095415080210b5e3c5ca2b81bb0116017416082b71dae3aa439280f901ae1d9442c87d902fa531c1c0417d8042515c04581bb04aa0a8402e85af056e3aa407c80d70ebe21b43a680e3282639bc11e8f1705823b5c39280e7073a05f43ac863d277a49ec775844b007e108c03b853108723c442a8936328b11d6606b8767105e216c357869e84ab0e7401085af1e2e515c0dd808b00de0174a578e8d055e23fc76b94cd01ae1d8c3b2886310b21e4c3ec875904a923fe746870f06be1c9448088ff01d60434a5654cd81ee386aa63c3991c35531678b86d50d9a1c3ca6354af804216bc78b94570376022c3b880f901de3aa4a208d70873b00842d78f1728ae06ec045805d1e1a03eca6282a101ae1d9442c87d9295e3a341ce8ed7058a0aeca65ce6f1d52532611e934ca98f197c9de8be8a95f515c04581bb1e1a03ec02e82a101ae1d7c43687b301c63c5c1609413056e3b5c7378ea90d6208f4a5754c58b5e3c3407d80211e2e515c0dd808b00ba1dc474682af01ae1d8c3b2886310b21e4c3ec8255298a1d6476b54c59e2e0d7c39293f79e1a1c4c38786051c361e8e2f98be284ab0abc037870f1cde095476b87a30721095615781bb04a91dc602e870f012a504c1388e6f004a00cc0ee81eb0566392406b8239007a1d7ca41886d0c7a1dc49de4759865e0c7c3ac94588f47017498a823f047a3b041d18ea8873b16bc78b81bb055e16bc12ac39d1c350086045805d004209549fb8097254e528c2428f051d260ee477a803f085a531478c8b251aee03bc35382a1057a0b1c7598e7b04ee078c11e825b00ee4f543d154c58116017407d84bd0d4e0a8415e82c705923acc73d8ee1047a06e405b53f784aa0084045805d1e261a9c15082bd058e0b241618eb31cf63b8474980f903c608f40dc94c508e24fdaa62c05d2961530e3d994aea62712ec02e83b5262552d602e9313886210422e9c05d0e1e504c1388e7b03d60ac49898e5084ab022c0dd85af0d4e038c15082bd058e0b2416182550ba63a1c6e38ed71d3a120424c848501f20ebc9f894c08ba7095426786a70586) (ReplayFast.packedGroup 6 0x51746df548580de01741da94738c7e4fae9f58416a86300842e9806f1e2e50c49cb9371265550c674a809528260de43ca81b9011601bc02e80d70ec6218c3f594311e124dc46ef945d8bd204642989362a86301bc1da9431086610c47908f1d288317f42f2543180de0174a0cc40f27d714c42f453b78ec6218c3c98e95012a504c73f83790f2a0174a39823903be088a2e9c6a300de17a49fe8e510ba63bd49b88549183a4e4e74881571b7d3bd677194091d153b8e26180c69ca30a9c1588e5c8ba701bc9fe81b90116017406b876310c61fac3c985d31ca23a2c5e68ecd858651da728c5e90a6206e40459371183a4f046df4c1d858619343554bcd80ba1c3c7358e8b1d4a02541618271047a077411245d380de17a429885e500ba031c1da8417081e18f421984310d560b0c12fce8f0bfa3a42063d4091d19008601080c704be4a9c78285d3179a0e14770839d0d3b3c8c34e82af0996022c02e81e3090618fc7719482870b2f3404581b906be0e125e6c0ef01f62f321c2cf23055e3b349538f050996025c02e80d70ebe1d8c43688630eae1e4c9c983851d6630745f58f19164a39546bb4beb8e1e1ac45f8869517d5307602e80d70ec6218c3f5876110de1e8460e84110486004c1d88e5104b63bd40f4863700ae09cc10a4385a54e3c8c78284cb055e017406b876310c61fac3c9939300d21d9442c87d90ec221bc3d0806f0572231478c93b7296a18f411981dd04c21a541c253b7812e0ebc24253939e460abc782805d27c239ea2e9c021018e3c8c12f92a71e0a132c04b808b1d26504c73d82b30c7e4e4c2368ee10372174a9c9c0c71d26097c07c94af056e3aca2e9c097282639ec76692a71e0a174c60e8ee3847a3aca766d2a71e0a10b42188ef524f23c622e9d2a71e0a025c03782b70ba623142188f1884bf031c12f80f71c4d2fa63478bea8faf39ec79186d50d9a1c3c782865f0f4718fc5f245d5856e510212fc021018e3c8c78984c704be3b842368e930ce2175434ece7b063e3b2c0b38e268bab00840638f2308da3a4c157808b02e61c3c2418eb3047a2b949a685d514f9120e045806f00ba1c3c15d83911c4e0e8c0d794a91d9511b6045805d0e1e0254a0982c11cf609c415981dd03d6394411c82230f2e20bc3b380d7073b06bc713425f8042031c791825f286e4d84749425f8042031c79184c7011606e402e82b501ae1d8443787a11cf6097c749867106be078c130425f818e39ec0108f23098e022c0dc805d056a035c12f8eb3047a1abc15a80d70ebe21b4a61425f812a1d84437873d0ebe21b43ab80c70116017438782b7288209b41388d7704e6077401c82559b4a0284236817d82ee0052063c02100de05f406387d7073a095407b80ef01f6097c16293b901850956063802102fa1f5c1ce839b055e025ca2b81bb0116017406b875f0ec61d9c4368863105e1d5c40287eb10b61e8c0618e9d1b8e095472a825e84ab095435884830d391e8e0109457011606ec063817d0fae0e741cd82af00ba035c3b188630fd61d7c436880500de0ae44628be91d9a01bc46292a70e261c3ca5f8bed0f46120e04b805d08623b8c34484829dc710c404b805d276d2fa603782b9118a022c0dd82af02f22fa4766cedb063e4ee40b38ec497d30ae402e80d70ebe21b43c192a700de4e4c02e80d70ebe21b4402876310c61fac04b84310d5a120e27184df0b8e121c20783af09050e760dd808b06be2fa415c94ad17d20ae4156945700ba035c76687650e4a0e725f4cbe901de03ec2b187250e1e01cc5404be9855a01a412692a7012e515c037805d0e221c3c06b875f0ec61d94436886310b220143f587d917d23b34392838127d63b8c5929279053612040758bf1160613a41698ea1179210b47524ee38e1e3b8c75653eb8e1e2fb4953809728ae01745f886890d623a9421893b7a96a10541d785c728ba120a766d457055a017406b876510b21f643b188630fd61d7c43688050eae4a9c3878f091d6e3b3412a83811dc72fc416a8a809d9b025c2b18e5584ee35ac6d24be9a8ae017406b876510b21f64766806f118a515c02e80d70eca21643ec876310c61fac3af886d100a4a9c7848f1d04aa0e123ebc0c702fa00847718be91caa03e407780fb04be0aec3eb4e55804205f40638ee317d20e6c04b848507720ebc15092a728ae06ec045805d01ae1d7c3b1886d10c61d343f58e55057652eca60863f1cba4f447338e61007e10b412380769cab00841cd805d1b8e398c9f58ed097d3025c24283b9075e0a8436692a70daa197ca2b81bb01160174387835f1caa035c07780fb093a158c3928be90c7e4eda72ac2a10d9a1b5432f81bb0e1e39543b288590fb21d8c43187eb28ae01747848ef9070a10b42e7840e9dc705f40378ee301ee03e407d87d72773231470f4ee3818e0084771839b055e05f4953809728ae06ec045805d01ae1d7c3b1886d10c61d5c4028793296652eca6393b928622c9493c8481090a121c1d794bd0c7e521470153b9a8ae022c0dd839b055e017406b876310c61fac3af886d100a4ee431f86ad28314ee61cd82af0116017472e8e6327a21ac47308cff048e4ee2a63c7930fd60abc04b806f0b920954a1892790902121401383af01d652f427586950d1e3352a5dc39b1cd6532475254b38042515c04581bb018e))) (q (ReplayFast.packedGroup 6 0x2c9470f47b580d20ae407544e5880e1b54366870f27fa197c70d8e2b1c0619c43d142559c0a17546aa417d9aea17547474177804201bc388870f02fa09341af87b508d24a9c2f2817704aa13949f18ea50ea2127435194c7013209dc981869705362c0a3a8c4c10d464c0a272c097004212141dc92a71dce01bc2f285eb0902121c12681730e261c443878e6b13a64ff475284e5093a026413b829b1c32069c0cc89b089cb08f401f805d086e01dc3a8886310121acc27249d3a54e11a40b987130daa1b3438793030cbe130424e80992612069c4ed85f513b909560bb80210f6a05f41af82ad099612f412a86a30ac7025c24283b900de1794240835f049a0de4388870f27fa158c59285fd09ce0a6c1d489d31de62f1c57c82d317653bce219842d1de5274e3898173034e1c3c7508d611c1210b44e94563855a01747398ead1dde08f401f842d00ee1d34436878f2629095604b8021090a0ee403785e50902022c0b987130e1e3be494285631e3a10b42738e2b034e274a0bbc02100de1ed42f285eb0bd214c404b848507720ebc2408487254e05f415681b90116017406b875f0ec621b44318757100a1fac12a8ee7007e05dca5e93e31d4a530c24e82770149530e21b84dca7c7025c24283b9004e120438882b9118a03ac082929282ef1ed404b8021090a0ee4953806f0bca120424383af0bd214c40be82ad011606e402e80d70ebe21b4402876310c61fac12a8ee7007e1d84437873d0eae17ac0f1945b002a37440bb854d27c63c0c21d84dc84ab017412a840f086610b477985fd1ddd1ed6010806f0f6a17a448094c91df64dc42a494c31ba51976163865ca99300840be87b512020d7c263847129921a8ca6054c980de0de436c86cd29924ff4a599396a9930de403786d90d9a52cca63c3790e1e3a9470c83a91dd70e645de490180de179426184bd1e1a17f448047b582fa008403787b51dd64d8477d93711ba617a42a494c382ae3c42775c7b5004253043518eeaa98301bc2f48f0928f215240ab8f20a97f0ae43534eeb804201bc2f4853102fa0ab404581b9297a078ca2d94791dd652b698386a0a9534ecc6eb530780ba18f4a41823d260d3bae15e8eeaa8f33c249b88ddea8b706e404593c09dd70de403786d90d9a1a9ca598f088f6b05f4156808b0372017406b876310c61fac3b0886f0f421d7c436880506be0084037870f0f6a4d842f485e50a6217aca18840f082a004c1d882611dd61c843448bc909c611547865431886610c478885fd1e1950662f584e297cf4e745f347b5a8621ed43518f168f6b05f4156808b0372017406b876310c61fac3b0886f0f421de4010806f08e6506416385e90bca14c4207843308621ed2a18d45b02fa0ab404581b900ba035c3b188630f2650c478b8e6f1d52519611e93f4a86305f4156808b0372017406b876310c61fac3b0886f0f421de41268379004201bc23994311cce17a4165853127e2105aa0cc17d055a022c0dc805d01ae1d8c43187eb0ec221bc3d08779004201bc23994191ccd516ea2d93fd1e2d516e0be82ad011606e402e80d70ec6218c3f5876110de1e843bc802100de11cca188e670bd2179415e85311e3a103c2fe943388663c82a18c06f00ba506621894189ccf01bc02e85e90bca14c42078417086618f435587b59e3a17f4790425580ba10c4207947909b905f60dc802101161c3c0be8469012e4a9c2408485090e00cc1dc825513be504ca51827104de0adc1398e67260639ac7528ee7098208f401f849d0f6a52a2733d2a7099612f477c8563283600fca1780a493bf025c24283b900de1794240846906f205cc38993ed1d12132c25e842d1d2a3a3c59286a709ce35740d382bd1c0a0ea40cc8e830732277a12ac06f0bd214c404b848507720ebc01992a706f2017438782552826528c1388795056e035c3af876310da218c3a687eb2836399ca568e6a9ccf01742078417085a18fc7334255812e12141d7846900ba4fb412a87eb10c61d8c06b82a10d4e516a0bec02100de174ca18817d272e131c9b89465286505f6a1882b503720084045806f00ba035c3b188630fd605f4a1b8e8d04be52ee74593711b7e17a42a481571d21097ea1b83b504ab01bc02e85e90bca14c420784330862097a0bed431056a06e4010948502fa095401081b9011652eca5ec06f1cd64dc46de85e90a92055c73b54bb856a017406b837900de1b6436694ad29674dc419f54af9d62055c6e154ad812a1d8c43187930ebe21b43d982b500ba1c3c752823d295209cc13781dd044552a615a82d707323862a39c5490c11095615a808b0372017406b876310c61e4c20382551cde4ef4754823d04510956045805d01ae1d8c43187eb00de0ed412a85e90bca14c420784330862392673b85fd1ce509561da805d01ae1d8c43187eb00de51ca0bec0950116017406b802100de1c3c15b94210baa09b41388273004a07740be8d5704aa3bea6abc7130bd217940758549021a182212ac76110de1cf43af886d0eae022c02e8e451ade00f412a417d8116017406b876110de1cf43af886d0eae355c01e8e491cde356c1da817c9c93017431f82392905355e3b0886f0e7a1d7c4368757011601747248d57076a00e40bec17d0141521615a808b0372017406b876310c61fac0378e8d1cb25214745937128bb) (q (ReplayFast.packedGroup 6 0x3b4411c81951c7a111c31b8057116612d41ff53518e4a3c4a9a6c4cf0e261c4472287250bb2134423a8c5b27da175425a4e459e263a4c23a85d5091635da2f8ce7b1cfe1c942f885d88bbb1c942ee4dbb8042022c02e8007002201dc0c2818104720d7c9db84cf0e2618146ff81d3196632bc34584e288f706e4045805d000e11cc03b8e8b04725084722440d8042022c02e86d50d9a101c25e843127fa1e5432f840d1dc2398c1cd81bb0c7e035c65f8cbb0ebe1d8c345886d10c620143f584e30b9629ea206d3fd0f2a12f4045805d0372035c02e84bd0862101c9fe876310c61fac53d876110de1fe43bc875f10da20140dc86cd0daa197c0108cad081a025c2408485090e0ebc26f93af2969103626787130c0a10c425e84070042022c20694b5277a18fc23d8e7b1c061a24a2f4cad899e1c4c30280210e1e3c8c71593b70be636ea206c021011600441da840d0302386c0e98cac94f7101c2078415075e0ed494e93bd1e2d1da66b485d51d0d05de0dc8021011600441da818506be031a010c06f0e1e05dc01080ed01ee03e40778e111c1205d66aa82bb072202449a8402194f64e740ba802100de17942f4806d0ed20cbc9a685fd1bb54d3638994731dfd29ee9ce8175004201bc2f285c500da29ec3b49445269a50662fe941926e2376a9a6c08b00de39cc7568eff295208f495381b71e1a131c9a693e71d1d51163b48175004201bc2f285e90db21b343878be7057617f41c883a30676156ca0cce1902d23c0a53dc17714f60e6a9e0cb2f07354e760bb802100de17a42f28175273a1a8c1cd84c1286e133c298808b0e261da419793b90c1215247458dd1055e4f029cec4cf02ea008403785e50bd205dc3898a7b07361da45f394731ddf1b543668e6b1d4a197c11e86b11ae92f9e2f285e90e261b64366870f05760e4430483a30a9a0cea53dcb2f0ed305d4010806f0bd205dc23eced526e215246e481571dbd05d6010806f0bca05dc0ba847d0ed21a8c0618b0302d238423b4c47d02ea101c0bb80210116017436a86cd0e1e1da41cd865f099639244e987eb10c61d8c06b81af02f63824701863f047a29ea4dac63f15f11da623e802100de17940bb8be702ea11f4a4487690986008403785e502ee05cc38987110d4e038c16482c31db63a7476b8e87164a12046b4829b034e3844273819904ee26d23b4c47d004201bc2f281770ed22f9e2198b2f16073b6c2fe8ede8ed305d4010806f0bd214c4045805d0ed2035c3af876310da218c3a687eb081e0ebc00383b5253a01dc754823d1cdd1da60bb81af0d4e0b24708447d82ea008403785e50bd617a429881770116017425e843108fa50dc351839b01863a1c74e82af0d62138c404880b10c61f743f58769082a035c0bd8bea88fb10c425e8175004201bc2f285eb0bd214c40bb808b00ba2f141cd89d3160605ec06b8be708f92c0e36684070daa197c581939c978b10c425e805d0d4e0a8416482c31d0e398c74e81e3047a261c20783af076a4a7476b49878fde20bc3cb93f1044905d6203802100de17942f481770116017436686d702ea4f8c4c394bf07364e5c9a782af2772035c7778ed7178a3c32777c6711ddd4ee60b981af1c820cbc7084eef876a0ae4034853100de017438987610ec621bc43187f90fd611dc2078417090e109c216863d0466007401580330f6a04343048eef0b1e0ff29a7d4370bca17a436686d71d1e3a1c5e2c5fd065e15924c3c175057201bc01085e527c650dc2f4853102ee022c25e86a70736261c76b8e8d055e386c19781af2782374a4c3c17700ba008403785e90a6217942f58175057210c4353839b097a133c04587130e1e0ed420787e70fd621b443188050ec6138c26e848b08de261c06b817b178a16543044987a86e0abc3498d5d130e4a1608287b4a50318f4940417582ee0084045806f00ba4ff41cd84cb250a4d3c72487eb10c61d8c06b81af02ea386c70884e585764ee20bac17727fa0e6c265808b00de4a149a7805d004239243f588630ec6035c0ba817b035e1f9c436875702e61c4c387846909ca095404c8039014611bc0d389d89c93132c203806f0bd214c42f2805d1c920ebc1da929d277a50c420a534f8e1e0a8415782b30f2a0e4472c8e7307460254086934e9c93132c03785e90a62179402e840f082e10cc31f8e48a50b05dc9fe839b0996008403785e50bd617a4298808b00ba10c4942847d283218fca5b82af288a035aa0cc05d004201bc2f485310bca17ac0bb840727fa0e6c218928508fa132c36686d50cbe022ca0c939ca96f101c38793bd0c7e025c2428e59006650929cec4cb273a4a0620a928109c511f626584070ebe1d8c4368863100a1fac26e840f082a121c1d7847d27794a162188177080e4ff41cd84cb0d9a1b5432f802100de17942f585e90a62022c02e83b5081e1f9c3f5886d10c620143b184e309ba11bc942941982f6035c15082b3296d4a163878bed0d1e2be26bacadd15c21a545744be995f22fa45f64be78ec6218c3f5875f10da2014218805d076a4c4c207863f0a6239742f086b128312c0e31f8beb1cb92be63878be693a70aa41598e5c82ef008403786d90d9a0de40bb80ed01ee03e40778e091aaa02444e987b5296638624e9c17701ee03bc07d8d55012203e4704825506be03b403787b509ca) (ReplayFast.packedGroup 6 0x1dc476b4dcd857250dc034802100de1c3c5e185e90bca53049f18d8f06be2f6c47c86711aae3bea6c7ce8b0ab615249c94bc38e1e3c147498f23254e0d7c99a8f1292b3022c02e817d05722f9c9ab80d7286e00844ac8bc31d0e0e6c76a92a71b992f9e0be94370042022c037805d08622f9c4ac93ef01ae1d8443787f9195a3a1c1cd8ee10f7217949f18ed6995b1d8c43187eb0ec221bc3fc877902fa50dc010808b00de01741c285e90bca14c49f1840f04be00446c743858042022c7918e93070a1ee47894be782fa0ae4a1b80690042022c02e895927de035c3b0886f0ff22f0c743839b0f723b5c04b949a97871d9442c882d0b8a05f4a1b80210e1e32b43928bdf0bb20d7c2f98e0492b352fc0be4861863e0cbc71c47b9876a51a234ec69d1d25120e0dc93b884bf1d8c43187eb286e097c746446d837206ec770439d8ec6218c3f5876110de1de498994b502ee3b5a0bec06f0db21b34387817d05760e441d1833b073a11b49fe82bb2632515c26584c7276623149cb93711e2511b626784bd17ce368a1cec17d0e1e0aec037839107464aac010846d073a39cc08688c527fa03ac7379319012a25743388e58873b11b40be870f057601bc1c883a325561b3436c833b00421b544309319090606bc1ce8e1f0bd2156c0868e190cbe03ac31f8958890705f4010846d10c24c6438782bb00de0e441d192ab01161ee42418ebf1d8a4a9c0868ec101d602544ae86711d09218615d86a68f7311b40be870f057601bc1c883a32556008404586d50d9a101c9fe93190cbe120c31f8ec512b21c7e08680ea88db05f415d806f00421c4c2678be70c0a11b47018e7b0be632cc65786a719621a2c98c446d873a0aec1bc846d0d4e0e6a241c05d0566035c3b188630f26059c3dc446d8566022c02e80d70ec6218c3c987b9099e1c4c302871f090611b474947b980de0aec387839107460174706823f04464c540ef8dfe8e3f022c02e82b301ae1d7c4368805004217cc6598caf0d2a1a2c9d4807528bd0e760dd839c881b0aac98a417d82fa0084037840d1dc238449fe847b1daa4dc4a48440d881a05f476d810d004201bc9fe839b08f63b5403592a71dae1dc407582b70e3d1dc604a886112b911ee1cd8e630daa1b34203847a82fb1034010806f0db21b340be877127fa1ee453dd4b312c701bc2f2802102e61c4c9cb8eff012e120459292790bfa139c0d38ee726123c0c21c89ee8f7301bc2f2802102e61c3c20384cb272e3c7404b8481118a49e42fe84e7056e3bcca278bc28ee34ff4a2b8f230996131c3dc94ca82fb05f420681b90116017403793fd0f2a035c3b188630fd61dc472485e50bd214c42e2806d28b65064a54477180de17a429885e500ba3c74a6085fd286629ea23dc65f0fcd05f6206802100de1c3c9fe817d1cf639cc73f8725021a2f7c4b1896501d60d7ca24417d8372022c02e840d27fa1e5406b876510b220b43b0886f0ff21d7c436874d00421c3c23d8407254e37440be835f17b651ac5ef417da54e101c03581b9011601bc27a817d27da0adc3b844f59e323a4c0868dba82fb01ac0dc802100de1c942ee89650bb217ac0be80eb056e3a3c27a842709ed13d62f585310042022c6bf8475090e13d20bec1730e260434082817d1c3e069c73bc19928c135fe61e806b00ba0ebc003842500ee19946bf8cca9ba306e4045805d01ae1d8443787f90f421de4010870f1e3a4edc981810d06be078c239847511f2060c12d8487013e065413980bd1af511ee01086d50d9a197ca65847b0fcf18fc65d8cbf0d1632f223ec7250bba32fc299840b1cee117c61e447b80421c3c79193b706be1c8c5ef440d9ba211ec731840d004201bc2f485e527fa14c42f5839b08fa1b543668407086217c431f865f0fce32fc65d886d0d1620142714e918fd2391643787f888f711ec6e8c4bd098212ec9fe930288f71034267806f0e2617a42f293fd0f2a51cc23d4dbb812a0adc075447b80de17a429893fd011606e402e80d70ec6218c3f585f10ec221bc3fc87a10ef21d7c43688050e9a17942f58e6b1e12516c6e8854d1e0610ec26e848708f63bec6b7c097090111ee010808b08f6122ca348d6f0baa3a2a2f8c05d086229ea206c4cf0042022c02e840d1b4617c47708e631daa06ec03592a71dae4ff43ca839b01ae1d7c3b0886d10de1d343bc87f9288a0ebc009939d084e39126d1c4bf097626ca2f8c1b9081a0084045805d27fa1e5406b876510b220b4a6585f1254e022c0dc805d01ae1d8443787f900421c3c6dd843b26a24d341af8bdf1d2206e404580210ec221bc3bc835f030a0444035806f1b463c842a88144a69b1d9442c882d0ec221bc3fc81b90042022c9a693b6a6a3109c035808b037201741d780131c8b107c31e8075290536ee953876110de1fe4010808b0e1e36ec722835f17be32b4748d46926a13916953876510b220b43b0886f0ff206e4010808b276e391439285d9187a17b474882b70ee211d426b8cc89d234fb47488475088a12247444dbb8ec221bc3bc875f10da20143a681b91b75532e36a86cd1e0a3c2432f8725197e532666286891991531e08280eaa96f017406b875f10da1d3403b800529051c7e38f8e86a88b51a423a8e87091617546b4539da54e3b5c010808b00ba1c4c38883af000e00441d980770302))))) (q (q (q (ReplayFast.packedGroup 6 0x61408a8d92800705f403786d90d9a000c25e84c10976368c9818751165e4db4a5984c1097a12ec9818da300421c3c7358ed51df608f4a51848313bd046e11e8482800705f4010811b0006030c3a2825f0d622b2420ec247047a4f44730425f84be05f408d800301861d147778959011605cc037805d1cba107406b81bb26364dc4759441d80ba1c3c3b0876310de218c3fc8793083a3a0c04a82c104e236140ee9374883b4a9c7548021011619c4a34847919820ecc2698ea1088e30e2001c11b04be0084037870f0be21074a1b876700061ac43a38bdd17860d7ca5d400382361074a1b93ef01160174010825f0be21d9c0dc80d70ec221bc3fc87a10ef21d7c436874d02e61c3c001441d8be2046c12f802100de19cc20e81b9036e107c236441d82361e542f8825f0042022c02e870f083a0e6c73187670d62374411e80950c7a4c3ca4182731d31107608d87950116017406b875f10da1ecc2f8825f00421c3c20e86b10e8e33245ee837b05ba08f4a5e8e7a883b046c3ca808b00ba035c3af886d0e9a008412f85f10ce601ac73f823d0ede01dc213843b086e3c8477c83b7083a211e298855128b6377a3b7c00508e51d9e1cd8ed51d0e1ac49538cac88e7022c02e80d70ec6218c3c9823d0445000e9818e95289e11cc0018bdd09a611d23a3c6b10e4a3322339c6d50d9a3c2432f8dd08be305f408d825f00423a747528eb713a64a9c04a94131d5219047598725299217c2320c06f0bd2156c2a494ae8be306e4045805d056a035c3b3882f10b61d9442c882d0ec221bc3fc875f10da1d3401085dd0e4a14c42ec869f09b2135c6bf847482372cbc351825f00de046c0dc81b708da3b5420fd3711b91046e12f85f102fa022c08d8ed51cc630741528e87023b078ca56411b84be17c4343817d0042022c02e870f054e035c3b0886f0ef2107c1af8bdb17be0614007811d023619cc5ec86110de219043b788468ce719349838e6a883f05f4045805d04be17c415380d70ec6218c3c9865d1d163594035864d084e10dc20f83b71d1119761618c1d0d5618f45e645f18d0e05f4010808b00ba1c3c74e8ea503724a9c60e8ea90cba3a0ca1c8e5d1ca2078c5ed8bdf260e035c3398bd90ec21bc443786410ef2211c0c28871023a046c3a3425f82fa008436a86cd080e097c2f880c30e8a197c6e889651cba18fc9528cba8be305f412f8431004201bc02e85f1286e274c4b081b908da0e6c2f485e50d62374429885eb2501258612f85f1286e4fbc010817d13a610c4045805d01ae1d7c3b0886d10de20143fc8dcd07363a1c35887b912c2137c6b58ed69b9b097c2f8943727de022c02e80d70ec221bc3d087790ebe21b4402874d004205f44e9843100de37341af80029b9b3a543588cc909c61c942f585e51d2517c60be825f080e0084045805d0daa1b343ca865f0be2035c0dc839b1ba23a722f8c4070d9a1b5432f8795086201bc3af876310da218c3a687eb0f2617c429885e91b3637346e8c6b112c9373602e8e7f047a01dc00282229b37101c36686d50cbe3a7472e8eb71d662f16392863f197d097e597817d0d4601bc12f81b908da17a42988bc484bf10c40be808b00ba097ca3780d70ebe1d843b1886d10de218c3a687790f421e4c1ce800306be398c47ac23d26290e76045805d02fa51bc06b876310c61fac3b0886f0ef20934010806f0e1e50e447a81850222004408c840f2672370a12fc17d073a097c72882a51cc5097e1ce84310116017406b8d6529460b0c12f4d658116396411e93f1296d0e760be8e9d1d06528c161839c995b3b5c3388cc080070084045805d0e1e06145ee8003001e01dc168825a93a71c3ca1c8eb717b6366c5ef49659992330434a8cbc92bb3a7434c8eb692b31e544e987448d3b35941558e5c89070d7c53c439d82fa022c02e8e5101ae097ea3b839c82fb0084037817d00d250dc15c825f090625649f986a728ae32b41cd84c70d3a043407589650d2e2572656d457004201bc3878bc306be258c47c8d5692b3120c15c84070986132434e88c527fa4e5a34ecf191e1a4f8c2f24483897a130425d8da32606179432e93e31df5097e0be848312b205f415c943700d200840b9806f0e26097c19786a726324d5434e810d118a03ac048895d034e19c44438e1b033235c234ece1f029e375a12fc25f12b205f415c943700d2008403786a71ba23734656869c9ba33b6c1cd810d118a37440754cad8e1e38e234ece951d0e3a3c392810d12ca03aa34cc70f06be1c945ef425f92b205f415c94370042022c037840704be0de419786a7263232b408c86990d3a17a49a78531055e4d8a646cc8d01ad1a6620386cd0dae17142b48698995b097c0be806f05720cbc4ac94370042022c02e8dd71b7e23141578dd301ae1ee4646ce450ec11a6604581190a763234649869926c5097e4ac817d057250dc010808b00de017435393ef01ae1d843b1886f10c61fe43f58e0d1bfe32b41c285e527c6097ca1883b50f72399a6ffc08b00ba05f4a1b82b912b21a9c9f780d700d20084037870f1bfe38e61af8bdf11f21c94075810d1e3938367438edb073623143dc8ed69bff1d9442c882d00424edc39285d917cf1cd4664495982fa120c4ac886102f925660be82b900d200840378be712b21a8c6e6839b1dc23b549538d571ba3) (ReplayFast.packedGroup 6 0xdee063800302fa130c2648ea90ac63aca08ec0c7000605f4010806f0db21b3408e945702ee0dec26584c7282e0254a098a7b13650dee1cd8e95012a504c73f83a91c5608f41cc8a8884bf031ca2b80031e3a3c6426584c712c64a9c7864177a6de3ada08ec0c7023a3a1c0bb93ed08d213142e98e9282ef132477189df1d250476a518c1d1de9031e0be802104be031c0bb93190186256408e841d0307017403686d50d9a1c3c53c8acb158e1a5412986710d162b145a092a70cbd04760be80c702ee030c4ac931904be000c010808b02e601bc02e86d50d9a04742f88e59047a2b2c5638695158a197c20393ed274a1e7c9d4411d9d1e0b0408e4177965e031a08ec06f0e1e0e441c9805d1d1e0254a0992e504e239cc13981dd047a0a9495140c784be000c0be8021011601bc02e811b018e50dca3f80d70ec221bc3bc87a10ff204740bb818306f63b6c1cd8ed5254e3b5c3b8867128d211e40088013090e060412e819504e609dc6b4810701790deea3f811b01161c3c1af8bdb030a003c08a811904b609dc24e8db1293e1a643388bc326e23bea0c1c177023a000c08d808b00ba097c0be80c7286e51fc06b876110de1fe43af886d0eae00840c18edb07361ee476b8097164a39546b4418382ee047408d808b00ba097c0be80c7286e51fc06b876310c61fac3b0886f0ff21de4010806f0e1e0d7c5ed8bdf030a004408a8db10d321a549f5838482ef0474001811b0116017412f817d018e50dca3f80d70eca2164416875f10da1ecc0108e951d0e3a3c0c181771d160dec034844b1c290dee74a80210a62363c2ee8bc283073a1ca3f83a51d0a0e541238c0518121a2c16e4177818e50dc08e811b04be05f4a3f802100de50dc045832528ba367a08ec6a3018f000c08d825f0042022c02e80c70f2a035c3b0876310de218c3bc87a10ff21e4c08e817703063b6c76a8e6307364a9c11e8ed7270251a431e83b324f63b420c1c02100061e5408d808b0e1e0d7c5ed8185001e096c13b849d03064f3473f418380ba23d20bbc11d0006046c045805d018e1e5406b876510b220b43b0886f0ff21d7c436874d04be05f4010806f03063b6c76a8e631d0e01ac95394a5047a3b5c06f817724f63b4401f83b300ee11d42138439090e108c76f84f10a6215242f585d71dc105de06b876110de1fe431e9483089605da0c1c11d0006046c045805d018e1e5406b876510b220b40be802100de060c73f8e6b1cb252f47398e7b294a1c9420f85d883070474001811b01160174063879501ae1d7c43687b304be008411e839d08e6060c9d480e70c7a11f4565870f0d2a1a3c5ed837b05b911f612f823d0116017406b875f10da1d34784876f24f601dc77c84270872108c4238f2088e70474063825f02fa008474a93ed08d252145e187250752521c702439d9e3a4ea431e93af12c9060e04a825f0e1e060a08ec11b01160174063879501ae1d8c43187930ec221bc3bc825f080e04741ce835f1cc60e6c11e863f27010e7636686d50cbe0084045870f17b62f7c0c28bd9022a1a546d8411d8d9a031c36a84070cbe1e5408d825f0042022c02e870f023a398c743839b047a025431f8cbb290632fc0ee868b04de09cc987411d8042000c063811d0d9a1b54203865f0236022c02e879501ae1d9442c882d0ec6218c3f5839d1cfe392423e8e7a873b00840be8003018e047408d808b00ba1e5406b876310c61e4c12f806f047a0e74a5280df0d9a1b54203865f00421f9c010817d00060474203808b00ba035c3b0886f0ff21d7c436874d283649e478b83b508aa19021cec40727ba3a520c1c39d04e1047636686d5080e197c73987e71e39031e08d817d0116031c239946f0cba060c08e8e628307022c02e80d70ec221bc3d0877904be05f4010870f06be23e40c28183001e065412d827304ee09d4a5686728cbb000c08d808b02fa11cca3780c7023a39ca239c11b018e11cc76a8c1d1d0d11ce239811b018e097c0be808b00ba0a9c06b876310c61e4c32e93ed1cb23594213808b00ba035c3b0886f0ff205f401086a70d42037c983817789e6004c993411b837206bc70840c7818e046c0be946f04be0084045805d0e1e035c3b0886f0ef21e840bb8e6306be23e40c28183001e065412d827304ee09d4339cd5b275a38ba0bbc76310c61e4c02e94648237097c00180210e1e39cc08d8eda818f097c010808b00ba11cca0494891d0e06e406b8d650ec2109c216886f1d121de43fc927902ee1a9c06380df0c8311d4241c48709e511ce12f80030e1e39cc7478edb05620254161827103720e760ee847284bf000c0be802100de3ab412f839d1d6e120c752936d0be23a0c3388ac7089601d461c45f185825292241c0c31cba3adc36a86cd0e221c3c203863f0cbe32ec5ec8ac50472120c126867104a63aa45968b250535120e74182c11b090e76597825f800605f4756808b00ba3a740dc825f1d6e0ad406b876510b220b41ce8ea51d3a3adc0dc802100de1904759895d0e4a3a0c2ec94a5083f17ac06f844b09ed0e760be8e9d0372022c02e825f1d6e0ad406b876310c61fac3b0886f0ff2000c756802100de107ca1b8e83073a2574219838528823ac220fceb71c92366a12fc6a302fa3a740dc808b00ba394406b876110de1de40be8e9d0372008404594092872)) (q (ReplayFast.packedGroup 6 0x5d21cec183043a03140688175000601bc02e870f1bca37a411e839d012a4b94160827104e60e440ee9344873b05d459784f484ab1a8c061421da83a08740ba84e504aa0e72272c17500de03dc07d84e50bb90e76a0e821d03064a9c0ba800300ba1b543668de51be237a411e82a50ac64c6432f84cb0c7e4e0c45793e6843b0874430817484ab0cbc18f80031bd605546d9421d82ea1b64366821d04aa2d0c2ee8385a85a0e8c19d425581ee000c6f0421d82ea01bc36c86cd0e1e0874150839104aa024c5a18193067600bc1d182710d3a4d5212ac70f02ea01bc150839100063794152940f1bd10876a0e818302ea0de40018de91be6379410e84c72781087611e80031be6023c0ba805d01ae4f9c3b1934b1bcd060e0ba800300de1b64366870f05760e441d1833b02722d0ca068ae282eb000c10e839d000609540ba8069286e12043518183036619045a18de083074a9c04b800300de1c3c2eb809700de1c3c0c18385090b064c01884848ba71ac426f4385800601bc02e8de91b664d4c6fd80f90996035c3b188630fd64a741d783b91bde10b420785310a7617a46fc4183800601bc02e8b431bd24d4c6fd80f90996035c3b188630fd64a7401883af077237bc21693e482eb0954953839d000601bc02e8385018a034c0ba85e9253a190429883af07722d0c2a68def1bd237c46f28ef3007e08f40c18076870b09549538003070a0e7412a86d90d9a174c728856308d2000c02e8dfb1bd237949da84cb01f208f494e83b91bde10b4a5b9359001608922b1d2a7000601bc02e94a3253a00c41dc92ed1bde37a46f88de51bce00fc21680f9047a01dc3a6886d0f1e4fd212ac2550cba50dc27a8b43271e095432e943709ea2d0c001941f286e158a32ec65d000650446c0456388fa51c433894a088fb11f46ef42558d460e7412a85630cbb2d0c36c86cd067d158e728800300de37cc6f88de50ac617a42ad85492829158e0018df1183a379c0f1808f1bd203e40ba8df926d252b212ac6a30ac62d0c320839d0bba1a9c1618255271d19060de81b31b6d177607b80f91c1109561da84c3011e39445a1805d01ae1d843b1886f10c61cf43c982550bba511c6de45dd8e1e024c0378193022201740f18015007623d46c94563800637cc35183b509860e740018de9054e01bc36c86cd1bca08f435382c31bce078c2b185e90bba37dc2f8c54d067d177603785e90a6201742198987081d158e0018de5047a1a9c1618de703c6130c04782a701f201740ba94b0893b193c1194481a8de51fc741439d800608749fe806f0e261c441ce94370572107424e84f5099e025c240848526ca1ed21cec00300de1c3c1ce8563012e4a9c2ebc4851be200c40c94563873a4ff43ca806f0ac6107415b8b430bae4e3c5a18003283e19c49aa45d796864caa2b1c003283e01bc02e8df11bf637946f984f500d6023c26380952842175415b8d571bc6354c0ba8df903be08e4077872529061a24574439da7fa1e54001806f00ba1c3c1ce85e90a62158c2348097090a00cc01883af25da37ec6f293b50996105c3f7882f0f2e5094001805d27c2379a2b1c06f073a17a429893fd0f2a50742039397000601746fd8de51be613d431f83b52842105c6f187ef03be08e4417879704490e7636693fd0daa101c32f8795000601bc02e81750ac611a404b848500620ebc1dc92ed1bde37ec6fc93b5085a132c392841113021fac431876301ae03bc1ce8b251aa5158e36693fd0db2158c2e986cd0daa101c32f800300de37d46fd8de51bf213d408687250c7e025415b897f01d5158e9fe800302ea1e5436c86cd0ac6174e5a1833e8ac703ec2039397000637ec6f28df30c7e008220ec7130e1e107227ac00329251276001941f00de37d46fd88c5157911f63388dbe88e73a5431f8e58883f0ac472c421d9c6a087220ec0932662064c011825f01d50e7607b80fb1c3d0e166f88b431b59097e08281aa84ab2d0c9aa4183881e05f699d874c82eb06f40e08ddd168637e2010c05d011e4e549894003800603dc07c8e090042000c07780f701da01bc38781748043000c07b80211c21031e731839b0daa1b3432f8ed50c7e32ea010c70f0042031c00180f901ee382400180ef01ee095208ec6d50d9a101c31f865f12ae32fc39284f4818f0d7c53c807300070084037817d018e0354001811d2632030c0bb825f09964f2c2f89417047a060a08ec0030d0e01c61bc93c08007031c0be80210e1e0474038817700060d7c5ed8bdf0d2e0ea4715837b87322ee2001c0c700e2515c00193df07363b8495384cb12c501c635180c700de01b41c2837b00e23b8476a85e90ab615246ed437b870a0dec08e817d004201bc36c86cd0e1e0d7c1ce83a917720cfc1cc93711c310e761ce870f004204741af837b1cf608f453c439d818e0dec9e2823d023a0d7c387802114f10e161c2837b023a031c010817300de1c4c26184c9073a3b8476b85e51c22025c5929279090217f427381a71ad23bcc0cc89ee873b031c26484c3000605f4010835f073a158c480439d849a1c443878f13164a0a6c6bb827715fd0e1608e80c7000601bc36c86cd1db61a8c1c28eff254e3c3426293b3067d0e1606386a30006130c2648f0d0ac63c621bdc6a302fa3a7408e80c700de1b64366837b1d4a4db426294b31d65) (q (ReplayFast.packedGroup 6 0x35747028e9303320e642d789e282eb000c3878d211a4a34549eb835f06f5031e0ea8e5906be031472e80c700ca1c4c38783a902ea380c081804d07322ee42d782551cf5107e02680652615075606280c700ca394438983a902ea040c02681d504ab17942f4860900fb165403e41d580c206e404581cf06be078c12a876110de1e8412d827303a9095612a8ead1c3e3c6407e8d8884ab12ec06b810101fe38220eac1030e2606949cf41cf8e2618147418e051d263a3c1cc85af0be6300a0bac0c507521c4c36c86cd0e2212d40d38175030717942f485f10c1105d6388829b0e261c3c302817506be060c2d789d717962f5c5dc8aff013e07546aa41758e2618147418d5d1c0a3a4c747848b073217cc5fd40c79ca206e404580031a3a34f46908d2500c2040425d80d70eca21643ec81b9000634541cc947c818b1c3c06280e101d206b40638ded1be637940478061056251ec20e8dfb284217541368271098e378c6a98273003a010c0ba821d01e237820bac0031a2212342458def08ae37d2063c0c501d20384001870f018e107c696817508f63a1a0bac41f04aa4f7c1cd8795018a398c9fd8ed7000634b406381ad01ba03943388175039e1dec239844d192a01840018d2d011635a407880d70ec221bc3d0807f04ba013c13c8e3c88e7031420f80c71dae09541cd867102ea073c3bd80031a5a0374072847309eb3b6c76b87130e2235a425a81a7091606644fd417581ba072c0ba4485809e4aba20fc6d90d9a107c19f447b8bba09c220fc255083e3c5c0018d39018e031407480e10e1e072c7898725090a0d7c23d8e8c890b3c4c0018d3927ee133c59e441f8db21b3420f833e88e7013408e441f84aa031c20380c501ba03a4070870f0396107c242844d273613d400e804d04e211ca27ac0dd01ca01fa239c70f09ea0d7c2eb8bc30d32275c2398e2a8baf1c3c2d7868d1c4e35dc338819913b113d674a8d5d1c0a39dc749448580061c4c6a493d71a8a345434c8d210baa069c73b8d06883f03140e58255018e107c242439d8b5e1a641ce441f81ba039420f44858e2618140018d4927ae351469e8d150e4a17cc659441f88a6020a12ad47b0189060e3878d771c4e3c640cc848b13a9031e04580c5035a4e149fe93970f2a060c76b8e6307363b549fd83b50c7e09546e48119018e19c47438769284238f402180150e7a21bc3b087e901ae4ddc078935c818f1b3473193fd07363b5431f86d50cbe1c4c38780c717ca05e40d28a2e84ab398c9fe839b1daa18fc36686d50cbe1c4c09c948f1c2216bc06386711d0e1da42ea8199034e28620c1c6cd018a1b640c1833f27fa3c5c9de86cd0daa197c38981cb1e261c94a628cbf06be05e47468a310baa069a0c1c6cd0db20cfc06293fd01d20394070870f039613d420f847b03063a4a062c0c50006175c68840c5818a000c2eb8d2c818b022c242870f018a025415b8271004a09b413985d5284206e438f85d704a917760848025003a047212ac00304aa34e22ebc0c5012a1c3c15b847b88f609c212ac0031a92131c68e806104a9158e3978cc888f7042423d44f58d9a1b5432f80031a3a352469a93d7178a3512242d453018911ee012846d803a01ea12ac0031a3a34f468c8d070562010c24580f5043b4e8405240c58daa1b3438780c527fa10740dc81b708da3b5c7318e87073637249b886710cbe3b54063863f02f62f920bac0031a5a101c0358dc7090a113403f804d27324efc50d411d88a601fa062c6d90d9a0cfc08e93fd083a09549b88407043a0424062847b1dae38446e3839b0ce21214226939b02ea286c272c1991ad112167708e110e26181476d85f3195d11ee9b88407083a4d4c1af847b26c239bc70d89b300c2515c39293f711fe113406b817501e235c223dc35f26e2101c084870f1c561a341ce844d273605d44eb8473833235ea1cecf230e260e7212ac6cd0daa197c10e810900ce1c3c12a8ed71cc63b541cd847b0c7e19c45f28179145e4e6403d42558d9a1b5432f835f04aa39bc77d89b51e2d095636686d50cbe04240338713083e17942f4854d04aa182220fc35f0e1e107c3388bed0e4a1f5a20fc6cd0daa197c08487131e4616bc12a839d8c0a0e7478e441da902063a1cec70f06be1a645eb85f31c550956231866b25f601fa10ec0030daa1b343878d1d1a5a34e46a4835f0ce22f6c9eb93710cbe1e8c69a41938006345407f8d3c83073a5436a86cd1d16197c2399422823b3a349fe8e95098e396403080031a4204246f38067018a4d4c702811d01ae03c44488d5c82eb0134084806700fd047674a84c71cb201843b188630fd604749b885e91d1614c41da8473082d04763b28859105a1d8443787791c0a3a5426380031a42042472c8e871d261c942d785d9292e17cc0c0811d00225272042c05101090346026930a818b031415682ab1cc5031620f8e8680df0af4174400380de05d410e8003058a0cbc062841d1c810316001825502e9000e037870f0326025c2428193012e05d4001870f018a379c1609494818b060c0018de91bca08f40c992a71be211a410e80d3018a03440ba941f00ba1b5436684e52632197c9da9347149a4e0499f9359164a10c46fa419382ea01bc387839d0126064c0179373073a2d0c0ba84e526320874001941f19e219c499944e5965e) (ReplayFast.packedGroup 6 0x39446f48de101fa06cc6fc93690732000c688817503060b2c20e809508ad0b2e03086a70d420b0c31e93828307000c688810b046a4a3c6f141759bf237840018d1100ca37cc0c787130e2237d430285f3180611bc5fd80d1096901f603e80c51dae022c70881af02ea4f7c1658e9d1c2203f47318061054a035c3b0886f0f420e6c0018d2d00ca060c0858463074201fc743801908ad0e8615280031a5a01940f1867104ba09d413b8e3d265235a20c1ce9d1c2203f47318061054a0e6c1d4870f1db61ac41d08095030609b4138827303d64dac987418381d2060a1d0c0fd00c20a9406b876110de1e8474381e30ce20974a138ae085970e6c76b80031a5a3b842d7877107420b2c22bc10b00ca1c443878463251e01fc00e804d053e09ba165c0031a5a3b5c77085af0742042c1cd87711c2206bc0458e9d01fa398c03082a527be035c3b288590fb2019474382cb267a03aa1d0cee10736384474e87131db618142f986b1196105d674e8e111cc6000c69681750742118c22b84c30be23b5222bc0031a5a042c2ee8e3d03be139407e81af054a018404594831d9a115a320c2c30d55177603285dc8be3133c353927f01d22c0c9b881531b91115e74380031a5a042c07e81af054a018404580d708ae03f41528061000634b403284e528ea1776027807e89cb000c6968065046a01fc0278e3c88af1d8c43187930ebe21b43c180fd035e000c69684570d4e038c07485e50bd6175c27281da874351ec0c1c7130305075e298937a82eb38440d783a901163b8426285af02ea502474e80fd00c20a9406b876310c61e4c74383a108ae3a1c0018d2d02161c443878bdd1982094c0eb8b3088af0a9403082d527e90e8674380031a5a042c388870f177230141298b0903af4a3c14c41759c223a7477085af07521c4c76d86050be60e84601407d82ea031472886d90d9a0ea403e81d71cde3aa470d8061073203f42ee94551e25075e03e86d90d9a515406283a902ea115c72e8e0902ee3adc759806103ad0dee3878bb9177a16bc063c6711e4501f606283a902ea39440dc808b00061c4c0638d391cde3aa478b8e1b00c20e6407e837b012a177478985f10132013408185e50bd201f430485d70f1221643b2874901ad17c67548e1b01fa022c3898d71034e06644f489e50bca1a5c2f5930c8bbb000c69c80651c363c5c0dc808b0e261c3ca2b872501ae30245e0875f02f221b44f487832732069c0ed81030be617bc78692991e210dee7548e1b07323c5c1d4870f1d1a0d7c5de8bc104ab1a2c5df40c7818a0ea40ba80c706f6115c12a85dd0006107c68a45dd812a39440dc808b00061c4c1cc80fd0bba39fc68e93cb009a040c2f285e900fa18242eb878910b21d9406b805f270a4dc46de45dd81fa0e6404a81b901161c4c03085dd098e035c3af886d0f0617c402681030bca17a42eb807d0c1117c60dc808b01fa018426380d70ec6218c3f580030bd214c4a2d8d0f26e24df469a45dd80c203f41cc80950372022c00187131a92013408185e50bd214c403e86090bae1e1c3c4886310b21db43b280d7098651e408c813e8baf17ac081804d00ca076c0ca85dd017109562e28e510372022c38981a70bca17a42f5853104aa380c7158c151aaa018407980d728b61d8c6db886326e21fac9be8e1884ab06e4045839901fa175c6ad819910fa09522ebc1b90116018412a81991af6131ca2d80d71aa21d8c9d88863076a18fc3f5841688af03141d4817508ae107c0018d491a2a4f5c6a2839908f71c94604445787521c4c0d385d7073211ec22b8061121a1c9473d45d78e26069c7158e27277e518223dc39908ae131c0eb8d7708e3066439089e888af3c8c6bd85af0332278a1bdc3a91ca2397470481771d6e01840eb8eb308ae01840dc808b1ac203c406b876310c61fac2f4853128b6370c9b8937e83af39440dc808b0b5e1c9460481d903ae176406b94011059060e36c86cd0305096e001870f1a92348468a867106be3baa0bad40928f603140638e8d06be000c69c80651d521c4c1d48e1b073205d4081804d04b617942f4807d251a182203ec06500f9096e3878bb91782000c69c80650e263c4c2e785c9176e2eec03e860282eb3a3475487110e1e52aa063c0c51ca206e4045870f0752031c72c8e5d1c060d7c1cc80fd11da2ef45dc84710b5e035c73d875f0bca21b42f5878303b6065c6c640c7818a0ea40638e5102ea17942f485eb0a62096c1bd835f08f6107c2eb45dd89ce01fa2ebc5fd00061c3c68a8d4127860e645de8bb908de11c45da945b094e139c6878d3117664dc42158d3488f7031406381751ca20ea42f285eb04b6115e001841f1a490dee001841f1a41096e03081b901161c4c388870f0536069c239835f03c611ec1bd84571aaa09dc0798b0104b611c439f44578bae0d7c1bd87130e221c3c1cc8af7177a38c4237804f176a115c25b45d780061c3c68a94a71a0d11ee1af80610116000c3878d251c123584032810b01e206644d889d913ae09e423784712746010497e44738372022c7418d5d1c0a0664079839904ab076c4f289e30f1211c4a1441d58eca035a0bac0c5075205d420f87130e221c3c14d81a703aa0d7c12a837b0b5e389ca538d7686f71c3c5dc8aff073209dc6aa42558e1e38246b08eb3033216bc4eb41d59d06)))) (q (q (ReplayFast.packedGroup 6 0x21a441f477f90e21ea200ac86300291dae431876a8ef721b4a4647798fbe1f4a3bbc7df0f911dd63ef87b08ee31f7c3c0476f8fbe1dd23b6c839104d1da641c88148ecf20e4401476590721fda3b1c8390efd1d8642e88508ebf2174400475190ba1fd23a4c85d10811b0643986c08e8f21cc42547458fba20c23a0c7dd10151cfe417885a8e7b2164416472190b21e22355c86f0d551c3643787e28d83217c36040158e820052355c73d00291a761af81b9055a0dfa206c061081905fe0d7817e83eb1be40fa4699812a4ada34bc095257102fe04880be8177024405d43158dd20c52119c069046509c604a827084d30254134426b812a09aa136c09504d909be04a826e86e31c3c1b845298dce14a2041c065010502e604880b8817b024405e414580ce051231dc6e50c7514be373852e8a571b9c29545278dce149a296c6e70a5901fe032807e86271ba418943178dd20c5a348c6e30e190dde387837686e71c3c1b9436f8e1e0dba346c09324d90636049818c8317024c0c5419181260642210c06b0841108e035842280f711a403d467380064f4a32ec3bf253d17d602792888be3042c94745d7800635222eac0031a8913d60018d4089cb000c69e44b5800634e224ec0031a6911f60018d3088f7000c694447380063492238c0031a4111b60018d1c88af000c68c444d80063452212c0031a1d10760018d0a873b000c683438580063442171c0031a5905fe0458115032e05fa12dc7c504ab21743d641d78d060a620c7c06b0849034641787da80f701f436c86cd00f62d0c1c240c785c6063a03dc07b2556095408480c7012a11b40eb40c784aa01f436686d900f60cec0e486d501a2031c12d937127fa197c20e931885c70b8c2268179073911363878be8883b063c38981a7277e286c1ceca350bea28ca171ccc512ca1a3c65d425b831e1c4c0d386c50db20c4c9df89cb143626a42d783471d95034695580d0818f01f436686d900f60cec0e492ab05761c4c36a8711034e031c9b893fd0cbe4c6420e86711cb238146ae8e8b033218fc4458a190e3e11bc25a89f8818f031c9fe841c818f01f415d825b0e26069c06385af277e221a063c6a7018d096e03e825502121b3436c807b0676072495582bb01d50956387807d05761b3436c807b067607241c892ab04aa025497282e101d5095603e82bb0d9a1b6403d833b03924aac12d82550122531a12ac07d0006345468882bb0e261c440d38d070332223438f8d3d096a122c4fd407b80fa0aec047870f07460c841c88e4101c2039406e81cd04aa01ec387807d05760e8c1c880dd01ca0e74448870f00fa0aec1d1839101ba1134171439d88ae01f438782bb07460e440e6800327ae0e7222bc25500fa1c3c15d83a30722073406e80e501c20c84720808f08ae01eea1085d525ca075c139801d00f6000c6888d1527ae346468381190086066407880a103021d5c436877688af1c3c03e82bb07460e4406e825b05c60394448844d8e22121414e425b8006348433893fd1a91095603e870f05760e8c1c881cd064236cca2c825b04aa0e763488c0484b701f4190870f05760e8c1c881cd1b6651646db87130baa069c6a8819913c61cb45104255a7fa11f20c1d3210455035e04480f304f6010c050407d80fa09540c180650e2601ec98580dd01ad031e0638e9284ab000c5a1935e83af1c3ca12418381261c4c387940481af06ac998408180be01846de407d80fa50dc04086a308390316034849c810301f4a1b806900061c4406280811a5a3b5c74e8e870d460e6c33880d70216060c03f804f009a4e6414c8e31277e26f20c1c00308c634b206bc0811dae01f4a1b8e870d460e6c3388e11000634b403480d109e9020606283a900fa50dc38780811d52386c746839906be2f045de86a304aa3c5a040c07d018a0ea40c181d70102035c1af845700d2096a1bdc1e90429035e08583a9286e12040348e831d2a38141cc80d7089a32547028713034e11c46ae40d7a86e3a0c702839906f63a4c07e84c7021606e49a980690d9a1b5c745806301ae1d7c4368783073a024402685d70bc217940e592990ac90e76263935303723a0c70280fd00c6035c3b188630fd60ed41cc837b1d261c4c0d38d5d08e606642f589e513d2178434a8531082d0dee2d7847a839f12ec2638f1c810301f406283a9030650dc0eb837b06be115c0e7806900f61c4c06e85e90bca18242ca808086f73a0c74a8e051d1e0e6435887211841073e0e7839d06be3acc713839906f5115e38987110e1e01349cc8051277e12dc4eb89d908de275212dc10b00f5075e351807c830750dc0018d250d46096a062c07d0006060c0628d2c8307060c0018d39018a01f20c1c07d030603140eb43a1883215920ebd437000635249b08d20830752fc03e4175898a131c79140c5890a042415c943700d21c441738891053901f603e8de500c237cc04780c51bda39446f4818f0e1e0ea46f081b3073203f40ba81d7083a37ec04a84c701ae1d7c43687b30742060c988946704e61a2413781dd29050e866fd8de90db21b543668df50d624d6c32f833f03964dc20ebcded1bca1b6436681d7098637c419f947b26e1075e07e81b300c2023c06b876310c61fac0eb42cb812a49ca0ebc6a70d4203a431e864d0bd2075c6f84175818a01f46f683a91bca) (q (ReplayFast.packedGroup 6 0x1f1c3b48d7a9cab35aca014e518d060852724c23d04724702720c06900ce0bbc19d4e3d80ce019471e91431fbe053c8c84e3d80ce019471e8f7102a23e6a71ec16702aa448271cc0db09ed38d6232808286ff06cc1bf4e31854a1f723ebc7d7044938be36d86df03f538ae2a881449c4f0ec4215840e9c3f077c70dc2b30449035620880d5044937e60268df89c33014498e4e158fca1fea708c2bf05120b9a706c4a11c0b0ee423f41858b5e0612701c50b078e1b826ffc2ab045537e6081807e9bef0d341a28a6c9beb13ac3024def878e11fa6f6c145067d28066f6812f026628026f6c9c702622dea6f5c067028a00a40754de380d208cc01580ea9bc31c3c38d4ddf8a0a1c04370462787ae147440988170e921ddc31386bd061537761eb8ddb8c1a18826bbc6b70d7235da6ebc5bd0c09374e1e986209ba320b498c4dcd8ece210a1f8c6890c2219d21f1c3e307e200d24c0c60d0c4626044224987930e01da6e4c1311af5371e10186289b7f16646ad4dbd9b7a40b424490289b7b122c24691509b6f18ac3424db38b2e356a6d8c4e70c1136b63b485169b4b42cc84f81992029264639787271321368e3118d9f8e921f126cdc09101264b1a1d0c6fd074134462dc8d109b271a7c39f87ca9b1f42b40cc900c9b1b0b341bc83a89b130b9c1d4486b8a321da443587049b0b1a0410b45b188de16c26c0c581259935fe22592a09af713ec2b985189aef14646b8c3091ad71ddc40b4d698c8a1b826b2cabd0539358630686229aab038c06c82e69aa735546a990b5033641126aacd5522d1357638c81a69ab71be43484d57833a065c81e4d55a142067481b4d53832e066480b4d51857e07c41194d49857234e26a2c055017535065588aa507a62a6a0fcc1f703f21b8269ec08d05461f2a69cc1e9046524361db890c9a6b131c1da863f082d34c631f84149a5b023c262877a9a5317bc2fb8ffe9a4b17b42ed4d21838a0dac0c5449f8b76127c38d4d1da1da10dc8734d19856e0b9a611c72f0e4e313260fcd1518461ca43968c1e9847340c39b8c229a2b1cbc3938733184133c60338cf09a23163c5df4d0f8c1a189a685c48b09124062683d02102ae401a678c06b0ac12b1625e8431158a105223ac5af08e932ee3388476995f025416080ea995b015c01a4c958c3230e637f86e0817f18ec33f8681017d0b7635882dc983b15242114c158df60d5434842eb820a02ea172c2eb01be0b92602c38705ee0dba601c5c317f702d40d5471f875a1c7c304460b8c16188a5f4c60b263d2f962dc871a97b716e42934405877e4a821fdc3fb003e10124c0c777060d25f64c0872912f92f66407883d0c421aec28b4bd787e614b25e6c7010ad12f2e1f68bc58a0a14aa5e1c3ed0a5d2efe2828528977b0fcc31d4bbba59e500a5dcc68b0cf12ede2e485b4976b022c0478b0109fa208c408851897670b041c84b418e1a201a59ec6170c2a00d2598c4cf0c092cb609a81a096570bb41b24b09811e0234581c60d0cf52c0627e85b695ff01843f79389147e4e44005822495ef006c1084445876e111494f4ae380aa02e2570d3bb0fd12b1e2088ac582fa01da1bfc2a707320dfa55ec6e90dca085a53dc0f3091a01140524a338b7a06aa518c04d017128be0e1811f0315286e34184b69433037c35349fb821227e6028928693c70edc2ad929e93bf03d4022848f01492766027846500fd275e084896488c3118404149d588be1f9a4e9c10d05cd272e01e8076937b187437049b58b7e1b9c38d49b38b821c6a4d8c3c307821b824d4c7f1081d261e461822492ff0ef41fe496588c6020a4b1c44908452056149881492c3095413e495d9186088a430c861044d255e08682e8921b111c9504901897e1dea47fc2bb05cd23e603381c901d523d608282e891db006c94a48c58556078c0468b2a915f0af41734891821a13ca446c2bb2885222e17b8374910f0c4c10b471f8576073438f4869839a21a243ec5910a0a4b8a439c5f709b921c61d8840e90df14c40a2486d86620cac3704869859203aa431c55b084521869c3841490bf0bb41b0485d891e028a42dc5bf0a512166085929490a300cc10b484b8622085a424c637108f1c2c33748418c7a19b241fc03307fd20e63bd946d0e9a1fc403b8007081d20c6371871a905f1deca5c482d85921aa2413c5310bc520761d88410902b12a405d480b900a1372401c6370801200608384a701751fe616c873705ad0ef61de83bb0dc11fde256871a852b0a5438d47f588a617723f9c551089e108a3f5d3db08191f9e385866c867b1c0419b4335866a1b4c19e47e384521f7e9c38410843b022410e47dd80c2520a3edc06127511f6607893a28ca301ac3284021898600823ebc06326b11f4e07d94c28f9312fca2f47b9854e519a3d8c08f0f711eb603193e0823b01ac08e47a980d61c7a3d1c0891b491e8600193d68f3f037c9a44797800649f203bc05d00ed088e0308222814b0224052425d811a09720c0c08b0301061604581848827018c209441180c61042050c089014111de0478476881f018c207441780c6105a20ac0630829089e030822684570184115422580c20892114c061045104fe02f813e88eb023c23a4479811e11e2051c0890145029e04480a684c30234130479390d221223c7c86910391e2643487f28f03) (ReplayFast.packedGroup 6 0x33c403380651f3a3ff47b985f30a76251a49dc067086210cc49d4359884e38e42e28cf100d634a448b835924c134a62e28cf100d6019c0328f971fea34a47b68535128d3b06103830f1b3e18a275fc2ab26f125e606d89789d6f4a2c1734eb38b760ff2758c2a503be09ec10e80a508121d6c9ed82249d5308d4718496780ca259c2394e8b9ebe3a2c7d64e7f804e005c37386e5080139be06d871b12f31294279496ba91611c24b3c06900ca009c45dd29d10ef01ec25a48419ff2123479d47d981b6126c279453da2ae053c8d3453980d6019c8a9814f23450796279867f0cdd060e372867f24e90046008815980d601947a78067211e053c85c4011802222ec21381591c72109c2168e7f086610c487e910d00ca10740138017004a060c86788030c6e0854292928b07fd060e03490d90472229a0acc011086610c403381591cde42520acc06702b2398c85d415980ce17f4849814f217900460328f49030600440ac85971eaa10bc21581e71ea607947a64011830601947ab88bb00ca3d24008842f08563d4c7a681e703ca16344b541e580ca342420e842700b6009c00b8d1124f2200c44d83fd1e823d447a18487094e259c04784c31e4a1f6479f40118a620194684841d084e3d540088d110bf617f47a988d911361c6a008c065084e3a547a984bd03ca14e44208877002114e603280ff1e81079603380651e7a06c47a0401180ca3d240f380671e7a016c008418380ca3d5c213818302b2245c2d58f54830701940348f4500ce3cf47a4805b1e82054c7aa85fd1ea6236425e842901fe1c2c4a7840b0a7214f40f281e7030602240478f251c1a3d420f3c06500d23d1407380db05620a947a594431e8d060e0d8818283cb01947aa8f490e1601a47a281df03ce07947a1883b10ca18dc312870512f107960f381e50d81253e4a7894c80234e449c4841700224d8a74ccf55085e3d4a4a7c727129d22ee03285eb123622ec7a98e95884e38e23ecc0430fb13a4e36d86cf0ac93a3e743871a9d1b19bc33686130c753a1e07380db0cde1a041734e85854a016c5234e5181161f6249dd15b029e46aa45dc91b084e036c03588bb09ee440a46ec5bf177d22ee48d84271276009c00b8025085a10cc73f8e3921fa4434742852511760ffc72888dd219d394603490d90472394245dc06921b2056431b88ba9d0b109c2168e3921fa01a486c8159100622ee8678239117539fe01380170dce1b942008d9c9cef48d4733c42d2459200e0138017100539460ac88bb8e6222ea720ce4122d6066c8234e41833a065c81c492d8dca1c6c33f892c9c7b18cc38d4d5b80d6019c88f814921712f5e255871a958f14144bac5bf17ad246e26c81591235259e072802324ea063249dc0e500ca17942ea493992723d0479281991e7d24e649c8f2b03363de249cc19d032e3ca2493c63307fd246e39889889227238c7ed4305860a1892481c013000a2b1a471c431086e48a246ece510e3505660ac870b1149236603588d9086210dc87c48d980d601947a784291e99229603380651ced228e1a390ee9137009c00b863308011be6340871a82b34b5c0ac43e9826614720acc6f907d20564471889b01b6039c00b80251cfe08e411e8e87042e199c48182e92311226e033889b2246052485e46f987d2056407380db00d2019400b802520063ef46ad92d71f3a240c33382e91fa60d5410b8fad046a226a1f4c1591c7a399c0358065200610c4932435980d6019c2189155029e46920acc159114e15d445186f9114905661f488d906b2056246cc91b11b208f40b4815711b9238e37d83551c81237606d80e700ce0ba488b48d991b20fa41aa80651ab63f8246cc0e701b601a403283411ab623647df824705d2477a46cc0e701b6019411f823b05d23f521f4d2d71c7a005c01286fb122623641f48667042e3a3474248d991c615d42c088dd127223621f4c4cf00d60194233866712ce25d426b892707d2160449d4e8d840a036c07382e900ce01947468fa702ae44a2746c06700ca08f47af8e8b82a63e32744c23504723f4a489c9171272244a743c06700ca44b47d6814f22f5228e45388a30aea24e44524e85923639fe034806700ca3ef489a814f2305246e034806700ca246c7b081632109246e034806502ae05347a249179236251c2c48916923715d42bc891a927301ac03385050ac9244e48985850b02246a489c9390b12244a451c8a70b02228a71ece3d1ccf03942f24e3d9c7a3a14033915f1cce39fc0a791ae9d0b38f47338e851cfe019c0b491249d0b38f473381571cff01ac033806520063dd429b8ff69ccf019c71e806b0ac2399a735c6fb0d21356e0728d5a82b3039403381591cd639fc0ab8d5b228939fe73580e51ab6490a735c15901ca019c0aa816d22be356e6ad85e682b3039403380651ab6179c8018fe102b23dd271ece6b1c7939de51e8e771cfe3a0e7a481511e7939fe033806502ba39ee0a38f669cef019c51e80651eba3d040a58f92947b28f40b3814f02b6422251eca3d216605548404a3d8292058488c413f845628f409f4e739ee2051c7a94e3d8e16036c27b8e3c9cdf05240a790be9cd703942cc85e71cd5226e45381d9113539ae03380650e16117c91f915d02aa3ffa733c94f0e56251a481c91b03b2240a731c14f02b6424272cc1332806))) (q (ReplayFast.packedGroup 6 0x22940f3842703ca1c2c46681e7008e07940338065084e0d6473f84250e35079603387d9085a10c48a8405b8b7e14b2023c0110292011c4a18011114a109c03281470f1a1c2c44d805b0bfa17fc7cf8d1303c9016e0088047028e016a44dc70b084e16ac21380db0e1616b4282852d0b7e13c402d4047808e051c00840479286011c44d8010918f13f428b489b884e39fc06d806502923e6c4bc84f7129e1e36032844c808f00440a380468413077c754404783ce10c42138e7f1286004445280651136231c2268f2b0e1612ac74785ab0b5a3e440238ac7128634a4452404780ca01a47c782a501b6009c00b83ff0176187c31b82731f1a011c0ef823504121e34490d3430445231e44d88c703cd2336319866e918f109c1ac8e7f00ca009c00b844d124210c40328f2b089a109c1ac8e7f0fed226e0f384cf084e250c452889b0a4a3484463859d119a4ad433748cd80ca11342138e7f1259231e2928431084e01940138017089a1c2c46683ff0c66231a466c4cf256a33c2463c017084e009c1ff80991cfe019431b8e8f1f1a0a7c7c8827b119a1344463489b8132226c690c0272539226e213889b004e005c1fe84cf252e4a6a5e6c74528751e96a1587a51a79253e2ff871a929b02240479056928700440a48942928f251c072806b00ce252e2f28560928700440a680650022051c7ce492d804e005c490ce3d07fd23661ac871a8957009c00b84ab11b1246e13d80a083cf246c6ad81e6923700440ad81e6900717ac40148d98a4a0ff2444c889100717cc48d4539833a14e23a2c08d03c61aaa29cc0f10145128e380833e86b3009c00b85b91d65079e008806500d6019c7b681471f2d056636d852c8023004406d842709ee05640f3874480b701ac0328f951f3610a47cb401183ce05641ac801100d6019402d84a31f2e1c2c2b488d90a72109c0f2c71b0b8a0792251c05b03ce01947c9405b8946079c0ac83590022109c0358065036a200c23d8d271fb63f64264842907623f7c2ff892d00b62484799405b8eba036c032805b00460224078804528da0ac415584f31fae3f0c24380a3032a06646908f80925b01940358fdb00ce3d9c29d84c901ce1fc420b863d0c7e1aa47f148038946079c0ac83590022109c29c88d9100601ac0328fe912863cdc02280f1093a06d42e28605125a1c6a4a1c06500d612742e286051243248438d492d81ce036c035806500b6009427984870d06126c1358ff11f8a1314155821d04ee0b9c7e8492181b612a4279480386b200442e2815903ce236440184270e16079246cc5ff0e89200e008856903ce14e438d47d980ce01947b584291ee11d1603288d91ea515a62e280e500d6019c032802700461b5c3668425253a4bb42b4853b0f42250a29cc0651a11079638c81e50c09136e213806700ca10946868f6b08523dc42ff870b09b5128e0f3815906b2109c035806900ca3ee47da8fb708523eec2ff870b00ca01a468d846d09b5079e035806900ce128c0f39133029e460226dc1e50e35079e251835909b6079c29c85ff0e8a01ac033814f211d1d16001806b1c2e1c6a29cce9503cf079c21b84a30a71136e26d81e7007e10dc25181590022109c07380db00d6019c02d80251cee45043ec81bf09e648cc8c784870d0612a426280f704d641948fd82ab043a09dc173920889b70d640f384370946109c385853903cb036c0f240a584f60292251c42d03cf0564033908d029e42da0acc359114a1c2c21381e70022056406d80670946136c21884f3212214ec4a744db8946079c03281590022019c79e853b1242109c06d806509e6252c2698f528947005c213802703ce0d641fe85210022171403580671799079e008815906b222940f384db125a14ec2f584c9084e01943858e6f1ea63b2c2538f251e8203c42518989129a1d1468888031e8539be1ac88a50e1600440ac81e709b624b429d81bf0b7613242138e7f00d239bc7438e99094e128486c90e12212023c7424e99829e402a743c4271cfe121c2dd892d0e1639bc0778039037e109c034805b0cde18dc7438075029e42bc75890ac9d0f053c8584e6f80ca1074747492d8b76019420e84271cfe019c737909089b7079c032841d0022056426488a5084e39fc1ac806709b638e484881bf125a407c25587f69d0b0a9411e80f91d0a003c9b1492d80ca10742138e7f1c721c2c243892d21c23a1c38d8525253524b6077803900d2436402d8017004a08f41528eb1043a433c13986370429136e0328e391ea5079e0088159099222941ac842700ce01942188f3d0a763a641f981e70bd64a6a0f3c0651d9618dc7a181e700ce3cf40df841d090e016c26d874b01ea3c94255892c8e971d2c27044db89b61d12765c089011e3c942508f508e8b01940348f4503be079c0338f3d037e016c9c8946d27b61d142ed822b01ce019431e868f0d523d6274cc8a506b234a63858cf1884e19ba49dc1df0445245e2d7909e89471c9c397898c86b30d642138027002e128c2dd85b907fa34a40358065122e3d3c21c90f8922f10cc2158f4c894724ec1ac80110b8a33c421380db09e2128c48b8d2980d601947aa9105085a43fa4a3c427122d24ee035893b128e441421d9102928f10cc218910c927701ac0328e991e9d0d6600885c50c06109c71c85c519e20d6449d89170b8a) (q (ReplayFast.packedGroup 6 0x1afc28c49338b9e102c933492f9a3a3d22495c68b0d2a3342286c50d0dc124a627e8b012592145a48ec101105d20ce2fc881f10652446361871a91fb0b8414f48d596564b3c9f448d391a62ffc3948bfc91a71cb439b8c888cfb184434a867c902b234c39b87391029234e469872b0e523032469cc210e6a303a467c3d72565232632f8665253d22fe45f872d27f122fe5028c1a81cf039c01a460189ce168430043f787ee22de107863a915729a4394872719f9228645087290e5e2652450c98d0e4e2622449c8930e521cdc5b14893975e1cb45af485d8e4e1cbc5d748558f721ca43978bb090a7333c3948ccc902b336c3968c0c900707c415f82708f93112c3dec65f0cd11ee65d78727175915f606f80dd04e200bc0c5456d8afa15fc2b68c348f6342f488685f322211ebe264880289b703f426d47ad8e2a359216ec10105b91e9e25f8d24814b03ec562402181f60082021c04301491e8e11f8e488e8b01843a24185837606123cfc34f1bed1c8e3738dde8e1b132c69846b381ea2172357c0ff0f911ab607e87b88d1b130c3d84569855e1eb229cc1c703190a3e02085388233041c40a40ef81de1e8a072c1050f3d01a6045808f1be64a9c6f8808d1bce50dc6f294a31bf61b5436686ae804f1c3c0c88031265e4a740e2807c804b1c3c01280e704e2008c07292ed26a6019c0328425070a0464035849d004e4a7425a84c312ce01a423682a50ad217542f48531036e4f0c9b1428d838e25e213fc6490e19033e0e3868c818309fc3cd808b011e022404686ad13060a3c3d7907b20b240ec06088d30d661f3c3d588fd06d641bc391898e81830224046808f20b21e9c0608001019e03341398681051a0a244bb904f20be2c2410282d910a61edc3de876727aa1d0424b849507a6247403b84e31e7217b423290788ffb18fc3eb428f8f3609fc35687190f5e0a3c083860512d21cac4c7428f93060a3c3d384870e32022c0478d4511a61acc412895f0b6e2c0427c852d127d0a3e3d387190e2a1c440608001019e03340478089011a09cc340829505260a3c4bb9201237a47e4584820510a60b643b387b70f7a125c24a93d50e820f4c03b84e3123a3f1c2f6846523fd1ebe3cd87a7090e35ba3d5c08b011a2caa356c27f13061e6c13f86ac8d5f18fc32f897c8d5b1e9c2e286ad090e1c6435786848d67022404682550502080445b46af811e0234357898b0d661ff43a3867b0c221dd6330897c8edb152422246b38d5e262c0478089092e125426786b30eda18244b4476d89a21db2359c6b3127e0f443b6c66712391ace2cf859d123a13444b446af8e4e263a356c08b011e1a044bb8b0910a61db42da895e84ff1e6c13f8729130919e63948737122109fe3d3827f011e023433c8b0917722354340897a8cf31e9c13f884f0f021ca446a868112f6183444988be84ff023c044808d0d5a19e442a88530eea1d9c359827e8d5b022404686ad0d5e09fa356c08f01121ebc3b386ad09291e9e047808d0f4e1a0433f892b125e23243d58bb912651eae044808d10aa1dd413f82d111411e9e3d58089011a24a434188cf12ee25cc3d3827f05a222aa3d3c08f011a1e9c3a38bb912f539be17b833691a304cc6bd4893840a188a3d5c7ab11261a0c4958b090c1a213c3c08623040a2282449c8d11612183442787810c46081444947ab8116023c044808d040e0a043d587a70f02207c3a3862316121aec2db895a91cf1b44348479b8f36239a359c6b3092938f639a88e69c7316442934e1b86820eb23cdc72911d50926124860b107a1e6a6ffc02f0036085a6adc77b001a103a694c0f90fad348636f833a988f0bc41b849038762104a3ebc9030fad31160e685e49683078c6ff4ac787b2343a54cc5b90a5128c637a86ef0de633ea4ddc10d0c0d26be4d78c470d1231224d7c68f0d1631124d3c10905d1266e1ec83d7153125e609392ea928f040c518494380ea2baa496c61b0069246e1db929e91b31934950469983e21a62453c8a711b226bc10289ba91b3080410189c6914f26644d3820713350f1e04b806706660cb40f986e1078e00d2386c6cf0d8e1b5436d81f3057208ca2bac435091e011407a84bd076215d471387e927121c3440483dd0b0213722bac435091e011407a85730aea0f745a084dc9137022c08c81b71c4522262b985750af631f2401c08b00c614cc0dd93951c4d1fde1d884bd091e01144ef821d0eb604f49c4840e86b3042471a41e7a5f2011e00f929e802f18fc70d401180ce005c02381e700220d6421984ab82b6448a1acc06700ca10942138d0d1ee610bc2158f711ed625e446c894683cb057c7ae401780ce019402381e706b2005c7ae842701b613dc21880672241005e008815b06b2011c0f38011084e036c0338065004e005c2558f27033a1fdc27881e51ee20ff4444852503551fde008804700ce01942558f27033a0d6421387d9111238e47b847d98b8606aa255c065008e019c6868359084a22940f384271d2a07947b884ab10061c2c7478f650fee019403380691ec2109c013801707fe18dc7af8235114d136e0ce891a86b3011c0f38011084e0d6426d842d0fb217fc0338065084a1c6c4bc815b22391f660338e7f1b95136e1ac806700ca011c21288a503ce343426d894e8f1b16bc7b744db884e25e426d4359808e) (ReplayFast.packedGroup 6 0x305460f4573990e15cc6534b139626160c2b88b1496272c642bb8b12961f30dc3968729161d30de5a38737162130c60c48c311e8a2812618c8d30b0a15cc342cc330e5230da0c4ca050b7a1c3c0c486e70e361a1450285bd0312328c618858f180a33341c3818707520adc17385e91be930c63878a050b7a1b9c38d86090c06129461885270a0a34726e6c6eb0dde32a24bcc72f12f1328e6518c1e9a3b17a46474ca3940a16f46518189071f34746f6838f198534766888a04998717a43014ca3831228142ce8c1e9923081c1028a52991f16f43014c8b876e10820c4c18918c70bdc6314c7589fa13ec6474c63940a0e1c7738a3298b313ec55c4c5590ce1c120c4cd150311314e399872f161d062617b8188985b16546d84bab826635da5d4c205148524ae5d48baa8c4f04cc31343758e522e12178cc4d0e5a2fda0c4c92b1e5622ac4958f2b0312322c7b383750e52319a0c4c2f112563cac50281890b7a1c3c6428c5318ea11bc62a84cf18b230b41e98d1d092131662ca86851ade3c3c38d4c5598a6321463a846f0b7a375c304859528a235bc1fd8c2d07a6466c8a7814721f525865ae84e092570bc44b088ab183e28145ce892b09ce2c0c27e8ddd16652e4e5a28207175924ae50281890b7a375c304854b28a230141c3892a9667313c3948c4a96073d9c6654ac78b7a18224b0ca050b2e16f438788310c1212a43ec42f192c23cac60f8b0305e2328c6318d01198613ec1ec85cf0a2e203440f8eb30b650bc664582f11f7205cc62a837507b22ccc6488ac71725315662c8c5516e23bcc2e78f4c9917332c1ba8c6a960725847958c1f190a314c7dc817318ea3bcc237926f104a1d84581824d18092b1e27d8207158d25866e689609863061c61849619156307c6458f671de625843948ca692c3173c3948b4505e221541038c05199a0e1c1268173075216cc166896110493d9e3948cc6991728146558c8b199613ec6ee8c4f09ce375c2e282f1199a2ec40b98f4d9ece23426e6cdcd1e993ee65028fb78b7a06927a6cf4d117d3d9e96485b29e9b3d3450288d309fa3d147b38fb70e5a37745fb4fb79bba31327b3c7370e5237745fc4f458b7a3d127a6cdcd1e653d162d08db09e673ccc79dc72d1e6f1cdc6644f3398121ca46034f2b940a16f4387868510613bce27e84ff18e1343e27580ea925b343c18346198c3224b25b0c79f16c12efe2c88bbe92571a6419f42f185e20624495450b8a163252495cc05070e0d4c34c892b0e023bca794cb5d09b925ce4b988c6909f213c33b47a583c60a8c3d24f0582021ac4154930e90a7214c395873519d93bfe6b5851a9d533c143df4ddf840e377a737c59f187936b61ec83d71849343e6cf8d0e958f36b4563492b85ee3aa47374189805e0622058c0b10fb11d6604b8758903724ac77f8cda8a83206c2a04f2382e606923b2c7651085377e6ef8af49e4317242e58c8e8cef183433b4f1d84b60c3a3b9c7c10ee5379e019850e9253146c4b98dda86eb11bc1ec88c71252204c0b987611bce0dd278cc9730c513c5e6598f138e5232c2788c58918593c3628586e09e0b207c2d94f038d320c7c1b743f188de0fc2698c1331a613bfe3448cd29df70f449594d81904620440998d809df307ac76b4ef5803a00cc1fe4c398dca184c61c4ecd8b0216146204c3181c23b322b7c2ff06dd15b62b7856d0b162224638456f9dea30c42b74ef598da31f42bb8c28986315c42c18c308adf31042b78c989de733341c381871ddf051419a4eeb8c221a2433b4ee786de0ea415b932286e70dc41b9809505fd3a56049809506e506260c48e948bdf17bc92985f7233117be2f785ed23293b8e8cb92510be6495217fc2fd05fe00d2770c61703f53b7e94e84b69db712dc08384f69daf0adc1354ed587e63812502c8151daa37345024ed58e521cac3938dcd19b13b4610083069d9b03a40e692c49d971b9433f8df29bdb1bec17b836f06e21a640c381891bd9359660283871ac93ace0b98ccc833f074c0cf4a49840e2922758c6ff0c361b820b8c07502e13aa634c836e9d1f1b6c3688e8e9d2b0dd41b882c104d53a3e117865e9d0f099414e4e858dfa1b826d1cda3061d39fe07e82089cef1b8c38782f70df61b82558c20704022ac26eec3d71bba36b66d688429c9316f40c683749483081c1028a409bf7170c9704df7826614626f9c70f24e937c602b840097b30f645ec4de7849a2c0a6f2c209201d377e1028a549b9b0bdc60283870df60d5c34c83369ae31bec1ab83369acb1a647374d45861e0c341a086bf0d2215ac28c89730c4534c66b888d09a4b1b8c6f04d1d9b9a376a524c2051491125e04f849694471cac5114ccd85ee0e1c1b84c7fa15643040cc90248c1708143054c7b8e1e0bdc64a4c35a4a24934214924897ff1bf432f43f58b7e0fd4296484f909e1e046ed4bb997721cd43978c7c977331ec3988c86973b2e643948727190d2e66644872f191529a65348ac58e521cac63d4a6999121cd463f4995932a2814394872719b128164ca8cdb0e5e33724cac72b0e6a1cc4681498993122e643948b9c93131cac39a8bae930b0adc138498380624a724b3c0e912cd25ee00f821692f31ccc60d49778b7620c242fd2cf10bd25ce3b4884292cf09c4019929c92bf070c08f818c927f219c3e0880f0612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ae2cd8d110b72181448d852106620574078845b124e01042f5839313da02243739279025606bc0ed87850f064d049dd811502fe028c05081ff0432018c3bd81371fba16bc7f042199fee16bc7f841ff88d63fec2648ff0826f09cc1ae87970542094409b8fc90b5e3f1a09bc269064e07e2095c0f108b634447ff833102ba27b402080991466249c04483930b7217ac37385111f163e147c08f87036a018c1da81db0f0e1e143c1876b277634b405082a104e604ac00a813703ba093c0ff83011efe3dec13482190c723782095cfff02560c8466683531f0627041be89d093db056c198482b8aee1bbc1a4870525ba3b42198c6e70b72116c19886090b36167454c433188b6249c04c8a33066220ac2dc89ed0c06166c2ce89f513e527b60a785fd20fe05a4849482ba14234442dc86031eae166c48d89ed1e9e14ec79e8fff1e7e49e484d89ee8663116c04c8a330b721b9c198909d0b3a109c54c43319a22109c48d80f108b602645198927072616e42f586e7066206bc0ed8783105638447a790a90c06441c2ce92792202131450f50a98bfa05a488250a18bfa41fc8544f73a0fe12aa708c45b084e428470885fd215210cc7b950a99eaa429e0a98f3ca143109c83f8e10a13716bc7a8507f9a2216e42fe81cb0a5214240a24e1188b610742dc86e70c06167484d4a99883a426a0f8c1f10189287e2d78a1f0e4e1762198c427123610740788089072617ac79f90a300ba10cc85385fd215206d426481db0f061dec87c83311c224282493d145222e2a642138d1108b644cc0ca8199225206742dc86e7124e0cc40a7907e8663019c0e4814506420cbc1958331071600a400d80311d9a343c31683fe924f06540e28427265e06346f0801b006212944935145a22e2a6422d8195033244a40ce86e71e7e42742ce894f084e233284ec5b90c06033c294509b919a1c6a708c2a705620ab484e909921360434708871aa2671b9c2dc91171532109c22d8195033244a489283a8a253009c1c251258e3612944484c2588aa13ca221c44312352c5e1da84c308212a660ce845b0b721b9c20e871b222e44a454c859b08b634448929133162e12940ce8199032a43e4896818c962f129400d803107fe1a043978c25013e2c5a899c4a5225a051400d8031124d44b606e84f2a253116c0ce8199032a16e42908603019e3cfc0b490a6a24b2ccc88cc59d25ad445e22d85b90c121b9c2cd859d119a067420e871aa183006c86050ff9b763012741c15d1d05421e843903b1e8d43e683f814f1e7d3a0e51e8e8288b716e4028845b021618242cd92f8a0ef13042659076a18300c41ff4ee3828e054480a445b8b72014497a807f08b61822230c10b08c117be2f78ee2a17b037c94a4fff823e3ffa607c3bf031d1f7600680130fb927a685e8c0f03a627a285ec1d903a228aa858c27f1a9218ea439c42f10e542ae25d84de8433015c10c50398dd240e284fc35325b10c5e1a983169a530a9469445d38202174a05bc05d016d225604a8091052e2252713c4c91c4d14de25e85371c4d060626183b5081d045608a81af030114e608f8538a10f056c0a79086a12b053c896508d81f201da496c205125914fe27d853ea10b0bb4360507b8d02056431d46018b76180226dc04109b50b7615482dc87ef1a0c1fb4bbd8cfe2ef2021c0f300853c2622588908fef3c2498c92a700f912ce02f87f685fb0bf41b744b189661c642584d358c7e34d49c38228a0f3013c96a506f85c20b7c07550658d02378282fc12f2805416e2cd86028b6705e42d95059a5be4b0ca01505789fa04c428c92cb25bd414614f829d05be09c2827cc05070e0a141d448fd815223f2823c091012e12da822c1412542159217acd1d05e9242e485834511d140f608180ba81cf038c073503b82b6051c7b2465b8cb61b82786c1cd07213bce28492ea952b0bec9754a318e023c32376ca310dd91e7e54a879f1de540e61778c9484fb094c13e4e7b947a3e4c73d8f48819711cc065839c94b7297452c83d114b540de1f385070a5940b6816827504f6416a816d05104ee46fa4b5c47300fa25ac22b5029856e09b21b0c25306c1400e02892f89fff070c0a24fd7a40a418413d91c481974b94065827708e11ace02286b29f871c9c7e14fd5838a4baa7e2c25311a92bde0178af69f870d2c1a88a6e9f7311fc30a83b90c7512ae25590bd1eaa3dce0a7909289573e742558f729f3b051c0a48f9c9ecf0b04138496b843625aa12ec67104b93d36019802f257e3d1694e807c9e570cec19b81c902893c4606e85e89e1f0b141194ef386960d4452b4b198dfe347437047a396323ea43d191b49dcf08049f44ecd867637b609186e08a1b037c06e839085eb1c0428642f385e60bd401a4d1d85f23472400c0551001351618e86e0986f151c3704b19986e2c6268ec2fb006930a62c3858b18511ade35b851699470bbc18a4c7d9d9a3c4463e4ca198be11bc6594c37848608d47da44a3988a17942f081cb094530c61a28a6e96c304cc85e4b19a3b61e8c7e64a9596c21e7c1a38a94961f1bec5874b158b7a20c2587c2fb066d1bb63768ca0917f1c9c5f8438f8b7a1c6a0c4cc63117e06242b58a050b7a0e3c60f48bf917e2c3c0c48b150c1a2c6438088d3183e224c1038d61108a1ddc0998d44963330c460f4b158ad6) (ReplayFast.packedGroup 6 0x405c81190072012047c29b8f2f28a2408229bc0930d62409450c886883033ec481189fb1a16406408480ff09760d6494a9021003621cc4049389030214dc29890071f8f072c0a24fb193f6342c07f84bb0be613744049389030214cc1ac9020904f12ec1da9389082218f407f8063011e07c44139023036a17cc3bd88050d5e3ec435880df1f831aa48124827a71206042988827036206bc8038fff2011209e0f88063011e12ec07f877b100a4e2441380ff097640844398d0b1bcb117480148278976023c232932d201a307480d8fc10bd63864041901901ba10a44138180983b307431e86551bc93f0625d88051c324064685842909b907c615082a3054a0aa4808900f03e240927bec429203201447be4fb1897a13744fc8d0a9f4b01943da8dbb201e1f7c8084f8b876240627c4c0fb00ed3e1e13a823505b13e0e11a823d201a3c947bfc82f0be2407a417c63f099604043588f7b1e4a4cb4810900b1e5e10bc4049389082210541d783b5105e14cc80e90230a7211fa7bec42725f13dee08082b3047a3dce218845a9edf126480c4f69890e11fa4c3c0010016261a29cc1b1035e401c80487d90a713d968048857835e402a417c00d05521ac408084bd00c620bc24383b5203a0ebc23f47df9c82109c4fd901908a6118c80d90770c7e0ec43ef85688f4f0ad4260929f254214c42ad85510c7a408c810872503821a7c3d3873d10ad3d8e5dd83629ad3192c6b44f5f888e23626d2c0a9035531f663e8fef0862497263ec429085a3ff2614cc7d0b1a30a210cc2191b493d5e0ab816302d2420279fc0dd25293cf668590fc891b3cf4884848d203d3cf62478489203916b638b86e30dce18142d64d379a5e128469b4f318dca1ba40f482169e5f12f42fb842f09c53cb600f92a08943015437286e709413a0e2448e830ce2201e4038e4508ed12861dc84a09d0712248554b5d8dc61ba41ad879f1b29137e5ae84de94071b8c374835b0f3e349a4e4ca030266272273dc133026227425faca5714822a3251eca3d1cf63a0c7a0814b1eb91ce65fa8bf90e72310a5fac72d0e562fd2720c109010538e600e8033080138562828e849c2313f4098851897870fb427048d78b72166c5e1434f86960d3c46b4d8f803200ac10b4d2d8d0649d25cbc091012a2e5c14d4ca39b1e425a63cd03f22c6066c8564b978122006404a802b0d02085c14b427d9dce096e12d827c91170254049888a96e3066c82042519c82094213ccb7104f23cb413a8f3084f309dc13c8fa696f34e2420848998fe20df244ac8b5112a094c44c4b719e5e3e9413d8fc082b316fc1f98159177922de34083f9116d2cd614e80b9820a02e2591c6e520c90db61b686e094871b943748a4295df2bbc5c14b1b8dca1b8c3374aef87b22dc255dc0fb01f23aaa113c1df0472089a558ca63172e080c577485180ae21442004a4994922cd41008acc955f2c8c55d4a438522084a504c6bd060d273e50486e50dce273c5214a098dca1b9c55849cf840a2c6a0b2c56b0e2e1b8c3748165029a057c0b189cf0b0e162c7058db51a260d6c19083a9090a04246fe80831412118c3044a098dca1b9c3748c79155e08145bc49cf82c6057c4e78717194606aa4e7c9cf1411328e20f8d12939f1b8c3748587026604c44e74a9983be29b6152822494a7004c11247e1a6761f82250c4a10805287e2538ae294131b8c37386e9170604bc50449f5941204cc4e749f3826a26924f7c6ff067d0d96176825306c927b620c866e93671b9c4d949c18a921972493c3c5253920fe00e883e911f16fc1f9852685eb0bd401a47fd99460d6a3cbc05d0f2d1fe6388829912d51e5e02f80631ed906de0db81af1eb91e362de818c8f171c6414d4787876611dc70a83de8f07013481e476b9e8a0ee403e449f89fe16c210cc49f0432066c8b3463984f603cc9ed87b70ff114462e0852c89c3141471c449f833a0862235c19d032e40ca22dc4cb0ff90df60d980ff28d90cc6161827084a3094480d424f849e403a134c01f00fd094685c81992145093e84c8199215d08668218197206907fe56b8a6d040e294a0bfc20104062e8209bc13702d2053c89d4137826e3d92095c12b02d2425209bc1531fa504ae7d681531ebd045601683fe81e31c9c3978a3881431154304401188b616e4198815f002218247b9860280230cc40ae80f108b6249c04c8a33008217ac1c9814713da446468880890dce04ac2fe876d00223ffca288ccd005e04dc0d781db0f0a1e2c3c193412776034408a80a30142121c1398e0502fe3f7c2458fdc82ff0224190832503fe3fe47f3846b02fd07fe044848b1fe23f9425e817f8d3a05fc3bd83830e4e223a0bfc2a1056209a47d841379f0a3e047c48063097a0c841928f831efa06cc158930c802305740788099072617ac7b884251eda39ec25e8137036606bc7b48f5b0746024c087903b02fe3dbc245828f0eba1d0426e84e100221ac44348f7682ff127c7024137808203c40ed87852776028c243848b1c0a3dba095c59b06620574078845b124e026451980410bd60e4c0a389ed1a2202242dc86e70c0a246c0958f75084a3db473d81b500c613240ed87850f064d049dd877b014204dc7ad817f1ec607fc7b482a7224a421a0ffc1c506d64cba0bfc2ad04ee3da41d19086826f3dd408a92790f19)) (q (ReplayFast.packedGroup 6 0x4054803854d05fa3ffc807832120120acc80b808b06f91cf680d9019084e133c02382bd1fde119c8058047057a3fbc7928d4d1a961cf40a7900700ce514400d80310246191458c473d807e0ec425e8063109219044169011202e02340d982ad016e50ec0a790070f4e514480781110e891c3642484cf203a123425d84dc8bb318f423287e68a6f0af40754535846a17c480644519092018c4fd900b203206d4214938c84bb0abc12e444980ce42820eac10b0105033680580fd0a6e3074996900c808f03347928047084e1cf2066c04703aa407c386901b086e4064486864d08924092023c1d5203e011c25f90230396401c805903303aa407c02384bb203a12fc811870d203603348108451138103360ea901f008e12fc81181cb0f66401a023c1d5203e2124423900b0bb23c9402390170392401c06681d5203e2124386901b13f2403c0d680dd02a6408422885dd1c8240341049012808f075480f8849108e1764792900b0e1a406c06e8535200e21cc2288551008d21ce0e58873204514d64fc900f03aa407c42482b10e1a406c0078531212a3ff2066c1d5203e2124386901b13f2403c047808b019a407480483bf038607140e39007202e408c00785310a6a4a7c22890208bb3402c2ec808b2012070c84b45d993f2403c2ec870d20361124812864d03aa407c424884713f2403c0d694b7047e4054529844f0fcd212607f900a908f18f4386901b108e3c94229870d20360374134c2692541211e31e870d2036075480f89f9201e01840d68f8b10924a8420283af076e407480c808f1a1600fc5299391016e1f9411f83df202a187c4234f8b93f2403c2ecc2b10bb121264248a529d33243480c48498e1a113c80d470d83aa407c4fc900f00c206b407484bd2126401c0e481c30396405c804902320160ac404580ff27224e247e08f2508621c34424853320423a6481294771f153a667e09098909327e48079093200e072480b82b1035a070c804808b03aa407c80580ff00c23f047928431097a4e449c48e99109218fc83b902490931f5c2088239047e0ec480690151092406283bc0e928ed1c364fc900f2126401c0e49017056206b40e190090116075480f900b01fe01847e08f25086212f49c8938901d21c327e0cfc10e7921c621488709f83075480f84bd2126401c0e19009011606b44fc900f00c2402c07f81c9202e0ac49c893890396408c074842708ca4084299870d882a1c3431e8fc09d33424c80381cb2046072443990168f67054c805438189920e0480d41d583aa3c94231873d81ba020a0eac1d50bb3428c80b4381899a1314812901d077e23620eace99200e402c07b81c32012022c0e5902313f2403c1588061035a03746a68d4b0892294c0b3902508be405427b870b0bd641dc80d84c903aa1dec390944d0e7a1ecc8549013047a1ab41cc81db0e520e040bc85d8a153117c89680dd09ee22bc341894ea1470724850d097201542760fc8270a10303f480549f993f2402c84e8f25064a405406e808302d6420284ec9f92016059c843c325202927e64fc9087200d426e32a823293f327e4812909988923c924fcc9f901ba007494a900b1e4a425e0a79006a12b03742288047808e01fa849d03d210f402c06e815301064206232902093f303a40624873a042402c0a9816b200e405443990212016054c80381c32012037415889f88bb714cc71385db0e7a1fb24fcc1691e4a27e480c808308a6118c80d901f01fe1eba224c44914a740843f9c16920151126805814f02ce401c80a88730892053c8038167202a1c2c83b901b01ee06b402e81c9202e0ad40e190090116075439e939127b64e240e590230e4a1fcc52985312102109c7c5c4591f161042529c70d082e01d45295081a04640240d685ab0b5217ac2ec85af203a4a746b783b90a0e016a83bc44f0aa2111494f85ab0b520f04832c5b90a591fce31e863f0fe6406a224c4cd0892408c0e58d068893132c26684c1098e406c811901f203a11244e05041850a0b9a656d2951e490bf625e82b901f610c417e8cad006e00f401f900d203207a431b83251a7b4b6410b42fd80c61d349ea933b082218f46a88233202200bc19790171e5e06b40dc900905fa4baa656c43101f612f40318f891ffe402404587a70c7a193c208902527120cbc80b82b503724e423d3cd49195a403234dc16b2029106e1d880ff097a018c40487412712104431e8d5120220234157904128d908ae81286b10982040431e82a10a62106420d900700be06f4007900f057e404469e873f0d3619c409fd2a72039003e0de805f00124e449b193db001e08aa004c009001604fa20dc41b0f4d38c604681e3041238c4806823d0bba3c9248ec6b11239410e6838f24a08306c40d99007065e405a6f6c1211bd9230e4618076a07f042481ece991e4940ee0da900aa06b156c8115033829e3c927fec15320413fee229865525413fe600c809701b2407403f8463203e114c0c0901a9fdf019408480ea9fcf0c7c1978fe59dc6401a7e4c4310866407c2fe90209f6306cc153877a9efb40241ae818a9e5f023415693908453230c1144cad848a08e480a8873864a403a413c3bd195906067be81808a6f06b40d881af200e40242a6811f0289060607f80630976023c0328181202607c44138809272206cc0da81b1035e) (q (ReplayFast.packedGroup 6 0x512150c12102160b0213ac12102163c940c2900b13aa27e2090c04704ea0afc80982a5054206148059081002e011c163902108be1c2c27b866d0bfa18f43269023203604840da80d10a6214ec3a242c792ca0b063f98f248543011c1cb900f047a14d47924275872e403a0c2d015030a118c22f8f2502da40820c2c2bf030a042c80a83811e49061680a9013008e0b0481082a1030a03ac04a901104ea4f3c8074275a02a08ec81082a1058e09d41cf900a858f51dc75f427584760a9484082748543420415082c905860b1c80b9011201e0e5411d840d04eb4f6c3db82d704ea40342f8816d1e4914de1db8f5e858313dc80990810bfa408c8058121036a14dc807806104760b0431e86a505920b0c80b90110fd63cba29bc047072f0b1c3278de2858342040238e3102ce404479280950586019407542bf9a9a352c08682bd057e13cc0dc82c08703059c80542c1821a3ada15fc9d704133c9422f8a52837313cc2dd84f6830b0194033904282534bac80441218992406c2258380823b043429b40c58362402a00bc017200e006c0628f252016054c9569020822318fc7c180d195fe1f7420b40c5802e4282039c23d078e00160028222804715246834017818a0444018811f2012022c01187af002e409415e82c905860b1c80990172022403c840835f00c201cc068901b0372408c94e901d030a131499b40d18046005c81282c7201e034416190110036037c15e9013081a08f465640d18046005c81282c7201e018408f9009057a404c84087af0116031401893db2722130c1cb4073802e4094091812116f1005e3d78023023e40240458123024203146a68d4b01a2404c15b82b92022403c08e80170fbe3c9403981ef203501ce807806109961964a1d4017823a1e4401180d120260ae48078061023e402415b901103c61ebc04580c5025250ec104901b002e1f7c0398f248413008c06890130572403c03087af023e402404580c5023a04a4a1d8849203e00c46bf411d823e402401180d120260aec80b82b720220d7c15c900f03c6031401893a70cb5034608f90090046034480782c5202e0afc808835f023a3c94090820906ee0b341929015072a0eac5384209848e421a08ec02301be23b2068c02301be006c068823d1f063c9408e901a81a342043d78023023e4024045803101a2408c26682c11e4a1f2c80d82090c7a114c95042098f96406c84080df04121fd480647cba10218fc1048f7f20190b063d7811f2012022c06288470f5e047c804808b018a048c09080311a9a352c09f84270ca104fea5b80b70c7a00fc74c40d1806204fc26084cb203e034480d413f80c242043d78023023e4024045812302420314018801b0f961eec51f813f202e0b04792900b0d5a1ac442c901e85831ebc08f90090116031401882c1108f406c31f87da8583156c0c7929f0c7a109ca5b413f858240440f18017027e406a3d7c11f1ec904fe6a68d4b0ab607bc0c740d18ab61aba011c02313064072011c14110ae406c3d79025098e04fc0148023008e03ac07680d1201e047c80480c50062063c31e88470bd2408a42bc7af204a0344807863f027e00a4011804701d603b4068900f023e402406284c310ae022c3ed4847811606ec3ed413f824604840188d4d1a9604fc80d86510d3b114c2278a531e4904fe0148047027e405c068900f0f5e40947c190131fde1a723d7c121024635346a58d690d511a76792823f0f5d196607b900a827f04fc09181211a9a352c6b486a9027d06e62ad818e827f008c01480470cb204fa094c121023e133426584c72046406c80e8129181d04fe812811f201206e41bc80d1201e018409080c5006200bc199901103c60d7c09f865b84c219c41cbd29d203904fe04580c5274e50ec26584c7027e406a199c37104e1034608f90090116048c09080c51a9a352c1978325202e40540dc83332036018c4238657204a196c40184cb202221cc3e580d10d3a0e5c8054873804600a4023865981da03aa199c121024635346a583330dc200bc32c8232908f00bc11940c5908e031481282b5202e3f9c805465b85f6047c1978370818b211c150802f0189195e32b865a908f0a84018801b004600a4023900f05660a9481290131fde402c792887305fe1a944238b799a9a352c6b449f982d24082439d00f054a404c023802905420ac480b802301d60aac808802f0d2e0b845d948478246425a403c321202d1f9e0df81c1200e405c3e9c16d0f5f0c8480a47a7808e05122f6c05d0bda12fc424877b100a1f4c386848725511d160a290068e7b1304267901d091a1c3433883b3100d1abe225929e8d270be47478eb08bb7403c3278d508ac3130415a939088a3405c0d9900a8837132c31f8410878f08f4846436b8be606d480d84bd084e0dac31f900f08ca40842ed841b0d1e1aba1b5c5f3036a171480d83b1097a109c42484cf008e10449c488090d5e119481086070a66176c349872508a21ebc80b808d12924024808856106d64c5a17ed01920360ec425e8063012e109c42480470e7a409480582fd00ca04247f787b51b760aec8079011202e18fc0d98b791e5d0bf604b873d204a402c80d9019084e133c0238d4d1a963c9423382fd0c7a18fc8078d4905721ed402c8233005e40fc49383c7200d0bf61d884bd00c610440b3814f0fe2) (ReplayFast.packedGroup 6 0xb6480781e3011a12f40048f2500de0a9411e908100ba291c25e80091e4a10c403782d9201e0a9411e8017008e06f480382230f324d0c3a683c7000e051429889a88413112c80d41b985de0d54189418f80ae18dc425882680df002479283690372407c809806f00d6011c0c784c10976409480e82bd012e03aa0c7c36b05ba4044155808d00123c940dc901f1092404c0c7805d04124e421b5c0091e4a0dac11f90152026223422842dd80123c941b5823905ba40321b5d01300de01ac0238dbb0372407c809806f00d6063c02390111d7e4f6c1bf80eb2022025c458836b20390dfe808808d10920024792805d057a0aec812901708a215821b5c64d204a19c445a42dd86fe404a0dcd013008e01bc16e81b9201d0b7615c86551bc506e6037844b02424094023806b1b7640440dc8f09090e063c16e849b094a407480c84c70ce20ecc23b87fb04134f6c5a0406f831e35346a5901b00de0484812820909e606e417e836b05ce121c26580091e4a0adc80882dd0936129480e90190ce210b423b8e9108210dae1da83b1203a097480c42098012082217ec4f303724a2a12ec455093213ca037d01b031e011c80f836b203a01bc80880951b761ed480782fd00ce401c0048f25018a0084158901707462292037d01b031e0024792901f06d6407498987ef147e01bc5a0900e80df01bc126901b031e0024792901f06d6407498987e91c8a011c1cb87b5180a409404982af0ce21a34804802102f623ea037c36b203a406c80f806f1696403a037c18f00123c9498987e9274e078c155802100de4094228825d05764ffa1b5d01b203e12f40048f251092017402380970f6a403c1b582fd20220ba403782bb204a405c228838086d7011c04b87b5201e406c0048f2506d6409415e844901d50dae25e80091e4a212402e82b306d608e411f900d202a0e8c805901703660dfc80883819e5e4f6c2b4437f856e41021b5c0091e4a21247b943698702403a16ecd4d1a961c6a150c4311f11063e16c900f0c7a063c03790250c7e406c150840505ba407c784927b05ca06e450d42dd831e0b7417ec2b705d10b760c7806f204a0b64807863f203618f41508405203a002479290111d3219c426784c7007e10dc24687870c3e19aa150c42705b2403c0c7806f204a0acc023806b0896113c223901f203236ec1509011204602341bf42a1808e01ac6dd901100123c94810863d05ba0a8460742dda03e1cf42fb900a831f0b64807863d031e22bc1739025056e18fc808901b121a406434e866b254210141d7901d05ba407c78481b90cfe12da16ec4c700123c944248437135e3a0a0c7c2d9201e18f40048f2500ba011c16f82fd203e212416e8369203601ac2239019007e0dac808808d0556078c1bf902301d6024c01680972012063c80e855b09760ecc44d900686ff111c80c844f2042109c0048f250fce17b21b5c06b008e36ea1b4c2d9201e18f41b442dd85b2403c16f863d05ba406c1b4c63f0d42409216ec63d008e01ac16e80ea85fb18f40238121204a18fc80d87a908960b7601692a085b300241c08f24844f089c0f8c03d118506060f98232819b40d4803400980124094066901b08a6236400f92f8819b00248128181202607c4979901f1092402c1b490070362017c25e8153204211947719003265a40648068429019a4e449c485d906290336046889d202208d42ed40098302404c8058369200e00247fe901b25e6407c16e900f1f060b62004c181202607c48058369200e06c422982fd06d6403c066808f203a197420285310c7a0022066c45325e6407c260818120260da4803837f20461ecc066902086ff4bcc80f884909820da4803805f0302404c0f8900b0362114c35885f30e96121c1bf92a920390dfe979901f2006342a1b5c4531a9a352c32a8ffb06360f0c518842285fb402c1b48fe48303402c7fc810905fa40940c0808285fb011c1cf418193f64064979901f2016114c80d836b0302408c17e901c86d30da4979901e86d30e548058017008e35346a5837f036a06cc0d79023202e40242ad855d2036060480e853908fe4bac1b48e0286ff402c023837f202604247fc839f1f4a40921cfc2bd1fdd0e5600b87a686ff35346a5837f20360e5480a900b002e011c0a2855102d640821cac45303ce4be42ac831d003e19421bfc37f1bca40621bfc4bd00c607c48058849002e011c21483b1072a11949969451028a403481185310be6103c1bf9389202a4e44120889c872b0ec4214900b097a07c442490210bee1a6c1bfc0632016005c0238145064214c480b840f07321fb49c48721289a4e440ed837f011606547be4367809e4be218ac4bd0852207216ec4652016060480e84bd06b2386497c840d2026406400f9389085220247b485d285b3406c35882a9201621241ca900f105e18fc8068e1f27b61edc16e82d90d5a3e1c1c9839f04e6405c808821b202a0d9c385831506b50e5623283950f6e4e24206c4bd0106386497c80df2032007421483b1046618f420843958d62402c16e86ad073e405c18f90148703402c163c167202a0c9484b42bf8ad61f4c6834073854a4f549ed80728543156c6834275886610e480d927b203106160a285470aa63512090c12102163c940c2900b002e011c6a68d4b04ea191432582a12042053c803831d186e)))) (q (q (ReplayFast.packedGroup 6 0x39dc4f48def234226c4210413b8dea102c308897112de208c41287890f1e1e4c3b085430cea19ec09d82af15a601d421e843f0c860f341ea84d517990b0e27f849f104620843c7883525b6334c26881d30bf10a8616082750b7e16e421385310ad616ac33082c31942333c1e982c705421242163c60d0ffe1e046e942c389a2074c1618cb90c1a0f4c565807508821d9431042c388de171c4199268858309fc13a85250b7e16e42b58cd718ca3314680859f0b2631242f08ca509a2074c2e384ff0bf220dc3c792db19ea198467483d3233d0afe1028da28543134c66d427f8e0616e44ca42758b7228ac39a8a3884c31ba41798f450dc108961028225061d097612e82611f2208e48be4261848608d47c7425da2f23e3411e917684570f6449642259b3e1892111c2051301082634c89ee831f063c09881331399063e503812f170106160c289fd025e2dda0c2c13102662712094c8890252161c2c58c6c82c328dc0978bac827f017c031908e825322240948c98827b139c9494129911216046384121824242448a181611ee104860908f5302aa43b2090c14b02923f7a06dc5c71951034e6588f211991034617b8a94819b1b9437c40c598fa10dc7fa40b78dc61bec96b8d7106720e9413f8c371ffd01ce08684f680df1414447406b826a395428e40478d0218ea011c1731655005e0e685e680271c3c4d9400f8dba1b3c19b400d820a014c05d92751165002e07f890080130ecc65d40078002001608282871a310006069800501da0024792805d072a14c4003810d203e402c000933b0016059c0b482c7202a408480783210aa2405c80d81b3056210c46ad400b800a001c086901f072a12f425f9035203500060048f2506d220143a6900b00123c940008239047e403480a89f9000a001c805810d203e0e5407680db01b200247928017008e35346a585510a8e154c2a68185203607b48118431097a063c2f984dd2032121c6f7870c80030014003900b021a407c1ca853100123c940b490210aa2153480d9023097a06d400081670562201c80a4007872a001c80d8551204200241604007a0260b6480782a500123c9411e83950a62002c3a6933b2686001c00682dd044a004c209400d872a14c4005874d2676001c80982d9201e0a940048f25047a4d0c80f84bd081e004c111400780161d3480982d9201e0a941ca853100123c942188433203e408416e854d000e408a005c0091e4a404c16c900f072a14c400590230a9a294a005c2a500123c9411e84c92076000600280ed00123c9402e80d105ba407c218883900020a82003c4c92676001407680091e4a017420b800d20761dea002c007000a03148034005872a001c002901b00123c940059007037e008c811400b8016405c002901b00123c942a882bf2041002e0038005203606f40e080cc800f003c80f800700de0b6480782a500123c9411e908100d6406401f8437022202dc3a6800b124101ae0909011012a003c80f8007000a406c035806f05b2403c15280091e4a08f4840805d008e0edc0399391011e407465780eb202e0b0c094863d0456261c213865c82530014486901a80e704848088095001e407c002901b00d601bc0238073254232bc075929f202e0b0c1154121800e01bc16c900f00123c9411e9081118901ce0048f2500de0b64807842700e5044601f84371f11003e0908005203601ac0048f2500de0b64807823d008e04f42288caf2022003c3f587fa801f0444002901b025218f495083af001e4074812804700d604f42288caf202219c4003848308ed04a6007901d204a001480d804700d6044409e8451195e404433882d9201e078c003806f054a0024792823d002e3afc3c893a71c8a09841ae84f3090e11e40bd8128827b003c80e808f027a01bc16c900f054a4204007901d011e00247928007000a406c11e813f022218f4211827520421544850413d800e01bc16c900f054a0024792823d21021f6a088c0050411003e002901b0222001480d863d089604f480b800520361974003806f21020b6480782a50a62003c8038551204215641df8d4d1a9619440048f2502da0c7480a413d800a406c1df800700d60024792806f05b2403c11e9081008e32bc808844b0d5e101431e825d1d7e38c480c9343007e1d341e38439204215444e09007037e408a088c44b0809001e00380d3a00e002481e40678c9a108a003c0052036005c02381450ab6408c25f84cd00ce407a002c017008e00140698006800b0444002901f00123c94037908105b2403c152823d05ba048481287d7085a406409e8d3504ba407209ec017008e14c409e87448223005c0238007800e21bc08842dd8c7e019a088c1110986132480e82dd20450446002901f00de0b6480782a52102044403342dd800a407c0048f2505ba109c2168fc91ede13c216ec005203e01bc16c900f054a0024792823d2102116c0334007800a407c003806782424092003c0091e4a01bc16c900f200e001480f82a5047a420422d84cb0222109c219853b2042408c2fe84f6800b01bc16c900f054a0024792823d2102011c7bd8431097a40943eb863d000e404404a82c301d6019c80382dd10ea01749c880b727b6001216ec1bd05b9001e16c900f00123c94037823d054a12f484084310fae18f47bd9025000e0b764169016800f) (q (ReplayFast.packedGroup 6 0x68240dc10d0f69201e6f6814486270c4c79a43dd87620f72402c245047e46ea3ffc2351a351fee7c98fe10be63f7a3fcc68308fd1fd62d092d68fcf027c141425d914222941ab87e6826f097409b816902a604ac11a8f608fe71a0458a47e78fce1cb43f38737131908ee11d8fa68fdb19bc33586f70d211f9e3f3890e8fd7090c7de47e78e52241a3f1c731187d1f862e0852e8fbb2924558419b8fba328a0ccc7e10336066485d47e18002065c82447df942e283c2e78a2a8fbb31e40ce819720611ec60618f4480cb01941b347258e4e312a34fc429014d1586247804508520ec418a87e107bd0dbe068836f25d5142e2e78a1c8a0f2d1c1678c2086f7130415486b10d3d01960f4804f00ca1f72188c59b0b7214ba0cad26b0a59029e1d8833280cb141c18f863d014e11740278f3103d20194231826908ca194c33286630c92193c1bd821704e60c442429295083e036406e80ed032a1b8493582f50bd2142c3038129221a051c8d542f594620bd2285c5e90c0e04a428585612362051c889456180be130435882a90ac2051c8d2919d0966412a2b0c60721ee44443d889690ac1142e8c4814721c5141e0f4804f0cc6085c17787de89bb33bc3948cea878b1a24572433380c6132c9c5432d8e5e2f3a16cc72704c31cbc63440a7809e4a5406f8d39014e0c9419687e6814f013c94a80df1a7219943f1831b063e013c94a80df1a721bfc08580ed01ba036420f848508ba109c79881e900ca4cb413486630c92193c1bd821704e60d4c05381950dc249ac16c87190c12252c0d185e704c10b66199829a84c304a4891916122be453439289e8832b1c44a1b829a814f1bfc0538031024e0982053c63d006a4bb41d7850b2072141c1e2818d032a28cc16c8129014e40ba16ccdbd05b2137481547e3809e4a5406f8d3903d2198c69e44dd891e4562053c0a70252456c3f1875b0eba4e243a0841109ba45542fb911e8fcf198c3ef47e3897a130425d925e8fbf07a444344e389821ac427147dda17a08ca038c07100f906de0db8f7903623d6a3edc15723611f5e40d8cd484d3114c7fd8655006609a406f82328fa71a3457089de8f9710c469447c98bf229bc101820515e91ece51d8729146d1ebe653872919551e9e260891c8f27450c0a3919089233f540d144838922120a3c4d40704951e1e0e3898325d91dce179865e82e3074c1a381708b131cd437e4171825e500c3b9858902e1045600c8114843b03d410e47819cf6282c0978b848ef74a84749421d891608723b2c50517b51d1679d8c08843b12ec10e47439caa4b3239ec9f5026204bc5c143d58dba0f52390d223240a1ac4913422385da088a38fc31d0ac91c36079821c8d5f1abc5ac834715191bf637e8a93068e2d7a37ec34d068a29aa37ccbd113b604d45a646eda1ca462c0a3913c8abb157460581d1144910363bb840c8dd714746b5840c8da735ac18646af869a0d1453246ad8da61b2c36c86df2139049609281908277170409d469d8dce385234dc70f0ff1174e26085d28313187c0c445398b7214e2346c4bd10e1032e99f80ca8cf7024494245338a66389a32dc5911795176e38185da8cb316ec6fa464b83864c5a012d2ed004e1c4c012809300623d140d582bb298d19160838a1e8c871f24337463980ca41e2259c4290965189617d8ecc8c43130478246118dee23222fcc3011bbd05360a68f9c8bdb1c3c4b5434f869e242a2edc6eb0dd917662dd8c2c8ba30be475845b3876e0f0429645ab8426085c0f5878a801b0a4400645818b761822228c2b308a115a63688d208ac307043928d92818b031463e8433085e10ac7f640c5818a158421c84351fe5158692c843b1fd10316062925a8abf244c91a455d83a607644f24553940a150e3418df289c3170427040a98152043a0fdc22f03f514ee51e8359075914e62ce85288a6b16f438f83a689e3184c5de44d588321bf4282855e896f1a0c6f044b1838a4cba24dc6e717c903160629260893333240bc8a388923124467b869519f91246345868f19e5120e67d8d030d12340223cc2350c7111d637e856488a3132c31f87e2889308041018b9e8883186c138443d8b0e31ca209c08d0e85103e3098e84881b0bb418643d586720cec1628180879b45fc897814f1f690f0e319866a8767173c2d9439f840e20f43e083979412188a1cac54d1ffd0e066d68c2b07a631421bfc72715d10dae39783698e522baa1aec70313290cde097813313c10026263800886273fb42458fea85b336f48a742c7858e0b6455342f393624a7a16ecb6507b22d9a16ccd41058e0f4454f42c793363502160c9c9026204bc5be42a1a53a12c213fc4c508e909d61298eea827716fc13f82c102760a8413a846f1996164c64942758b7e09fc09d82a104ea16e41638cab19ba164462784d11ade33740e98c4f2352250c2308f98858f04ec2dc859319361cd465442a198d6164c62b413b84fe09d42df85b90a62178409d8c5b18d6317c2e38c5f03a606e45b9812f217d04ee2dc85310bc209fc13a813b054226542cf8c430b8e1ce40dc835716d62a8c09788a2854339bc665413b858214c413a851f0b7e16e4389856b0dce109c15085ab02762f9c65942c3868e2e5209dc4270a6211bc27f82c30b8e17442e68cd3081604ec2db817302f22f8c37d82f7199a) (ReplayFast.packedGroup 6 0x2652165cc570d2507de3728c590412086c62b82cb0e2207dc2f687650d271c0c393872f10aa4ba4461837f19522fc4176882a8bdb184c0fd8711132225ba165c5b90c2618ec801826f8dca1c6c7dc85ec8437315c3818fc310ba2e74099893e83f70be40fd41f78dfe086c34c826f0596228c0fb869313de15643b94c6f9f7201f2636c3871ecd31a61c383a8984b1c0c3978855173a063c49f40a188b202823f1c72f0fc52e3e2e0907a95573094563457f8e5e15fa54dcb910e6a2e3a2bbca9b0aee2aaa619c135127f35dc49f87049073042414f47e38b1a1f8a2bdc72f0b1a15ec619422d9aa208b441c4c658e021b842b2832100f92286450837094eb1c9c53a498da0a226341384a758b0e29d2630cc8f08be375a62fd09f183d315e3818c56937b03a44de4c5d8b2a2b1a62dc7270b1a161c6174c598e0619b262bc317183d29d63978c8894e729d45398a79118f160c4634c558e4e2e742c3872f191220dc16c4acd8e562b32598c72f17e121ae2e28b30887b1c9c5ce843d10d531462bd8ca8893f327c65b8ce7093e3182627c3bd05d5191e3238e92989318bc3914875812a024406c80e310e9311e20f84850535272614483a8937b03746c446778cee3582175c1ed137904b684f8d1480a7014c1754015825a00522c5c58b1391310e27e8c5898831cbc5594c3789fa13ec5064c358e5e1cc45f04c2d8e5e2f42613ca370e6a28a260ec73719d927969658dc88ddb398c739457393ca15ca0a5c6ed029605740a8908a829742d40a5911a91cf16744738538981f30d46079247085e4912607c42b086a492a5e9c1a5035602ec06e92ea81a71ca40694b07990a2c1c5e94c0b81be1aa259acb35053126be39489ae89af317426b4be78e6e1cb46264bdba49e47f433892568aff32242bf8cda97b3120c6e849e18d1227825e7c3ad074e0aec173810514652f366d9866c96971c4c388807d0ed62d2a5a1cb43048a08fc8db4bcb927208fc1274b439f5608dc7dd4385835e06c41c28b4308492ece30486070bbe1e320cdc19b12712e0e26484bf1fe512362468f3d21f52de6018840084bb073412e44d79896309c26b8c408337066c11c824e96cf2d9c7da4451a60235241d2416d847e11420aac15523d2055c897415582da055489a4b778e5231ba5b8c37f06d30da45734b67a3c610c48f34b65846e3efa48ec32112391fae3f58e891f5a08f48e147eba3ba1fac8dc4b4b897235ba594d2b116512d1e1428ef8967b091c122823f23650cae1958a3c96671ca439a8c42807300ec01c80009647139423e842909392c7e3948c6a9633327c65b85cf19dd238e6538cc70b9e340a2afc55f11c6399c7ef49b58cfe26d206dc4ef0189034e06d80d2960f094c58f4aff89a2319a069cc9719b6173c06940db9e42036c06948e391c610a47ec4afd89f632a2467c3d71e32233a570c87110ae1c8a558c135061d2a9e35d851a953f0254048829c94e337e44fd829e94cb19fc74643e387c6011a529cbf70e522fe2523c1d113cd29061678b2894630b445834985853a261414f4a2b9bf206aa513c01d25f128965208bf504062bb24f3c9e703b2289a293c3c10a4d287e2e08b228ef7184c3bd44e38202138a507c7130355282e0d78de903622d0c6e1404d8e2601340d54479854a11e205bc357016d0d261a482be8f4f0aa43d344b381ea12ca22dc0fd1f61002e0da800a844f08e411342b38566116a2b7ce950add28269588afc940f216430249ff81561f624fcc56b0c1204a2175c29105d513562c884d493eb32a427f8cc893cb15ec2c38c6e93c31a2c67149d782fa2c5a4eac591178911ae15981e30ce2104a127c24f08d62dc48b245b189fa16c24e4c58713fd271634189b493632b1c4008a32935f1cb460840d181a20cfa4c3cd51130d0ce609183389353014c0d5496f87ce25ba4cdc70317390dfe397837e931b037c571498784660ae414c49718572274a4b7c61307f224824b5c701208925a6380850512591dee30a877a832b38bc0ca49658066007c10a494b803602ea4a1c0dd0bcd082617b8387199a30144af8208925b1b9c37087130a51032e43b80ca92431b9c4238872923b3ffc62349138532229414d443d8af610f2487c4ed0c111d1e3a3940292171cbca1a49079ffe0cfa480c6251e5523ee1c680ea91eb215c37048ed89fa3bfca0148c98b7223223b2c58f0ec923262c78602918b02d42e181a69187308c59945359b3614d464748a580a6085a451c1f904dd22864af833e913726c4328488fa182065241dd40309fe1d1e0bc8ea88cef20ec3a38676911b1c6414f488981be13ca095c12b1d1645ec0ab9114910f0eb447f83a690832104245848920c52106915848f20cd0c4e18988410912123c79c487585d20a5a41cc29911ea0a723b9c6db0dbe1dca12ec1c51072375c2548d5c817b041405e419584ba065217ac25d05e914d612e85348c33097430c411d84ba0472439c25d163121c612e8b3c90df097487f456f84ba15ba434c25d20dd216612e8d0e90af097468e42ff84ba0bfa1b9c25d06e50f8e12e83e2909709746dd484984ba21a2075c25d01d513b612e84ec806b097401a484784ba49aa41cd12d1bad20de5ec8c54906b1a0c41846d389fa04cc3698df690670de41b1482f8d0602d414e4827805e379a40ec179013e))) (q (ReplayFast.packedGroup 6 0x160e1a086fb0d2216742d08db30b062f3c375458386821bec348859d0b4236cc2c186eb8dfa293c394873717f220dc46745838df61a442d0859d0ad636cc49f8583077629ac5598a7f0fc6063c37545838e521f242c14a638e522ada52cca59068e0d345aa4a5995120d145304a4f949e2972528c34125b21f82506ca0d151d293e1a28a84944b0d345a8493f8e1e24fa4e8c34d13a1286650c8a5e943f0d345a94a19868a2a1a507ca0f068e0d345b14a0f98622a5a436ca83068a29623f0c86d04a309443f04a0d868a299a4e8c34716b5233e4678a8693930b541678af0927324ac1028938877727241dd8a509393080c1038a6a93370d341a38aec8b1316244c8c991069a0d1c5ab499194c60d14545498d869a0d1c4e14981868e2d3a4b9c3d7119e18a44b98c92927324ac1038a4e84bf0e9c1c5825f05cd091e86282471e85090612082451e8d1ed64028fae847724e411d43a5874a1ed4490497ba2ee08fc7c649718e3206aa11dcb3d04763e8a49cc241046e09147d9486d868e2622159c54710d9094639a872915a5093e0a28a3c82db084c12788a71e86433486590c321a60ec40b6424f979609441278939056631fa4b5cbf30e522fba4a5c989026629a24a3c807257a051249fc2f7070e02dc6664921961e3bba488c38d074d241e37d86e312031b6c36f890091fb0f5c5b6485b90b60ffc29544d789ae336457f8c4a915f07e459a48a386a2298a2c1caa3156e233c5604305907a203c28b851d0d760c122bbc5770ae2160c54e48378c3e2892415c7810e52063a3f1caa107ae2aca3f0c5df15d11f2e08584b88f073f0c3b3c34125b11ae600c802d0802411a35bc051080109d656f8275150113a62748dfa8d6b113c32f469d8d9a2442349c5f30fb919ee05a8a328c3700cc4bd45f99e460d8a057cfb7015e4baa2f6c4e70b76166c30445df8e562b3a2edc763034115f62e58a0c8af70f5c463453582ca3b7228dc3d90a35148e3818c1f062e3f0c11544f58e4e1cbc62843fd8b72416a1eac23d07a907ee30d81fa818f009c06343d5897a1f2a006ca4300190656296805903290d265198293071d08ae1bf834904560ff4270849707aa1c9c291422b8e4e08ac3978ae884570f54270870305b22e7445584f504550d26270872706920f52291c703040a2cc4176898111550d261bf87030e5e22ac51c860d025e0d22270d09f10b9125e009843d870e272460243fd85b21c0c4ca872707aa10f42fc831707fa125c974839f10ce1cbc27088450eee0c1c35c87050ad626c43f04497862e0f5439383fd0b7210f42fc92e9073e219c39784e1108621143b38777060e1ae4382856b0a5e0f2c51c8cc9092e11bc67f44e18c52188c1e586b50eca3144382443d862e21721fec2d9087a17e438183fd09c221143bb830709eb1ae462a43fd96420f641fe862889c318a427083d9156d13866e383d9133510f65378b8515ea2dcc1ec8dc707fb210c3b4858707b21adc41b43d5810a242a1ddc20515e10dc64e8809f16e50b2e16483a884df1cbc0c7422d85ee241c1b8421b845a261a072c4ff2109034636a863a810b3454042866301ca021406883ed171e021406880e50e06086c1c5838d132a17046cd859b121d086e04280d107521c0c07283ed2932265427085e918c1034607280850e060344137821b0746265434086e50a6a0e3c36a82ca84370394068826f070e1a0447e808504361164555835c84df0394068868106ba1b94637838e81a303940428c5701a20e2c1c683bb1f8609ba1ddc703132a366c2768c5c81a3315c06883a7068209be2ed870304de21540998b9c84df1c0c393843d0e5e2bf45ce40d187520394042835d29321c0462e859512e209bc7db864b01a109d613a8ae484371a0410d829885c31b6c36a83d481cb0d7404288d701c9003e31d8987001d039653a808511ae0392165c459008d09be4458c05199a3b5c15b802f29321e34487421b808e185c7b341b78a0a0f9c4b581f6810b02140db87e283ef0fe41f38ae0836f02140db8d110af506de62d80858e0602144ca40af929628ca042c0af010a06dc2e086e51c8207dc340871b1f72082603e887707460cbc51e41f7810a02bc4488dd7036e1704304858f059633340c385e8836f1c0c04281b70d023a342aa89950d021b942de838f141e383403e92bf034906de3818995015e1c0c042889118b2184c2de86091bae16a42a485df1466041433d88af17fd02160578c590c2606dc170804715c602140728681053a025430980470dfe1b9445b83e7105641444018fb910ee07e4291871a836f1c0c4ca80e518b2184c0578209205207ec62b82091aaa390434987650b1e13d44b740e598ae3f0c61240af8dca316430980e5036e1a0414c829f008e02bc6fc81f7143e200c702821b09de170431e871b08e6115c25a844d08da13940478385097639fa10dc5c117ca0ea47b38f4d034907de37f8ef507fa0eec1db8c7b10060cc432f41b781ca316410d835d0b820eb41d48319070e0e34519878304de1c4461c8ef30349039662c861318ae1b940fb868105320a7c0238b97128e2b8c02a85ed07ce3b5442b882b100615f437f8a190cbe4a7c34e800308e601f40728321036e1cea415c70f04ca24823b9c5b90c0a18242c78f108bdb3bd41fe898d077631ea0fbc70303ee) (q (ReplayFast.packedGroup 6 0x24c66680b9012200ac1a0866725ae36cc123868120a218bc05c86e5001e0d040a882b3074d091e06c84f701c61a940708de3003202540158211048e0b9c45a88b111722304454889f112a1a5426c9202848f0b9c108823a83f7225c1a588bc83370d0400780e101b2038c6f5815181b2006494a8a3c8173003c0a8819b017224120cdc34d115902e684f81510171059e0b382cf25a5059e52582d315a9003e3b3800e818f1b3c170405984ca07ea007c00f00b2054435786670f3d003e00780c70f3e016602c8341049d031e0a8866101730dc4394819a801f1f841a08bcd0cda016433587e106821bec473800f0fe61a8436a86d90172059c05e86fd0276283c205868f0fed02e637286810b7a37841d682df14661d246018291067618ec77a8232801f0c141a087e111ce1bec33580590d021b9449f83a5048e09d41d3838d001e02e43178367018e0c4a05cc2470d0218ec19c83810dba02e400d8f2a801f239c2dd8835001e4be406343a58d020d0447386fb20060e9477a855504ea0e9c285c32b1e550e9647385bb106a031c1d3434986922b9a0f1c1e30556104a1c0c2470d0231b414c437195aa0d1c5cf43458b3e4b5a0ccc19922da06646ab90a486731a044c240b3a1ea43c400087d321e5003e10780b3070e003a161c26f0e79003e1238681001d09d6228898684bf17242be40b38d02007410780b320a1093e1d383ad071a21a2123c6810c2e082c31d42458db622dc423419b95b20d1c5d1416d86721b8202ccfc300b1059e50c8347143d016602c8304817b2744506405980b2097c1b487290691016602c8341179e01643fa816d0cc20d046d9819b048a059c88c8661127e4b5c1a08db30df61b9470d949906b20e9c1c580c704ea031c05e94990dca1c6c2fd932f048e2f2c375824f1056000416187290a162842161c34706e1093e4dc89b70b9e26fa0b3c16715ee0d9c1c6824e848b016488c92d70ad61fd40b68661127e0d046d98e1b2932159c122930484eb18ac1894245884617a413a8a63048a1ca473d4275957e2ba456e8aa11aea24cc564424594c6310c28c88130e521d8413a419b80b205b433083410dca19fc1d685bb22324b5c6d9949906b217a432c8605129e031c1d2416d80b205441a0819b1b6605b20cdc24502a205b41a08059179e05441a092d704260b0c70d83a706b223fc0828a3d068e3ffc197819b138d0c4e4038a3c85872b54150c72915b109160a886ae80df163c0374237963e319a0cac729174501660ca824500b10656398805980b208dc02c8735032a2b9a12fcaeb068e2ec20b6c16d15ad09161a588a2846f0d14568419580b20d220b6c3471741016602c858882770b0c436405980b219841c0405980b24b5c3718341265a084c97b862f0c6a18dc33383ad074e1144a4c807307164a840758105054211fc43b813b02da169209dc83106820eb4a4c85930276179c348416d856628f20b3c3ab2932352449040598682016448892d7127e05b41c08667074e0eb41c582e7020a1f6411b838b05ce04141ac85e51ade09440398245032a2d0c37585f3068e059c1898b6e848b3c3c858801d005e1c645e942378aaa12420cac97b046e09147c7416d868201642e0825f1c3501660b6866706824b5c37183a707160e340758e1b06b204140ca85a5018e016451e40c7883a37443c0818f0d16031a0cac34125ae386c1ac8a3d06820e9c1c6893f25ae164c00b816d0cce108c1c580eb1c3604141ac832f028a00bc01881590d2e11fc43b8623032a1a4409d405982820acc316805910e105b61a092d702a219ac213859f08b21194227893f14020e9c1c5838d105a1b4c075824101da041451e832f145e05b23a4c64b03491bae3da880516c9091e12382328a8328b42a08ba2848f209c0c042418482091a369cacd15b11a46350872b0e5230fc78b8cd10fae24cc64b4623a5ae18b437d86e307f214841f388f48b071a3c6744541826a320a1c0c85302a3054462f8380881b187c33443b3868e23a21c0c15110aa0d1c0a8878306d10d261a38bac868b0d1c5cd434395d21cb454942c3869a26020a8c34125b229440a882c306821bec348859d0b4215ac6d986e30c3e0d0c1a286fd127e0ecc1d68a3306920d6405a83fb070211f21d9c40d031e1464406881f068e2e445c48baf169a0ecc4e6434594a20d046d9815106860d14206c4fd09f60d1c5c3434586821bec34885a10ad61ca41a2834716d50d1639483411b6625cc6ee820512550d0e52883410df61a442ce834508190b0e1a092d906820b0c5e783048587187c10983410df61a442ce82c313361bf4172898d04060b448628343026228921a1c343066d0b0e1a086fb0d2216842ce856b1b6624fc16183bb031e103463a851910261d24314862307ae1af461d86d316d110361a38b8085870d1439482c31cf61f249668973102e2f242068b6a868b1ca41a38b8482a30d0496c8a5106821bec348859d0b4215ac30f858302a2150452c8a4f10da13f46ee892b068a2a422a0c6fb0d2216742d086e3075a28cc1a48359016a0b1c1fd847c82a30544182c6fd0e52283a0a8ca5106821bec348859d0b4215ac6d9893f0dd629ac5598ac9135629fc3f18abf15d231d482b83050de6173c0a885408dd7298c3948acb135a29bc5408e1102f220349e38833074d) (ReplayFast.packedGroup 6 0x2da46158e590d0905ae1068c5682cf1bfc372870f12de0bdc4bf415d840209f20a5c16718222a341688b0a81af083c105803480f30bfc1bb4049811a0abc0534015883e052c0ae80fd1bca4bcc00a804908ca38d497c80dd0036035c0a38079209a41c48359027064a5144715905520ea41b403082a5046a080c0da84c908522274990407981ae107c0a5815d002a012423292f9006e007c00d8e3501ba4bcc6f28079033a05ac0ec8325028a14c410a91cf2396473424780b30d65085613d84db0eb64f6c10191f323e21f4c8f74203854a08d449d41d98296057400a841f009238d406e846525f2006c00f80d7028e05ac01b92f31bca01e418983392292452c26d81d1891e02ca0b5c46504d238ac95081d9067218f411040d7883e052c0ae80150092119497c8037003e006c71a80dd25e6379416680790002432487890f504f6123c4ef80b321e609a4950863d056e38ac0ec40b3885205aa024c30504060c9411f82a5046a24ec3c893db27761edc06b907302be000200ad2f31bca052c03c841f009e01941b3932d252a114c18282df069a08fc06c80dd063a0c9c0308b4b01661b2436d8123100e2f142ab82f50bde181c0ee81eb06de068c6a98a290b1643dc02480148167107c979804f252a2d2c0a5932d060a0c9c18e80d9069a379416f836708a607442988141042a1b8431c862f12ca09cc059815f069641ca10ac5351b3107469968de50a56107c979804f252a2d2c0a58305064e0c7406e80df01b20d9c0ae82cd00f205147ff802f0062068c55e86e10c5e37fc10a8353123a07442208d6905361e2c341890f13f211fc5ed855c83a3052c027929501ba4cb41828145064e0c7420f92f3169600bc55e86e10c5e01e433440d781fa09ec06b81d105ad05ae3ad87e527120ec418a83df0c7a10320aecde502ba05ac084848501064a541748463069b49440af90f485d30b7c0a58305064a08fc10181df00c200dc20f8453002a0004879857521ed0056267815f20e6022424780150eb60a3a16fd24902be43c20b5c15d2426057c86f415d88ca3864230841f1c82020c97c921120ba483486f80dd0036123c0a3828f22721d6c0a28e2b271214c4346920e8297003c20f906102d6118470c9223243e052c232808325f20d9c06e810900363f5c16f407980f2003c0ae816ba44a057c872415d801e01e470c921f02d6042c911841f02ba04247eb83ab01ba037c8308eb90dc6052c16f802f00360bec5878123023e4be411986570346168439082e885bf051471585310fa648820b5c079001e43940af8e3524490576027929502160d9c03c841f265a114c0ae8de505bd05760b5815d21ed0b7e91290612446487c2ba922080f301e416f866506cd0c4e8a3814721e10b7e03c863d083e19943858083060a0424192823f056e057c16f90730442474215bc00121be0884864423fa3ea057c86b422183be11e411a8a6c80f31c2c03c41d9a1ae051c89840798442107c1aa92d700f2020c94a801b00a2013c18281a30cce3ffc979845317660d3c0ec82b7035501e6110841f021608fc08492d71bca0d3403c866703564b5c1aa841f06260adc2de837083b30e040ec87dc8703084c1a8834e86e30d3c3ee81d906a320dc5fa8b5904022c2a1a7d1cf239a41348e5857523a10d360858de5181e107c97c83050346006c7ff8bb30e7108fe2298f2d25f1088620f823f044212140278367252a168406c80df01ba0c4c487434b8fa64932189cc150cce16aa110c70b047e107c9798de50c0e160418992f9060a007c4af8863064a11fc6a98c0f133a27c44f5822109190c4e182866725e6182420f895f1aa630543fa8313056f1c6414e829f056e269a11fc357047d0ce6864814722550c4e453820384064742110c15f20e647d40308221043e01040ce808902be4944924848f0d661d6c3ab800b24aa00542ad8453084500563f29249181e49341ee83b1002908fe11f82e8860b0c140a3815321ed0c16845815f22990ba64f381d3148e303216fc70b2426057c8c3423b84761e8a160c05700aa2612155cfdd1fc216bc7c040f18dca03c213bc48f25060c52101c15f2191079618a87e92776277c1018560829b12ac7ab8277029a079213bcf57214e3d0213ac27505aa0b445824275963a0b3c5fe424f8e522b0209bc1370fd5091e25681aa847f1ca44f440e181c2291454382d3157d03860708a31180107ee54b873715d1078e84f819b97ce294a0a8c01b16f104ee20f8839010503c633f927081c7107c0d540e185aa2902065d0bb1f36052489040c78da2240205ec7a90cbd02e607887b2812743b4873842921d1021e0c787810d1e0b02016c06103c5003e00780e101c600b4387809700fa0e4484f800f0172066c007802d012e01f406c80910032199c043807f0195021e00780e300561984119402d8ece054400780b9069e19840a8800f069e02e407180e101b20244043802d0032025404983410d4a378c94a80bd05d21bf40638db30cce264427b813b254213640fd868912560d1c45a41fba4c647dc901900122ea486c83e91ad00c61024155823f035e09dc9b340c782a2003c1a780d901c2038c6f180b90dca0d046f58921120e031c73b839082a3003c05c81510cc2427c0cd4151a13e003c0a8819b83f60d441d941518336003c06c8019252a))))) (q (q (q (ReplayFast.packedGroup 6 0x6be5de8084835316ec25b419d9af60fa41e8868483270bdc450417b800603320bbc47f24f2185431d415587120ea209dc6e5081d046e3e48ad9167608045d1410b9a12059469f40b58e522e22011c5c3016a008c417405f80be35d207ac367027503b625e827681d7111c64540bf85a60b4452b40ad8482431c86e82431e91017e347868b15b501461038ba8808312f424784290081002e005917e808303d426f80a2801702b47da90d502be47a4232808300be435408591e700a247ac8bf85f3097e002c0768041033a02fc8f080eb1e52028a075c10b0236479a061d42f13bd017e02f9052817f123c79486b280a33c44075917f00a2478c2a4855b018647a2028c05123c2040c829810b23ce123c298868d0fd24eec05f40eb80a2478408591e71f6a05548f183cd0a9a47a42ba80eb20a505562a4855b02a901468bf80511f6a05dc70c91e882ef057c86a40eb82063ed48bf805180a203aa08dc487091638148f240bf8206414c08d917e80bf040c05f40518a9a053c8974043889e153c2a2889a8017042c8f38e5f1cc2109c00591e9087610d42178fb523c2478c0848103076e14dc8ed905322fe4a7c8f686b10bee0aa40bb91eb00a206d432880430ab2017c89741778216479c00591e9085e478c21a91e1084e45fc4f180c382a644ba028c10b23ce002c8f4843523c210ec7da8051085e478c1db80d910ad010e08591e7097e0224076874b090e122c95491e4801705ec213810b23ce05dc29b80670c9a15442a480c3080a44bc8f58109020621044a6805f23b6414c8bf80430eae002c151864123b105de0bd842723da064c8f581a923c211142a8912f00be06fc1e6810b23ce130407681090206476c829917f055202249d081768353064c8f5810b23ce130407684371f6a042408191db20a645fc358848f008617cc4b041938216479c260817b084e03b406e876d138215248f091e5253e10dc047848900623ed408481031c5645fc8ed9053225e010c154805f03624e820bdc4270216479c5b391e30852400c8f0417780a2010c24591e5077205dc86a404380864cb48da417782ee136c31b91b48217042c05f417787fe121c08dc28f21a903ae0b491e881873ed48f38b67086e24348f040bfa2fe3ed4056c15b21a9020612d93e8804706a4126802280931c2c90c402d90ae0cf2004c00f08f5000e389870f1806121c34082730006200c004820b050a18dc1458f670662286c25c879508d24a9c2f88673270a11f48948473073a175c265804502361c32004c70f0006200c601802700d21b6436a86cd0dae1a0417483eb07ca29c48948457001222ec14f40098e1e200c2368061012a121c1398e0d015a129c143807d096a139423984bb020208d415280090bae2364424849d0baa0ed413f81bb191900263588621159205ec53f40038daa0fdc601868104e6000c14e80bf03ae383425389fb00fa21dc23884b508ae064c06b8379065e52fc0f081cf0736109433882af00be104a001c7130daa1b3460186810c6e411c00180090536286c25c93fd254e04342f885d7093a03ac40d912908e20aec236865f05c618fc1af8af8801302b436a83f7035e300c45986810daa0fdc00180ad04e6002404087130c6e12bc9538469005a01249c2929508e644a423882e309ca064c339846d06be12f43d240498d4601942eb402d916612043898637095e4a9c234802700d2030c016806508fa44a423882e3164613940c9867306be2fac02440c38d0e11cc7528ead1c123a840bb8e9d00ca018c1d8842906fa39743f8841a81031c4c31b84af254e22cc013806901024c640618959062e3a947568e0914163a8472e863f01fe1a7a18bd319005a06be94a80d7870a1132040c2c90eb100b63898637095e4a9c9c2802700d2121c94a8b230f4e1392004c8b3164a17c403e912908e211cc22684b5165e06bc07e85d7018619c4263802d08d9000e34087130c6e411c601802700d2121c07480dd035a000c0188edf1e8a4a7445981cd11f212bc2f88b2f08fa11c4239844d084a175425a85d70f62256400480fd00be515c64640038d021c4c31b904704161b541fb8c0304e6035c18b88b30102000c0bac38d075102060d680dd01d21b5436b8b250be20f2403e84b508e211cc22684072136073447c8b2f02ea03f43fb808108d611b2001c637116603740748713208e009c034870f095e11a41df83390696000c47c8f3f225211c423982e30baa1394226839928c5000e01380690c6e22cc1a581ad01ba4a540138069000619cc894847108e617542128b8303260a8c9e4434b81ba1b3436b85e1188a072c298856509022764339847d05c61e5c272844d097a2264346433981ba03a4389870f090e17ac2c0860513b2072c786867308e60b8c3cb8b2309ca11340c984bd08b6202a18bc6370e26300c24386810536286c25c93fd08d217c42eb839d0ce611f4894847100c6132c02282af1ca21132189c70f12ce4bb2182c769154d0bd61a98317168e0eaa178ccf70e5233ea174c6e50c761c4437042df9816020a15bc63707f509f62bc92da83ff1b94334417f82fe07fa10ac9a9042105fe10a817f19222bca11fc93f1329085656b817f1671076662681d90e49083642f940283b307645e3893f05e10766626800f11862f9c3958bf7187e427c1ab91191b66) (ReplayFast.packedGroup 6 0x22e6d58d0902ae35f2044c33902a605a47bb40698c96200c13886ad005e3f5419f401380261c9c397898e804f08041454013804e004c33c898e804f1cb400989090cf2004e009815925ae168484f80270b7a28ac047808d018201a423884b513060c4a013c01302b2427c0cf879b004e04c496b85a10b2e15ac04482f5033a09f2044c08b011221e40d088ca804f009c034419d811602240998bb5033a221440b877116590bd62dd883484fb022c044887f124606864f28b2c833f004c0ac92d70b3a427c46d8881001e0682098d2d7213e167409888db001e067c44081a1825e0d0c1de419fa5ae168484f8273033d04c684f879b25ae15ac2cb85a1213e04c4139800f02660d0c0d0819f8b7a28ac0cf80c181822c520d0c93f10f5067e046806927b211c2098c1310efa1f0c408819f026a146435f800f0611067e6e488de8263022c044813082b3265c394898a80270bd40d081b902b20be471e80c1011e022c0099269176e254496b85931281004e96b86e30116023c0448823104a20a43c7875f0ee21de40cf87ab06e225f41e4827d0026164c44088f1122a154c48f84d1092909f627f85c704fa24fc47743c9a5ae167c1dec93f11e10dc61de866525ae24541b885930d090ef696b86e3011e022421383710026164c44088f10aa6247c268849307a6198449e4013926a23cc009888286e34b5c29885a5127e21ec2e089b314560c1217cc08b011e023458088250ec20be44958b0911d6239433e877485f3023c0458d811601056696b88e1001e05644a28593126e04cc17c834397761eaa0acc00f11c24b5c045808d068624dc2cf8919127e23dc3d588d50f9e1f440fe875f0ec21d8c0cf888506e205644ad8b0912a90dc62e0808f01122494268849301820f2c4d986d70a590d0e72c82f9927e23da17ac96d12a60bd44a484ff0116023c0dc85b7131220a43bc87ab127e06fa17ad2d70ad6427c2c9898914d204cc5da41a18e56265a098c13103410bbe3948c1685d730141c382f48583369c6c886b11b5d07de1c588fa83eb165c4c441b78b4226220ccc3431311032e37680ca83274b4409dcd1113290456a25829e822714143808115022616440cc813b0dce045403d811313aa1c042828591189e0e8426a81431a22179209dc19300f604ec33441938226164408a87010a0a064c0ccc6d51259064e08985910a0a0e840a081150dce32542e88bbf13aa1c641f78a9f0069044e03d813b0cdd01ee03d865b02261a0454f8199028207dc0c94199822a01ec391865b0ef6066429280cc8333196c0898681032704ec7464113822a312403dc1930b1e1c4c5e186d5116e000c08a853125f201ec81b847e80f7003c23d807d063e11b425a807b08e60a941908425011e107408980d727864d8c26284a30ba9064e36a811512d104ee08a85050dce164c0cc819307e60f9c1f6813b0daa07d43308e052542319209dc1930d0206642c981150a0a1c8c09d8631153e06da0c9d2d10332164c08a87010a0a1b9c38c87130b7e17040fa8723077a0bac2e8866503260b0442d42eb8c3a0bac00e88ae83271c0432486470642064a08ac115033204543b289948333164c5e2411585f60be436c83dd022a024401a81f707c2066404e866e83330f7417c82fb022a024401a83b70792307a08acd110e02066428283dd05f20bec08a8035076e159418e83e106e207d4337411586e20bbc17c819911ba0f7408a83cd177d0dc617c82f70d0218dc4c241998dce1b6429283dd0b22164c0d582f905f60bdc0c881990e360be41778d848333261434183710a4606621eec2fb05f20bdc68883df00ae0fbc02a82c107ba1c642c983710356148c0c8819989ae066461343df8a0a0fd21eec5050a521c641608bc4879b1c6410b8a9e87931c0428285930e3e07d21e2c3bb166d0d561aa8c5e877f502c1d643b99b2a365c38d41d183a2277a0f4c1e911490ed622981e6867b14c43ef85cb06790ece3ee81d3114d0eae2dd86670cfe09da1d2c5bd01c50e7613b841c8737432c2ba90cc871b0c841d4436da15a43440a9908282ab52640aa424186da1afc120434b840a0d2a1c4c32102990e0614e8a6e86ef08144228777068e0c3a1b8c4a509dd0dbe16887e686db0f6478c851a86bf2e9c3948ba486a72ddc63940b5816a2e321a7c5b3253d0d363459230869708045934343a80606fa19ec5c714410ce67d087db224d0cde88e8f95029242da198cd6112550c5e1498886842300ac00c8210860b003c1ab847a844b08141878225060a1f1a185c00313690b8e50083d307ae27dc0978b6c85c31b5c29c42af8b7a033214ec72905172ba414585de808b1b3c02241b787da06da147c45d14e1011636382e080830114020428b85160d0a133c387180a125c1d48ed704ce274c3b982e685170a2c12b419f825e067a145c00f22320d5c49f909f156636cc53f8a6b1cb22afa12cd2f30299095e1bf8ae6813b0d5c0fa409b88de05e482c8f63280606cc3e287bf0f8e1d8440f93c70ec649bc2da8b2b03421aec280850304ae096404e809b0cea13347114287819e0db2142c50715d109fe16882d3152d017e6ba805f078909de6fc808320061f2a12dc2d104021e247684241840a18a46cf830a83c343b4385910c83af39041d641cf8e163f320dfcbe30e522f820ddc3371385)) (q (ReplayFast.packedGroup 6 0x6c55e87fd01da0af46f58869020a04f4115873d055d03b637286c70d861b8c3de40c98e2e1b9436386c30dc6117c301814d03960474321408d9c161c5c38a8d2702b60ee2030cdfd02b6361a006c00f03fe18f429886e50dc603fc197800d00c203242a8854d0cde109c22c845f028603dc046822701d9050e02e8e011c2e383c7128e1d1c260ac40e084c901f6240c3f8827c811b0324372834301fe003437181ff065e1544337845f08b2109c2a6806100ba050c31e8531050a0232076c15b1b1502367168e4f1c8638ec71f8e4b09920ac40468902819301841a180ff001a0cbc0a181ff0c7a14c437286e301da19bc2138285066603240b48dfc819303240b48e008193077c11c8227019203dc4308e168667388473a8edd1c9a03dc1588332850b1b943748d8f10d2084a076c1ff0dca1b8c4f64061865e07fc38b86e30dce018407684190ab639043018c291a7d03b603080ff065e050c0ff86c717fe0af40858109252a00647f7406181fe003419781ff0c7a14c437286e30aa215341ac8d431a36344c6998d2b09920184158866f084e117c20a8d3b011b1fc4142400d86860e8c0068d2706b20232006c3430746003405ece0b02d23b1a006c34307160cbc0a180ff03fe153400680bd0b5900361a183a3065e153476485511d7a382c07b80ff001607fc31e86c50e2a109c22c845f044e3aec7618e370be600340768d62865f03fc1a181ff0d861b2c19d83a313dd03fe1a181ff0c7a1b243278655065e11d41ac833d074603fc1aa8e171c5236d470782b5037a2c6c213845908be384c70e80fb014d03fe0ff86c908ea0d6431e86e50dc634346898d471a6634ac0d882b50cde109c22c845f1a5e34ec07f80a686ab056c0a78d7c867b0cf46e2432f865e4eac1a1c6e3183d02f638b86e50dce1c5408680bd0d7213ca05ec6c70d86047405e41ff8dc607fa19ecd27029e382a199c1df047225744e5432d8dc61ba43dc820505150b2e16586950d1233b2183ccdf13c23382165c58319c90abe0bf8d8684f70e8c19f41e3864a36d20ecc5bd1a49066e0ec8b331186066c96b81e303b21ca400785970b3a1a1449f8bc916d63964617425f81b619b2122c17b055e0ea4029800281e703cc13d82d6845b0af416542158a7a3fda0d7c33d0fbe097c50a411b8e4e046a06dc1af0dfe036c139820f1a29036e0d7870f0dca184c37f82f70dc2036c10a888b00b2091206dc0db042b1bfc0d78c53041f08b46b240db835e1c3c06d80f106b90166105805881b7198c61186ff0c26083c0d786e505ee0214387866312fe1a0437087031a2a33342d48367024e0bcc06280db225a1e346f040db8b46036a0d7c4f5065a19fc3098313001e0be443387c1060e4fa40fe863b0796085460181af101e0ccc3978b2916390cce38182010e5e095a183c215065a300c33f81af0c260be4433880f060e07f431d83cb0666282457d4333865a19fc309830703fa18ec1e58663062606bc17c8867101e08045394307835e30b417c88670f82003c189880f0cc608541968c03060e1afc33f86e50e06145c1e58a65186a170c180809a865b0c4c17c88670f82003c199808503fa4fa419643338626003c17c88670f8202140fe93e9035e198c407872f17a22f5477d81d8842b06bc189830105f2219c3e0800f066602140fe8214866706bc33183130e060ccc1a1856d0aee08040bd8b1286870c4c0d7833306860d543978ab304022c740bdc5bb02f50d563818343035e2ee21a1c67f0c260ccc0fe863b07960c4c17c8867101e003c6198c370a2d0cce0d783130602003c17c88670f8208569f4830f0e5e1be20d7c3130c2606bc00782f910ce1f040fe93e9042908b617b838704590c4e0e7885c845b3c0c116420f841e0fdc04242f99a2a1c0c4ca872f001e0ccc393872f0626003c393872f0e0a427c42e8bab05f10cce6e684f50e090c4e2c382f99a22322210ac72f117d026e1c781a51e9a0852009c0130135029e00980a685eb004c19942dd80261e9a142c01306f909fe00986aa84fb004ca364271802650ea046c08d1d8d0906142827f16220b5452a40e781ce08ca021c043253d073e1aa92d883734bfc5a541b787b208140078240834308047e240038d02000c637419f85ba0f4c47e419d84020dba0c3c72b0181057639480c082b31c2c2af41578e164b5a098c1b725ad03060988b950ac6332c0608c3d001e3cdc60492d7127e0d142cc8bdf18ee396464941318ac606e466540c18182158c66540c182ae19843a28cb919922b2c060909f25ae2e5400782050c4e04c463b4157884e1d1496b870b03ae1d1496b870b1596003c03a8cc9197e1a8466286891fc5054e0e78fd28263167439a8cb2818315ac2c68ccb25ae1d12046c1651b2901fe03f808d011d01fe6eb8a33020e0ff4647858f1bae01fc27940b1991e31842d4407f991e375c2de865909ce16a4058807f035612a44d988e30ba9023664381330119023e84f87b8811b023c84f87b9011a0e1c5f7408f9bae0ea4086808f17de333460281871095023e84f87b9011b323c2b5800f011a23246438743198d023600794030f8e1da43df93c7011a03040478256818316f41bc85f8811f0ea416680c1011e33f4595815d02e623145a240c19bae0ea41fe8890811f33f41298c03168902366538d7b190d) (q (ReplayFast.packedGroup 6 0x1ba401f943d03d62af402b80370dca084c13981ff0dc634ec6828d2f13be123c3ae80b30cde1d0469984270ba619346a3405d8dd200fca1e801703d62af402b80370dca084c13981ff00421b8c12b805d011634ec6828d2f0d62277c2478d4701661934699408b8e2a1c5c25c863d0dca1b9c0458e711dda0b1c2138094811718f4358808b1cca3bdc1ea864d1dc9022e31e81110e9a1d3c99d93bb062a277c6bc864d1ad901760068eab1a46357c74f80c3022100fe006803d1c66008472d8d23002e2aec37181ff0c7a1b943378427044d00f637180210082095c0ff863d002e0034372871500ba00f469d8d1b0d622a646a387990cde00fc32687f1084e0a7c030cd33162e0c5469b403d83fe1b8c010804104ae017431e8017001a1b9438a8abb007a39c43588e7d0cde00fc3268427053e39a44e5874d26764c4c18a8e6d0942399201ec1ff0dc60084020825700ba00f431e8a9926861d3402583c680bb18f401080171a2e38b472583d50d62390c3268e528083010402e8d17047a38b202ec2430ffd01060068d231c6608e472d403f83fe18f437286e30cde109c01f8021001a1ba412b80411c661cbc0bf40418c7a1ac40208d171c5a394c1ea864d1c85010637286e30dd2006201fc021002e003469d8e711d56392c55d823d03e22a62010c6e50dc619a404580170dca1b8c37486550042084c01f8d3b1a2e193c6a386b10f720a2c1dd8201166d00fe32a804b0042022c00b8041007d012e37286e319e10106327819b0dc61b943748c1f0726084c31e84590082012c3588e531e3e090c01e817f00ba3c1c2b880a480bb1b9c37489cf14b9012e36186c90516003c1218e371c9a012c192856480971b8c373857280833c6c77e8e4b0552090c01e81090e9a1d4c99d87bb162e03cc78584a11ae500fe37186e50dd219540108213011618f400b864f0cde00fc21380bd1df900fe025863d0dca1b8c3378427007e3c1c77b8e53062a05f4084403f8d620a2c1218e431c7e0c543f793890e7e20241bd872b09c50086139808b0c7a005c37286e30d92008469d864f0cde351c358800f1a4e00fc03084591a2e34fc1968ceb064a0e8427a403f9a761ac41548d33020234bc18a87ef0f761cfc16d872d06f5008604580170dca1b8c374805d00423bf4327866f1e0e109c358828b001e090c75e8e4300c207a418f83251dca35b47698dcf091e06f416e40218c9e09cc045863d002e1b9437186e90cde109c04b80bd00423bdc01f83150fd21fc49dd875513be04246bc81e91ca5008600680171576022c31e87170dca1b8c38a86e90d621ee4145800f0486008471b8ebb03d2358c02083b8804309cc35886e50dd20c7c19280211b72372c0f48d4f1afa0106097804080430aa437286e9004238ec76781e90966359a010c2a900ba06f416e82f5014e008424383af08fe3ba205ec00d15763c6c77682a9014e003c761831f064a3b640de8dd4812f003438a8061053e128404b8e4b1e1600f44eb8108812f025c7298f15007a04240be9312812f003c15486b10516090c7238e3700420c7c1928e3b037a36e2045c63d002e00347558d230caa193c07d8ea31d6a10c404b8d5f001e3a5c18f83251d36370415a81bd014e00840458e9e814303247574097801a3aac04b8e330dca1b8c38a86e901320a7c00c4097801a1b9437186e900c23cc40f482131d3e00dc6af827303a1022e2508ea680c3015c79840179636117c58d808b0dca1b8c00b8e4d089602f4334401782162c6c06a808b01f2018422a804b023a109c08d874d26764d0c07f8427001a005c7518e5b1d3e0ec411c80a0802f109c1218a9901da39941d88b17120614cc2088e6d0a6239e42658097002e39f208ec0d502160c7c0b4800f1c15046e00681691c0e37f4084c243211903fe2138e431c7e0ec458b89030a66104472385311c9e132c04b80171ca503e631e81fe81db00347518a991cd1035600686e30752307a064c00d02d2381a05ec4270c7a003469f8eaf1e02115401e824301f23bc403b83b10e9a4cec9a1841109963c7c3278e750143077c06a40618dca1b8c225866e80970184697804b1a2d022e05e808a802f1c5c16481cd121e005a045c0c91636117c05081390292022a050c6e30dca0284334863d1636109c0768d9d1afa00fc0068d91064a02546c540ed8dc602843748b1b08be00341ad838d02c63762064cb1b08be042a05ec057001a1b9437387150dd2084c30d8abd0806129c08a40a18dca1b8c0078d270cde117c05e4095847a0a9411483c6811b2ad41ec8aa8801b003458d4061807e00f471f4019823605fa006c00d0032025401580910f5a3552006c7170142038c05080c9001a018468b400d81421b8c37486e5011a05fc60186e90dc6003407688550dc608145b840ed8dca1b8c37386e9193e32045d088d1101a207c58c849e811b032437186e9011a0d6c00786e50456300c08d408d801e0232064c717148606aa050c0a10dce1ba437182c3001a1c5c37186e71a12042471a92f313f236aa050c0a1001e1c5c38a80c91b060ee40a783251af90326007814902b6078c70540a180da1b9c00686e3019202842d381291c42056c6d540c98d861b2c37186e9147a09ec1ad40a18e2e1b9c37480c90c12113c30280a1001e003437286e30e2a072c7e3808d005e) (ReplayFast.packedGroup 6 0xc0417c88670f82219407186ef0d820c0c398811d0331057617c8867107a35843938bec82af0f2c6ed8a7c826f0be4433880f007a066c00b857b18590326071811d06b900f6071803d06260be443387cd0f82008c3938733019202f40348bc0807b0c4c17c88670f82038c1ae813728061cbc393803d17e104de0308313060209ba072cd8f10e9038e07192e8818f1b5c06340e39a2a003c17c8867073e138206bc6ef01c9019e1cb833080434b5c0cd87190e22366c01083a7075a0974515806705762162066c521018102a61e8819a813b051c212406980d21c4c0714069801201a403e8d6f0e262fea034c3a301ae11cc597873a800716f404e80cd000628cc1228df9089a0e14034829102ca0eb2034c5bd013a0334340800300ba28cc6fc82450d3a003c23d83a305320e2c03481a48007027460185bd019a1fd40548663010a2f6400140a9813a16f406681ab083e0a440b6409d874a05741d48171039a055c3fa83ad06420d0433d8d9b013a08ac05485fd09da0b1409b8368813b05740b685bd013a28ca054c15d075202a40becd9b03ed05c6630815682db0eb41d4844d070a0596239873b045a1a9a0aec67b02ba35bc104415d8b7a02541498a3282af16f43378a2b001e28cc0ab85bd075a11ec1498094811b07f411584dd15de08140464159805e223a0a1c59925ad04a634082f7041609947708c050435047634185bb0129046e3248653012501d603a819a80cf019c007815880cf1c2c08d86050b76375c2cb859d039e109c03386610845019e213806702390496917922b0b5e45ba08ec00f125e1e045bf82e3069a063a08dc5970236109ca28800f00624a7c0ac411b8e1628f2088c207061d031606284670335026e341827680474fa40fe8022801b003404d4043801a010a085c00d050d04260068bd68203003417940ff801a05b2063c00d018d03ee00682b281f300344a340f3801a0602076c00d03dd0356006880681a7003425b40c9801a150a061c00d05f903060068872817b003469640b7801a1892059c00d071d02be00685d0814f00346f940a5801a07ca050c00d03f102760068294812f00340f64095801a1c6a049c00d0dc10186030859f25ae024c3008814812701842cf85bf10fa36c42f0408ba5ae205203bcfcb230a053c89b40618bda265202ec00d1bc101365c5812f1425012e0a285090a5900860068247071d005e010801700963ccc0268061127e0d5c488807703060eb451987f300b901de0c38f1680c3018431e804b0cd5018600b8f33127e073c007815d00c2330465a8b9117ba088c1454061802e198465e404d860a013497c405d820a02ba02bc42101d6149a025c0c1002e3ccc96b85a10e563c4a020c4d3033500fe2dd859d07e614ba01dc3d70335008606080210076005e00b8b02807b00340d4403b807a012c01f8357001e00ec06085e10082034c877403b86ae36fc298803d009600fc96b856b127e003c0208d9700ae00ec09284b1016d015e0cd8a17143a268c26c807503c207547a4403b8336003c01d80751e9237e410c403b85161cd401d404b807a02742f0834503360d5c007804b035e285c50e89a309b201d491f81d51fc1012e49f8345033600fc01e8f170e6a2f740b8828a807f073c54d803d8fea066c96b85970b3a24fc1ab800f007a073c03a8185007d0106097813313f900fe7a483b51bca4bcc049403d839e2ae45308aad1cb229e2010c729004100ee55c8db3158500863968c06802f1c9c060400d802e1b9438a86e9001a013c1098abd03d6311a006cb1b002e119401081650076005c00686e50dc61c543748e4d02fe107c14f40218e2a0034010829f00761b9437186e9055d00ee37386e9007a1c9c01d8780807b00f400b87170e2a0d9c13b8522807b1b9c00b8717007a36ac39384630c1215fa01ec465002d00ee00b871701c5008620f80178042005c00686e50dc607fc31e803f008200f46918e811cb62aec75f93430e9a33c400680770076364201ec6e3008200fc0ff863d0042005c00686e50e2a1ba401e821304e6244c0ee80571576012c73882a514da4f6c9a187b70e9a0b5c1c98cf100b9012e0068abb0dd21c5437282131226077413986e304ae18f402580610726022c03b803b1b160b041ea864d1b41022e3a6875326861eec53682d70546395a030c04b0dc61ba438a800d0dca084c48981dd0c7a1e7c02e874d268629b41ad800a80bb01dc01d8b5c80af1ba401f8715001a1b9401e82131226077414d86e30082095c0ff863d0042005c69d8d1b0d6229b46a387990cde19343f8842700c1010601f81ff0042005c00686e50dc61c54374804104260a6c02b805d1a76346c68f866f084e0a9408086e50dd2084c139863d14060e4c5a0879927b61fc43db82db0d62351c326806080bb08f46c5815b1c01015e01f800d0dca00840ff80170dc63aac6918e811cb619bc02b8e9f08b2028202bc63d001a015c75183150fde28fc5a04057801a113c050403f802e003437286e30dd200fc10981eb287a09cc55e803700ae01747558d231abe3a7c6c889df091e10dc059819b1d46058c2278eae80bb017401f81eb157a015c01b86e50dd2084c139943d03fe008400b86e3011608f47388d591cca362c4ef848f086e19bc3ae80b30e8239a40b185d30c9a113c78f408b802e)))) (q (q (ReplayFast.packedGroup 6 0x2cc00b409f839a027a059c17b000a1a8445581991ade442c23781bc813b027405c40b1861e1f1c04e85da81572e743e387691c21027e0b881131076060204ed2f1013e06f2048c1f90152147203bcfe32462086c91c40719e92086c874404d8b8a00962d888aa802300ec0cf81df025e27da002c011213e0014415400da13e0c1416140058b7a28cc6cd8003034a00143028107038a009438893d9164a4bb403e801b0176216427382bb213e37e4006869a804b00142de8a33191e01343858005004a00440584025800616f40d281c5146618144008107191e16542cb8c63004a02cc25480bb00364baa012d09f000616f4388800d1d1900165198005020a0eb41ab80030b7a06945198005020a0ea41d68103004a02cc0558c6306460c641468db7012500160be8004804b4f643c3807108e212d433888aa800b009451983a7083e1c2c008800307520b9c2de81a5038e0af415c8a33000a00941ca886f0122027484f86ff00ed02761d48005213e0cfc36e86b500ef066442a807702660682048c395038e16a42a58a95067d012e1008b70804b012c1d48a33158e16f40d281c7004a02cc08c801b020e21bc975404b94662b1c083817c8023446400881ed0096427c11b404d875a02540828316809734442dc8a331bf206947ff8a3c802316e40088605223209140f68d1103aa012c0268521088619bc33680910c6e25d431986ff02ee2224353865f063e0c6c03e8c38809b16e430281ed213e446468890650da21b5c36f8017020202740268a331366099c25481a5225a3bca026c04d0b9e038a04ec215013a3dd40a38f9e813b086c0ad8336809716e4008860503da0754688831d1ffe0c84193801700961b5c115852c809734442dc860503da4464122809d0096037406189bc813b14840488092802344640f68d110b7200447e38321039600bc014804b0cde19b43b5896e812318b43374011848a17f40f68d110022419436886d70dbe040404880cb013a0cdc10382231f2d02760ad81471ed6088c7b6409183da004483286d71a221b7c36881010db64464720866d01060efc06f86a70cbd00460f690031a2207b448d82450bfa032c0088091013a1132048d119119a26ca008d11903da091484f8d1102c201340208011089a02440a48f9703e6070433785210c2625d41fc8187019902467ae820b223d004688c8d11213e01340f6824502b6051c0088f6d084a3c9c0f9809100aa070412386130199091e88c81ed0cdd03362dc9037019909162dc852f0c12180c97a907f029907b6188859b03da427c88c823782c21ca4071c0e3025e036a116d23f0b5e45ca115d2790f410226044833922c2053c8024229a25a0512113c5bb140d066e21f819a844710a40cd421b885a066a105c43103350826219819a840f10dc0cd41ff8872066a0fcc585033507de215819a83e7102c0cd41f1801e0922094c00f057d016602c812883df003c11141ed800626c20f4c00f049506e608181b88183030407941c5838a26f2085c70f0215078e1a3825a80bf18f402f40ff85f603fa0efc3d3033507766f28a3c83a305b409e80e3036e2e62046c0230cee0234427402380461372026c023009901fe011807e839b008c1a441c180460bc20dec023046d06be011896a8353008c5c941a180462c1a0b0c02302c1066601184828313008c9484187804624c20c2c023132506060118ca682ff008c6334171804628da0b6c02315d505ae0118b4482cb008c5a4415d804633620abc0231a0504f60118c6a826f008c5f9412d804632aa089c02317dd038e0118bb081b7008c51d40d780462aa2064c02303123b2c26e408580461eba03dc2cb060d01be0378b3f05aa2c32037c2cf05a2305a02dc5bb00b9008e1ae812d004601bc33f805b07d604f404c85bb208e0214274807b0e4e0dfc38182f910ce1dfc42a80c9059a09040fb83a881934b9c100828280b7066c037802300b61c0c17c8867101e032453283cb002e231c5ce40c980de008c042807b0cfe16ec006408580f601bc2dd80230cfe1c9c1bf87830e061cbc97488ab00ba2fc409688550932068203dc06f02f6008a037c02300de05ac00b808503fa1c9c38182f910ce213403d80db04c203243dc892b07e22e9a064c01705f2219c41087c10f064fa4399872f184233fc4fa8bf11d6649ba03dc023010a01bc0fe802300f60be443387c102d61c9c3c1870301921cbc42a8b9d156228e2064c703017b000c60f406f8e064bc41bf872700de0be443387c10f061c0c3978c1f18c62fc4773808e80df1c9c011808503fa1c0c17c88670e5e0b6497488ab183e1dfc51c809f050209341298c0517e1008e011890a80cf01a405e405b8e060184037825e8047003c02d82f910ce20f4011852303fa35844bc405ba13e0be4433883d0046148c0fe87c100cd00f600189948047008c38780c880470c4c17c886710421f343e08865090e038c00b805b004600f406b84ff0c1a183c3938733146a05e49608b2b06c616dc2e681c1055a0e0c23b8e450fa900f618982f910ce1f0402d93e9040a1f340718023007a044c4d0831305f2219c3e0905e807b0be443387c10626016c9f48205101e00f40cd80170af6310202dc2f910ce0c4c41e815d040a055c189815d040a04dc02d8a7d0c1a0c4c10280e3022629dc36b84f90626) (q (ReplayFast.packedGroup 6 0x1c2e1803d004225da042c0850117001c0e78130810b02140e7808b004e2e7c003808b010a19840e78194801b16ec006408b800e021403e81cf009a022c5ba8b7b16fa07cc4c480050756108c52e80751e9d022e0e78381039e01f405a807506be001c03e804d25ae16942dd8005039e02140f9808b1b92271c1d584231e9d022e00381f30dea4b5c2b58813101a1d4440c819b10d614fa042c007039e04c402681cf010a022c01d8374801b001c41a809b0019022e003807d009a4b5c2d28005039e15ac4958ddb10861da428e8374810b001c03e804d25ae169400281cf17122e0427d803b125224aa040cf49041643a203fc59704a101f600381cf03ea4b5a038c0070a764b5a006c04d001a1072026c00725ae1c2c00392d70b3e003c026900300e211ec29283c30129013600392d7009a0d6438583ac809b001c03892d70e16167c071800f009a001c96b870b0b3e003c23d8071223219ac4da84ee80c3003c05e405b9db613ba026c4230179012e9189241044648e201ec00f145611ea013c661000d009600381d9014e13ba011c5b90116001a00cc00705c2001c2dc859d138a004e304912d1985001e60f8017132a001484f802501c6016c00c88550006001c00985cf0e52027a009c007132a006400180251156427c42a8005030a036c0b68137001e07bc0098023061604f2003c00700334bc401e8c63004a013484f804b1156215401381fd09e20062013c995001e001418787bf278e06bc17680270101012e03e81bc807b01f40de8025009a265407186ff041e003c02d84ff000a01840258b71017206bc18787470f8a173c3ce803d02ad018684f8854807b0804012806105a200f203ec07d293205d203ec02501c626542dc84871986166c03e909f009a1bfc10780050bd21814448888909e6041c03f8af725d6069c04e407f804a26542cd80e3009a1bfc107826d04f201d45b8407d998611842f4860480b700940718084809b19b4012866911ae265201ec07503d1009662f8855132a013401287290312307c002803d027a03c401188ab0c1a04a40b6403d801e0094394805b25e200f405c8c1f000a05b41008f1d0339016e02680a9035d0136176803d0602009460f82c3001e2e7418489950e5234c43e3812d0ed201340b280b300b606f40e880910cc6008a02dc6830b7604742ec839c809b00f418082c3001e00944ca8b7105da0c243e282550e522e74698812d0172067409e85d900ea078a01ecc1f007a307c012899506d64bc400285bd001e0804168830f0f8a095414180990355009e6c68360804b030c0128b9d183e00142dd8c5f0f72009c0bd867f02d6016c089804d03064aec93b88ab0d3a1b6400b8253039a23b410683cb06f20ba403e92f72539013660f8c5f0f7205c4007867f00b6044c0bd816b000a500c3df8017278e05e40664027804a317c3dc85bb183e00145ce8023004e01340b8807f0226034c0b5800f0ae6005c055811080ff06043dc81cd1cb1013601187b9000a19ec064800f02d606a408988ab04a602046c6820c804f008c62f87b90b76307c0028b9d025e044c007801711da176401d4025983e427c0478c1f132a00145ce817f0f72009405981cd002e198c04680a9022500963dc8c1f132a00145ce817f02d6009435e800f1a620c240c087bf0f8e046440f87630226005c40e80b9009a01fa012c16b0f72009c3dc8c1f132a001401282ed0226318c0078ccd02e205cc058402582fe2e743dc8c1f132a00140ab830d0f7e207c05d81810232005c08984fd210a1c7401240bb89f61bcc360408f983e26540bf800500462e745b881b7011d02a60038c1e811b02a447640718cca4b5c88c870b00e201ce03983ac80e34b5c05d852100e219943308009011a1c2c07186f7074e035c44389c52182142a05dd2d70e161994004808d01c6003c05e83a7069e147c19580ec80e324fc06e86650cc2002484f808d25ae1c2c007911901c602ec29280710196051409040d78652046a065c00f01b2446400d81591bfe20d44ff91c907664642038c6652232003c96b870b011a02ec065803103ba038c332891b25ae0234385800f22323ffc4a18017253a01c2065c0e3001e02ec06e814503b902ee06e80e3017a197494f83c1006214444a1818b002e02ec0928207055502f60238102811b4b5c38581d680131994046800903aa06e4041408d8e261b5c385852880e30aac105923722e216bc9194047808e3f641059228808f088c1038fda806f01c48734007927e04ec0a0893f04e602f4175885511563014126800f0e1e0b0c11f811d011a24fc13980bd1116333408f818d0e1e08fc08e8d6f05d605040a486ff05860e1c60282f703860cfca3d8c69000e0a240d6826304ca184c02383e321360a3c0b3912d027e00dc06580d700ea3d2c7ac8f51056a087206bc28b0082035a08fc1490dfe33341c382f70e1e047c093811b067d05061c3893f180a1c3c1d482890281052649f80b31329050624d89948277413c60f408d804618340e8808d0d1604a4145412f80ba10f408cc11918c6307a08cc2f70e02307c6668c05070e1a6419f815502820632061c0c302b9034638880d0820748b47ef821b2469038e0c9813b0b72164c04540cd86ca22aa061c72b02ad02f697880bd132902ee116923a813b027400040b38cd2) (ReplayFast.packedGroup 6 0x39ac00340b3800626ba058c00306a102ae001850c81532c3c00340a79cee001a052c611000d028e6d98006813f000c4ab409d8b42001a04cc6fb000d024637b8006811f000c1c8408d80062d7a045c003183502160018c1680ff000c172407d80062a3a03dc70b000d01ce0018aec80e3000c609406b80063062034c59d000d01963968cf880a3029407340418cce001a00fc007003e199c332804100a201ac8708065221201a40388f53039e186c02b823d21b235443fc891280e3001c0348051003e199c02781cf042d01a600380652212014402987091b52249c04b4065800e01940348f5280cb01ac870804104e6007c229845d220643f42618065277601c2032c06b21c2014403290d9054a014c85d80fd003e114c881806304e206c40d99091064243d2038ca7b083e0002035c05100d612147a9406b800e01a6029834100d20782028c1cf219e014402b800321c201ac102889280d7001c00f86650ace443c333807a80a301ac038805080d7001c16690cf0082007c332806a80e3001c16690cf0082007c332829d00d7090c11a8f5321b2354420f82968083000c003801f0cce0b94870814b039e084c86783bb0e6e0d4200fc00700a60d040f0801f0082440c1048de51ea5015631b88508083001c02a80530e1601041a081e100bf07e40024055803e0154071891a80ab001c001865521b2198431e801f00be3d4c29b910f076e10046f883fb00aa433c24380010472088470f90e10f220b949dd827301dd017e00383b7121a246c33080e30d6d007e00380530682078487e81ff1ea64be4003806b21c2014c1a081e121fa07fc7a98df9000207dc881826921b2007c02788d9219e443c11a805f044101ae00390fd00a60d040f081ff1c823d4a034c16902c642ea033c00305dd015e145872900a1014e00780531fbe46440ad90ec80a7003c8c88053247a057c876405388ca001c007841f20d24644762900325f20d9c0418e4121da48b400d91c901be0374905815f0f26136c91e8e2b28a205143ad86fb246a48fc298854727124f6c1d884c9082e080c31e80f30015014600181fa8083008c07180568073000c40a40218006224a006c665000d00164698003800e4b5c3858067000e000c0028531001e003496b893f0042014401c8f4921da01340404021800e1fd41284003800e00140078003001a008496b856b008213ec02187f50a32396440b876f00a605bc49f81bf03a6277439489da80a7001c00792d7001a010c09c846514790136075896321ce081c8764041800e013496b800d001e010c3fa8a68800b01340028353000e001402692d70b2e29a2002c0210266001c0028667000e008400281430fea010400792d700a609cc22f8465089e11648768f4921d2439c3e9800100d2431c1028aaf0e6a3272034c00f0006003422888b3001608f486e4053800e00140a18041039e003c01082130696431a002c0070082003c026800d25ae014c2d280050085014e0038041039e013496b85971296001c96b800f001a010e0218051a006118497c90e721da007c11192a121d10106145800725ae01fc127400d800e073c0268003001a063c038828a8077003c01d8224801b1cd40038003004201a403e86650072014c039800f21da0104028803b00d63b044cc89a5001a267a028c0070cca01f401c806900a6000c026800f21da01040398aa500a200345344051800e073c007804d0cc200841098051218d01ae003802125ae15ac01d806b0e522a0203ec93f000d01ce00380690cc20a82034c0070cc2000c01081cf009a01a41028073000a150403e8135144501f60268ac480e7001c038c00f0cca075c0214069800e019c0078665218e0d9c0214067839e0134002894a80a700140018021009a27cc5344039800e000c96b80731b6600142fe800f08c2014c01b8039145e28f201cc00700060134007800525ae11847a486450072000485980f70bfa43bc0da8db30bd60e4c10c814f03b642243c293bb0146121c2aa822880a743bc32e929f21d600c40c88917002d010e03a8f4880070eb4033808d0006014c51984ef00060eb403380531466003c021406181163fda021c007075a019c001808d0bea013496b85a5056e02f42a88a3c8007001c0468067074e013496b8043000601a42d2806107f618b407d807080c3010c001808d00c2019c003804d25ae1694277800f017a15440384061811a075a021c3a7075a0aec9778007011a01340338043075a22441d3932525ae018451985a480c3001c02683fb039e003c05e802125ae165c2a4807d058e01d404287fb1491010e1d383ad00ce0234992804d008615545198a050921010e06883ad074e4c9402189710c75010e00392d7075a019c04688910dba18540218060811b023c04683a7075a0aec17381050345023e003866725ae1c1c034866502860e9c03881c901f1023600381431ffe01c2033c067074e0eb415d89ff05cd022e7f885af1f0902161fd91c71f5201d4163407d8426471c8c6922d0d2648ba010c007039e04c400392d70e16001c026807d25ae1694002800f010a439c01080751e92079c23090e9044643b2010c021039e013452d4085800e073c026807d25ae1694002800f0042400c1fd8f490cc201d45338c8b14be00f60f990e88043001c03e804d25ae021404585a50e16))) (q (ReplayFast.packedGroup 6 0x8403a80f51eaa04cc009400180060004004802100fe032c00d800516762c84020813303f2438a002c0090016000c010800100ae032c10080070f8a00f40998004800f010403a879d03d1000602b800f0026005c01081330006006c03f80410c7a07e403a8007000200ba007c0b30013004c01081330042015c305802106ee015a003c0070ace39048024007a43a0b7c0074001819600040e780110006015c0218005003604cc01b8007042600d41b640078006001400d8041004e07e4019882d002e444a000c0cb002a001c231845d08a600240e7841f0e52000c0208213000a015c02180350266007c1cd80008013032c003800d00661bc4020845308ba118c03681cf000603240028057042600a4153801b22f643448e9800923aa03f40d983db079e144c03184bd03e22fa4138821f022e09fa003c003000a015c00d81cf1bf2001c97c8083003a07e406f8023003243440998031017e023200cc01b046a0064135902c8047006c4e4839916c1006600d80310162436c0138232802b015c00d80151bca465c85a80252325004e00180048017002c0598070800700e4022801b004614a404c80470dae038c36f81010a12006c01181d5039e01242f085e91f8e004c07480bb003200fc04a8213094a1a9c00180cb019204ac04489390d160eea024c01b0046180c01c40458b72011403484550a5d011e01c80458b7201a430440258a2a009406140439392023200bc72d0d2a1a3c0454003802e000a007c00f01a100f6007830e806f0c840014031826601ca017c0751eaa3d1c0fc80c2804b008c297401b80f6000a008c7290195002e3968c1c800700e405180b5013a003c0e780570016006c00183b506b24cb471a80251c32118401380dd009e014c0a2864f009600440248223238e481c3588034802302d404e8e191c6a4cb41ac8df90172073c4468051013636940088a008007006c0058057007228f40518fff028a02ec001402981620b5401a4003817202d404e800f039e3edc0c780751f9a3e4c7c082d5032e000a00dc00b00ae00e405c80a3016a027400781cf003600c497c847b0052009c210802f008a011c01b8fff00a6021c2ff81a4805f00bc04c80b71e1e03fa01bc031016a00e404e80a300ae00a4013842100364be431686a1009900a600780b5013a006c97c847b05f602e40e7866b1bfe05440148055047602a407682bb013e02f2014c0b5013a19ac007801b25f211ec0188029013208c432480c1024628f2005c1cf0072015c021803d01a602d404e866b0c7a02e4051800f006e431c0058df9076a3864230800121d2439c0f280528017003c86380b5013a3d2405682390176002c32a881b0102014a021c04300ad00f602b8039014602d404e805b00b2009c012803c80b701fc00781cf0c3e084c02d80b1040a272486e405b801e431a026c00f00ed00f603f80a3016a02740078f4921ba0134019803d01990166007807f0192437202ac0b5018e151c2b44051801e44fc87381472319013e04c8f2b05ee03740558eee804b026404192f901be037400e801b0466051479580250669011e007866b0c5a011a024c00f2282463c0a390e88087010400780b5004e010a01bc1cf001e0d9c30d8055253e00da01ac449078900ce0378a4d00fa0b4c14540078bba084497b8af7009e001c01a402d80d61cdc67c402b8e5201aa012c2f7011d001e5138006802f0d0406c80db00920342003c0070cd6005c02c80250046038c00b80dd0bd2180c5024025800e19ac0198007254200bc015801d10e200b40628107004a18ec06b84ef146600b400e802b005e21c4012863b0e32001c00b80332542031406b84ef0c060144019801d0ade0dcc04c810a804b001c00b802d00664a84062801d005600bc4388635004a00e40288033003a00ac00b82ff03d600bc06e8e490c0601e406780a680a30e2405a402d9dea024c3198ef5005a005c3878109021d00b600b8033000e4a840868105018a00b471c86370c663a1c03f402d804600cc00392a1021a031400b83c300b9005e01c801d006600ac42b8099000e00bc0558f45002e014405080971dc219aa00bc0dd005e005c97581cf005a00cc00392a101be00ac02d8603044e26ec30387190b7a3bd423f81070d52045402b807500c2024480280871ea902460fc81f70186036202dc033005e00b42878557029900b606e80e30046330c01680070cd60fcc33f802300664a84062929d00b5012610d8048805b038c00b801d005600bc0198007254213bc062883f10e2026406e92eb0bc638143d080d4800f001c052802d0122024e2758038812313bc051832104b100b606f802b005e007430c80910066215c7a28093014a08bc01689ef015e1a9c74740a5845e0074019802b10ae037401780a5028a27ba052c22f006600ac017801d0c322cbc0524007803a00cc0158027005e186406e80e1253e031471c80070122035606a814c81c3009c0718e39018a03840a680af806602ba070c0270fd902be2ac83211e8a02ba06dc1f703fe3f4206ccfcf242a082490b40d78cfe19aa004c05300f6475a001c0030375001e004800681a7000c072406f800601ba01fc03f000d03460a98006819b000c07040498092001a065c003048102fe00180be8193000c0a540c3800609d205dc003287d02e64738006816b) (q (ReplayFast.packedGroup 1 0x9c002806501090016001802700021cdc01540038016015c0098021026600ea000c0010012002a000c0010006010402f400180ae006c00086810082) (ReplayFast.packedGroup 0 0x1800d00020014033872d000b00b4000c1cf0001000e0e780010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39734 : (runProg 6 (evenMask 217) (s39734,get4 s39734 0) p39734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h91 h94 h103 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s39734 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z6877,(R u1 Z4 1)⟩,⟨Z875,Z5015,Z7675,Z875⟩,⟨Z1762,(R Z5622 u120 120),Z1762,Z1762⟩,⟨(R Z2501 u128 128),(R Z6298 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4083,(R (R Z7038 u74 74) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5114 u84 84) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5777,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z6450,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4420 u127 127),(R Z7152 u74 74),(R u7 Z344 7)⟩,⟨Z1288,(R Z5231 u117 117),Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6638,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z621,(R Z4707 u127 127),(R Z7416 u80 80),Z621⟩,⟨Z1577,(R Z5379 u120 120),Z1577,Z1577⟩,⟨(R u12 Z2255 12),(R Z6108 u74 74),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3458,Z6769,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3735,(R Z6897 u74 74),(R u65 Z24 65)⟩,⟨Z924,(R (R Z5035 u109 109) u127 127),Z7734,Z924⟩,⟨Z1815,(R (R Z5651 u120 120) u127 127),Z1815,Z1815⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6334 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,(R Z4147 u84 84),(R Z7059 u74 74),Z268⟩,⟨Z1129,(R (R Z5135 u84 84) u120 120),Z1129,Z1129⟩,⟨Z1957,(R Z5810 u127 127),Z1957,Z1957⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6504,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4518,(R Z7197 u80 80),(R u65 Z427 65)⟩,⟨(R u91 Z1373 91),(R Z5276 u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2164,Z5984,Z2164,Z2164⟩,⟨(R u64 Z3220 64),Z6700,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4912 u84 84),(R Z7468 u80 80),(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1626 64),Z5406,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2285,(R Z6142 u74 74),Z2285,Z2285⟩,⟨Z3519,(R Z6792 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R Z6933 u80 80),(R u1 Z40 1)⟩,⟨Z981,(R Z5060 u84 84),Z7762,Z981⟩,⟨(R Z1844 u52 52),Z5691,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2634 u52 52),Z6372,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4188 u84 84) u127 127),(R (R Z7081 u74 74) u80 80),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R (R Z5164 u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6548,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4587 u127 127),Z7250,(R u91 Z535 91)⟩,⟨Z1394,(R Z5306 u127 127),Z1394,Z1394⟩,⟨Z2212,Z6016,Z2212,Z2212⟩,⟨Z3321,(R (R Z6733 u74 74) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),Z4938,Z7512,(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5520 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2393 126),Z6190,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,Z6818,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,Z6992,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z5080 u84 84) u109 109),Z7823,Z1049⟩,⟨Z1862,Z5741,Z1862,Z1862⟩,⟨(R u116 Z2694 116),Z6412,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4283 u109 109),(R Z7123 u74 74),(R u71 Z324 71)⟩,⟨Z1222,(R (R (R Z5187 u84 84) u117 117) u120 120),Z1222,Z1222⟩,⟨Z2054,(R Z5854 u120 120),Z2054,Z2054⟩,⟨(R u121 Z2964 121),Z6592,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z4640 u109 109) u120 120),Z7289,(R u12 Z560 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5350,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2237,Z6060,Z2237,Z2237⟩,⟨Z3384,Z6751,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),Z4981,Z7589,(R u1 Z817 1)⟩,⟨Z1740,(R Z5569 u120 120),Z1740,Z1740⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6236 u80 80),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3632,Z6845,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z6885 u74 74),(R u1 Z12 1)⟩,⟨Z887,Z5019,Z7690,Z887⟩,⟨Z1771,(R (R Z5631 u109 109) u127 127),Z1771,Z1771⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6308 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4094,(R Z7043 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R (R Z5119 u84 84) u109 109),Z1106,Z1106⟩,⟨Z1925,(R (R Z5787 u120 120) u127 127),Z1925,Z1925⟩,⟨Z2826,Z6464,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),(R Z4459 u120 120),(R Z7158 u74 74),(R u71 Z366 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5239 u109 109),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z5958 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3106 116),Z6652,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z631,(R Z4722 u120 120),(R Z7440 u80 80),Z631⟩,⟨Z1582,(R Z5387 u120 120),Z1582,Z1582⟩,⟨(R u12 Z2260 12),(R Z6116 u74 74),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3472,Z6774,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z6909,(R u65 Z28 65)⟩,⟨(R Z942 u27 27),Z5040,Z7741,(R Z942 u27 27)⟩,⟨Z1819,Z5665,Z1819,Z1819⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6346 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z287,(R Z4164 u84 84),(R Z7065 u74 74),Z287⟩,⟨(R u7 Z1139 7),(R Z5146 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1966,(R (R Z5815 u120 120) u127 127),Z1966,Z1966⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6512,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z436 u74 74),Z4531,Z7204,(R Z436 u74 74)⟩,⟨(R u91 Z1378 91),(R Z5282 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2185 u74 74),Z5992,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6715,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4917 u84 84) u117 117),(R Z7474 u80 80),(R (R Z703 u74 74) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5412 u117 117) u120 120),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2292 u76 76),(R Z6152 u74 74),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3528,Z6796,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R Z6941 u80 80),(R u1 Z44 1)⟩,⟨(R Z994 u52 52),(R Z5066 u84 84),Z7772,(R Z994 u52 52)⟩,⟨Z1849,(R (R Z5704 u117 117) u127 127),Z1849,Z1849⟩,⟨(R u116 Z2643 116),Z6380,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4211,(R Z7086 u74 74),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5169 u84 84) u109 109) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R (R (R Z5836 u109 109) u120 120) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6558,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4595,Z7258,(R u12 Z548 12)⟩,⟨Z1409,(R Z5312 u127 127),Z1409,Z1409⟩,⟨Z2220,Z6028,Z2220,Z2220⟩,⟨Z3326,(R Z6738 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),Z4947,Z7526,(R u71 Z748 71)⟩,⟨Z1706,(R Z5531 u127 127),Z1706,Z1706⟩,⟨Z2404,Z6200,Z2404,Z2404⟩,⟨Z3570,Z6826,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,Z6996,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R Z5084 u84 84) u117 117),Z1070,Z1070⟩,⟨Z1871,(R (R Z5751 u120 120) u127 127),Z1871,Z1871⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6422,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4308,(R Z7130 u74 74),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5191 u84 84) u120 120) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2069,(R (R Z5859 u117 117) u127 127),Z2069,Z2069⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6606,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4663 u120 120),(R Z7298 u80 80),(R u12 Z564 12)⟩,⟨Z1485,(R Z5360 u120 120),Z1485,Z1485⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨Z3390,Z6755,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),(R Z4990 u127 127),Z7593,(R u65 Z840 65)⟩,⟨Z1749,(R Z5580 u127 127),Z1749,Z1749⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6252,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3644,Z6856,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R Z6889 u74 74),(R u1 Z16 1)⟩,⟨(R Z911 u84 84),(R Z5026 u120 120),Z7700,(R Z911 u84 84)⟩,⟨Z1788,(R Z5640 u120 120),Z1788,Z1788⟩,⟨(R u57 Z2518 57),(R Z6316 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4121 u84 84),(R Z7048 u74 74),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R Z5123 u84 84) u117 117),Z1114,Z1114⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5794 u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2833,Z6480,Z2833,Z2833⟩⟩,⟨⟨Z387,(R Z4467 u127 127),(R Z7167 u74 74),Z387⟩,⟨Z1316,(R Z5246 u127 127),Z1316,Z1316⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨(R u126 Z3197 126),Z6660,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4728 u120 120) u127 127),(R Z7448 u80 80),(R Z650 u109 109)⟩,⟨(R Z1603 u127 127),(R (R Z5394 u109 109) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2270,(R Z6126 u74 74),Z2270,Z2270⟩,⟨Z3500,(R Z6782 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,Z6918,(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R Z5050 u127 127),Z7747,(R u91 Z961 91)⟩,⟨Z1825,Z5673,Z1825,Z1825⟩,⟨Z2596,Z6356,Z2596,Z2596⟩⟩,⟨⟨Z291,(R Z4172 u84 84),(R (R Z7071 u74 74) u80 80),Z291⟩,⟨(R u7 Z1146 7),(R Z5151 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1972,(R (R Z5820 u109 109) u120 120),Z1972,Z1972⟩,⟨Z2888,Z6520,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z453 12),Z4548,Z7218,(R u12 Z453 12)⟩,⟨(R u91 Z1386 91),(R (R Z5289 u109 109) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2189,Z6000,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6720,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4923,(R Z7485 u80 80),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5417 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6168 u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3534,Z6806,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,Z6955,(R u65 Z65 65)⟩,⟨Z1025,(R (R Z5070 u84 84) u120 120),Z7787,Z1025⟩,⟨Z1853,(R Z5714 u120 120),Z1853,Z1853⟩,⟨(R u116 Z2647 116),Z6392,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4239 u117 117),(R Z7091 u74 74),(R u7 Z314 7)⟩,⟨Z1195,(R Z5176 u84 84),Z1195,Z1195⟩,⟨Z2041,(R Z5844 u120 120),Z2041,Z2041⟩,⟨(R u121 Z2956 121),Z6572,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4619 u127 127),Z7267,(R u12 Z552 12)⟩,⟨(R u12 Z1414 12),Z5342,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2224,Z6036,Z2224,Z2224⟩,⟨Z3353,(R Z6742 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z770 12),(R Z4951 u127 127),Z7535,(R u12 Z770 12)⟩,⟨Z1723,(R Z5548 u120 120),Z1723,Z1723⟩,⟨Z2414,Z6208,Z2414,Z2414⟩,⟨Z3595,Z6832,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z157,Z3875,Z7004,Z157⟩,⟨(R Z1075 u117 117),(R Z5102 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1885,Z5759,Z1885,Z1885⟩,⟨Z2735,Z6430,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),Z4383,(R Z7137 u74 74),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),(R Z5205 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2078 u103 103),(R (R Z5863 u117 117) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z3029 57),Z6614,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z572 12),(R Z4671 u127 127),Z7355,(R u12 Z572 12)⟩,⟨(R Z1496 u94 94),Z5371,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2245,Z6080,Z2245,Z2245⟩,⟨Z3428,Z6759,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),Z4997,Z7598,(R u65 Z849 65)⟩,⟨Z1754,(R (R Z5585 u120 120) u127 127),Z1754,Z1754⟩,⟨(R u64 Z2462 64),Z6268,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3651,Z6863,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R Z6893 u74 74),(R u65 Z20 65)⟩,⟨Z915,(R Z5031 u109 109),Z7714,Z915⟩,⟨Z1799,(R Z5646 u127 127),Z1799,Z1799⟩,⟨(R u121 Z2547 121),(R Z6324 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,(R Z4136 u84 84),(R Z7055 u74 74),Z247⟩,⟨(R Z1124 u94 94),(R Z5127 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1951,Z5800,Z1951,Z1951⟩,⟨Z2840,Z6496,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z398 1),(R Z4483 u109 109),(R Z7192 u80 80),(R u1 Z398 1)⟩,⟨(R u91 Z1368 91),Z5268,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5976,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6680,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z654,(R Z4904 u84 84),(R Z7458 u80 80),Z654⟩,⟨Z1614,(R Z5400 u120 120),Z1614,Z1614⟩,⟨Z2276,(R Z6134 u74 74),Z2276,Z2276⟩,⟨Z3506,(R Z6787 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,Z6925,(R u1 Z36 1)⟩,⟨Z973,(R (R Z5055 u120 120) u127 127),Z7753,Z973⟩,⟨Z1833,(R (R Z5683 u109 109) u117 117),Z1833,Z1833⟩,⟨Z2605,Z6364,Z2605,Z2605⟩⟩,⟨⟨Z295,(R (R Z4180 u84 84) u120 120),(R (R Z7075 u74 74) u80 80),Z295⟩,⟨(R u71 Z1161 71),(R (R Z5157 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1976,(R (R Z5827 u109 109) u127 127),Z1976,Z1976⟩,⟨(R u57 Z2941 57),Z6536,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4562,Z7239,Z493⟩,⟨(R u91 Z1390 91),Z5301,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2204,Z6008,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6725,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4929 u109 109),Z7497,(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5513 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2386 126),Z6178,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3548,Z6811,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3823,Z6976,(R Z87 u74 74)⟩,⟨Z1041,(R Z5076 u84 84),Z7798,Z1041⟩,⟨(R u116 Z1858 116),(R Z5730 u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2655,Z6404,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z318 71),Z4274,(R Z7102 u74 74),(R u71 Z318 71)⟩,⟨Z1205,(R (R Z5182 u84 84) u127 127),Z1205,Z1205⟩,⟨Z2047,(R Z5850 u120 120),Z2047,Z2047⟩,⟨(R u121 Z2960 121),Z6582,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z556 12),(R Z4632 u109 109),Z7278,(R u12 Z556 12)⟩,⟨Z1433,Z5346,Z1433,Z1433⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨Z3373,(R Z6747 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z777 12),(R Z4975 u117 117),Z7568,(R u12 Z777 12)⟩,⟨Z1729,(R Z5561 u109 109),Z1729,Z1729⟩,⟨Z2425,Z6218,Z2425,Z2425⟩,⟨Z3610,Z6840,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z180,Z4055,Z7023,Z180⟩,⟨Z1082,(R (R Z5107 u84 84) u109 109),Z1082,Z1082⟩,⟨Z1895,Z5768,Z1895,Z1895⟩,⟨(R (R Z2743 u54 54) u61 61),Z6438,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u109 109),(R Z7145 u74 74),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5223,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2083,(R (R Z5867 u120 120) u127 127),Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z6628,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z609,Z4686,(R Z7400 u80 80),Z609⟩,⟨Z1553,Z5375,Z1553,Z1553⟩,⟨(R u12 Z2251 12),Z6098,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3443,(R Z6764 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),Z5007,Z7637,(R u65 Z856 65)⟩,⟨Z1758,(R Z5597 u127 127),Z1758,Z1758⟩,⟨(R Z2476 u46 46),Z6284,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3663,Z6869,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z6878,(R u1 Z5 1)⟩,⟨Z877,Z5016,Z7681,Z877⟩,⟨Z1763,(R Z5625 u109 109),Z1763,Z1763⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6300 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4087,(R Z7039 u74 74),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5115 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5778 u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z6452,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4422,(R Z7153 u74 74),(R u71 Z361 71)⟩,⟨Z1296,(R Z5234 u127 127),Z1296,Z1296⟩,⟨(R u57 Z2102 57),(R (R Z5872 u120 120) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,Z6640,Z3071,Z3071⟩⟩,⟨⟨Z623,(R (R Z4711 u117 117) u120 120),(R Z7419 u80 80),Z623⟩,⟨(R Z1578 u27 27),Z5380,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2256,(R (R Z6110 u74 74) u80 80),Z2256,Z2256⟩,⟨Z3469,Z6770,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R Z6898 u74 74),(R u65 Z25 65)⟩,⟨(R Z938 u27 27),Z5036,Z7736,(R Z938 u27 27)⟩,⟨(R Z1816 u103 103),(R Z5652 u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6336 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z269,(R Z4150 u84 84),(R Z7061 u74 74),Z269⟩,⟨(R u7 Z1132 7),(R (R Z5137 u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1961,(R Z5812 u117 117),Z1961,Z1961⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6506,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4519,(R Z7198 u80 80),(R u65 Z428 65)⟩,⟨(R u91 Z1374 91),(R Z5277 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2167,Z5986,Z2167,Z2167⟩,⟨(R u64 Z3221 64),Z6708,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R Z4913 u84 84) u109 109),(R Z7469 u80 80),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1637,(R Z5407 u127 127),Z1637,Z1637⟩,⟨Z2289,(R Z6144 u74 74),Z2289,Z2289⟩,⟨Z3521,Z6793,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R Z6936 u80 80),(R u1 Z41 1)⟩,⟨Z982,(R Z5063 u84 84),Z7763,Z982⟩,⟨Z1845,(R Z5692 u127 127),Z1845,Z1845⟩,⟨(R Z2637 u52 52),Z6374,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z303 7),Z4190,(R Z7082 u74 74),(R u7 Z303 7)⟩,⟨(R u71 Z1171 71),(R (R Z5165 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6550,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4590 u109 109),Z7252,(R u91 Z538 91)⟩,⟨Z1405,(R (R Z5307 u117 117) u120 120),Z1405,Z1405⟩,⟨Z2213,Z6018,Z2213,Z2213⟩,⟨Z3322,(R Z6734 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),Z4939,Z7518,(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5524 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2394 126),Z6192,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,Z6819,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z6993,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R Z5081 u84 84),Z7826,Z1051⟩,⟨(R u116 Z1863 116),(R Z5748 u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2695 116),Z6416,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4286,(R Z7124 u74 74),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R (R Z5188 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2055,(R Z5856 u127 127),Z2055,Z2055⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6600,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4646 u109 109) u127 127),(R Z7293 u80 80),(R u12 Z561 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5351 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2238,Z6062,Z2238,Z2238⟩,⟨Z3385,Z6752,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),(R Z4983 u109 109),Z7590,(R u1 Z823 1)⟩,⟨Z1741,(R Z5571 u127 127),Z1741,Z1741⟩,⟨(R (R Z2449 u103 103) u109 109),Z6240,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3633,Z6847,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R (R Z6886 u74 74) u80 80),(R u1 Z13 1)⟩,⟨Z897,(R Z5020 u127 127),Z7692,Z897⟩,⟨Z1773,(R Z5634 u117 117),Z1773,Z1773⟩,⟨(R u57 Z2509 57),(R Z6310 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4104,(R Z7044 u74 74),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5120 u84 84),Z1108,Z1108⟩,⟨Z1928,(R Z5788 u127 127),Z1928,Z1928⟩,⟨Z2827,Z6468,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z367 71),Z4464,(R Z7162 u74 74),(R u71 Z367 71)⟩,⟨(R Z1312 u58 58),Z5241,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2123 121),(R Z5960 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z3117 116),Z6654,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z646,(R Z4723 u120 120),(R Z7444 u80 80),Z646⟩,⟨(R u91 Z1584 91),Z5388,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u12 Z2261 12),(R Z6118 u74 74),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3473,Z6776,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,Z6911,(R u65 Z29 65)⟩,⟨(R Z943 u27 27),(R Z5041 u127 127),Z7742,(R Z943 u27 27)⟩,⟨Z1820,(R Z5669 u120 120),Z1820,Z1820⟩,⟨(R u116 Z2587 116),(R Z6348 u80 80),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨Z288,(R Z4167 u84 84),(R Z7067 u74 74),Z288⟩,⟨(R u7 Z1141 7),(R Z5148 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,(R Z5816 u127 127),Z1968,Z1968⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6514,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4539 u117 117),Z7206,(R u12 Z443 12)⟩,⟨(R u91 Z1379 91),(R Z5284 u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2186 u74 74),Z5994,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6716 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R Z4918 u84 84) u120 120),(R Z7479 u80 80),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5414 u117 117) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2293 u76 76),(R Z6154 u74 74),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3530,Z6801,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R Z6942 u80 80),(R u1 Z45 1)⟩,⟨(R Z996 u52 52),(R Z5067 u84 84),Z7777,(R Z996 u52 52)⟩,⟨(R u116 Z1850 116),(R Z5705 u120 120),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2644 116),Z6382,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4219,(R Z7087 u74 74),(R u7 Z308 7)⟩,⟨Z1177,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1177,Z1177⟩,⟨(R u7 Z1996 7),(R (R Z5837 u109 109) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6560,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4610 u120 120),Z7260,(R u12 Z549 12)⟩,⟨(R u12 Z1410 12),(R Z5336 u117 117),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2221,(R Z6030 u74 74),Z2221,Z2221⟩,⟨Z3328,(R Z6739 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),(R Z4948 u117 117),Z7531,(R u71 Z749 71)⟩,⟨Z1712,(R Z5534 u109 109),Z1712,Z1712⟩,⟨Z2407,Z6202,Z2407,Z2407⟩,⟨Z3589,Z6828,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,Z7001,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5085 u84 84) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1873,(R Z5752 u127 127),Z1873,Z1873⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6424,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4311 u127 127),(R Z7131 u74 74),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5192 u84 84) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2071,(R Z5860 u120 120),Z2071,Z2071⟩,⟨(R u57 Z3019 57),Z6608,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z565 12),Z4666,(R Z7300 u80 80),(R u12 Z565 12)⟩,⟨Z1487,(R Z5362 u127 127),Z1487,Z1487⟩,⟨Z2242,Z6072,Z2242,Z2242⟩,⟨Z3415,Z6756,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),Z4991,Z7594,(R u65 Z843 65)⟩,⟨Z1750,(R (R Z5581 u117 117) u120 120),Z1750,Z1750⟩,⟨Z2454,Z6256,Z2454,Z2454⟩,⟨Z3645,Z6857,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R Z6890 u74 74),(R u1 Z17 1)⟩,⟨(R Z912 u84 84),Z5027,Z7701,(R Z912 u84 84)⟩,⟨Z1789,(R Z5642 u127 127),Z1789,Z1789⟩,⟨(R u121 Z2535 121),(R Z6318 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4123 u84 84),(R Z7049 u74 74),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R (R Z5124 u84 84) u120 120),Z1118,Z1118⟩,⟨(R Z1946 u46 46),(R (R Z5795 u109 109) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2834,Z6484,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z389 1),Z4474,(R Z7169 u74 74),(R u1 Z389 1)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5248,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2145,(R Z5970 u80 80),Z2145,Z2145⟩,⟨(R u126 Z3198 126),Z6664,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4729 u127 127),(R Z7453 u80 80),(R Z651 u109 109)⟩,⟨Z1606,(R Z5395 u109 109),Z1606,Z1606⟩,⟨Z2271,(R Z6128 u74 74),Z2271,Z2271⟩,⟨Z3501,(R Z6783 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,Z6919,(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R Z5051 u117 117) u120 120),Z7748,(R Z966 u84 84)⟩,⟨Z1827,(R Z5677 u120 120),Z1827,Z1827⟩,⟨(R u116 Z2598 116),Z6358,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z292,(R (R Z4174 u84 84) u117 117),(R (R Z7072 u74 74) u80 80),Z292⟩,⟨(R u7 Z1148 7),(R (R Z5154 u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1973,(R (R Z5822 u109 109) u127 127),Z1973,Z1973⟩,⟨(R u64 Z2898 64),Z6524,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4551 u127 127),Z7220,(R u12 Z456 12)⟩,⟨(R u91 Z1387 91),(R Z5290 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2194,Z6002,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6721,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4924,Z7490,(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5509,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6172,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z6807,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,Z6961,(R u65 Z67 65)⟩,⟨Z1032,(R Z5071 u84 84),Z7788,Z1032⟩,⟨(R u116 Z1854 116),Z5715,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2648 116),Z6398,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4243 u120 120),(R Z7094 u74 74),(R u7 Z315 7)⟩,⟨Z1197,(R (R Z5177 u84 84) u127 127),Z1197,Z1197⟩,⟨Z2042,(R Z5846 u127 127),Z2042,Z2042⟩,⟨(R u121 Z2957 121),Z6574,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4623 u109 109),Z7273,(R u12 Z553 12)⟩,⟨(R u91 Z1421 91),Z5343,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2225,Z6040,Z2225,Z2225⟩,⟨Z3357,(R Z6743 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z771 12),Z4967,Z7542,(R u12 Z771 12)⟩,⟨Z1724,Z5549,Z1724,Z1724⟩,⟨Z2415,Z6212,Z2415,Z2415⟩,⟨Z3596,Z6835,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3881,Z7005,(R u12 Z158 12)⟩,⟨Z1076,(R Z5103 u84 84),Z1076,Z1076⟩,⟨Z1888,(R Z5760 u127 127),Z1888,Z1888⟩,⟨Z2738,Z6432,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),Z4387,(R Z7138 u74 74),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),Z5206,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5864 u117 117),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z3030 57),Z6616,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z599,(R Z4679 u117 117),Z7357,Z599⟩,⟨(R Z1497 u94 94),(R Z5372 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u12 Z2246 12),Z6082,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3433,Z6760,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z851 65),Z5000,Z7600,(R u65 Z851 65)⟩,⟨Z1755,(R Z5586 u127 127),Z1755,Z1755⟩,⟨Z2463,Z6272,Z2463,Z2463⟩,⟨Z3654,Z6864,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z6894 u74 74),(R u65 Z21 65)⟩,⟨(R Z916 u84 84),(R (R Z5032 u109 109) u117 117),Z7726,(R Z916 u84 84)⟩,⟨Z1805,(R (R Z5647 u117 117) u120 120),Z1805,Z1805⟩,⟨(R u121 Z2548 121),(R Z6328 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z262,(R Z4138 u84 84),(R Z7056 u74 74),Z262⟩,⟨(R Z1126 u94 94),(R Z5128 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1953,(R Z5801 u127 127),Z1953,Z1953⟩,⟨Z2848,Z6498,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z404 1),Z4486,(R Z7193 u80 80),(R u1 Z404 1)⟩,⟨(R u91 Z1369 91),Z5271,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5978,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6686,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z657,(R Z4905 u84 84),(R Z7462 u80 80),Z657⟩,⟨(R u64 Z1615 64),Z5401,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2279,(R Z6136 u74 74),Z2279,Z2279⟩,⟨Z3509,(R Z6788 u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,Z6926,(R u1 Z37 1)⟩,⟨Z975,(R Z5056 u127 127),Z7754,Z975⟩,⟨Z1836,(R (R Z5684 u109 109) u120 120),Z1836,Z1836⟩,⟨Z2611,Z6366,Z2611,Z2611⟩⟩,⟨⟨Z296,(R Z4182 u84 84),(R (R Z7077 u74 74) u80 80),Z296⟩,⟨(R u71 Z1163 71),(R Z5158 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6538,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z497 12),Z4566,Z7244,(R u12 Z497 12)⟩,⟨(R u91 Z1391 91),(R Z5302 u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨Z3318,Z6726,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),Z4931,Z7498,(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5514,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2388 126),Z6180,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,Z6813,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z6978,Z88⟩,⟨Z1044,(R Z5077 u84 84),Z7799,Z1044⟩,⟨Z1859,(R (R Z5731 u109 109) u127 127),Z1859,Z1859⟩,⟨Z2657,Z6406,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z4275,(R Z7103 u74 74),(R u71 Z319 71)⟩,⟨Z1206,(R (R Z5183 u84 84) u117 117),Z1206,Z1206⟩,⟨Z2049,(R (R Z5851 u120 120) u127 127),Z2049,Z2049⟩,⟨(R u121 Z2961 121),Z6584,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4635 u109 109) u117 117),Z7283,(R u12 Z557 12)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5347,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2233,Z6052,Z2233,Z2233⟩,⟨Z3375,Z6748,Z3375,Z3375⟩⟩,⟨⟨Z782,(R Z4976 u120 120),Z7578,Z782⟩,⟨Z1732,(R (R Z5562 u109 109) u117 117),Z1732,Z1732⟩,⟨Z2426,Z6220,Z2426,Z2426⟩,⟨Z3611,Z6841,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4067,Z7024,(R (R Z188 u76 76) u84 84)⟩,⟨Z1088,(R Z5110 u84 84),Z1088,Z1088⟩,⟨Z1897,(R Z5771 u120 120),Z1897,Z1897⟩,⟨(R (R Z2744 u54 54) u61 61),Z6440,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u117 117),(R Z7146 u74 74),(R u7 Z341 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5225,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2086 57),(R Z5868 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6632,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z615,(R Z4691 u127 127),(R Z7407 u80 80),Z615⟩,⟨Z1557,Z5376,Z1557,Z1557⟩,⟨(R u12 Z2252 12),Z6100,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3447,Z6765,Z3447,Z3447⟩⟩,⟨⟨Z859,(R Z5008 u117 117),Z7645,Z859⟩,⟨Z1759,Z5601,Z1759,Z1759⟩,⟨Z2481,Z6292,Z2481,Z2481⟩,⟨Z3665,Z6871,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z6880,(R u1 Z6 1)⟩,⟨Z879,(R Z5017 u117 117),Z7688,Z879⟩,⟨Z1764,(R (R Z5628 u109 109) u117 117),Z1764,Z1764⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6304 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4091 u109 109),(R Z7040 u74 74),(R (R Z193 u76 76) u84 84)⟩,⟨Z1103,(R Z5117 u84 84),Z1103,Z1103⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5784 u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6456,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4448,(R Z7154 u74 74),(R u71 Z363 71)⟩,⟨Z1302,Z5237,Z1302,Z1302⟩,⟨(R u121 Z2112 121),Z5954,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6644,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z625,(R (R Z4719 u117 117) u127 127),(R Z7433 u80 80),Z625⟩,⟨(R Z1579 u27 27),(R Z5381 u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u12 Z2257 12),(R (R Z6112 u74 74) u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3470,Z6772,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R Z6900 u74 74),(R u65 Z26 65)⟩,⟨Z940,(R Z5038 u117 117),Z7737,Z940⟩,⟨(R Z1817 u103 103),(R Z5660 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6338 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z270,(R Z4154 u84 84),(R Z7063 u74 74),Z270⟩,⟨(R u7 Z1135 7),(R Z5138 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1962,(R (R Z5813 u117 117) u127 127),Z1962,Z1962⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6508,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4523 u109 109),(R Z7199 u80 80),(R u65 Z430 65)⟩,⟨(R u91 Z1375 91),Z5278,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2173,Z5988,Z2173,Z2173⟩,⟨Z3231,(R Z6713 u74 74),Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z4914 u84 84),(R Z7470 u80 80),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5409 u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2290 u76 76),(R Z6148 u74 74),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3524,Z6794,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R Z6937 u80 80),(R u1 Z42 1)⟩,⟨Z984,(R Z5064 u84 84),Z7769,Z984⟩,⟨Z1846,(R Z5698 u117 117),Z1846,Z1846⟩,⟨(R u116 Z2640 116),Z6376,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4201,(R Z7084 u74 74),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R (R Z5167 u84 84) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6552,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4591 u109 109),Z7254,(R Z541 u76 76)⟩,⟨(R u12 Z1406 12),(R Z5310 u120 120),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2217,Z6020,Z2217,Z2217⟩,⟨Z3324,(R Z6735 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z745 71),(R Z4944 u109 109),Z7522,(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5528 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,Z6194,Z2401,Z2401⟩,⟨Z3568,Z6822,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,Z6994,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R Z5082 u84 84),Z7827,Z1054⟩,⟨(R u116 Z1864 116),(R (R Z5749 u117 117) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2700 116),Z6418,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4291,(R Z7128 u74 74),(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2056,(R (R Z5857 u117 117) u120 120),Z2056,Z2056⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6602,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z562 12),(R (R Z4648 u109 109) u127 127),(R Z7294 u80 80),(R u12 Z562 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5352,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2239,Z6064,Z2239,Z2239⟩,⟨Z3386,Z6753,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z825 1),(R Z4987 u117 117),Z7591,(R u1 Z825 1)⟩,⟨Z1744,(R Z5577 u117 117),Z1744,Z1744⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6244,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3635,Z6850,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R Z6887 u74 74),(R u1 Z14 1)⟩,⟨Z908,(R Z5021 u109 109),Z7697,Z908⟩,⟨Z1779,(R Z5635 u120 120),Z1779,Z1779⟩,⟨(R u57 Z2512 57),(R Z6312 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4108 u117 117),(R Z7045 u74 74),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R Z5121 u84 84),Z1109,Z1109⟩,⟨Z1931,(R (R Z5792 u109 109) u117 117),Z1931,Z1931⟩,⟨Z2828,Z6472,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z370 71),(R Z4465 u127 127),(R Z7163 u74 74),(R u71 Z370 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5242,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z5962,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3120 u128 128),Z6656,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4726 u120 120) u127 127),(R Z7445 u80 80),(R Z647 u109 109)⟩,⟨(R u91 Z1585 91),(R Z5389 u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u12 Z2262 12),(R Z6120 u74 74),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3488,(R Z6779 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z6912,(R u65 Z30 65)⟩,⟨(R u91 Z954 91),(R Z5046 u127 127),Z7743,(R u91 Z954 91)⟩,⟨Z1822,Z5670,Z1822,Z1822⟩,⟨(R u116 Z2589 116),Z6350,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z289,(R Z4168 u84 84),(R (R Z7068 u74 74) u80 80),Z289⟩,⟨(R u7 Z1143 7),(R (R Z5149 u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,(R Z5818 u109 109),Z1969,Z1969⟩,⟨(R u64 Z2886 64),Z6516,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4542 u120 120),Z7211,(R u12 Z444 12)⟩,⟨(R u91 Z1381 91),(R Z5287 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2187 u74 74),Z5996,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6717,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z705,(R (R Z4920 u84 84) u127 127),(R Z7482 u80 80),Z705⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5415 u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2294 u76 76),(R Z6160 u74 74),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3531,Z6802,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,Z6950,(R u65 Z62 65)⟩,⟨Z1023,(R Z5068 u84 84),Z7778,Z1023⟩,⟨Z1851,(R (R Z5706 u120 120) u127 127),Z1851,Z1851⟩,⟨(R u116 Z2645 116),Z6386,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4226,(R Z7088 u74 74),(R u7 Z309 7)⟩,⟨Z1182,(R Z5172 u84 84),Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z5840 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6568,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4614,Z7261,(R u12 Z550 12)⟩,⟨(R u12 Z1411 12),(R Z5337 u120 120),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2222,(R Z6032 u74 74),Z2222,Z2222⟩,⟨Z3351,(R Z6740 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z751 71),(R Z4949 u120 120),Z7532,(R u71 Z751 71)⟩,⟨Z1713,(R Z5538 u117 117),Z1713,Z1713⟩,⟨Z2412,Z6204,Z2412,Z2412⟩,⟨Z3591,Z6829,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7002,Z141⟩,⟨(R Z1073 u117 117),(R Z5086 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1876,Z5754,Z1876,Z1876⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6426,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨Z334,Z4369,(R Z7132 u74 74),Z334⟩,⟨(R u57 Z1242 57),Z5195,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2074,(R (R Z5861 u120 120) u127 127),Z2074,Z2074⟩,⟨(R u57 Z3020 57),Z6610,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z566 12),Z4667,(R Z7302 u80 80),(R u12 Z566 12)⟩,⟨Z1490,Z5363,Z1490,Z1490⟩,⟨Z2243,Z6074,Z2243,Z2243⟩,⟨Z3425,Z6757,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),Z4993,Z7596,(R u65 Z845 65)⟩,⟨Z1752,(R (R Z5583 u117 117) u127 127),Z1752,Z1752⟩,⟨Z2459,Z6260,Z2459,Z2459⟩,⟨Z3647,Z6858,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R Z6891 u74 74),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z5028 u127 127),Z7705,(R Z913 u84 84)⟩,⟨Z1790,(R Z5643 u117 117),Z1790,Z1790⟩,⟨(R u121 Z2541 121),(R Z6320 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4124 u84 84),(R Z7050 u74 74),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R Z5125 u84 84),Z1121,Z1121⟩,⟨(R (R Z1948 u46 46) u54 54),Z5796,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2836,Z6492,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),Z4475,(R Z7188 u80 80),(R u1 Z392 1)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5249,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2151,(R Z5972 u80 80),Z2151,Z2151⟩,⟨(R u126 Z3204 126),Z6670,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,(R Z4730 u127 127),(R Z7456 u80 80),Z652⟩,⟨Z1611,(R (R Z5396 u109 109) u127 127),Z1611,Z1611⟩,⟨Z2273,(R Z6130 u74 74),Z2273,Z2273⟩,⟨Z3503,(R Z6785 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z6922,(R u65 Z34 65)⟩,⟨Z971,(R (R Z5053 u117 117) u127 127),Z7749,Z971⟩,⟨Z1829,Z5678,Z1829,Z1829⟩,⟨(R u116 Z2599 116),Z6360,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z293,(R (R Z4176 u84 84) u117 117),(R (R Z7073 u74 74) u80 80),Z293⟩,⟨(R u7 Z1149 7),(R Z5155 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1974,(R (R Z5825 u109 109) u120 120),Z1974,Z1974⟩,⟨(R u57 Z2939 57),Z6530,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,Z4555,Z7223,Z459⟩,⟨(R u91 Z1388 91),Z5292,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2196,Z6004,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6723,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4925,Z7491,(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5510,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6174 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,Z6808,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3809,Z6962,(R u65 Z68 65)⟩,⟨Z1034,(R (R Z5072 u84 84) u127 127),Z7791,Z1034⟩,⟨(R u116 Z1856 116),Z5723,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2649 116),Z6400,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4251 u127 127),(R Z7097 u74 74),(R u7 Z316 7)⟩,⟨Z1200,(R (R Z5180 u84 84) u120 120),Z1200,Z1200⟩,⟨Z2043,(R (R Z5847 u117 117) u120 120),Z2043,Z2043⟩,⟨(R u121 Z2958 121),Z6576,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z554 12),(R Z4627 u109 109),Z7274,(R u12 Z554 12)⟩,⟨(R u91 Z1424 91),(R Z5344 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2226,(R Z6044 u80 80),Z2226,Z2226⟩,⟨Z3359,(R Z6744 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z774,Z4968,Z7548,Z774⟩,⟨Z1725,(R Z5556 u120 120),Z1725,Z1725⟩,⟨Z2417,Z6214,Z2417,Z2417⟩,⟨Z3608,Z6836,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3903 u84 84),Z7006,(R u12 Z161 12)⟩,⟨Z1077,(R Z5105 u84 84),Z1077,Z1077⟩,⟨Z1893,(R Z5766 u109 109),Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),Z6434,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4390 u109 109),(R Z7140 u74 74),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R Z5207 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5865 u117 117) u127 127),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z3032 57),Z6620,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z603,(R Z4682 u120 120),Z7391,Z603⟩,⟨(R Z1498 u94 94),Z5373,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u12 Z2249 12),Z6084,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3439,Z6761,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z853 65),(R Z5001 u127 127),Z7601,(R u65 Z853 65)⟩,⟨Z1756,Z5591,Z1756,Z1756⟩,⟨(R u64 Z2464 64),Z6276,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3656,Z6865,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z6895 u74 74),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5033 u109 109) u120 120),Z7729,Z917⟩,⟨(R Z1813 u103 103),(R (R Z5649 u117 117) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2556 u117 117),(R Z6330 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z265,(R Z4143 u84 84),(R Z7057 u74 74),Z265⟩,⟨(R Z1127 u94 94),(R Z5129 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1954,(R Z5804 u120 120),Z1954,Z1954⟩,⟨Z2849,Z6500,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z405 1),(R Z4503 u120 120),(R Z7194 u80 80),(R u1 Z405 1)⟩,⟨(R u91 Z1370 91),(R Z5274 u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5980,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 Z3217 64),Z6688,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z663,(R Z4909 u84 84),(R Z7464 u80 80),Z663⟩,⟨(R u64 Z1616 64),(R Z5402 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2280,(R Z6138 u74 74),Z2280,Z2280⟩,⟨Z3512,(R Z6789 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,Z6927,(R u1 Z38 1)⟩,⟨Z976,(R Z5057 u84 84),Z7759,Z976⟩,⟨(R Z1842 u52 52),(R (R Z5686 u109 109) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2613,Z6368,Z2613,Z2613⟩⟩,⟨⟨Z297,(R Z4184 u84 84),(R (R Z7078 u74 74) u80 80),Z297⟩,⟨(R u71 Z1165 71),(R (R Z5161 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R (R Z5829 u109 109) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6542,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4567,Z7248,(R u12 Z500 12)⟩,⟨(R u91 Z1392 91),(R Z5303 u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨Z3319,(R Z6731 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),(R Z4933 u117 117),Z7506,(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5517 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2390 126),Z6184,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3551,Z6814,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,Z6983,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5078 u84 84),Z7808,Z1046⟩,⟨(R u116 Z1860 116),Z5736,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2658,Z6408,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z4278,(R Z7118 u74 74),(R u71 Z320 71)⟩,⟨Z1207,(R (R Z5184 u84 84) u120 120),Z1207,Z1207⟩,⟨Z2052,(R Z5852 u127 127),Z2052,Z2052⟩,⟨(R u121 Z2962 121),Z6586,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z4636 u109 109) u117 117),Z7284,(R u12 Z558 12)⟩,⟨Z1447,(R Z5348 u117 117),Z1447,Z1447⟩,⟨Z2234,Z6056,Z2234,Z2234⟩,⟨Z3380,(R Z6749 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z811,(R Z4978 u127 127),Z7584,Z811⟩,⟨Z1734,(R (R Z5563 u109 109) u120 120),Z1734,Z1734⟩,⟨Z2427,Z6224,Z2427,Z2427⟩,⟨Z3613,Z6842,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4069,Z7030,(R Z189 u76 76)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5111 u84 84) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),Z5772,(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R Z2745 u61 61),Z6446,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4411 u120 120),(R Z7147 u74 74),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R (R Z5869 u117 117) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z6634,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z618,(R Z4699 u120 120),(R Z7412 u80 80),Z618⟩,⟨Z1568,Z5377,Z1568,Z1568⟩,⟨Z2253,(R Z6102 u74 74),Z2253,Z2253⟩,⟨Z3454,Z6766,Z3454,Z3454⟩⟩,⟨⟨Z864,(R Z5013 u109 109),Z7656,Z864⟩,⟨Z1760,(R Z5614 u120 120),Z1760,Z1760⟩,⟨Z2485,(R Z6294 u80 80),Z2485,Z2485⟩,⟨Z3671,Z6874,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z6884 u74 74),(R u1 Z7 1)⟩,⟨Z882,(R Z5018 u120 120),Z7689,Z882⟩,⟨Z1765,(R (R Z5629 u109 109) u120 120),Z1765,Z1765⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6306 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨Z194,(R Z4092 u109 109),(R Z7042 u74 74),Z194⟩,⟨Z1105,(R Z5118 u84 84),Z1105,Z1105⟩,⟨Z1924,(R Z5786 u120 120),Z1924,Z1924⟩,⟨Z2825,Z6460,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),(R Z4458 u120 120),(R Z7155 u74 74),(R u71 Z364 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5238,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5956,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3105 116),Z6650,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z628,(R (R Z4720 u117 117) u127 127),(R Z7435 u80 80),Z628⟩,⟨(R u91 Z1580 91),(R Z5382 u109 109),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u12 Z2258 12),(R Z6114 u74 74),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3471,Z6773,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z6908,(R u65 Z27 65)⟩,⟨(R Z941 u27 27),(R Z5039 u120 120),Z7740,(R Z941 u27 27)⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6340 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z271,(R Z4162 u84 84),(R Z7064 u74 74),Z271⟩,⟨(R u7 Z1137 7),(R Z5142 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R Z5814 u120 120),Z1963,Z1963⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z6510,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4530,(R Z7201 u80 80),(R u65 Z431 65)⟩,⟨(R u91 Z1377 91),Z5279,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2183,Z5990,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6714,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4915 u84 84),(R Z7471 u80 80),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5411 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2291 u76 76),(R Z6150 u74 74),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3527,Z6795,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R Z6939 u80 80),(R u1 Z43 1)⟩,⟨Z987,(R (R Z5065 u84 84) u109 109),Z7771,Z987⟩,⟨(R u116 Z1847 116),(R Z5701 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2642 116),Z6378,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4210,(R Z7085 u74 74),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R (R Z5835 u109 109) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6554,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4594,Z7257,(R u12 Z547 12)⟩,⟨(R u12 Z1408 12),(R (R Z5311 u120 120) u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2219,Z6026,Z2219,Z2219⟩,⟨Z3325,(R Z6737 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z746 71),Z4946,Z7523,(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5529 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2402,Z6196,Z2402,Z2402⟩,⟨Z3569,Z6823,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,Z6995,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R Z5083 u84 84),Z7831,Z1060⟩,⟨Z1866,(R Z5750 u120 120),Z1866,Z1866⟩,⟨(R u116 Z2706 116),Z6420,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4303 u120 120),(R Z7129 u74 74),(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5190 u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2067,(R Z5858 u117 117),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6604,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z563 12),Z4650,(R Z7297 u80 80),(R u12 Z563 12)⟩,⟨Z1484,Z5353,Z1484,Z1484⟩,⟨Z2240,Z6066,Z2240,Z2240⟩,⟨Z3388,Z6754,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z827 1),(R Z4988 u120 120),Z7592,(R u1 Z827 1)⟩,⟨Z1746,(R Z5578 u120 120),Z1746,Z1746⟩,⟨(R (R Z2452 u103 103) u127 127),Z6248,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3642,Z6851,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R Z6888 u74 74),(R u1 Z15 1)⟩,⟨Z909,Z5022,Z7698,Z909⟩,⟨Z1787,(R Z5637 u127 127),Z1787,Z1787⟩,⟨(R u57 Z2515 57),(R Z6314 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4113,(R Z7046 u74 74),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R Z5122 u84 84),Z1112,Z1112⟩,⟨Z1937,(R (R Z5793 u109 109) u120 120),Z1937,Z1937⟩,⟨Z2830,Z6476,Z2830,Z2830⟩⟩,⟨⟨(R Z386 u80 80),(R Z4466 u127 127),(R Z7166 u74 74),(R Z386 u80 80)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5244 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2131 u109 109),Z5964,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6658,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4727 u120 120) u127 127),(R Z7446 u80 80),(R Z649 u109 109)⟩,⟨(R u91 Z1591 91),(R Z5390 u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2269,(R Z6124 u74 74),Z2269,Z2269⟩,⟨Z3498,(R Z6780 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z6913,(R u65 Z31 65)⟩,⟨(R u91 Z958 91),(R Z5047 u117 117),Z7745,(R u91 Z958 91)⟩,⟨Z1823,(R Z5671 u127 127),Z1823,Z1823⟩,⟨(R u116 Z2590 116),Z6352,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z290,(R Z4171 u84 84),(R (R Z7069 u74 74) u80 80),Z290⟩,⟨(R u7 Z1145 7),(R Z5150 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1971,(R (R Z5819 u109 109) u117 117),Z1971,Z1971⟩,⟨(R u64 Z2887 64),Z6518,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4543 u120 120),Z7217,(R u12 Z452 12)⟩,⟨(R u91 Z1384 91),(R (R Z5288 u109 109) u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2188 u74 74),Z5998,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6719,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4921,(R Z7483 u80 80),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z5416 u120 120) u127 127),Z1659,Z1659⟩,⟨Z2310,(R Z6166 u74 74),Z2310,Z2310⟩,⟨Z3533,Z6803,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,Z6953,(R u65 Z64 65)⟩,⟨Z1024,(R (R Z5069 u84 84) u117 117),Z7783,Z1024⟩,⟨(R u116 Z1852 116),(R Z5707 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2646 116),Z6390,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4231,(R Z7090 u74 74),(R u7 Z310 7)⟩,⟨Z1193,(R (R Z5175 u84 84) u120 120),Z1193,Z1193⟩,⟨Z2030,(R Z5842 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6570,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4618 u127 127),Z7266,(R u12 Z551 12)⟩,⟨(R u12 Z1413 12),Z5340,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2223,Z6034,Z2223,Z2223⟩,⟨Z3352,(R Z6741 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R Z754 u80 80),Z4950,Z7534,(R Z754 u80 80)⟩,⟨Z1720,(R Z5539 u120 120),Z1720,Z1720⟩,⟨Z2413,Z6206,Z2413,Z2413⟩,⟨Z3594,Z6831,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3868,Z7003,(R u12 Z152 12)⟩,⟨(R Z1074 u117 117),(R (R Z5087 u84 84) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1879,(R Z5758 u120 120),Z1879,Z1879⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6428,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4375,(R Z7134 u74 74),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5201,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5862 u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z3021 57),Z6612,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4669 u127 127),Z7354,(R u12 Z569 12)⟩,⟨(R Z1495 u94 94),Z5366,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2244,Z6076,Z2244,Z2244⟩,⟨Z3427,Z6758,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z847 65),(R Z4994 u109 109),Z7597,(R u65 Z847 65)⟩,⟨Z1753,(R Z5584 u120 120),Z1753,Z1753⟩,⟨Z2461,Z6264,Z2461,Z2461⟩,⟨Z3649,Z6859,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R Z6892 u74 74),(R u65 Z19 65)⟩,⟨(R Z914 u84 84),(R Z5029 u109 109),Z7708,(R Z914 u84 84)⟩,⟨Z1791,(R Z5644 u120 120),Z1791,Z1791⟩,⟨(R u121 Z2542 121),(R Z6322 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4128 u84 84),(R Z7054 u74 74),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5126 u84 84) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5799 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2839,Z6494,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z395 1),Z4478,(R Z7191 u80 80),(R u1 Z395 1)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5255 u120 120),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5974,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6672,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z653,(R Z4731 u127 127),(R Z7457 u80 80),Z653⟩,⟨Z1612,Z5397,Z1612,Z1612⟩,⟨Z2274,(R Z6132 u74 74),Z2274,Z2274⟩,⟨Z3505,(R Z6786 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z6923,Z35⟩,⟨Z972,(R Z5054 u120 120),Z7751,Z972⟩,⟨Z1831,(R Z5679 u127 127),Z1831,Z1831⟩,⟨(R u116 Z2602 116),Z6362,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z294,(R (R Z4179 u84 84) u120 120),(R (R Z7074 u74 74) u80 80),Z294⟩,⟨(R u71 Z1158 71),(R (R Z5156 u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1975,(R Z5826 u109 109),Z1975,Z1975⟩,⟨(R u57 Z2940 57),Z6532,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z465,(R Z4559 u109 109),Z7237,Z465⟩,⟨(R u91 Z1389 91),(R Z5300 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2198,Z6006,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6724,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4928,Z7496,(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5512,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6176 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,Z6810,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,Z6965,(R u65 Z71 65)⟩,⟨Z1038,(R Z5075 u84 84),Z7793,Z1038⟩,⟨Z1857,(R Z5724 u127 127),Z1857,Z1857⟩,⟨Z2652,Z6402,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),Z4264,(R Z7098 u74 74),(R u7 Z317 7)⟩,⟨Z1203,(R Z5181 u84 84),Z1203,Z1203⟩,⟨Z2044,(R (R Z5849 u117 117) u127 127),Z2044,Z2044⟩,⟨(R u121 Z2959 121),Z6580,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4630 u109 109),Z7275,(R u12 Z555 12)⟩,⟨(R u91 Z1427 91),Z5345,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2228,Z6048,Z2228,Z2228⟩,⟨Z3372,(R Z6745 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z775 12),(R Z4971 u109 109),Z7557,(R u12 Z775 12)⟩,⟨Z1726,(R Z5559 u109 109),Z1726,Z1726⟩,⟨Z2423,Z6216,Z2423,Z2423⟩,⟨Z3609,Z6839,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z164,Z3947,Z7017,Z164⟩,⟨Z1079,(R Z5106 u84 84),Z1079,Z1079⟩,⟨Z1894,(R (R Z5767 u109 109) u127 127),Z1894,Z1894⟩,⟨(R (R Z2741 u54 54) u61 61),Z6436,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4391 u109 109),(R Z7141 u74 74),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5222,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5866 u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z3046 121),Z6626,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,(R Z4683 u120 120),(R Z7398 u80 80),Z606⟩,⟨Z1499,(R Z5374 u109 109),Z1499,Z1499⟩,⟨Z2250,Z6092,Z2250,Z2250⟩,⟨Z3441,Z6763,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z854 65),Z5002,Z7626,(R u65 Z854 65)⟩,⟨Z1757,(R Z5595 u120 120),Z1757,Z1757⟩,⟨Z2472,Z6280,Z2472,Z2472⟩,⟨Z3658,Z6866,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R Z6896 u74 74),(R u65 Z23 65)⟩,⟨Z921,(R Z5034 u109 109),Z7733,Z921⟩,⟨(R Z1814 u103 103),(R Z5650 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2560,(R Z6332 u80 80),Z2560,Z2560⟩⟩,⟨⟨Z267,(R Z4144 u84 84),(R Z7058 u74 74),Z267⟩,⟨(R Z1128 u94 94),(R Z5132 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1956,Z5805,Z1956,Z1956⟩,⟨Z2850,Z6502,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z424 65),Z4515,(R Z7195 u80 80),(R u65 Z424 65)⟩,⟨(R u91 Z1372 91),Z5275,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2163,Z5982,Z2163,Z2163⟩,⟨(R u64 Z3219 64),Z6698,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4910 u84 84),(R Z7465 u80 80),(R (R Z675 u30 30) u46 46)⟩,⟨Z1623,(R Z5405 u120 120),Z1623,Z1623⟩,⟨Z2282,(R Z6140 u74 74),Z2282,Z2282⟩,⟨Z3517,(R Z6790 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R Z6932 u80 80),(R u1 Z39 1)⟩,⟨Z978,(R Z5059 u84 84),Z7760,Z978⟩,⟨(R Z1843 u52 52),(R Z5690 u120 120),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2632,Z6370,Z2632,Z2632⟩⟩,⟨⟨Z298,(R (R Z4187 u84 84) u127 127),(R (R Z7079 u74 74) u80 80),Z298⟩,⟨(R u71 Z1167 71),(R (R Z5162 u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R (R Z5831 u109 109) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6544,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4579 u120 120),Z7249,(R Z519 u27 27)⟩,⟨(R u91 Z1393 91),(R Z5304 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2210,Z6014,Z2210,Z2210⟩,⟨Z3320,(R Z6732 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z723 7),(R Z4936 u127 127),Z7508,(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5518 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2391 126),Z6188,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,Z6815,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,Z6986,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5079 u84 84),Z7822,Z1047⟩,⟨(R u116 Z1861 116),(R Z5737 u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2665,Z6410,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z4279,(R Z7119 u74 74),(R u71 Z321 71)⟩,⟨Z1210,(R (R Z5186 u84 84) u127 127),Z1210,Z1210⟩,⟨Z2053,(R Z5853 u117 117),Z2053,Z2053⟩,⟨(R u121 Z2963 121),Z6588,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4639 u109 109) u120 120),Z7287,(R u12 Z559 12)⟩,⟨Z1461,(R Z5349 u120 120),Z1461,Z1461⟩,⟨Z2236,Z6058,Z2236,Z2236⟩,⟨Z3382,Z6750,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),Z4979,Z7585,(R u1 Z814 1)⟩,⟨Z1735,(R (R Z5565 u109 109) u127 127),Z1735,Z1735⟩,⟨Z2434,Z6232,Z2434,Z2434⟩,⟨Z3620,Z6843,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4079,(R Z7037 u74 74),(R Z190 u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5112 u84 84) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5773 u127 127),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u126 Z2815 126),Z6448,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4418 u127 127),(R Z7148 u74 74),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5227 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6636,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z620,(R Z4706 u127 127),(R Z7413 u80 80),Z620⟩,⟨(R Z1574 u27 27),(R Z5378 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2254,(R Z6104 u74 74),Z2254,Z2254⟩,⟨Z3456,Z6767,Z3456,Z3456⟩⟩,⟨⟨Z869,Z5014,Z7674,Z869⟩,⟨Z1761,(R Z5616 u127 127),Z1761,Z1761⟩,⟨Z2491,(R Z6296 u80 80),Z2491,Z2491⟩,⟨Z3674,Z6875,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39734 ok39734)
