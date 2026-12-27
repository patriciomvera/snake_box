import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s38048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 3422871587) (lf 8412535047308448284716) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172896167501956) (lf 16643981402) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 129757741859012) (lf 828759099197227040) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 774704907479523460) (lf 3473789) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686315) (lf 7527172402059630149686) (lf 11879686315) (lf 11879686315)) (node (lf 990904631520952460) (lf 1130525561656688652) (lf 990904631520952460) (lf 990904631520952460)) (lf 15906726093)) (node (node (lf 14295474325) (lf 918820091930968092) (lf 14295474325) (lf 14295474325)) (node (lf 1466517) (lf 8855401031261475225664) (lf 1466517) (lf 1466517)) (node (lf 14564384979) (lf 138001058758704) (lf 14564384979) (lf 14564384979)) (lf 958549)) (node (node (lf 18143888187405) (lf 918839882200645672) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 8634085144969901506636) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820701) (lf 7231790286609372577804) (lf 6241820701) (lf 6241820701)) (lf 3162383))) (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 15369347205) (lf 8265042159511796252716) (lf 15369347205) (lf 15369347205)) (node (lf 5973286981) (lf 9150639028225121796196) (lf 5973286981) (lf 5973286981)) (node (lf 8121098343) (lf 828759099599880230) (lf 8121098343) (lf 8121098343))) (node (node (lf 1433759) (lf 1117015860944044043) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 8855446061760190873654) (lf 7449468967) (lf 7449468967)) (node (lf 1958095) (lf 1130494776001740822) (lf 1958095) (lf 1958095)) (lf 110620845065368920025317422)) (node (node (lf 118209782145171) (lf 9150548916650155622428) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 8265060189303468556360) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 1130534361105285182) (lf 53332287348809) (lf 53332287348809)) (lf 140754200477880)) (node (node (lf 1302559) (lf 1080973869248479272) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 8412679184486756958292) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913153249393488019486) (lf 7969849200743446724620) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326231))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 100067236438178) (lf 9150539918246993887276) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829040083011) (lf 138000118751274) (lf 58829040083011) (lf 58829040083011)) (node (lf 13282160192310947151912) (lf 8191210146121038413866) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 10805715085) (lf 7084324429206577840156) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605737) (lf 12885426234) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1130514567479771162) (lf 6107603027) (lf 6107603027)) (lf 1974385)) (node (node (lf 14564139157) (lf 9150638988642703196188) (lf 14564139157) (lf 14564139157)) (node (lf 9076653868811560468630) (lf 1117002666804461640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043081) (lf 7969669054559328321544) (lf 136903762043081) (lf 136903762043081)) (lf 140754267504860)) (node (node (lf 12819095707) (lf 1080980466318344232) (lf 12819095707) (lf 12819095707)) (node (lf 1663171) (lf 125358553464916) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517664) (lf 7010456384819777716246) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260711))) (node (node (node (lf 109960827576452) (lf 3482023) (lf 109960827576452) (lf 109960827576452)) (node (lf 90068884532267569981440010) (lf 8855491092258906521644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1130522262853320712) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1071961177267748926) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 7379562406379015110684) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 15301640250) (lf 132504104607917) (lf 132504104607917)) (node (lf 117112149942421) (lf 138001058676774) (lf 117112149942421) (lf 117112149942421)) (lf 974899)) (node (node (lf 85231410240267290920763402) (lf 954863182198259752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575931) (lf 9150666034429723279432) (lf 4362575931) (lf 4362575931)) (node (lf 52232909905995) (lf 972878683709308936) (lf 52232909905995) (lf 52232909905995)) (lf 3318163)) (node (node (lf 12953329823) (lf 1117015860944044072) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311491) (lf 125358687682646) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 8191327228716233981974) (lf 15504023779) (lf 15504023779)) (lf 3424567)))) (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 94564040261676) (lf 1466531) (lf 1466531)) (node (lf 15503843529) (lf 8855473106447699329120) (lf 15503843529) (lf 15503843529)) (node (lf 65428391780391) (lf 972878685319921696) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 918828892453707908) (lf 864776894657298439) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906250925) (lf 109963377180726) (lf 15906250925) (lf 15906250925)) (node (lf 1062970472097415308) (lf 1130491477332590612) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16175177901)) (node (node (lf 10537312389) (lf 8855355975473992138780) (lf 10537312389) (lf 10537312389)) (node (lf 34638307680295) (lf 8486511185782886891584) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384919) (lf 1130522265537675312) (lf 14564384919) (lf 14564384919)) (lf 8121147447)) (node (node (lf 85837127663780156267462668) (lf 1053947873035026472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864796144030826654) (lf 8634103159368411021388) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101304989) (lf 8781316788803793485836) (lf 15101304989) (lf 15101304989)) (lf 3293455))) (node (node (node (lf 106663500726404) (lf 3473749) (lf 106663500726404) (lf 106663500726404)) (node (lf 30239321546787) (lf 109962706092076) (lf 30239321546787) (lf 30239321546787)) (node (lf 4899512329) (lf 136354743648356) (lf 4899512329) (lf 4899512329)) (node (lf 8121016361) (lf 972878685722574886) (lf 8121016361) (lf 8121016361))) (node (node (lf 1187857) (lf 774704900767809564) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 125356540198966) (lf 12819243183) (lf 12819243183)) (node (lf 7583948873) (lf 1130507970141470742) (lf 7583948873) (lf 7583948873)) (lf 132507192090855)) (node (node (lf 12416376981) (lf 1080949679992815644) (lf 12416376981) (lf 12416376981)) (node (lf 105015642841255) (lf 112163608428616) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 1130525565817438282) (lf 66526963769429) (lf 66526963769429)) (lf 2056315)) (node (node (lf 6375612447) (lf 963882476215304232) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231119024) (lf 117661971955796) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123160269340878) (lf 828747003763834900) (lf 123160269340878) (lf 123160269340878)) (lf 3277083))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652258) (lf 9150548925446248644652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 138004682154094) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 909828291610361904) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 11879587985) (lf 9150359765465805717532) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 1080980466318344250) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916691) (lf 1130496975696117792) (lf 14295916691) (lf 14295916691)) (lf 7584210993)) (node (node (lf 14564139145) (lf 94561892663336) (lf 14564139145) (lf 14564139145)) (node (lf 12953526455) (lf 123158724870216) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 828753600028393480) (lf 15101272277) (lf 15101272277)) (lf 17248952545)) (node (node (lf 14966841503) (lf 1035945568885194792) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 9150639019429028773972) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 828753600967917590) (lf 141302345490593) (lf 141302345490593)) (lf 3195179))) (node (node (node (lf 614411) (lf 3375481) (lf 614411) (lf 614411)) (node (lf 95669055742114) (lf 131952938975276) (lf 95669055742114) (lf 95669055742114)) (node (lf 42336231399437) (lf 666609718919331852) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194667) (lf 1071978769453793374) (lf 7584194667) (lf 7584194667))) (node (node (lf 7748434236364146507923) (lf 8855301932278463594524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564880044) (lf 16107044922) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990910679573217476) (lf 1130525563401519142) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023651)) (node (node (lf 87421711769747) (lf 1026920777309929512) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362575901) (lf 8265096220299510841420) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608357357961290) (lf 8191237149027105013768) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178761)) (node (node (lf 12953329821) (lf 1080989262411497512) (lf 12953329821) (lf 12953329821)) (node (lf 112713432342661) (lf 9150666042126304673878) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772475619) (lf 7010483408616565243930) (lf 15772475619) (lf 15772475619)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3260747) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 11543199788) (lf 15235080355) (lf 15235080355)) (node (lf 15503909059) (lf 128657893703776) (lf 15503909059) (lf 15503909059)) (node (lf 135805726941351) (lf 7969876233336327274528) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 864791188308672523) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 112162400469046) (lf 3288719403) (lf 3288719403)) (node (lf 909391) (lf 138001058529300) (lf 909391) (lf 909391)) (lf 8855504637150434525356)) (node (node (lf 10256777031044682629126) (lf 954848888949997596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65425170161703) (lf 8855473088855513284672) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967038103) (lf 138002266783818) (lf 14967038103) (lf 14967038103)) (lf 16712130775)) (node (node (lf 88521223348365) (lf 918844280247222312) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356260897) (lf 8855473095452583051340) (lf 35738356260897) (lf 35738356260897)) (node (lf 1008927826794610844) (lf 7969687071156861091852) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 8633995055385167888428) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286921) (lf 136354877866086) (lf 5973286921) (lf 5973286921)) (node (lf 7584129065) (lf 8191237165519779430438) (lf 7584129065) (lf 7584129065))) (node (node (lf 139277) (lf 918820090991149084) (lf 139277) (lf 139277)) (node (lf 16040452267) (lf 131953610063926) (lf 16040452267) (lf 16040452267)) (node (lf 7584096333) (lf 1130534358420930582) (lf 7584096333) (lf 7584096333)) (lf 132507192058031)) (node (node (lf 14563942551) (lf 8855446047466539712540) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322663) (lf 8634031099575349706824) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900403601495457864) (lf 1130534363252768862) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2056427)) (node (node (lf 4228112407) (lf 1080976068271767592) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 8412724220483030745172) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 7010483405318030360596) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3178785))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 123156845821996) (lf 3288670217) (lf 3288670217)) (node (lf 113813212455107) (lf 1130488177992351752) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 7969849220534656024624) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 864776894657544220) (lf 1812111379) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 1117010363385823290) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 1130514567882424352) (lf 1744981) (lf 1744981)) (lf 141303419363505)) (node (node (lf 972878684649324680) (lf 963864884028997672) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711688377) (lf 9150611991234194735176) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 7231889363602151653384) (lf 136904298930377) (lf 136904298930377)) (lf 3162371)) (node (node (lf 53330676293661) (lf 14362001448) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926090784102505085681668) (lf 14362034262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714764448) (lf 7010555464011580047382) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326251))) (node (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128654538793122) (lf 100061598400566) (lf 128654538793122) (lf 128654538793122)) (node (lf 5167947789) (lf 1130491476795719692) (lf 5167947789) (lf 5167947789)) (node (lf 7584194661) (lf 8781650082664010203198) (lf 7584194661) (lf 7584194661))) (node (node (lf 1243039678052057092) (lf 7822320292945868685340) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1080969475564863632) (lf 8265060184905422045248) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 990910679573102740) (lf 1130507971483648042) (lf 990910679573102740) (lf 990910679573102740)) (lf 2056403)) (node (node (lf 10470252690) (lf 1116992771199516712) (lf 10470252690) (lf 10470252690)) (node (lf 35738356244527) (lf 8265105227498765598796) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321755) (lf 5534689831825006821388) (lf 6510321755) (lf 6510321755)) (lf 3293449)) (node (node (lf 123708011454621) (lf 1080990361923141672) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377247941) (lf 1080987063388209242) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 7969786158045244817434) (lf 15772442787) (lf 15772442787)) (lf 3277119)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 15369347235) (lf 9150449846254446313516) (lf 15369347235) (lf 15369347235)) (node (lf 126458200129730) (lf 8855473108646722584676) (lf 126458200129730) (lf 126458200129730)) (node (lf 7584145509) (lf 8191327234213792120864) (lf 7584145509) (lf 7584145509))) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8855401025763917086774) (lf 3154468903) (lf 3154468903)) (node (lf 1695947) (lf 1130525562193559572) (lf 1695947) (lf 1695947)) (lf 62129856929839)) (node (node (lf 12282159251) (lf 8634031075386093895708) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 9150666030031676768320) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1130511271360757822) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 990879889489084564) (lf 1008916274136809512) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1441187618913386528) (lf 128656551526476) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690001999) (lf 828753600296828940) (lf 53332690001999) (lf 53332690001999)) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3342681) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 7896161321232462676012) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119310502109321) (lf 136355548954736) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121098313) (lf 909828291207708714) (lf 8121098313) (lf 8121098313))) (node (node (lf 3288604689) (lf 1053928081825529884) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1026926274868150330) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473472877428752) (lf 1130500273828397082) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 1080995317913796782)) (node (node (lf 10805747849) (lf 125354795368476) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651925158) (lf 8634040106774604464200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 7969624018563054534664) (lf 119311441764553) (lf 119311441764553)) (lf 2056413)) (node (node (lf 10805829783) (lf 1008922871206674472) (lf 10805829783) (lf 10805829783)) (node (lf 1614019) (lf 9150593983432754987092) (lf 1614019) (lf 1614019)) (node (lf 53332690018337) (lf 7969849205141493235732) (lf 53332690018337) (lf 53332690018337)) (lf 3326241))) (node (node (node (lf 79791760605864921497911300) (lf 3260783) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 125355869110316) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053955576194228418) (lf 1130500272620437512) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407411765419) (lf 882809992917844030) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403094675) (lf 1053928081825677340) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 131948912263226) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632852) (lf 1130496976098770982) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153054011731837104)) (node (node (lf 50029725442067) (lf 11543085096) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576115739) (lf 126457259802696) (lf 34638576115739) (lf 34638576115739)) (node (lf 9150593986187843240136) (lf 7969786148149640167432) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3227907)) (node (node (lf 10625756967207516225552) (lf 1026943867054456872) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112713432342723) (lf 9150593984532266614870) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214430691488) (lf 1071957876451164182) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3244337))) (node (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416811) (lf 1080963973643714614) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 1130500272888872972) (lf 130305886871693) (lf 130305886871693)) (lf 7315693613)) (node (node (lf 117108525670547) (lf 9150485866255372320796) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 8855392024062220468288) (lf 1466515) (lf 1466515)) (node (lf 52232641470487) (lf 1130525563669954602) (lf 52232641470487) (lf 52232641470487)) (lf 1728691)) (node (node (lf 18143888236557) (lf 117653516009512) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 1080976068271882316) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321749) (lf 6272559594774731063308) (lf 6510321749) (lf 6510321749)) (lf 3244301)) (node (node (lf 123708011454609) (lf 15704342568) (lf 123708011454609) (lf 123708011454609)) (node (lf 7822338331541218279556) (lf 1080992560946430042) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806341) (lf 7969903251635556663322) (lf 6778806341) (lf 6778806341)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 6644097059) (lf 100067101294636) (lf 6644097059) (lf 6644097059)) (node (lf 14430052547) (lf 8855464099248444571744) (lf 14430052547) (lf 14430052547)) (node (lf 1892455) (lf 7969786161343779700768) (lf 1892455) (lf 1892455))) (node (node (lf 918820095555379332) (lf 3506557) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390292621) (lf 7896107283534492270646) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 1130534357749841932) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15906726061)) (node (node (lf 1220741) (lf 8265060165114212745244) (lf 1220741) (lf 1220741)) (node (lf 1515669) (lf 117660629778496) (lf 1515669) (lf 1515669)) (node (lf 14967054551) (lf 855780694075883568) (lf 14967054551) (lf 14967054551)) (lf 2023543)) (node (node (lf 33537319477269) (lf 954868679756480552) (lf 33537319477269) (lf 33537319477269)) (node (lf 105565935550638) (lf 8855446073854818779212) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241755165) (lf 7453151215494289850380) (lf 6241755165) (lf 6241755165)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 1876101) (lf 8633977040986658373676) (lf 1876101) (lf 1876101)) (node (lf 598085) (lf 128658162139236) (lf 598085) (lf 598085)) (node (lf 7584145481) (lf 855785095410728998) (lf 7584145481) (lf 7584145481))) (node (node (lf 1695903) (lf 1080989262411497479) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 123157516910646) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1130496975025029142) (lf 16040845519) (lf 16040845519)) (lf 13503521126143666798638)) (node (node (lf 963870386419851410) (lf 117658213859356) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717107859607) (lf 8633995070778330677320) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 1130514570298343492) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315055288)) (node (node (lf 2214846491) (lf 1117002666804314152) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 8634040113371674230868) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913148743045081579550) (lf 7969903243938975268876) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162395))) (node (node (node (lf 1155205) (lf 3162463) (lf 1155205) (lf 1155205)) (node (lf 126455515504802) (lf 116559775957036) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979623499) (lf 138001460928574) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605658472488) (lf 7969903260431649685546) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 11879456909) (lf 7379472334386467536924) (lf 11879456909) (lf 11879456909)) (node (lf 26941055115281) (lf 13422362682) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107619411) (lf 1130525562596212762) (lf 6107619411) (lf 6107619411)) (lf 62129856946225)) (node (node (lf 12416458889) (lf 128653330300956) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 13422510152) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 828747002958528520) (lf 14564384969) (lf 14564384969)) (lf 17249018097)) (node (node (lf 14966579355) (lf 1117009263874179112) (lf 14966579355) (lf 14966579355)) (node (lf 1728707) (lf 8855473099850629562452) (lf 1728707) (lf 1728707)) (node (lf 123710025212121) (lf 828750302432985110) (lf 123710025212121) (lf 123710025212121)) (lf 3309863))) (node (node (node (lf 106507) (lf 3359091) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 9150638997438796218412) (lf 129204361732267) (lf 129204361732267)) (node (lf 5167996997) (lf 1130525561388253192) (lf 5167996997) (lf 5167996997)) (node (lf 9224435015574619766954) (lf 972885284000301124) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14161207443) (lf 864776896402423836) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 15435874362) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237829) (lf 1130507971215212582) (lf 121510599237829) (lf 121510599237829)) (lf 1007699)) (node (node (lf 85232590831888008332066826) (lf 963870381587218472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124077) (lf 131954818023496) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 999900281473581064) (lf 52232909905947) (lf 52232909905947)) (lf 3350935)) (node (node (lf 15100813471) (lf 15033172008) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182403) (lf 8855473100950141190230) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 8781623039076013375510) (lf 15772459235) (lf 15772459235)) (lf 3522871)))) (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (node (lf 1859747) (lf 1026915279751823404) (lf 1859747) (lf 1859747)) (node (lf 15503909065) (lf 126458870415456) (lf 15503909065) (lf 15503909065)) (node (lf 16040911075) (lf 1071957877122252832) (lf 16040911075) (lf 16040911075))) (node (node (lf 253969) (lf 131948911853575) (lf 253969) (lf 253969)) (node (lf 15906218125) (lf 7822338321638029361206) (lf 15906218125) (lf 15906218125)) (node (lf 1695823) (lf 1130494775867523092) (lf 1695823) (lf 1695823)) (lf 15906676941)) (node (node (lf 14295474325) (lf 9150503880653881835548) (lf 14295474325) (lf 14295474325)) (node (lf 34638307680279) (lf 123158187999296) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967038163) (lf 1130525564072607792) (lf 14967038163) (lf 14967038163)) (lf 7986798647)) (node (node (lf 88521223397525) (lf 1080969471201902632) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015575691422) (lf 8855464088253328293964) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832804045) (lf 6272586616372495335436) (lf 14832804045) (lf 14832804045)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 7822338316140471222316) (lf 30239724216359) (lf 30239724216359)) (node (lf 729161) (lf 8855491124144743727206) (lf 729161) (lf 729161)) (node (lf 6912811049) (lf 999900283486847014) (lf 6912811049) (lf 6912811049))) (node (node (lf 1140957193) (lf 819740897712603164) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8855473083357955145782) (lf 16040468655) (lf 16040468655)) (node (lf 7584096335) (lf 1130514567211335702) (lf 7584096335) (lf 7584096335)) (lf 132507192090831)) (node (node (lf 14563860629) (lf 10469720092) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841239) (lf 7896161336625625464904) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 1130534361910591562) (lf 66526426865737) (lf 66526426865737)) (lf 1007723)) (node (node (lf 2080595991) (lf 112156226453544) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231119008) (lf 1008922871206723668) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1008928926440472734) (lf 7010456383720266088468) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293467))) (node (node (node (lf 1613957) (lf 3440993) (lf 1613957) (lf 1613957)) (node (lf 26940786663433) (lf 11543461932) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1130480481410842632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564976683) (lf 972878686393663536) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 792721505079361672) (lf 7527091322972686172188) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35737416572945) (lf 1117009263874179130) (lf 35737416572945) (lf 35737416572945)) (node (lf 14430134467) (lf 1130500274231050272) (lf 14430134467) (lf 14430134467)) (lf 925805)) (node (node (lf 828750302433935496) (lf 864785690750451752) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136902151184567) (lf 8486529204579442917448) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026697) (lf 7231871349203642138632) (lf 136903762026697) (lf 136903762026697)) (lf 17248952513)) (node (node (lf 8191210140627843104918) (lf 1053959967663112232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 9150666041026793046100) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 7231871356900223533078) (lf 123709890961569) (lf 123709890961569)) (lf 3244331))) (node (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 1053937981860438178) (lf 136350985551916) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 51132458688525) (lf 1130484879725854732) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742821) (lf 8191264200311683235902) (lf 7315742821) (lf 7315742821))) (node (node (lf 1220629) (lf 9150449837458353291292) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 16643981370) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990910679573217428) (lf 1130534359494672422) (lf 990910679573217428) (lf 990910679573217428)) (lf 2023635)) (node (node (lf 86871888846994) (lf 1035927976698888232) (lf 86871888846994) (lf 86871888846994)) (node (lf 4094009373) (lf 8634031101774372962380) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 7969903241739952013320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211529)) (node (node (lf 15100813469) (lf 1117018059967332392) (lf 15100813469) (lf 15100813469)) (node (lf 125908377215173) (lf 131955757547606) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 7969714100451206758426) (lf 15504007363) (lf 15504007363)) (lf 3506491)))) (node (node (node (node (lf 286731) (lf 3342667) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 7379562415175108132908) (lf 12013887651) (lf 12013887651)) (node (lf 15503909071) (lf 9150666047623862812768) (lf 15503909071) (lf 15503909071)) (node (lf 16040911015) (lf 8191237162221244547104) (lf 16040911015) (lf 16040911015))) (node (node (lf 385055) (lf 900825483422728199) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 8855392018564662329398) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1130507970007253012) (lf 6375989323) (lf 6375989323)) (lf 1957999)) (node (node (lf 10256777044238822162438) (lf 8265096193911231774748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65425170161687) (lf 126456722931776) (lf 65425170161687) (lf 65425170161687)) (node (lf 135804653068439) (lf 138003206307928) (lf 135804653068439) (lf 135804653068439)) (lf 16712130743)) (node (node (lf 121506840682637) (lf 954873077803057192) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 126457528238156) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 828750301761896460) (lf 1826911) (lf 1826911)) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3178841) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 8855355984270085161004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 9150666053121420951658) (lf 14564270277) (lf 14564270277)) (node (lf 8121000009) (lf 828759099868315690) (lf 8121000009) (lf 8121000009))) (node (node (lf 2214731785) (lf 954848888546983964) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 136351656640566) (lf 12819226791) (lf 12819226791)) (node (lf 7584096329) (lf 1130491477735243802) (lf 7584096329) (lf 7584096329)) (lf 131407411994831)) (node (node (lf 12416376969) (lf 9150593952646429409308) (lf 12416376969) (lf 12416376969)) (node (lf 135802505322647) (lf 9150539933640156676168) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449987498056) (lf 5460866824533992112136) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 14020074998952721350716)) (node (node (lf 6375596055) (lf 1117004865827602472) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 8486511196778003169364) (lf 5033730115) (lf 5033730115)) (node (lf 122609909481630) (lf 7969714097152671875092) (lf 122609909481630) (lf 122609909481630)) (lf 3211553))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8634103141776224976940) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 1130491476527284232) (lf 129206509478091) (lf 129206509478091)) (node (lf 58830516477995) (lf 7969876242132420296752) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1812127763) (lf 918820090991296540) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 14362001466) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133264076869) (lf 1130522264463933472) (lf 51133264076869) (lf 51133264076869)) (lf 140753663541484)) (node (node (lf 972878685320429704) (lf 1053936877918584872) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 2039993) (lf 125357748158536) (lf 2039993) (lf 2039993)) (node (lf 15101272265) (lf 7969759126551875895304) (lf 15101272265) (lf 15101272265)) (lf 3187075)) (node (node (lf 10625612834976808796176) (lf 128649974726696) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681079912863791333380) (lf 8412724221582542372950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191840) (lf 7969786155846221561878) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457325))) (node (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1026920777309962294) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 1130494775330652172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 7969903274725300846660) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220755) (lf 900805693421453340) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 9150503900445091135552) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1130511270018580522) (lf 1761367) (lf 1761367)) (lf 2056371)) (node (node (lf 10604470418) (lf 12214255656) (lf 10604470418) (lf 10604470418)) (node (lf 35738356211759) (lf 9150548943038434689100) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869909) (lf 5682263784414951669772) (lf 6241869909) (lf 6241869909)) (lf 3326217)) (node (node (lf 12953329809) (lf 1117019159478976552) (lf 12953329809) (lf 12953329809)) (node (lf 117111747289221) (lf 15033172058) (lf 117111747289221) (lf 117111747289221)) (node (lf 8634112179769926238370) (lf 855785094605422618) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309887)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1876131) (lf 105564659515436) (lf 1876131) (lf 1876131)) (node (lf 126458200178888) (lf 9150621013826612281444) (lf 126458200178888) (lf 126458200178888)) (node (lf 8121016421) (lf 8781623044573571514400) (lf 8121016421) (lf 8121016421))) (node (node (lf 1302673) (lf 963880277192015879) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 117659958689846) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1130534358286712852) (lf 14966972619) (lf 14966972619)) (lf 62129856897103)) (node (node (lf 14429642899) (lf 8855392004271011168284) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957927) (lf 131954281152576) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 1130514569895690302) (lf 53332287348821) (lf 53332287348821)) (lf 2039929)) (node (node (lf 990879889489084556) (lf 1026930672914726952) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691389105) (lf 9150666036628746534988) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690001951) (lf 7231871351402665394188) (lf 53332690001951) (lf 53332690001951)) (lf 3227927))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 8265096202707324796972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746287240) (lf 137998776573974) (lf 118760746287240) (lf 118760746287240)) (node (lf 8121098281) (lf 999900283755282474) (lf 8121098281) (lf 8121098281))) (node (node (lf 270353) (lf 1080949679992406044) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 1053947873035026490) (lf 1450033) (lf 1450033)) (node (lf 12396716473472877395984) (lf 138001058578458) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 1080995317913600174)) (node (node (lf 14563942549) (lf 8855473069064303984668) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651925142) (lf 9150548940839411433544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 828743704423596040) (lf 14564384981) (lf 14564384981)) (lf 2105581)) (node (node (lf 12819112095) (lf 1026937269984591912) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 123159530176596) (lf 13624713411) (lf 13624713411)) (node (lf 6510338081) (lf 8781623037976501747732) (lf 6510338081) (lf 6510338081)) (lf 3162407))) (node (node (node (lf 9740205152083120300038) (lf 3285391) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90067113590792198824411146) (lf 8634112148975479734316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128656686547147) (lf 138001058430984) (lf 128656686547147) (lf 128656686547147)) (node (lf 129207851638955) (lf 909831590682116158) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013707411) (lf 1080949679992553500) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 737338) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726246480931749908) (lf 1130500274633703462) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140753663541424)) (node (node (lf 50031738724379) (lf 100059450884136) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 8855491107652069310536) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189259) (lf 855785093397463048) (lf 52233044189259) (lf 52233044189259)) (lf 3252619)) (node (node (lf 10805829789) (lf 1035951066443415592) (lf 10805829789) (lf 10805829789)) (node (lf 117111478853827) (lf 123159664394326) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 7969849206241004863510) (lf 6913040483) (lf 6913040483)) (lf 3260721))) (node (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532865974057410602) (lf 12214288438) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 121509793800333) (lf 138001058463756) (lf 121509793800333) (lf 121509793800333)) (lf 7315497005)) (node (node (lf 14295408787) (lf 109961632350236) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 9150539929242110165056) (lf 12282388643) (lf 12282388643)) (node (lf 65427317907479) (lf 1130534359763107882) (lf 65427317907479) (lf 65427317907479)) (lf 1126035161941164210)) (node (node (lf 33537319477275) (lf 6040272936) (lf 33537319477275) (lf 33537319477275)) (node (lf 11732412989545260630046) (lf 1117004865827717196) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321741) (lf 6493920523659648335884) (lf 6510321741) (lf 6510321741)) (lf 3260685)) (node (node (lf 8265006124671624773776) (lf 1117024657037197352) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412634141899923931268) (lf 1117021358502264922) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 8781623041275036631066) (lf 7315693637) (lf 7315693637)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 864785690750566444) (lf 1368227) (lf 1368227)) (node (lf 15503794371) (lf 9150612004428334268512) (lf 15503794371) (lf 15503794371)) (node (lf 7449927719) (lf 8781442900588476366880) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611234445) (lf 8265042165009354391606) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472097464460) (lf 1130485979774369812) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175177957)) (node (node (lf 14295408773) (lf 8412634117704157593628) (lf 14295408773) (lf 14295408773)) (node (lf 12349489300) (lf 1008911876090445888) (lf 12349489300) (lf 12349489300)) (node (lf 122610110881943) (lf 1130507971886301232) (lf 122610110881943) (lf 122610110881943)) (lf 8121147495)) (node (node (lf 85837127663781805736280084) (lf 963875879145439272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105565935550622) (lf 9150593979034708475980) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305045) (lf 7969660049559096819724) (lf 15101305045) (lf 15101305045)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 125355869618308) (lf 8855337969871575646252) (lf 125355869618308) (lf 125355869618308)) (node (lf 4899512329) (lf 9150666049822886068324) (lf 4899512329) (lf 4899512329)) (node (lf 7584145449) (lf 882806693175001126) (lf 7584145449) (lf 7584145449))) (node (node (lf 1695919) (lf 1080989262411497483) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8634103147273783115830) (lf 11879702699) (lf 11879702699)) (node (lf 6510207053) (lf 1130500273559961622) (lf 6510207053) (lf 6510207053)) (lf 13503521126143398363182)) (node (node (lf 10805764245) (lf 1008892084881145884) (lf 10805764245) (lf 10805764245)) (node (lf 135802102669479) (lf 8855355999663247949896) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882121) (lf 1130534361507938372) (lf 66526426882121) (lf 66526426882121)) (lf 136905708208312)) (node (node (lf 2214846487) (lf 13422362664) (lf 2214846487) (lf 2214846487)) (node (lf 141300197630113) (lf 8855401042256591503444) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025162959) (lf 8781623033578455236620) (lf 123710025162959) (lf 123710025162959)) (lf 3195163))) (node (node (node (lf 13221601413) (lf 3277151) (lf 13221601413) (lf 13221601413)) (node (lf 126456052375714) (lf 8265105209906579554348) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979639883) (lf 138002266234954) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 855785096081817648) (lf 1925227) (lf 1925227))) (node (node (lf 10805715081) (lf 8412490002516081475612) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672361) (lf 112156226453562) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 1130534358689366042) (lf 14430150867) (lf 14430150867)) (lf 925807)) (node (node (lf 14563942537) (lf 136349911810076) (lf 14563942537) (lf 14563942537)) (node (lf 1515703) (lf 8634085142770878251080) (lf 1515703) (lf 1515703)) (node (lf 16711885015) (lf 7969687068957837836296) (lf 16711885015) (lf 16711885015)) (lf 17249018081)) (node (node (lf 12819095703) (lf 14227767336) (lf 12819095703) (lf 12819095703)) (node (lf 1859779) (lf 126458065109076) (lf 1859779) (lf 1859779)) (node (lf 141302345490649) (lf 7010483406417541988374) (lf 141302345490649) (lf 141302345490649)) (lf 3326247))) (node (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 128654404042796) (lf 129204227498147) (lf 129204227498147)) (node (lf 6241755211) (lf 1130534357481406472) (lf 6241755211) (lf 6241755211)) (node (lf 9224444022773874507946) (lf 999917876880851032) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 12013756563) (lf 8412580074508629049372) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 1080992560946430010) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307415701) (lf 1130514568285077542) (lf 119311307415701) (lf 119311307415701)) (lf 111830139851395718072385586)) (node (node (lf 85232590957989897477251082) (lf 100061598367784) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094124061) (lf 136352864600136) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 7969849198544423469064) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 123708011454623) (lf 1035953265466703912) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747322053) (lf 126458199326806) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789635) (lf 8781650060673777647638) (lf 15369789635) (lf 15369789635)) (lf 3359035)))) (node (node (node (node (lf 286727) (lf 3195211) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 1080958476085575724) (lf 11476983971) (lf 11476983971)) (node (lf 14430101699) (lf 8855491120846208843872) (lf 14430101699) (lf 14430101699)) (node (lf 15504007335) (lf 7969849211738563002400) (lf 15504007335) (lf 15504007335))) (node (node (lf 647185) (lf 131948911853579) (lf 647185) (lf 647185)) (node (lf 1062946280693907596) (lf 918834385582129206) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 647243) (lf 1130496974890811412) (lf 647243) (lf 647243)) (lf 15906676909)) (node (node (lf 1237015) (lf 112160655638556) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 8855464081656258527296) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 1130534360165761072) (lf 14430134423) (lf 14430134423)) (lf 7986667575)) (node (node (lf 88521223397517) (lf 1116998268757737512) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 9150611993433217990732) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 828747003226963980) (lf 14832803997) (lf 14832803997)) (lf 3178773))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 8265060173910305767468) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286921) (lf 9150666050922397696102) (lf 5973286921) (lf 5973286921)) (node (lf 8121098341) (lf 1071957877524906022) (lf 8121098341) (lf 8121098341))) (node (node (lf 2214731789) (lf 85765799608348) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (node (lf 6510190665) (lf 1130522263792844822) (lf 6510190665) (lf 6510190665)) (lf 132507192090799)) (node (node (lf 10805764233) (lf 8412724189696705167388) (lf 10805764233) (lf 10805764233)) (node (lf 100617327796375) (lf 954873078205808712) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 1130525566756962392) (lf 66526963769417) (lf 66526963769417)) (lf 1007707)) (node (node (lf 4228112411) (lf 1008918473160097832) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231053472) (lf 1117009263874228308) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123160269340830) (lf 7969687075554907602964) (lf 123160269340830) (lf 123160269340830)) (lf 3490077))) (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (node (lf 3288670247) (lf 8634085127377715462188) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385855918090) (lf 1130484879457419272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076801099) (lf 999900284157935664) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1204243) (lf 8412535038512355262492) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 14227767354) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134419) (lf 138001058627616) (lf 14430134419) (lf 14430134419)) (lf 925745)) (node (node (lf 972865490509791368) (lf 900814488306286632) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 16711622839) (lf 8634103157169387765832) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 7969741112153366380552) (lf 14564368585) (lf 14564368585)) (lf 17248821441)) (node (node (lf 1318945) (lf 1080981565829988392) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 136353669906516) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441441) (lf 7453250300183650320406) (lf 141302345441441) (lf 141302345441441)) (lf 3260715))) (node (node (node (lf 24740152582149) (lf 3424633) (lf 24740152582149) (lf 24740152582149)) (node (lf 128654538801323) (lf 900819985864540214) (lf 128654538801323) (lf 128654538801323)) (node (lf 59928551710733) (lf 1130485979237498892) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742797) (lf 8191327250706466537534) (lf 7315742797) (lf 7315742797))) (node (node (lf 1243008891726479364) (lf 105563585773596) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8855301943827497320592) (lf 9150485886046581620800) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 972894631594852500) (lf 1130500274902138922) (lf 972894631594852500) (lf 972894631594852500)) (lf 2023603)) (node (node (lf 86871888846994) (lf 1053942375476805672) (lf 86871888846994) (lf 86871888846994)) (node (lf 1564735) (lf 8855392030659290234956) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 8191327221019652587528) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227913)) (node (node (lf 106113677893777) (lf 15301640232) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853765) (lf 136353804124246) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 828753601236353050) (lf 15504007331) (lf 15504007331)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3391821) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 8412580083304722071596) (lf 15235113123) (lf 15235113123)) (node (lf 117661570236610) (lf 131956428636256) (lf 117661570236610) (lf 117661570236610)) (node (lf 16577781927) (lf 7969903254934091546656) (lf 16577781927) (lf 16577781927))) (node (node (lf 647199) (lf 1008911876090232839) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 9150539923744552026166) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1130514567077117972) (lf 7449731147) (lf 7449731147)) (lf 62129856929895)) (node (node (lf 10256777044239291965446) (lf 8412670146501176623132) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65424633159703) (lf 8855491103254022799424) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650839) (lf 138003608961118) (lf 16577650839) (lf 16577650839)) (lf 16577781975)) (node (node (lf 121506572181645) (lf 963880277192015912) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047702576) (lf 8855491109851092566092) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690034775) (lf 7010483400919983849484) (lf 53332690034775) (lf 53332690034775)) (lf 3326229))) (node (node (node (lf 4630618117) (lf 3211609) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 9150503889449974857772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 131957099724906) (lf 13490495625) (lf 13490495625)) (node (lf 8120999977) (lf 855785095679164458) (lf 8120999977) (lf 8120999977))) (node (node (lf 3288473609) (lf 1008892084880736284) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 900825483422728250) (lf 16040452263) (lf 16040452263)) (node (lf 12396644405983100600336) (lf 1130494776270176282) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 131407411994799)) (node (node (lf 14563860617) (lf 123155772080156) (lf 14563860617) (lf 14563860617)) (node (lf 135801968320663) (lf 116561655005256) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900407449987481672) (lf 828739306377019400) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 2105595)) (node (node (lf 6375858207) (lf 13690830888) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 8634085149367948017748) (lf 5570601027) (lf 5570601027)) (node (lf 1843297) (lf 8191075026037589147668) (lf 1843297) (lf 1843297)) (lf 3244321))) (node (node (node (lf 9740061023700435124228) (lf 3539301) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 8855464070661142249516) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 1130494775062216712) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 8191327243009885143088) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570224147) (lf 85767947239452) (lf 5570224147) (lf 5570224147)) (node (lf 91882494649641645491191824) (lf 123151745499194) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972254741) (lf 1130525562998865952) (lf 48933972254741) (lf 48933972254741)) (lf 1153054011731837104)) (node (node (lf 972878685320413320) (lf 1080958476085461032) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711688377) (lf 8855473093253559795784) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 828759097586614280) (lf 16711950553) (lf 16711950553)) (lf 3195139)) (node (node (lf 10625756950164884652048) (lf 131948912263208) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926681115941660810297348) (lf 8634085150467459645526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564941984) (lf 8191147084731138834454) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522861))) (node (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350187) (lf 1035927976698921014) (lf 33538393350187) (lf 33538393350187)) (node (lf 112713566560397) (lf 1130496974353940492) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 8191327254005001420868) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295408787) (lf 8265042150715703230492) (lf 14295408787) (lf 14295408787)) (node (lf 1499315) (lf 7896161332227578953792) (lf 1499315) (lf 1499315)) (node (lf 48934106587159) (lf 1130514568553513002) (lf 48934106587159) (lf 48934106587159)) (lf 1859795)) (node (node (lf 1286173) (lf 105557411708968) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 1008918473160212556) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869901) (lf 5903624713299868942348) (lf 6241869901) (lf 6241869901)) (lf 3178765)) (node (node (lf 15100813457) (lf 15435874344) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182341) (lf 15301640282) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1071957876719599642) (lf 1876069) (lf 1876069)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (node (lf 1417349) (lf 7527172396562072010796) (lf 1417349) (lf 1417349)) (node (lf 126458200178882) (lf 126459138850916) (lf 126458200178882) (lf 126458200178882)) (node (lf 6913040457) (lf 828755801064947750) (lf 6913040457) (lf 6913040457))) (node (node (lf 1433745) (lf 1008916274136809479) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 12214550582) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1130488178931875862) (lf 16040714443) (lf 16040714443)) (lf 61030076833871)) (node (node (lf 14429708439) (lf 9150539909450900865052) (lf 14429708439) (lf 14429708439)) (node (lf 101717107957911) (lf 136352327729216) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 1130522266477199422) (lf 48934106603593) (lf 48934106603593)) (lf 1693419988264583256)) (node (node (lf 990878240020267148) (lf 1035937872303685672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389089) (lf 136353133035596) (lf 106115691389089) (lf 106115691389089)) (node (lf 52232909938767) (lf 828759097855049740) (lf 52232909938767) (lf 52232909938767)) (lf 3277079))) (node (node (node (lf 1122437) (lf 3391835) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 8634031084182186917932) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 137999045009434) (lf 1663051) (lf 1663051)) (node (lf 7583899689) (lf 1071957877793341482) (lf 7583899689) (lf 7583899689))) (node (node (lf 401425) (lf 10469310492) (lf 401425) (lf 401425)) (node (lf 35737416622121) (lf 1080969471201902650) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716473472743178256) (lf 1130507970409906202) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 1080995317645164718)) (node (node (lf 12416360585) (lf 126454307012636) (lf 12416360585) (lf 12416360585)) (node (lf 9076626847213796245654) (lf 117661166649416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930391) (lf 7969660047360073564168) (lf 136904298930391) (lf 136904298930391)) (lf 2105565)) (node (node (lf 14966595743) (lf 1035944469373550632) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 8855464092651374805076) (lf 14161584323) (lf 14161584323)) (node (lf 6510321753) (lf 5903651740395191353366) (lf 6510321753) (lf 6510321753)) (lf 3211559))) (node (node (node (lf 13490004101) (lf 3309935) (lf 13490004101) (lf 13490004101)) (node (lf 90068884478223274941366282) (lf 8855473077860397006892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128656552321218) (lf 1130507969201946632) (lf 128656552321218) (lf 128656552321218)) (node (lf 9224444023324234498250) (lf 972881985465417790) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14161191059) (lf 1116978477548388380) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 15033172026) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726248130400518164) (lf 101166210785318) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140753663525040)) (node (node (lf 50031738740763) (lf 900819985864507432) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 9150639012831959007304) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52233044189211) (lf 882806691161735176) (lf 52233044189211) (lf 52233044189211)) (lf 3260675)) (node (node (lf 106113677910173) (lf 1053965465221333032) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571876035) (lf 8855464093750886432854) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 8781505945485701529622) (lf 7181475939) (lf 7181475939)) (lf 3309873))) (node (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532865973856059404) (lf 7379562420672666271798) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 1130507969470382092) (lf 130305886822541) (lf 130305886822541)) (lf 16175177963)) (node (node (lf 10537312389) (lf 7822338307344378200092) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 116561118134336) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856315822162) (lf 101166881873968) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 991349)) (node (node (lf 51129505521691) (lf 131948912001064) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691372719) (lf 13690945612) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321693) (lf 828743704692031500) (lf 6510321693) (lf 6510321693)) (lf 3293453)) (node (node (lf 1335331) (lf 16107044904) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 15704342618) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604257418382426180) (lf 828753601639006240) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 286725) (lf 286725)) (node (lf 1400995) (lf 918828887084318764) (lf 1400995) (lf 1400995)) (node (lf 14430101705) (lf 125359358771296) (lf 14430101705) (lf 14430101705)) (node (lf 61029808365607) (lf 855785095008075808) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918828892453732493) (lf 3383707) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686285) (lf 8855337975369133785142) (lf 11879686285) (lf 11879686285)) (node (lf 8707854107422429315212) (lf 1130488178797658132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177933)) (node (node (lf 1745045) (lf 8633995046589074866204) (lf 1745045) (lf 1745045)) (node (lf 1499191) (lf 12885639232) (lf 1499191) (lf 1499191)) (node (lf 16577667287) (lf 1130514568956166192) (lf 16577667287) (lf 16577667287)) (lf 8121147479)) (node (node (lf 85837127663781805736280076) (lf 105559156588584) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105565935485086) (lf 123158993305676) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305037) (lf 8191020978444014092300) (lf 15101305037) (lf 15101305037)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 9150485875051465343020) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 131956697071716) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016393) (lf 909828290939273254) (lf 8121016393) (lf 8121016393))) (node (node (lf 113261375897744) (lf 15435874315) (lf 113261375897744) (lf 113261375897744)) (node (lf 11879702695) (lf 8855464076158700388406) (lf 11879702695) (lf 11879702695)) (node (lf 6510207049) (lf 138001058545686) (lf 6510207049) (lf 6510207049)) (lf 13503516619794991923246)) (node (node (lf 10134659209) (lf 1053928081825939484) (lf 10134659209) (lf 10134659209)) (node (lf 135802102669463) (lf 9150503904843137646664) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 1130522267282505802) (lf 53332287332425) (lf 53332287332425)) (lf 140754200232120)) (node (node (lf 4228128799) (lf 954875276826345512) (lf 4228128799) (lf 4228128799)) (node (lf 869299194036617376) (lf 9150548947436481200212) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025162911) (lf 6124994653782087483412) (lf 123710025162911) (lf 123710025162911)) (lf 3244315))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 126456052433063) (lf 8855401020266358947884) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829979607107) (lf 138003608412254) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030211084363) (lf 882806693846089776) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 11879456905) (lf 8855211860285916020764) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 13690830906) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 1130494776672829472) (lf 14295916739) (lf 14295916739)) (lf 7584210993)) (node (node (lf 14564139169) (lf 819749693805658152) (lf 14564139169) (lf 14564139169)) (node (lf 16711622839) (lf 9150593976835685220424) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493385) (lf 7969714090555602108424) (lf 123709622493385) (lf 123709622493385)) (lf 17249018049)) (node (node (lf 14966579351) (lf 1008923970718318632) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8855491114249139077204) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 7969714098252183502870) (lf 123710025179297) (lf 123710025179297)) (lf 3162411))) (node (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 129204361715875) (lf 9150666019036560490540) (lf 129204361715875) (lf 129204361715875)) (node (lf 5167996941) (lf 666609718516678668) (lf 5167996941) (lf 5167996941)) (node (lf 1941613) (lf 1071975470918910040) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 8633941003393546321948) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 15704342586) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 1130522264866586662) (lf 121510330671253) (lf 121510330671253)) (lf 2056439)) (node (node (lf 85232590957989897410068490) (lf 1008906378532012072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575917) (lf 954875277229064268) (lf 4362575917) (lf 4362575917)) (node (lf 50033349713947) (lf 7969876220142187741192) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 10805813393) (lf 1053967664244621352) (lf 10805813393) (lf 10805813393)) (node (lf 125907840344261) (lf 8855491115348650704982) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789603) (lf 828750302701420570) (lf 15369789603) (lf 15369789603)) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3244363) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 1116987273641410604) (lf 12013854883) (lf 12013854883)) (node (lf 15503843523) (lf 9150639026026098540640) (lf 15503843523) (lf 15503843523)) (node (lf 16577847527) (lf 8191210140623480274976) (lf 16577847527) (lf 16577847527))) (node (node (lf 253963) (lf 100059450884103) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 8855355989767643299894) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 1130500273425743892) (lf 778319) (lf 778319)) (lf 15906480301)) (node (node (lf 10256632915856606773254) (lf 7896161312436369653788) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 125357211287616) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716439) (lf 138001461477438) (lf 16577716439) (lf 16577716439)) (lf 16712130791)) (node (node (lf 86322065875085) (lf 12885426216) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356260913) (lf 125358016593996) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832738461) (lf 7010456379322219577356) (lf 14832738461) (lf 14832738461)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 8412634126500250615852) (lf 56628540153895) (lf 56628540153895)) (node (lf 598025) (lf 131956831289446) (lf 598025) (lf 598025)) (node (lf 7584129097) (lf 7969876236634862157862) (lf 7584129097) (lf 7584129097))) (node (node (lf 3288473613) (lf 900805692213231644) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 128655075131446) (lf 12819226795) (lf 12819226795)) (node (lf 7583932489) (lf 1130525562327777302) (lf 7583932489) (lf 7583932489)) (lf 132507192058063)) (node (node (lf 12416458903) (lf 8486511165991677591580) (lf 12416458903) (lf 12416458903)) (node (lf 105015642742935) (lf 8265096218100487585864) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438565960) (lf 1130534362850115672) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1007675)) (node (node (lf 6375596059) (lf 1053954470104891432) (lf 6375596059) (lf 6375596059)) (node (lf 1153027619828400288) (lf 14227816532) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123160269275294) (lf 828750302298767380) (lf 123160269275294) (lf 123160269275294)) (lf 3522845))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 2751782921) (lf 9150593961442522431532) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 1130485978969063432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 1071957878195994672) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (node (lf 62125695639569) (lf 1080981565829988410) (lf 62125695639569) (lf 62125695639569)) (node (lf 963886882651390098) (lf 1130507970812559392) (lf 963886882651390098) (lf 963886882651390098)) (lf 132507192107185)) (node (node (lf 972878685320429716) (lf 954857684640038952) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1581241) (lf 8855464086054305038408) (lf 1581241) (lf 1581241)) (node (lf 16711885013) (lf 8191102041038283653128) (lf 16711885013) (lf 16711885013)) (lf 1157561459784024256)) (node (node (lf 53330676293663) (lf 1117010363385823272) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 1117010363385856086) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942040) (lf 828759098526138390) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309867))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 128654404575394) (lf 918834384642457654) (lf 128654404575394) (lf 128654404575394)) (node (lf 6241755205) (lf 1130488178260787212) (lf 6241755205) (lf 6241755205)) (node (lf 7315742765) (lf 8781623061066245931070) (lf 7315742765) (lf 7315742765))) (node (node (lf 10182981046450943836164) (lf 7527172387765978988572) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080969475564880016) (lf 109964048269376) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 990909030104334484) (lf 138001058709546) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056419)) (node (node (lf 10604478619) (lf 1080963973643681832) (lf 10604478619) (lf 10604478619)) (node (lf 35738356244535) (lf 9150539935839179931724) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 8781623031379431981064) (lf 1810525) (lf 1810525)) (lf 3260681)) (node (node (lf 123705863938193) (lf 1053968763756265512) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571875973) (lf 1053965465221333082) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442819) (lf 828755800259641370) (lf 15772442819) (lf 15772442819)) (lf 3244351)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 1417379) (lf 8855301941074556616748) (lf 1417379) (lf 1417379)) (node (lf 126457663258818) (lf 136354475212896) (lf 126457663258818) (lf 126457663258818)) (node (lf 1108016365720846502) (lf 8191264183819008819232) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 1053947873035026439) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 116560447045686) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1130522263658627092) (lf 7449862223) (lf 7449862223)) (lf 62129856929871)) (node (node (lf 84023517546408279781031942) (lf 8486457122796149047324) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 128655746220096) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571222) (lf 138004682702958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781943)) (node (node (lf 720662262378037388) (lf 109957203165224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047702560) (lf 9150639015030982262860) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690034719) (lf 7969714092754625363980) (lf 53332690034719) (lf 53332690034719)) (lf 3162391))) (node (node (node (lf 4630683653) (lf 3277145) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 112161729380396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270217) (lf 136355146301546) (lf 14564270217) (lf 14564270217)) (node (lf 6778593321) (lf 882806693443436586) (lf 6778593321) (lf 6778593321))) (node (node (lf 139273) (lf 1035913683047612444) (lf 139273) (lf 139273)) (node (lf 16040583343) (lf 105559156588602) (lf 16040583343) (lf 16040583343)) (node (lf 12396716463577138528272) (lf 1130496975293464602) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 1080995317913796814)) (node (node (lf 14564139159) (lf 8855464061865049227292) (lf 14564139159) (lf 14564139159)) (node (lf 7010591510958326464662) (lf 8265105225299742343240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 7231754255613330292744) (lf 123709622509781) (lf 123709622509781)) (lf 2056429)) (node (node (lf 10805829787) (lf 963886874261880872) (lf 10805829787) (lf 10805829787)) (node (lf 6644342851) (lf 8855446078252865290324) (lf 6644342851) (lf 6644342851)) (node (lf 6510338137) (lf 828753600833699860) (lf 6510338137) (lf 6510338137)) (lf 3277089))) (node (node (node (lf 9740205138888510980100) (lf 3309929) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747488291) (lf 9150611975841031946284) (lf 32438747488291) (lf 32438747488291)) (node (lf 113263389532354) (lf 1130496974085505032) (lf 113263389532354) (lf 113263389532354)) (node (lf 131407411962027) (lf 8781623053369664536624) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10134659219) (lf 1026906483658801180) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 128649974726714) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 102762974726248130400632900) (lf 1130534359092019232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507124990128)) (node (node (lf 1269787) (lf 1116987273641295912) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 9150620998433449492552) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885001) (lf 7231916385199915925512) (lf 16711885001) (lf 16711885001)) (lf 3219847)) (node (node (lf 87046201075363972919820304) (lf 737320) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681115943860034904068) (lf 8855446079352376918102) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1153045214564909216) (lf 855785094336987158) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178801))) (node (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 1053942375476838454) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 792710508083281932) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 8191327257303536304202) (lf 7315693645) (lf 7315693645))) (node (node (lf 10537312403) (lf 8855337961075482624028) (lf 10537312403) (lf 10537312403)) (node (lf 1466531) (lf 8265096213702441074752) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1130522265135022122) (lf 52232775720983) (lf 52232775720983)) (lf 1859763)) (node (node (lf 18143888236565) (lf 116553870164008) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893935505438) (lf 1053954470105006156) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6241869853) (lf 6124985642184786214924) (lf 6241869853) (lf 6241869853)) (lf 3195149)) (node (node (lf 15101075617) (lf 1080992560946429992) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172896167502018) (lf 15435874394) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693667) (lf 7969849208440028119066) (lf 7315693667) (lf 7315693667)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 1335429) (lf 1335429)) (node (lf 1876141) (lf 7822320301741961707564) (lf 1876141) (lf 1876141)) (node (lf 1646665) (lf 8855491123045232099428) (lf 1646665) (lf 1646665)) (node (lf 6913040425) (lf 7453250308979743342630) (lf 6913040425) (lf 6913040425))) (node (node (lf 1695889) (lf 1008916274136809483) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 8486511180285328752694) (lf 4228243495) (lf 4228243495)) (node (lf 1827023) (lf 1130491477466808342) (lf 1827023) (lf 1827023)) (lf 13503521126143666995246)) (node (node (lf 14429905047) (lf 8265105201110486532124) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091751) (lf 918844281186779208) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 1130525565012131902) (lf 66526426882133) (lf 66526426882133)) (lf 140754200477912)) (node (node (lf 990879889489035404) (lf 1053952271081603112) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691323553) (lf 8265105231896812109908) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913153249393756454942) (lf 1071957875780075532) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293463))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 8855392013067104190508) (lf 127005875364007) (lf 127005875364007)) (node (lf 50032947060803) (lf 137999850315814) (lf 50032947060803) (lf 50032947060803)) (node (lf 8120770601) (lf 7453340383171314171946) (lf 8120770601) (lf 8120770601))) (node (node (lf 9731940489) (lf 774704901707366428) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446959) (lf 1116998268757737530) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 1130511268944838682) (lf 5839167571) (lf 5839167571)) (lf 1076488969238724782)) (node (node (lf 14563844233) (lf 8855491083462813499420) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651826838) (lf 1008916274136957000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 7231799291609604079624) (lf 15101272279) (lf 15101272279)) (lf 1941725)) (node (node (lf 10671579287) (lf 1053958868151468072) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 9150611997831264501844) (lf 15235326147) (lf 15235326147)) (node (lf 6510288929) (lf 6125012669280108625942) (lf 6510288929) (lf 6510288929)) (lf 3227943))) (node (node (node (lf 13490069641) (lf 3342703) (lf 13490069641) (lf 13490069641)) (node (lf 90068884532267570048622602) (lf 126455380754476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128656686538946) (lf 1130514566271811592) (lf 128656686538946) (lf 128656686538946)) (node (lf 9224444023324234498218) (lf 999903583229689918) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10403111059) (lf 10469457948) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 1080989262411497530) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530437) (lf 101166210834470) (lf 119311307530437) (lf 119311307530437)) (lf 974931)) (node (node (lf 50031738707987) (lf 918834384642424872) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665754) (lf 128656283091016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 909828288926007304) (lf 51133398212635) (lf 51133398212635)) (lf 3285391)) (node (node (lf 123705863954589) (lf 1080987063388209192) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 9150611998930776129622) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 7453367393773962166294) (lf 7181492323) (lf 7181492323)) (lf 3408183))) (node (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532865974057410572) (lf 105565330604086) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1062970472097464516) (lf 1130514566540247052) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 15906726117)) (node (node (lf 1286293) (lf 7896125283639350624284) (lf 1286293) (lf 1286293)) (node (lf 1515699) (lf 8265105220901695832128) (lf 1515699) (lf 1515699)) (node (lf 12618104419557713788950) (lf 101166881923120) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 958565)) (node (node (lf 15944730714125) (lf 475176) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 8412724216084984234060) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 7010429357724455305228) (lf 6241820749) (lf 6241820749)) (lf 3326221)) (node (node (lf 2886000675) (lf 16643981352) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 16107044954) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789637) (lf 7969759139746015428640) (lf 15369789637) (lf 15369789637)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p38048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dba801cedd19c940060f585ae9fff013c04c8fa9022d3ff605a8ffb828631527fac0cd01a63fd27fcc0bd01313fde44387e49feb3cd465a4ff381460e2a7f8c0b9016a314a7f7c731162d3fb60d281ab19653fae3988aae9fd300bc02a4fe78de61b9c0dd8f57067a0e2a7f2c8770eed3f8e79682d29d270c1c79948638dca1ccc74988629fc33f546404fdf808602027e6cfcd1f9d3f76033805103fe3f0c12e87bd1fb721dc3e44fa39f461efa7ecc1f1075d3f5e0288fc29fab127c7db4fd38f0221d43ba4fd1808a02127e7c03901013f3639c812d024e06627e5c739007200ec0ce476381321d8c3c54fc98f0a02627e3c28504d93f160fe82709f8707fc11a4fc18e6a1bcc373833d075e0e0a7dfc173055e3ef601182709f770abc1384fb5860e3ed41c14fb99ef2332a7dbc5110b653ed61ce8d009f671cc424a8f999dba341a006c06704ee02bc0064f899f123dc47718f8d1f3233ba7d8c79b021d3eb676e8cc09f333e647a18f891f1a3dc47d68c7a9f5f0154002810e9f4b3e9404c4fa789223e9a7d6c27714d31cdc39a86d90d9229a27cccd011f1b0acc18f8f1c9f130acc1028f8d05663d0c39a8f99034207240e281c103760ebc1c183071f113eae7d480988ebf1d7c04c4f8f90ce1e6a7c4cf891f36340414b8ca7199a32ec02780d30172043c7c78fa98f363e8e43387848ebf1d7c3c34f9985663c547c48f430e6a0e1c1c580a7071a0ebc1978f791f3209cc7cd8fa31a02329c027848b1f4f0a5c05e80990d923e963c482d50ec31d843ee4fa3994e06ac65d4fa19f3e330c0d98c9c9f3f06ac0d78cae801b0a5c39882d11e5e1f5c006804f0ea6328c3e38edd04ba3e763288caa9f3701940338cb69f331bcc7ca83049f2f32e40d58ca49f2b06447924f9390ea1e5a7aac04f1ea93e4602a8f2b81323cac3b44f8f994e3454027849701313e3618f82408f53216c3d44f158e6a026c0608f149f1709544bf4f898e6208341384f87871a074a7c2c39b063e0e0a7bbc307071a3dda7c1c7c10ebf1d7c3ce810e9f030a4c02880991e5e1e141c6875b07061efc18382329eff0e3418383829e973d2c3dd4f7d8356043a7bdc2b306793de60c6816e9eef0b4476b82329eeb21d43dd4f7390ee1e927b8c7370e620a347b7c2af1edb081c1384f6b81323da63d2881190ee1e0a3abc1630f4a1ea43ab875f0f06204404c800f08913d9e0dd82a9073e0e1a7b2c7531ec71ec40ea4f5381a6013c7a94f178e6a3c5a7b0c387014e0e342458f5f83a602647aecf2b0f613d6e04d82e69eb31d4c3b480549eaf06ec1ce83869eab034c04c8f538f021e0c3c287530eae1d6c3d887a50f3607540b1859502213cd60e081728953092c05c8f3500a2074c3d887b50f6e1d4c3ad875f0f021db43ed809900b612a416b4f518f3a216c3e04f4f821e01547a6c7971e9721d43b44f49869e0e0a7a3c7b31e8b21dc3c74f439e860d3c68b4f4387060d1468b4ee38e623b8a7a0c7610f853cfe0a18c649e7b1f0c04c87610f113cee1908f39873a0e0a79bc7790eb61e440764f358342068c0d28cc51e6232c2799c1ff04653cc606f81729e5f0b44796c0990fae3cae43a87809e531cc405e82d10fae1d4c3c08099091a3c82793c17502ee05e464d8c831e4b01040404f238e62124c790cedd1a553c7e04d809d07153c7610282409e370acc78cc20504853c5e04e80c71e2b0ebc1c34385893e16ca1c1c38501420e0a789c0a3070d3c461f287e38b1613a23b3c7670fc5084610782110df51d963b288709e1f1fdc1cb4f0d823e0cf20c2c15b03093bce77987e49e170bd41824f098e260d1c3914f078e861c7a782c20900513c0e2628efa9e030d4c1824eff83a20e5a77ec4c50a763bee2c6810109d53be61a7810706091c7637e871c9def1c442a2874706a21c8a413c86f104d3bd607286fa9083011c11247eb9082213c3f5483b910e20ea779c88710d13bc606482e6905b221c4164eef85ca0b740534eed8dde3a5a775c2af04d13ba6436886f10953b9e300873f09d13b9600e802507f13b8e10382af04d53b7e24f8ede9dc3144428580e89d430f047504edf8a063af276ec4990782117a76dc7450e4d3b661698ed78f7621d43eb4ed5893e071c28885aa9da7105c38a84149da3216c3ce4ecf837a16ba766c73310a221bc43f42098412082c37d4ecb89321052764c49b08bd3b1e36986dd1d8b0aac761c4a3014d3b062c384849d7f1ba437a85169d7b06f42d54ebb8e8e1c9a75cc70f0e493ade24684b89d6b0ef41df83010df5210e43a88429d67161c2444eb18d1e1d02757c0a103f53ab63988ae69d57031c0304ea990ea205a753c0f31d4b085c0144ea385561af2750c49908ad3a7e39a87390bb116b662f856518c516a62d680a30b513a7626584cd1d313a6e399839510f621f43fc4e998446086c0144e978b1e1d0274ac73310763a4e44388789d230ac41364e8f841a09a213dc27b11031ccc3e9886111013a363478e8b8b0e1d02744c745069a3a1e2aa872297af039c0b64ba5974a2edc28f8bd6974b148c2948ba49d0b1bf4384871c91d323a41b0836911b523a6474836515793a0e26384c9005139fe73f8e818cde27da73fc21f12a939f634b8699013139ee39782f306de0d841ae4e798ae21cb42ca84c30ad12e1625784b31709) (ReplayFast.packedGroup 6 0x32a4059829f08820eb47c3824b0726226481681b7193e07046548393038632bc86681a11e5e09cc81a8ca304aa2b02220d02d0fee31b401681c3195e43340e08ca9053e06dc64f80b30342013405090cf01321e0c43b87550f0221d43d887690eea055c83d809b00aa08a4220817102ea074c038838d04e60b9a220d02d036e327c0518731004a033406c845f003632146558441030201ca3fbd02d038632bc86681c119520a7c0db8c9f0166068402680a1219e02643c088750f6240943fb9066a19f019c0318ca3215e31b2866c73109263b7465550c9836e0704050804d0e620c3c8158ccf016601543b4876b10ea21dc3c087772192024414982991a0a33c481a90af04e209cc63e802300e2432e0ba8170a19307040db8ccf0166070c68f81a1009a1cc476e8d1b00d2124c04c50c7891e02627c3cd05061e32923fbc175036e40b40d08c9f1f0e1fda862c29903fe019c39887870f82026411d86030d3a1afc7918d30a06f0aa481b50c382c2425c860cf8f0f4d42fe81d8abaa17b211c3e750bb8e623db467650b98642221a85bc1ff06f21cc43f787f310ce211c3df87890476026430184971e4642d615586bea16742cc662507f840e41fa859c35b19f542c622f8d06900b219c40250af8e620a0c1364fd39fa60262856c78301313da61ad80991ed20582754c09909763aa43c050ab85561b4a854c78f01d940c605980ab198e40c463950a781a2033c65a902d1941402e805810f019a05c2852c1a102de3fb2851cced06b63412850d0610731427e06182e6a13b05d40bc8c7ba0ce31ea83fc73120fd426e02680ab00e2015c84ccfbf0ef1425e069810ea12b0d6c12d50938ae2130c2ca856aa1231654603508f838242361548386a117019c12d505ba0b60262844c6af0e6a1cdc36950878e720a9c173809b018605bc0b980d9033d42161b382c10731420e16082c5162941ee83487e10de641ec0db816f03160d141825081854e0b9a83fc2a504e141f63988feaa0f71f848348053068a41e681686f30dce052c80c833a8fcf21f43f35077809a02cc0d281d3021e41d67c787b4a0e71ce439a90718bb216a2837c8210fea1dfa836c7cf108e1df2835c0c3050e0b9a834c7e1068a32ea4a0c73903321cc44a0901520cf030c1438fdea0cb3d9c65c506383ee1762830c86d0ff51d8e3b188209fd7083415682708fc31f847f58735207641041b681cd208d415e1538240a0ab1ccc435887d10f53fae3f0903b20820db439a8feb20aa0eb4659902d193e0c3c7d28cc6a0ab1f8481d904120aa415a82ec01d0072067c0b8505b90b61e1a82bc7e1207641041a78cbaa0931cd409c813d075504a639a8129024a0eaa3b2c76510553e961538f1c9dd33ba42e047f78e72028404d81b70fee0b9a443c39b07051f863f08eac907b1bcc7d247f7850e067a3f4c75319b51f9643e883c8fc31f843988b17069e1bcc8248d0e8fc3415c394838d06c20e0c6878feb05e60d7c3f287e9110e21bc3fb87e120b60d4c82e505f859a0e5282ec731186d416e3848317049a0e5282ccf8f0f95415e39889f89e1f1f944438f0ea0ab06dc0f4816e90db21bc43650538f120262828ccbd205a32a2827cca7209b40b465d482590fa2092825c0ff0609412618290191975411e1a783aaa08b09c4678503b871a40ec75650418e624102821c6c915c9410681d8abaa07f01443988f3304663f1465b503d873632ea81dc7311fd60dbc58b50399a36125469050358e6240d281bc1c1071540d6137826d004602840b9503381b205ca818c1b71ef140be7ca83aea05b06fc798502b805a00bc63e8c93204b03640c781709f2b03047ca478f8f1e21dc3b54fa5a0320c12534ccb70ca2330235cc6b914d23d0a78bc09b018a3c5a534c2bb14d11ae67a482bb0de61b9c39a82b7204a0e2c1c383af0d720cf44ac8ce1049604b462d45ad8b5a314235cc2b7204a0e2c7a48ee30e620cbc30986b90d7e090c360848b0946008c79a8f9b1f420e2c1978387071a329c0278cef052202f47d250298e6a1cdc39884a3204f1b7435d5025856e3d2415d8731014607140dd86bf0c263f02811c29105263362810c4a30b5d407e2499002a03b0714190838aa03702fc7e7501981b23cd280bc09b1e49405680a901718d605dc6375017830205e46435015991232cc0bf8c70a0270d541a68382a0230c0c626500f99a206946554fed9fda32740d18c9ea01b068466481a3034a32dc7988ca2a017043c06980cf190d402612e8811813220443e447c790ea1f1a7a4c3451e913e2e3988edd19e93e0639881ff1f023e2c4fc5007855e1cc4136827104e607f47c0500590ce1efa7fec10f19453fd605a80af18953fa63da8fbf90ce1db279dc05104963fa23a9cf43052e3e24248875b1f7e1d4c0e28f3106423cec65a8383198e0e340d1813302523154645804d02ee3d7a3a9cf891f7e1d6c7a187370e6a1cc46508753034206940d58cc7196a3d5c0b98f79014a0abc0128f7118e61b6466c845f04ee1b24672865114c13efe398806500ce32d466c81c11f7d1d6e05c8ffd198d1d4e7c48ca11fea013c7a18491052e02643c087850ea61d6c3d8879b1ede33648028cc7073a0e0c183810ea00b3fd40278731021e044418384f307060e340ec85b50b5233a42ca8bfd1dba19446724f6f8e62)) (q (ReplayFast.packedGroup 6 0x1052822c0a10e6207f40ff9044a22307340868227039610b4888911aa21f089c1838383061e32f406980b3034201340ba911703aa1ed4433876d0f36443c08884f32237107c05184251a3244661dc8414a22f0734113830707060c3c08681cb0b6a16a42df91118a063472887c739039a089c0cd830707060434059804d00b6092c8538f86a21b1e9c3d2886710ee1e6c3d98111220b075427991018b6a16a2878c38d06e20c1c1c180b3039a089c0d0804d0e7232d4671806501a60dbc67090f102ea06640b0810102821e9c3d28acd19ce219c43b879b0f66044428d81d4a1e3089c65a81cd0e721cd446f817703a2322c56e81410bb10dc61c680b3021a089c0d0804d06e208dc65a8065212e1e5c3ce887510b61dd43b4878721c60264059809b009a43c402a802b005a31cc833808119b60a1481150f1844e32d4032838d0166026c05082bd19b6419c1738c7304e6430e01690c2a1c71bcc3738731203e33a40e4834119c62a7481d8445200508de0598227034240c411b8cb920fe32dc14c90d9849e3d3a11bc1a1206202cc0268065212e1e7442d87870f8208dc7d850318166092c1498f4e846f01340d090970f3a216c3e0879710ea1da405980a301421cc4818824f1e9e01541508007210e08dc864c6030d7d430e0bc8070a10f41fc67d5031809a068484b879d10b61f343e0878700ca02cc051809b01421cc40ff8299013208ec30182e70d7e09cc12e825b218a1a741ad81c91a413ec60d080a301421cc485d81ff0532026411d8fb30c061afc6864371871a0734113873903360dc481880650e720734113819b009a068481890970f2e21d43b4879d10b61f04843824b0f36219c3d380d302ea02847d8816302c2159485390bb1a16094c0e490a2a14f028483550878166068405180a1009a1cc47a7805505260a641508007217608dc85786030d7e33ea818c0b3044e068405090311e9e0a4c14c8cb9215e32da818c2270142092c8434fb1844e068402687311f62216c3ce90971f593ec639c81cd044e066c0ba80b3021a0684050804d0ede40c402a824b210e3ec406990c2a10f41ac65c50318f821ce40e6822703361cc476e80070142421c1259030a10f02cc0d080a3014201343988f4f046e0a7c15086031a361afc7a14fb18e72089c0cd81990142013402a824b1f6240c68358d069f63028c050873108b601fc835826d06063f048514371844e05d4059810d034201343988cb500ca034c84b879d0f36216c43387870f4e05840b1900300ca068437986e70aca33a40e4834119c640ec1b884450131089e0d080a301421bcc3738731205a07040e181b7044e43c48828fb1068240c46718ce9198e43f48808cd9206a09c41398023004e05c422f817519ca01a48438393153a336c86c90af10b631cc3bd8070a10f43f481881d320ee1edc853885b19161dec812807118e53ec683e910d210e123c7d8508780ce01a47c54fb1a0fa441487881b703820684026908719e2332405990e301321e148648867000a3ec2871d07d0146028439882a321d233ea864d0f1036e41f466480b3038233c488691050342026c050804d0f021e1443a88670eea1ec43cd810f219203341c6839302e233b40ba82e7222209cc0385087816e441487881c10342013484380052056043c14d8faaa10f02dc88290f103820684050804d210e05c401180cd021e1e7442d878701320a6c14e82430c263482843c1b700a6421c87181c1210e44540ba910d220a055c83d81a1009a02643c3911110b6443c3f8827704aa0dec682511585360a446825087a21a07040d080a3014201343989087016e444404c829b053a43a46905111a20a43c40db81c1205a068402686f30dce1e143c3886710b61e6c08780cf2222436454e9113868a0cea888cc71204a3222843c175036e070439c873500d6067c8878273210e0c0c1d5510f8156441487881c10342028c026807121361de43bb841f10ce21dc3cd8783022a0264279829b053a3484309841aa21b41f488290f1036e070c0e081a1013602840268d1f19aa33e405980670536443404c87810f0a21d443387750f621e6c864810f071a0e4c0668005019e342c0b88c9905ce05d4812827300e23202886c1c30e62442e88391099dba34a2882c22703860c1c88290f319d1441e05180a10e6212548748d30a20b089c050873121ea4404881cf6d19b1440611390fd203e0704671903103420134033829b01321e0443a876921ff10bc02b50fd805a00bc63990251915407e398901ea1f70a8c67d50f987260b5a87bc731219d43d618390f381423c72878c22702ae41ec8168ca120fa328c8778cab0ca243b465850ef8e623b72876c0a3014243ae39890e98c261afa873c5bb097543961c682ee9f8b02843988f3304663f1465150e381663fc466550e181421cc4799823321bf3f146644f4f809a3ebc42387c3046600540038f4ea1bb3f1467c4faf809a1dc43cf8fae8883125c7914227849e110481681c10de61b9c113834112e53e8e7d18238a1b73b7466850d98f6e1e740d0804d021e0454066859502e205d40ea50d781320de486ac78721a7216c3f850cba0fe3322864c1a1009a043c0e980cd21951106220824f2191434632890cf9dba346a7aec5bb0fef02647ae81d88883055c83d81b7038240b40268735193e) (q (ReplayFast.packedGroup 6 0x1db405a8f5318f6019411381a1014229ec794849721ad3ec686a80989e531cc479490b304e609b27a9c0a301421cc435f86bb0c061b047d8823898f70a7c11381a1014240fc448c7bf10ce1fbc1bc476d861e0a7c11381a1014601341258c7b19661db465d8cb9074641fc05b8891216e32da63dc24b061e31ec66590cb19170d6c53d4c7b84960c3c0508a7b06b642ec4c383a314fd261e83f8cee801b12a4127822718f632f411b8ccf0952043437986e7068202847e08c8b13563d4c687800d0e623b7468d8565130d3f7e150804d016a02643c0878510ea219c3eb87bf05ae08d434a8fee801b089c65e8065208a068404d80a1009a1cc40ee83a31f0e02d414990b11a42125c797827304da33c40068fdf18f942c614980a301421cc435f86bb0c061b0411a8fb19dae0b5a63dc0a1021a08dc7e08c8b135612a411380a30e623f9c659824f1f6231ec14982990542332c6648cd71dc60b8435d4c7b844e32cc03281a1014602840268731199a0e6c66580b518f6335c35f86bb0c061b0416b87d910ce1efc11a8fc321bd40c61388cc898f7332c24b90071f0233224d5c237021a089c0508c7b1f8226ac65e8fe719653f060de81c9199d26ae254824f0142043411b8c7b19160e3425480a30e721bcc37387370e623ec41a08f531f820a4c14c8f8719e209c4857802718fa117c2428d1b08ce15944d54fc1a08a034c03281a10146013439880b7091e02643c087830f0a21d443b88670ed21d543d2880d0f7e08d43018edd1a3615940b181751f820ec40048417083e01627e0c09b009a006c224802b005a11840418c7c9ea741140d0804d1f823d4c1194fc18146028439c87370e620a4c14c8d0519e209c4857802718fa117c2428d1b08ce257a7d8c4a9046e043405087390e6e3f9c1c1830721de33442b28fb105260a646658cc9215e31c4242846713553ec602681a121c23d4e3e188470f3e425a645cd1f1fce335263dc4a9021a1bcc373836d061e0d0412789728fbb0194187829f0342026c050804d037a425c3ce885b0f821f34870824b1996432c17381ff06b609cc12d47db90ce1e6c84b476d998606f465944a9846e043411380a10de61b9c3988cb5198e3f9c0de834119c633a425487590aca400a3acca9d0ea70dbc56d475187463382254c237198e02840868fe719c6089c65a84a719b20d6c0f08ac0894f02841b8c7311ed908de1b88751046e129c2548307110e3382254c3710ea208dc0e48ce9044e32d405981a1009a425c3cb88750f6216ec0ec44a78ea20dc411b81cd021a028c05087350e6e1cc466d8fc1204e1d4a11bc1c90166089c0d080a3009a1cc411b8c7b094e1ed43db886710b61d643b6879b0f7e1e1c3ed84a900aa092c11582291972342c03280d30132006c24983b1216112a605981a1009a000c00281110952092c11590c71a1512a627980b301460284026805b083e12a485d82991f861a6e301841a895300b40038003005602cc0d080a30142013439882931ea60b5c04c823502ea1b0434d86bb0951129e63d81c90166068402681d903a605d425387970f3a21d442d87690fae1e1c3e08c8b00aa00ac0018007005a1f747a9c1a10146026c050873105260b4416b8099046a09cc360869b01021aec6414c8b8392092c3eec5bb1a15129e0d080b303a6076439a8237060e0e0c0e68c7b075e072411384a7049632e468581770b72323c0a08d08894f068405981d303b21cd411b83070706073463d83af0392089c0268fb100ca034c7a981110fb21f746458867108e342c3b687890526016c25380989f63330c6458111019e0c0c6434f5382ea07240d080d302ee05e40888c8b1a16320464c829305a209cc80b4c8b8b2a275a63dc237060e07244438d15044e32ec03280b30342013483f909d19de3d4c14c90c6846f089c0d0903118f632e465d839b046d31ee0d090310166013403280d3212e41dc3ce817502f2216c11b87870f823ec41cd8c7a8ea30dc411381a10ea2322c818910f197a3414069907702ea05e48338c7ca21f06843a88c8b01660a7c86c50f19dba29a2645c751039a043411381cb06e206840268cb519c6034c84b90f120ee1e6c639817502ee219c64587ef202e0a1466c829b22070d6c1ba4751839a043411381cb06e21d4465a8ce3220605dc645830319c144367df87d8a207089c65a80b30342028402687311a320d6c88150f1844e32d4032837101660684050804d0e6205e40e98d190f6e0d6c42d8cd90ef609b4139802d00e134660698065221a05823a8c1cd021a089c0e580b30342028c02687390e6a0c3c65e904500ca034c3a881750332066c88781d300820eb43da87b710ce216c3ac876d0f36207408884f30b5216d468c80570036107c1d884149a33026c05080311a320a1c04282eb08c211d43608eb71a351d46113830f197a019482280b3021a068404d804d22221d44015802d006231f468c80810106419c13984751f0e346c1258293091a3cba1b8c0b3021a089c0d0809b009a0e341b88307070643c41878cbd00ca443c88890450ea200ac016803118fa3464041906708ea3e1c68d824b0526123488dcf2b00b51d461138cbd01a601940e6810d039602cc0d080a3009a1ce439a873100ae1da443a87510f2e006c08883b109e6117c2d48d1b0bb20ecc68c91178866) (ReplayFast.packedGroup 6 0x42cc66281a1014201341208d17060e0c8c1ba8cb10fb61fba34bc00d21e6089c006907d1f360684026869701321e1c42d87f1060e0de2253c227001a41f47cd81a1009a32f469084a70d2f1cc434b8b16a1bb003483e80a30e62028486a86bb1f1208dc39a81cd075a2c6c1c98d2109220e4c1138cbd001a41f47cd81a1009a129e04c8785094e219c8798ca90f360c1c84b50db9a3e071c65450d782f20e4c47650d58e6a431e39b86dca0631e0404c47dd87260d6c50244a79a1e0c8c8794237a22a0a54678400d8fba06e48188cc70166089c65a8065001a0684026823719d2407c04c878110ea205c05187310142129c35d86c10b7610bc25d5031801a028c0508731094e1afc30187dd037208dc113804d2062330c66a80650166093c8638731219b3b742468d28a18f068404c878510ce1efc050873113563f0c86e5031801a028c0508731094e1afc30187dd0372089c0d0804d049e40c465980b3207e42dc138802703fa117c4d58069198142de7cd8cb703fe26aa81fc73109263eb2818c24f001a028c0508731094e1afc30187dd037206840268065207e40c405b89ab0926436a818c0a10e6207f40ff9030a07f0194127800d0146028439884a70d7e180c0d0804d016640fc0fe800703fe09c47c584931f2140fe24789aa9fbf093c4d5400d81421f740dc81c5046e003411387390e6a40fc14f8293053241446678d1f19e23414857819b18fa17541278fdea07f1f740e28ce305360a5466c907f19b53f7e0bc85bb1169129e3ee81c5094e3f167e282a10546338a7e2cceb053e3482253c0b70fba06e40e2823701421cc42538ceb19ae34846988fc51eda33ea7e2c227198a01940d0804d1e4602643c188770f921e9404d873106b607fc12d82731e4e059444cc5651e41129e05b87dd038a08dc1138731113233a468f8cc3094e33e41ad8fc5092a44227e2c4a719f207fc1138cc300ca0684026873101321e0c43b87c904c219448844899816e1f740dc81c50e6a42dc1d68fc5113240fc7ef8cc719c633948638cdaa1970e4c5834fdf8142432c7ef824b2175432e39a81c503720eb4050873103fa411413890bb199233d4863c3930aca2c1a7efc4970342013403280990f0e216c422878510ce1efc39a81c503720eb44d58233060e432c8638fdf19a215943ac50cb8c06125c0d080a301421cc468d8cf10aca09c4013841d09e6168a863cfdf0726431c3ac4fdf80ca125c5838fdf218f159468348998e6a1f740e281b9075a125c11381a101421cc465a8cbd196632e465b824b072609c444c81fd1fbd3f1639a87dd038a06e485b83ad092e089c0d080671f8a32d465e8cb3197207fc12583931fbd42de1138731216e41ec861d07f21e142de3ee81b91f8a432c24b80b70342013403280991f8a40fc3c3885b108a1e0443a877501421cc485b856519ea09b48578273218631fa85bc1a1216316ec2cf503f81460284398843d08be009c1388f8a9f8b02dc39887dd038a06e424b81a1009a019404c878710b61fc476e8fc49fdf16ec56e4fc583421cc463d83910f76346a1c8c7290e620d6c1bb8adb06f62b9c1c885650ac61574327864919ca3114794c3110612218a63dc73118f6333a73ec65115ad31ee668835b0ca2159456b47dd801a028439887dd1eda328a4d5cf3d04691f760068237195e4334650876d044e327403281a101460284026873105321f7465886bf0c06093c11a87c3108e1e2405b80988fbb003411b8caf044e327439890ef19561eee2b284a98ca22ff211bc00d038e3284127800d038e32843b68227193a01940e48ca9053e06f464f80b30342028c050804d0e6208dc2548cb10d7e180c11a87c31dba211c65587890efb123404c44a98eda089c64e8065053e02cc0d0804d09521f0c42387890d3b124404c44a9853e08cc1b7897e846f00340e38ca10eda089c64e8065039232a414f81bd193e02cc37986e70682068405180a1009a1cc411b82350c061a7435f8ca519623b74655849501321e043c1887510ee1dd43e484a919460d6c32882608d3b1db41138c9d00ca327c0598ca90342013439a82bb075a41048588cb10d3a3f7a3b6c0a10e6207f40ff8271194508de026800d038e07246548227193a32840de8c9f016608dc032829f0de61b9c1a081a10146028439a87310f861eec42388750f121f5c3b68f87075a0b5c82086c11cfa1aec658476d838e00341138c9d19420724654829f03421f0c42387bf10ce1fbc3be84a919460d6c1bb44a9844e071c64e8065037a327c05980a10e6209b48578273218631b211bc065053e068405180a10e623f143e187bf108e219c3c487ef01320dd41ad8ca304e2009c22f848d195500360d080a1009a1bcc373810d046e12a44d5800d06da0a7c18783410eda31ec7948fef015640fc0de87dd21c231c43df90af10ce33243f79102a07f0db4086822703960c3c14f80a1009a1cc453d835b207e08cc0fe8271217631d483381dd14fd40fe0d088909fdf0684187829f0eda3d3a7a9c731092a436a794c237095226ac006830f021a1bcc373836d06821db463d829f009a0aec05a8f531e521f747f78d308fbb0c3c3b68c7b06da1cd40de83ad0fb93fbe032829f1fde33e41ad895a9fdf068405180a10e6209c4136802704e6117c79784951a513ca6026829f061e)))) (q (q (ReplayFast.packedGroup 6 0x89c006907d1f36068402680990f0a219c3cd878310ee20343c088750ed2097c653911d09e642c487a8d10a163028c02683b10012105420f80569f3b003483e8cee82531e1c42d88450f0621dc40687c90f4a3e6c0d08731039604a40b28163002e3c9c1ad8d211dba43d468d4f278f0e216c42290b1199104a60d0809b0e6205d409486490f16333c76e817702f2346c6498c7d0ca20104226846101051e2e1ad8ada8c93335c6908f2706b609cc0b3801504b504a6664911f19f2167c0e88129160d0c4e3c5809884bf089c006907d1f36068405180a1009a1cc412f81b9037606f489490f1224e405c1ad80990f061e1c43b885b0f4a1fc48768edd0f7631ec18980d302c10c4e1ad87290aee34646948c450ac63ab41bb837b0c92193c1b483129a330d6c398864698f732bc2b28caa8f7734c42b28f2084bf00340d080a301421cc463d81c9038e097c8788f9d220a3b74875903906b6442468c87baa21332c424a8caa9a33013468c5105a0fa43ac7bf50f1a1e20a6c14e90eb1a4143c683e8cf121d63eca7cec25f18f6071c113800d20fa3e6c0d080a30142013439880990f0621dc3d287c91dba43ac86f90f102c2005406982611f3a32c2878cc7b04be437c3c288670f361e0443a87b10392164c0d0815f06b6441466750df8f0a219c3cd878110ea1ec40e4800d20fa33c48788cc884bf097c87690de8f771eec66b50df892212347904f7f9f16125467d425f98f60724006907d21da097c624cfb32245097e63d81c921da056c0ba8227001a41f47cd81a10136013439880990f021e0c3c2887510ee219c3b487b10f4a1f24406879b19223b746248cd71f82334427d86510896097c230806f04e6021c6384c4982b215dc0ad8175038e07241bc81a1009a1ca40bd81791efe447484b84f309860c1c2d485b503b2312486f86490c9e194468d8c450625437e113800d20fa3e6c02682612076001c888805698930c1c3948c491a423c8481d86530c960c4a7bfd06718d93246113800d20fa3e6c0d0804d01321e14433879b0f0221d43d8837919e23e2c83390de98f7089c006907d1f3606840269127202e31ec0e590ed1e860a7404c87810f0a21d443387b10f3632448848caf1efe3352884cc91001a41f4893822718f6072c8768f43053a405c7cd81a10e62159476e8cd11eaa32aa648c227001a41f47cd9017034201348938c7b039643b47a1829d01321e0c43b87c90e6205d40ad8c9102ea0de439885651dba33440bc906718fd31ee006901720fa449c1138f9b034201340e2912906b60a6c04c8c7b0f0621dc3d287c902c2005412d8273044e003483e8f9b0342013404c878710b61fc41bc809b014244241bb50178146028439890eb0882442a63dc175001a41f489381c522520a6c1ad82271f360684026873101321e0c3c3887710b61f243f890ed18f634c4648ccd51dba05dc0bc8d2919323204328901704e6097a63dd12905360d6c39885651e420ddc6488edd18f5324639c873502ee074456e85d3026e04ac6484f218e623c82876d0ed001944a63988d1f1dba159468d51279f16159467c512581a6328a891ccf1053a3482882d0db220a44727bfc1d31efe425a890c0a301361ce439b87310102021c010804508be11fa858d0b119f1447e6648177191944760268110a21f028c04d873108b6020c63f8565190144261c682e6a1f7003483e822721ef41ec534ca69198943d6328844ea1e3089c006907d196e068402690f0a1bf003483e8cc9044e32dc0d0804d0e7231d40cd817921be33e4878c1c71946425c68c90e186de074a86fc56512553ece14d90fa9f5b0c1c1204f2389e63aa60698110962f16ec75448999f82347c0dd8cd48d2f3e1468a44a79f7e206a1bcc00d014602841bc84a71a0a43ac7c444a786f2028c05087350e6e1cc42538fb3204e3432323c65115cd13ee14d835b002e00640b3844704c1129e113800d20fa3e6c1bc8ced0536068402680990f0e216c3f8878510ce1e6c1138379197200340d080a3014201342538d0b038e329406990f5021d129e83e8ced05360d6c3988adb06f615941838d0708be009c12043798146028439a87370e62409c2538227001a41f43988f890d2e13ec006907d1f1208dc25386470f760de23edc35b15811eee24a87da86f3089c006907d1f363e2411b81a1009a02643c3885b0fe213ec87a83788c8f089c006907d1f3606840268cd7216606f46988f2301321e1c42d87f121ea0dd227dc00d20fa3e2411b84a7044e3e6c0d0804d0e621eec27d8cc519ae42cc0dc81bd196234c40698f2301321e0c43b87a51132059a27dc04d044e00342538f8920fa08dc3dd838f0e622c5c27d86510fb6191c7d647db8e623d4c24b87da8c8f0d6c113800d20fa3e6c0d0804d01321e1c42d87f121ea0dea189c3130616218a27dcf9b03421ca46648cb7188212440dc81bd0132328c67c87830f0e21dc42d87a5108a3e2c27cc0d30aca1934323816702c6167c2d183590afa13ec27c8862962f1cc48348b17199206f467c8bfd21bb15947c54b1786b63ab23edc1bd22111eee83e87310d2f3f0465e8d2119e2347c3dd90f6894f003405180a10e62435435d8f8921ba129c1c986c71a41129e86a800d01461cc405086bb1f121cd40e683ad21ba41f411b84a70d2e0814006907d044e) (q (ReplayFast.packedGroup 6 0x1ce439a82ab0623140c2ec82278192029a0afc0d3061e3ffa0acc7311dba057c1138d311a52056405980b5015633546858c811ece347c1888377854a42ba0acc15f044e34c469481591a3e3dbc67c865106ee33a434b8f8886ef089c39883591a16092c4fc4359801a0aa47ab838682b3057c1138d3102b241f4188cd1919f105660af82271a62125403281ad009a0a8c04c878310ee1f24674815919f219441ad81ff04c105661138ce902be34c424a8065035a013415180990f0e216c3f8855f0ace311c39481591a16092c62286c306b20dec1bb8ead06220c241c7864d10c50d663618065035a0a8c1ac8357040618243038862988b0a8c3988fe315d309cc21fc20704dd05663c188770eaa1e0443a8775044e01940268731054a42bc1368271190209cc0fe802d04f201c421f815900351fa604f82ee8ac71fa4670455d8776030c24442278e623b7411343919e86348213cc02d00e9080e04c8789108e21743c288670f7e26ac11c86a504060c443618862844f057c2b2855d0ac611040d78065009a02dc13c828f01321e1c42d87f1072233d41138d1b05660aa46728d070fbb092c7c042278aca34ac39a873706b6089c1538f28844f15941138d2a8723110403281af016e013414780990f12211c42e8d2b188a1ca439a8737055e41f41528d1b19ca1b6468386c904961a8c57486a51fc60d641ab86090c0e19bc43142798aca02dc0af8d2b0aba158c22081af00ca0034026827906e233d414e80990f061e143c3887710ce216c3e4879b0f7e1fc41c88f7f1a360e2c18387dc9eff34ac39a873706b6029c32780c91e531b6468386c915d1193e39c87350baa3fbc6684391853a0034672864f1a360e2c1c383070721193e67281ff053a31140d780650e520d6c12d826106ee0dec33783670c9e3ca213cc565016e057c6958441035e0194006804d013e0dc467a829d01321e143c3886710b61efc3f8827922520e2c1c383070722339418f8d1087230134799824b1a220e6c68342798aca34ac14e81af0e6a1cdc1ad8377071a1b4c57486c905de341a113c35b035e0a741bd856519ca0e441878cd118f604bc688415f8e623b741138d290abe159c623815f00ca01343948731016e12347bf80a5051e0aac15a82b70562342c6748d1f19f2092c0ff81ad1356026430187830f0a1adc43b88670d821f243df8fe304c23ccc13c82750ca63ca27bfc227016e0034026873109421aec360837119f23dfc04981ad1f3e068c68f8cd507160e1c7b38307065e0e346858ce91daf092c16b8ed71e653dfe39886bf0c06089c694848d016e019402690eb19d20a640ff8fde9eaf0e6c68a47dd865e425c63d45df816a02ac63c4227844e0adc8948227056a0aac14780a50aba158c2b281af02be019439887dd1dba177a094c12901313c5643a8817096d177e02687290e6231146838ce5016e123c0ff824b013226ac3c087830f0a180c43a887710ce1adc3eb87c90f7e1b041698261046619bc13a85df1e511f7611382b121b9089e00687390e6a1cdc39884a10d76089c22d87dd08bd089e39884a10d76089c2b2800d1a360e1c77790d48fbb0eec78a80a68c9309dc3ee4227801a1ce439a87370e62089c14d8649093a116c22f80a70d760eec78ad017091119262b281af00ca013439880b7091e02643c288670f7e128435f860321d633941278fc286f3001402b42278aca089c1bc8f8a844f1cc47b68cf482bf056c0af8f150c923d5c15b82271a3d3d5e657800d044e347c1c58387060e0e3483b8cd51eae3452324c6491efe0adc8944f7f8e6e1cc47bf849d08b61ce422f83bb0912003439a86bb014e405e06186dc9eff19242b28f1502be056c0068c7b1a360adc1c58387060e0e3483b8cd11eae344278acf15044e347c15b901d1a29089e398835b044e33e278ac64922520adc0068387203a159439c87370e623dfc24e845b08be029c35d83bb05ca3c542444f7f9a360adc80e8d108c931cc41ad8227224d0de6398825f856209c4013849d08bd089e1588f6c82531e147df8058801b02dc00680a301421cc40948edd21d643ea094c227001a41f47cd81a101460284026825f025206e40dd81bd21e2405c04c87830f0e21dc42d87a50f92203442290eb06f2058c7bf912486f31cc476e864906f23244069816706b642c62548d1a86f332c41bc8d208c931ca43988c4119e23e2c6518cf919f6034c0b38bfd06ca13e21bcc0d306b6059a094c25f044e003483e8f9b0342028c050804d0e6204a40e481c721e243b41bc8edd0c923dfc3d288770f0642c404c4f7f82c60594069835b1951192605080a3001a0724878822720fa3e6c0d0804d1efe437c04c4379a1da04a40e4825f0e6205d41bc86491dba42c63c590388c9305d41bc90ed0142028c0068129039243c40e3825f044e41f47cd81a10136013439880990f021e0c43a88770ed21e943e4880d0c923b7464880d302ce0d6c6678d1b222243d47cec00900ad32466548cab09f643d21bcd0ed0142028c0068129039243c483e8f7f192104a6006907d025243b405080a321e23d0c14e83791f0a33ba094d0ed001a0de480b825f044e41f47cd81a1009a02640948f85038a3d0c113800d20fa3e6c0d0804d01321e0c43b880d04be1cc47ce8edd2162005c06990f5195542c67ce87311dba) (ReplayFast.packedGroup 6 0x3f54281815f192217642d18f7e92fb0a94053415d893e00660ac8065009a1cc400c898702ba347c67181af1dba346c6798fc5072202643c087830f0a21d443b88670ed220343cd910b0762005c4be841f085a105468e84f30a1204446544cf3801a1cc415586bb0d7e44943018cf1085e0a6489749878e62123c866415d835a00640ac8065001a01348998fc501321e1c42d884502ba33a456d859f06b616ec66c8cc70b470a94113415d8e623b7403281ad009a02640ac815d085a168c3c5878710b621143c18877101a06b40ac806521d5168e20f8065035a013404c878710b621143c188770f4a05641d88017082a059c279835b02be168c4c38d2d026e32ba0aec78310ee1e943c088750ed206b40ac8065009a3e5c0ae835b06f30de40b3415d8e623b743c3885b108a1e0c43b880d035a0564032815d0b3e2d0c2db907f1f1633dc224843308c633ca899c159001a1cc415586bb0d7e180c89291330f163362899c1ad00ca0a7c898c42f225f093c896c04d01321e0443a876900b2001c4d551258e6209b4254c2e3014d00660ac8065009a1cc4052848b0032347c0d78edd0942346c7e2839101321e043c1887510ee1dd4406910b001244942548cf0a24b1cc41bb826d18fa09cc2338074a21743d42248cf108ce0ddc63e497d809a002412780588033122c0ac8065009a1cc40d684a11f8a02643c1878710ee216c3d2880d108a3b744be910b00321e2c875c7390e6e05742cf84ad08922df47c58377090905766948cf908920ddc2338c80803301340ac84a1091601940d68fc5013230fc006878310ee1e943c3885b108a1cc476e897d221610b420f8789108e21743c288670f7e1ce439a83b1002e00640b3835b02ba13cc20c860304760dbc4c38b070d4a0e8c25990878baa2fca0aec1ad0916057c2d18caf1a5a1424098815c987f1e0c43b87c90f4a06b40328f21210e13ec875497d835a122c03287290e6230fc6748ce519d62b6c5fe859f06ae16ec2db84f912fa331a885c1591f2e43ac5a184090c0a2fda875c78310ee20343d281ad0916027c0ac80651e42421c224835b08c2118c23381651a4a320c86fc1751f6b01140414f978f0221d43b48f2292fb32840988ce68403119c5ba415d8de61b9c0ae8123026e0ce20aec1ad014a01943988023019a035c138816702c60d6c88f4159816e43ac100815d1d5a0e4424881591f12341414b912482b343ac0ac800d0b6616bc0ae87390e6a0a9c4be8f671f03140c2ec497d840243ac0ae8ead07221244878912482bb056400690eb0b5e16d42d984f304021ce439a873722160e44248912d22561b6486f8fd50a0617647f382af1f2e1b247c081ab02ba3284125897c9f031b242488065009a02643c0878510ea219c40b879b09760e3c216824b1f0233da7cbc06502ae3e5c65280d31f6a3ffa896cfc5224944ae2d785b30e721bcc373873505523d9c1c3838b0bb20e6c282833ca24b056400690eb0b6613cc1008065009a448e7ea8ca901a606ac88dc0991f520442885d0eb02b21cd439b8731220a442c1479026a217056410090eb220a1cc4888910b1dba123468d51118e6a1cdc39882b7204d442e0ac800d21d616cc1008065009a338c682824b1faa140c6548d1d035610b488d5105801a181a2afc7350e6e1cc42af50fb82ae068c7f68ccf065e0e2a876c73108bd43ae24f8158a1bf0a5c1508cdaa1bb41fc67a4201816e0802857c30f203b194453b5017854e029a7efc7350e6e1cc4248855f1e41080687782008407109425a420184020d6c0ac800d0406122c7ef8fd5202e3ab42488d2aa02f32ac1b686f30dce33941a08fef861e29ea7efc48d04053f1e1c98aba9f3b016c7abcfe903b1080e100829b035a0564032800d009a02643c288670f363d5c68c8fd5093e080c6554f5784020a6c03281ad009a02643c288670f360564006849f0b6613cc7548f57071e3e740af8fd519553d5e15a8fc720513aa6006849f0b6613cc0268ea91ead3f1e15390ea9f3b0564006849f0b5e16d42d984f304020a6c03281ad009a02643c288670f361e0c43b87c90f0221d440b835b0e620e3c0ff82610886057c7ab8f6f0d6e1b0475b4f6f809a180c7ef4f579faa32c20afc1ad00ca057a791c04d1f39159e2da84ba8abf0ad48134201a1de3dbc2488f6f054606b40ac8065001a013404c878510ce1e6c100907d1faa127c1018ca284033dbc1518065035a013404c878510ce1e6c0ac800d1efe41fc1c782011faa127c7ab8caa840305640d682a300ca013404c878510ce1e6c1c785670abe08021c7c00d009a3f5424f8ca104073c8c2d942018546013404c878510ce1efc3cd878110ea1f5c1b6800d0de61b9c394873106e202942d984f31faa0d047cf824b040e09bc13982d105a60e3c81d8695135608e4100830f1876080a7cfc04d1f0e045465243118e721cd424f85b3062216ba7bfc2a300ca06b40068cd91faa127c7ab8ca29edf05646908d2b091a33ec83e8ceb06da3f140d68065001a3f5424f8cb11eaf16cc069830f09e63ffa794c0a51f8d34862518d211d5b0ad48754d21801a128c0d686090d863f543268cd919da328c623c24b188b0c3c7a746c3852a0a7c66d4697894616cc27981ad00ca3f543268cd902be328a326c7350e6e1cc415890268c13128c303c5b30b5e))) (q (ReplayFast.packedGroup 6 0x29a304c4a11d5a1cc405b84a11dba0aac35d86bf0c06349414d806700320034026860915b2261c04c878110ea205c73e913119c939f636080b7003241ec221842f096d349600c800d0e72349483e8cb702de05cc06c84a1202e34be06180c9033d312600c800d0e6232f46248cf09a4b02dc1558019001a1cc425086bf0d76180c8928f8b19b201a4246829f085e0c4456c912e9a4300640068731198233d4624cfbd02e52b660d881b5195e40b46614019816e0062406c12f06811d4e2488f428b3f013476b45639a0e124c68544fb87262ada113c759160d056613782731fc5006600c8159001a1bcc3738731044e122c248848d130e3c847ef91111dba3f5468d8ce51a420d04655837986b60c3c53843578e623e62113c01902b21cd439b8f970db2089c7c48f4306ae1b244ea824b0ac50d5e00c8f97044e3e247a18cdb06ae33b415790ba86af1cc476e8d0702b2194412789d2844f006439a87371f2e1b640ac8227187e3e5c1ab907d18920194026815900321cd439b86d9044e167c0d680990f0621dc40687c90f4a1e0443a876902ae13ea1abc357001a3e8c7cb822700321cd439b86d902b23dfc7cb822700321cd439b86d902b230fc7cb8fc500ca013404c878110ea1da411383571e4233ac125837900b2107c21684251a5e34941dc841509e614240af8cb086f3019402680990f0621dc40687a502b200ac0048005000e00b422481630ea6320c230817504e602221abc22700321cd439b8f970db205641bc907d1892167c0d683568b3f1cc41c88cf10d923b747c2435780ca013404c878710b621143c18877101a1f243d2878110ea1da483e80190e6a1cdc7cb86d902b2055c24f8e7d06ae13ee7908cfb216613ec2cf8f5c86f3127c679873102b23e5c00c87350e6e1b641138edd1f8a0294032804d06f20e446718d1b0d92092c5fc8fe30ca209cc1368cf086f305647cb80190e6a1cdc36c80a50e620de4138826d03fa09cc3a98c3f19d51d4e032804d01321e1443387bf02b2092c797875304650de6032804d01321e0c43b880d0f921e943c088750ed2006439a87371f2e1b640ac8157187e3c8467d90b309f60de42cfcad9095e1122113c0190e6a1cdc7cb86d902b2019402687311a0a343475481ad1dba0a8c83e8d070132336c3c288670f36089c7918d0b1f6e167a791c00d0b6614442798f9e8b3f06b4032804d054602643c4884710ba1e1c42d88450f0621dc406878110ea1da40ac859f0d4a12cc2588f230891089e00c8253044d3ede5fe869517fd3e5e7cb8019094244427cbc0191f2e12842af4f97801a12847cb8fa3835a06ac6798fb719513e5e7d184a100320564032804d0e623e5c6718edd0c9a092c1498d1b19e202640ff87831ede21dc35f86b70f4a203404e86c11fc609cc13b8c7d00860214040846102ea113412a81649f2f006439a87370dba01940268fa3052a02643c18877101a1f243d2878110ea1da425081590e621adc7cb835b1eba059c56c8017002a12bc7b7844920053e5e7d184a10e621aec158842f1f2d3e8e00c815909421934754437982b2019402683789f2f019402680990f0a219c3df878310ee1e943c088750fae1da40ac873119b233c4125912d00b2180c00280070d6e059c11986c106de0b5a7c2cd1b0ca22fe27bfcc3f07213d760ac8065009a059c56c8005002a0164162825a9d53428c56d4c3f8d922ffa27cd0230532336a113c0a52175006600c8227091612442468ead1e41089e00c82a7001a13e461f81ad044e43ea61fcc3f00320034153838b065e0c1c1c38f8506da13e483e87311d523d7261fc4f900320a9c0068c3f1d5a3dfc1888d1e9eff0a9c83e8159001a0c4473ec73119f234c476e835b1cfa34a261fc065009a13e400c82a721e2026483e81590e623e5c7bf8c3e9f2f13e475680189eff13e400c82a7001a089c3c3885b108a006483e815915b6167c1ad85bb1991181e2c9860689f30064153907d001a13e41b68f6707163e1487d8307065e12847a18ea980ca0134677829d01321e14433879b212e329a620d07503b113e627c849f19e513e600c907d0942056439884f9187f33c41c88edd216113e600c907d09423124032804d01321e1c42d88450f0621dc3d28159187e0d5c3c5849f19f10d5e83e80650e521cc456d8bfd0b3e0d6c1ab85bb0b6e3e2c62084f9199233dc0988ca299e706b40d78d1e8c0f1ce439a81cd06b316ec8434019801a00641ac848b2256261a1acccf3003200347b381590e721cd489585d506b23aa466343599ece181c154800d070e0db439883591ebb0e44666ceef0d750d66666800d05520e1c1c68f5d06b1333600682a9070e0e6c7b38ccc9ebb019402682a11eb933ce00c800d05520e1c1cd8f6719e6068c6664cf3894200647a182a9001a0e1c1cd8cf319c13aa66748d2d8b762fca679c00d00320aa41c3839b071a3d9c032804d054202643c08875199a1ec484e81d299233e8c04c4607835e068c66a45a385323cca0aec30f1539006600c815d0916124424691051e4105760ae801900ca0034026849f0b6644142798fc522450e3e43b880c82bb0064006815d0916124424686071e4105760d6801902b20194006804d0e721cd4398815d0b6616bc27986071f8a02643c1878510ee219c3d287c9101a1e6c754838f1dba) (q (ReplayFast.packedGroup 6 0x330465a848d04960064660806902b200340268099200e1e147c28cb710ce0adc3df8e93071515760ac8019001a1bcc37382a9070e0e2c1cd904d067905663988159219e00640ac9051197a00340b980cd004615742ef907b00d21adc671907d19e208dc3288391056a1df450181b31a3e157e251855e940701343ac80988efb122c7564759809a1e14433879b1f5a043a35bc069003205648288cbd001a05cc06c8c9302de05d42ae85df2056341479d876b10ee1ddc35b81a5199e3de463e846700e51ade2ae81591a0a00648288cbd001a05cc06c8c930bbe3cec3b488750f2e1e041498069019a013404c81110916124c27985b31a3d05663988edd02b10d5e36484b684eb12742af4159803241ec13a815920fa3e148168f2104ea056483e8f85001a05cc06c80cd004a008c2ae85df205a3ecc02683571956325467a802f00ce1adc04c848b1fbd1ade02687810f0a21d443387690f36015c088810f083e13cc18386b686af09d40ac907d1f0a00340b980d9019a0094011855d0bbe40b400c907b06123ecc02680690efa006483d907d0ab601343c0878510ea219c3b4879b06ae19446468ffd005e0c1c02b8111083e13cc35bc2410c9b029420a43578f0221d43b4804d193600bc128805482b309d42ae8019001a3f140ac902d02de0d5c0d881a715b2327c24f900086af157413a8fc502b2177c816864d14060d5a326c2751f8a15740ac902d0de61b9c1a0864d091a40d41398069001a05cc066816f02ea177c816804d01321e043c2887510ce1dd43cd8f7f0d6e1d6487e8071050a31ca3acc069009a02643c288670f7e1e0443a87d70eea09cc00c907b04960b4c79786950eb226ac11c8443000e0c3c03a828518d91ade0268ca51d52336a326c00d02e603348168f9914f5056600c800d198a3e1465c8cc1196a01a424a81590ac706c456c8fd51939056612580b5003241ec026873101321e043c2887510ce1da43df8563193a0c3c64882330d2a07f40ac4563849602d400c856301ae3cec64345638032013402a802b0062081c01483b9197d15861c981d28ab73b5c65843099a0e33b43288d0c84eb1574250855f0942157400c800d04ea40b40b7817302ea03642b082b10612023c0d881a715b232946428ca3193e16cc281802f1ef232b46368277085a426a184c55d094209d4816800d0bbe05cc2b082b1019a1b0c02683090b6613cc2ad8cd91942339403381110f3a216c3c3877c8ab712842ae87350e6e1cc42ad86dd0d6d156e250800d061216cc279855d04ea40b42ef81730ac20ac406686c3009a180c2b1824b0ab63f0c03381ff0f863dbc423879f091a32ac18781168ac715747c390d919490c262ae84a104ea177c2b082b10d8601341848cdb19b243f46748067203e02643c082511eb10c262ae84a104ea40b400685df02e6158415880cd004a1b0c184824b0ab619342b18c451955193639890d50d6d158e0ff8067009a180c7b78fc309261f0c6578847061e3eba184c55d1a0e3e1c652856300d23ffc18484f30839158639a87370e62409a2adcc4519450c26676856303fe3dba13ac6c30032003465c8cc1196a02d412582750b66144464e81b1188909d600c864d196e07fc83d864b0ca601a465c824b016a30f402687290e622b64661903f135602647b787850d6e219c36087bf1fc63ccc13a82550e160c2456d85610ab6218a501cce5188e32aa2efc00d016602d47dc85de8c1300340b980d919da323479d8cd8846f445411b8cec8abb006483d87310c1215741c890d10aba31241528cf08abb182400687390e6e1cc47918a0320fa0a9c6978f8508b6117c2ae901694071cc476e8a029a4b00940b94a038c123f14791801920f6003402686f30dce3e5c81681731a5e0d0406682a5140616cc2798a7b1a4a19446728cab03fe0c3c089879d10b61f04302823a9a4b40b467a8ca303623e6253dc04d196233ec67581b1061e3dfc3ce885b0f82093c7994a03854a00340b980cd205a006483d804d15b234947cc8f8b19ca32ac0ff830f14f6043c12a879d1406216c16d87c115621a5411d4f99801a05cc066902d003241ec0268069092a194466c8ca3061e043c3ce885b0f0e026405980ab19923de463a4d2580322b640068173019a40b40268cfb1a623dfc03384410f3a216c3c38d2501313e5e83f8f849a4b02cc0558d249a5f1ce46974f85803243da7aecca320ee3322791c0a50c12003424f8f5d1e4605cc01180d90486180c83e8fb300322b6405b848b009a10247c2806701321e043c48875108e1da442e8f970d8a1a927cbc0b7009a326c01790fe9f0b1cd439b86d319f61b142178b629ebb006424f8ad90c123f1405b80a5001a1cc4791902d02e6008c06682711dba122c00c907b009a3d7403380990f0a219c3cd8f7f0ca233947548caa9eff01346588ea919d53d7624580a5009a348466c8ca300d20c3c04c8fa91ff93c8e00c907b0e62430c6624f21836232c46558ed78ca2328a754c30f021d349666b8f791905182600c800d0e720aac69284a10556003475686090622261a304c7310556128435d86bf0c06182405b8019001a013437986e7062244947778ad9044e0d048168cb5053e093c85b4e7d853e3362304c2ab0032003439c86091a4b32f40b7817301b212846924d2f82de05cc06c8d259a5e) (ReplayFast.packedGroup 6 0x1e0443a881721ce107c211842b1a46349c1dc85090829111e83f86f30dce29ec1a0806d00ca068404d800d0e721cdc13a8447037a167c465835b0f86328462a8cc7009e034c01c848d017602643c188770f4a05840ba8ad795ae020a3e1c1bd0142028c39886bf0136003439c87350f860c3c6278ca700720184546c149081641c23e1c1ff00a2028405187310d7e180c0d087390e6e29bc53b8a71047611fc22287c3008a211c3c480990c1210d475548cb837a026c00687390e6a315c6648cd9194600e424680bb02be13cc2d480610bbf154c2ec459f8e721cdc242819b0b3e0d6c53785df061e331c6238c728bbf327c6238c6c8b3f332466c8c751946119c0bc830f1195111e37986e714f60d0403680a3001a1ce439b86f10396167c2ef82270b5a449c223835b14de11fc21a83b9028a145c20a45df81461cc405086bb03ba0b84890459f8e721cdc2cf8485151a0d6c5378447061e177a546ccd918ea449c233830f151929ee83f806d038e06e4642835b0eb2071c53d4c858e6a1ce42ea8cc9224e34b467c4c4999023354623c17908ce234a5f7c7350e72175400685ad18c6314c2dd8ad494df1cc453b8a71088629ba100c7350e7217546648c75224e33e42dd820095b341fc678488f827a06623a8c35b2039193e0068c5706b62fba2efc751044d01b683f806c8b3f1cdc39c848518f631b42b1c46716f90de67e9807480db01b41bc856319790de60d681ab19e63f54654406d9f36003439c87350bbe0de4534859f00da317468d83910ca2343c0a1864f0f161f362d78f810b651e2e8948ad88c9f127c327406d8de61b9c1a0835b00da33947f78caa80db1bcc373834104ea0d6c5f780c700da311c1878d1919611d763c584478aca31ec1878ce880db0d6c398888f14e229dc22285650ab6194422380d319d634c424f81ff0b6613cc0af81170f3a1e6c42d88670eba1f343d3801b04b60584015806d04e605d40408c82988f34646754bef801a1cc462a8c4f215e31922cfc37914d21bcc37385df068209d46788cf519b2328c67d830f092a157424f85b309e6057c24f85b30a0616bc0068c57018e1ce439a87370bb202c463a80390b3e2b5e23f8a03886a01822cfc039018e07ac041455da24e2a721bcc00d0556157415585df0b3e128418882ab107a1bcc3738341001a31546278c5d0b5a0de22efc5df14062b5c5344ad99a3e333c39c87350e6217542dd8bee94d329a48344ad795ae04b456c4c3d8266344256cca030bbe3f54327cad91a3634a41ad864e95b31cd439c85d515b2347c68c8d3095b31cc42b2878b199e0e442dd865117dd2b5e006873118ba317c632835b0ca22b5c7ea85ac94070aac0068a030abb15746284a038bbe12845014a7b801a318c0998d1494073f54155800d140620f42d64a038556003456d835b18ba20f606380a68fbb02ec668479386b61d662b28ada8d6f02ec6674609801a02ec62945df801a315c0968cf50b3e33ec24a8cd900a232dc13a8f9b1992177c7ea8cfb092a33e42b28f268bbf02ec04c459f8556003462b855d818e13e625080a684eb09d414d829919c509d673e8cf082b3344400cc5651a290036006815909f20064159838707160e34183832f0aba09d47b38fed0bbe126c69742758aba006413a81588abb056400c800d05660e2c18f883d02b2006400682b307160cbc83e84f91fda3e847c28f670abd00663988edd02b20034398859f02e6008c7dd859f001a40b42ae8159003241ec35b8f4306121d647bc8f710d721824328827718fd18260068173019a05bc0ba81592032157427c808b191a182401790a88efb216c3c9475989f2006483d900d0ca2403a35bc159001a40b42ae82b7070e0e2c7f3838d060e177c25191108bbf00340b980cd02de05d481684f90bbe41dc0d98cd48bbf327c0d48cae8b3f157427c808b0126056400c800d009a1cc465a8cb90496167c77182af04e209cc1c3838b03fa3dda2cfc01909f2022c0498159001a1cc47c28cb7056e0e1c1c5838d060e167c36084a10d7509d613a8f8889f343bc05b815909f20034159838b063e0e1c83e87350bbe1adc0b7875903d20eba3acc6b7001a05641c580531ece41e235bc159001a0e1c00c87311f0a32dc1488cb9094233322efc15909f20034159838b063e0e1c02687350bbe05bc0b980cd0d6e0ebc0f680a709161d6404c806700d234823acc159001a0acc1c58307009a1e14433879b021e056400682b307160c7c00c904e8d6f00340b980cd004605bc0ba815905660e2c1978307070e0e3483e804d1ece34bc7ae809f0916019c7b080990eb2327a2efc15909f20034159838b063e006465d44f982b21bcc37384f90d6e40b42ef8753a11e40dc1cd833c8d6f02d405981590032419465944f982b2003437986e70e621adc147838707160e341838753205a05bc0b98fe7067a05d401180cd073609c427c8f5c8ea70564006828f070e006465a8293207a32e235bc6b702b21d4c35b848b02b2157488846b78d6e05643be82af0fba019c0348cf48fbb006483d855d02b21adc3be82af056e0c247a1804d01321e0443a87690c1219443ee8ce48efb00340b980cd004605bc0ba902d02b20134398838707163f9c138838d060e3d7403380990f021e1443a88670f621e6c0e9810f193d1ade2ae80191972))))) (q (q (q (ReplayFast.packedGroup 6 0x75e006814318b105960068f3e815f072c03686c30de61b9c39a83ad015e075c6728d0719a201441c980b902ca34a40e38341088232aa0ebc0af014201b40e581d7038e0dc437986e706821cd41d686c30e62096c15c8cc71992335c64f830f0ea10ae611381ad00ca0e4c05c9041088a156c02780990f0e216c3f882b90ca23364220c30f14fd0ae60d68ceb19f60c3c881425b8e620c2485190be83af1cd403683ad001a0ae434b8c5882bf1cc455b87bb157502be39a806d075a072c36181ad00ca02bc6728d071a563344028839301721f3c0b28d2904b6057c2d781d70f6e216c3c3869c84b7334439c8c7f0336281a0b2ccd1035a01942208099160e2b043c0815b10ea1ec40e940af8e6a01b41d681cb0e72059412d82b9015e057c3e641d78b6a07620afc7311e5102be2c986c30e72066c1b880a50b5e16cc2da84f303ae331c66b8f5318e202bc0af8fd5193d075e0d68065072602e42828c7302f222240eb4505835a019402881d702f2320c24a898683af1cc40eb42b980da072c39a83ad0e721cdc36c85d50572335c66a8565187d0ae639a87370db20e4c32485051a61096e39a83ad001a1ce462c825b1a16127c3e6425b8de61b9c2b141658e6a01b41d681cb057228240b284fb04b602fc24f80a694df33ec66483930c931b2458d425b80da072c39a83ad14121ce439b828d033629bc324806d03961cd41d68a090e72066c53781ff00a21b0c0d6806504b621dc3c1878a84b70d6c03287c91a32096c13b8c8294df332486b8c74940f05e447644fb801a1cc46328c5718a619441ad8fc682cb01b439a83ad140e13ec22386c302ca1e4c6744a098e620c248518ae68fbb1f7462f41cb83960ac41b841cb8396028c39880a114121aea324ccc70c9231ca504c73500da431a503c73500da0eb42ae41cb80da00340e58c5f0f9e1f760a18d108f9f33d41ad8d070e6a0eb4668839315811f0e0a18d148f4b1cd40a183a883af075c47388e30f6e111482d47898f0e026234bc6f30dce342c2b1c5651196089c099834089f71ce439b828d033613ec1ad85630d2e159466a864919011a5e55b8a09072609dc6384563999631e468581790aca235227dcced18ea332467c8179072615944714447801a315c62c8c530b5a0d6c27d41cb80da072c2238563028633822b1c44719b20d6c0368cdb0e721cd41d68cc707262adc2b287c319d1111e03681cb0d8606b40328051088e158c25185af0f4a1a5c1ad81ff140e09cc3ee825b0f9e211c3c48a6d891a3fe2503c0c503d63f3a3eec1431a011a5e3618ced017a1a5a3d2c4a30b6613cc2c986c30e721cdc14684850f4a12343ee8c79017a261e0af8fe118d91f76246835b0162119c0af8a0704ee04b465247a58d8633b463a80af0d2f123434b456380a21b0c0d685630fba0d6c0ff8987091a03140328d0b017a02643c188770f4a1f2412d82731f9e3e540ba8c9901a205823eec98719f1158e39c8737051a12142b1835b0fba32044c3c5650286232e37986e70e6a0ce41d482268fbb119c5038ac504ee1594685456398ea33e42b28562888f01b40e586c30e721cd41d6844702ca1f0e25187cc8b3f14fc2ec4165817e01440d680650aba0d6c0ff878b0f0621dc3d287c904b609cc7e7859f02ea05940b080d318f51e2e2468099017a02ec665459f817e3f322aec7350e7217546768cc919f20e4c282c5650b762c12223c73500da0eb439c86f30dce1cdc242819b088e128c2d785b30bb214141a0859e888f1cdc14687390e6a1754223835b1892159446a8ac515aa2adc504806f03a231c2223c7350e7217546768c75199233e423383930b762bc20e5c6c3035a01940068c5518ae316402880bd091a0d6c0ff80990f061e1c43b885b0f4a1f243f8825b04e609dc625804303963e540608c4d010203440ba816083970d6c0d6800d0e721cd46298bef0726128c2d785b3220617641878505189d01b603681cb197a111c83f8a68888f41fc660848d0142028c39886bf0c0601a465a800d18a2068422380b1017631bc3e18cb2888f32dc0ff829f00a2003462880990f0a32ec43387bf026608ec1878c9c8397111c56c806d088e338c68d855d072219443c586e703963f040de90391f8a4114028800d18ba01940d080a301361ce437787370d6e02643c188770f92097413987dd0072021423f8617077210d420b47dd9a361ce439b873118fa12140cd846702f2241a3c5c1b9038e1e2a2aec44700da028405187310d7e003462e87390e6a15740de8d0f007a2a34755455d888e157403681cb8c8e072a3e1c1db0ebb00e404d87390e6e2b5a323c00d0c0f31740a18d0e8abb111c036810d0372071c86d8ccf2252181a223c6f30dce111c672855d068232ac1878c8b21b91576223800d187a317a223d07f00da157437986e714f60d042238fc50c8d193e32890be8c8f193c0de87310b3e232c1ad86470dde1b9c30b87350e6e1b4c39c8ceb19620c3c53a8a6f14f211fc311843514d9157637986e714f60d04223907f0ab905760068c55189e16b40ae455d8aba0d6c3ae87c28abb3364651830f0ab91f0e3988a7714e21eee32887ba888f019403681a10146028439886bf0d76180c360844719ca014414f87c31956034c18790dd03fe3e0c11d47c38342028c0dc81c719a21f7469489870132) (ReplayFast.packedGroup 6 0x1114232813d029213ec2218061083e40b41b886c300d215740d885ad0f021e1443a8867102e1e6c30381c30c8e05d42af80cf191e325c64c85b7096a02e46444647836240b41b8817120160334187811119ce13dc6744607a05a0dc40b7817302ea03342af45ad80d21e2a2afc1b10f021e1443a88670f621e6c087830f19b6331c3ad85608abb40b464f8ca5034e02e41c980990f0221d43d881d903a632b42dc8175195e13d60e1816e88cb089c0ab87e1088a01a4361902d06e2003462a8c591fe2313c18781b101321e14433879b20220e46067810e82b30564036902d0de61b9c1c8833b1f490e460ac8315868a3e920c1c5b909ee2f6a0acc06d02b240b437986e70682003430381b702de062c7bc81570fc240b4379818306090c361c8822684b7096c6534275801a316a0c1c3a30286089c00687390e6e315462f8c4f061e110c2428a9082b301b40ac8d1b001a317439c873103060ddc1528271004605c40cf813d1a1d060e0068c5d09f6031c030841f00d2333c0ab9051034a338c81683710de61b9c1a087e104ea33c432586530d6e123404c87810f0a21d443387b1102e1e6c687848d034a003462e8c430e5204f40a48c931a3a033c2df810f022212d40ea830d062a13d4232818310c5111e223822682bf33bc3288d1682b301b481686f30dce0d040af87350aba0eac0ac44fb8076157a0acc159018e1cd439b86d305de13ec05090328abf1ce482e455d8e6a056409e80c70e6e0d3c36984fb8e720bbc17880a1050e067c0b7415f855601b481686f30dce0d040ac81570fc21ce439b873102be0ddc1388485004605c40cf9049027a089c68884478886329c12d8a908723110c548425b861e33820afc06d205a1bcc373834102b2031c155827502be019c0ab87e10e6a00f4755841f04b60eac177906b0d8234441ac822706e211142218ca70362059212dc159007a3aac20f82ab018e055c3f0902d0e721cdc378813d02920d3c27582ef05ce089c83586c1090a067c0b8821f004a0ffc12d8ce5195632546938c7f1a460c3c26a84711515096e1b884450886096a1b8c04f00a2328212dc3590e72067c852816581323c543c0415fa05a33d466c8cc9201a328c0348051061e123405d80990f0a219c3cd87bf021e014439880cd002a05cc11d80a3219105660ab87e1205a003462a8c5f18a6313c14f81a7061e02bc632865120fe315a057c06900a2003439882ab0c12123404c878510ce1efc057823b03fa07fc1388c56815f0aac398860309421afa036c06d20fa02bc0ae8a68815f0564687815902ca02ba0acc15f072202bc03686f30dce096c2238143025a0cec0ac83711a2d056615a86f30dce0cec113902902b1111e057825b07221e9212dc39100da41f40ae800d18b2317c39a873718ca1b6412d437186e234421c8c06d015e0e440af8447001a317c68c8c64872302bc00687dd00da02bc0af8391088f050c22344878372029a223c6f30dce3e94096833a87230d6c1c882a720d600341d18c5a8723003406487390e6e312c2428467158a16b40de84a3202d057e03680af001a41f462b814319dd02be0af8d1b00da41f467880af02ba0e443288d05001a317439a87390e6e1cc436c86c915ca2fe40ad8d0f111e24fa0afc735015e0eb4036907d02be341c6688cf507261f6a220c11901d1072e102822482bf01b40578735075a110483e81cb090e0d6c223815f0e72157403084fb093e17642d485af0816028478c455d8e721cd404d809f0f9913ee2a985430b51121e39a87370db229bc676415f8aba1e4c1ad8d0b19aa0e4c0af44478e721cdc398803b00723f2c01f9015090e235446c844311a5110683e800d18b2111c2af84fa815f110403681cb001a02bc62e44418882003462f806d039602ba220c06d03961104057c7350e6e1b4c05745638042105a057c0c7054e1cd405782ee888341f40068c651a32315a1acc0bb016231c215cc81104c1072e036815d89423ab2057c3ab06923e92036c06d015e32ec006814318a101b60578cc100da32f43618cb90e6a0eb46598cbd196a41a40ae84452195057603486cd0172069c02880990f0221d43eb824d21f102be057864702b90596006814318b90576057806d1a36019466781a302ba40e40e58d05199e338c1c88735075a1cdc39886d90d920ae47b680a1014a059215cc0b900a20a4c04c878310ee1f243988cf103fe194412e908313ed072e68d8d1f0aca347c1c88ccf1a0a1ce439a87370db217542dd86c917e105760e5815c83af00f403041cb89461cd439b873102ca028481341658e721cd43e6415d999e347c2b287350e720d62057c00d015e1f740e5806d0e6a1cdc057815d0db206f436181ad00ca1bcc37382b902ca075c22083391196192481d8ce10886014405e86c914da1e0443a88171d6e16d4282c49f0b5d1106057800d1ff601b40e580af0e6a1cdc36c816503ae050c00686f30dce1b240978341189e0c3c55841d783ae34021b8c73106b6193a0b2c1651a2d0ae639a81ad00ca0e341d481650572075c0a1800d0e6231540288ae91f4d0ae639a83a902ca1cdc36c8a090286096e006873118ae0d6c328904282bb02bc0ae800d0fb905760ae80af00da003412d87c318c5096e37986e70aca232c406822682bb1cd403683a9015e050c1a1812f02b9)) (q (ReplayFast.packedGroup 6 0x215a399c85b10891ca642d88368de3216c3db401b90ee006a372c87710051b0e44287328d6f220c399469d90f61cca34bc8790e65199643f87328cc72194372401b8eaa006a330c35b035a0a6c1ba45a380a2168a32fc0d3009e3df221cc1a30871197639690928ca7171c76f464f8e62197a325c7310cc5182639886608ba71cc433245ad8e62197200cc43d003116763878f068abb0f04765455b807a3aaa006c00d18c113ee0068c5e88db003462c446b801a315a232c00d18a9111e0068c4a88730194068817702c10e462df842d1f390dde2f7802886e31d3c3a0435990c21f4a186c74d1d150c26388871e84b709cc7ca42598d1e11fa113c227022e08de3cf80af06f5089e2ce8fb106f508060de85b2815f211c3f94099853e06b41ad8f3306f61efc43387ee803301b437986e7003240b43a94019a0fe02bc834806d05520264443873117fa01b41c581c9003102be0368099110e32ec04c806d015e221c154838b01460e0c3988cef0ca23d0c35d82e115b6095452540af80da0aa41c581c9110e006204cc0af0dce1bcc04c833d0de6049c182415f8fea204a057c275013341fc18380af00da0aa41cd809920d6057a0c1c3d908fd057e03682a907360e1c83481c91ece0aec1b687390e521cc4378819b007a08dc8098149027a250427590150dfa246447388d9124e241c2b98361221e11b474d4099860e02bc03682a907360e1c0e4809b1ece42e47f6837100d2003462a8c6318ae124c14c81ff05ce09cc12e87c910ee1e0c3048098815f41fc057415d8eea056643a87a2815f01b4154839b070e07247b390b91fda02bc0ac815d0532096465a875919d1057603682a907360e1c0e48f670e721cdc65b8183090a08020acc06d05520e6c1c38f6721723fb40578159039201a41b6815d03060d640af8cb3113231c409e80d30926159423390150ead060e03682a907360e1c7b38739111e1d720afc0a31fda0dc439c819b017604f480590150f2e1e7443a885b0f621e1c86281d321c602620aec7390e6a32dc6648cf90aca052409e85d319ee066488f85b9124902be0068c5518ae0a6432880af18c9056603682a907360e1c0e480a31ece42e47f683710e62328464e8c9f0eda32bc63d849302ba05645fe415d80da42e4154839b070e072464e8c7b18763d9c64f82bb06da1ce43948377033631b40bc823711c62354480836108da11ac74d415980d21cc4651855b05321afc30180bb1e7a08ea036c15d1a2201b40ae8d0e80db01b4816815d030606dc0ab86f30dce0cec3f0815920fa05cc0118241056a057a0acc06d02ae1bcc373902d02ba0cec3f0873502b20ea40c181b71ef21ce439b825b090a0c320c1c15d1a1e01b40ac815d04ea060c0ab86f30dce40b419d87e10e6a0ea4223822721e605ca113c4fb205a008c06c8241029e027421b8060830701b427d815d205a1ce439b82270136018411b90250306053a11bc7390e6e1212113c06d09f6057481687390e6e05bc0b980d9033e053c05f8061030710e423f415d82b201b4006815d0286317c62e8069036e05bc0c581751ef240b40068c59189e3fd46258c4d052a013c0d88033030601c43bb88770f0629b20c1c00d04e609dc81a8c5682bb05640368157001a119483e823702ba414462e8d1b199e341402781a5027a01a405c8c93019e052468e81830386347c2d6864e830701b40ab9051199e05646828d1b034a013c83e82370c8e05ba0aec73502b20eb4036902d001a1ce437386f102ba317c6838cd1195604f405c83930292349c0c181c31a52174c28b84f70b722bfa0c1cd27205a32ac64a80cf009e3344807816f02ea074c3da88670f36044427984f720e634a20aec15908ca41f411b8735075a01b4113813d0292157402781b102ba02840e185ad030632246698cd5019e13dc1c841838dce40b437885170e6a1ce42e981b1030602e41c983088b5b124c8834309809e01a4184817102ea3d7a0c1cd090306342a184c04f0046033412083070b5a043a0aec06d02b241f411b855d0362013c0b980cd091a057418483918b5a0442184ccd309e613dc8398cd482bb01b40b7817502b241f411b855d0362013c034815d01720e4c7af415d80da013c0ac907d046e055c647815d06121f8418383910b5b1e7442d87870b591576034815920fa08dc39a83ad00da40b464f8ca50726192c2ae815d2211192e83e8731112e05742ad422780d240b40068c591fe2313c629804f03620e4c3258c4d019e194c0e18c63092602643c0878510ea219c3d8879b03b2043c08883070b2a089a329c00d205a313c027806902de05d40e987b50f6e219c42d879b0f0e044404c84f30916124c2d98c628c97003462b8c590e6e4094625828d04ee286a232c15900da40b40ab800d06e211948288c5d1a36338c6678d05034a04f403480b90526324c06781491a3a192c0b781c31a3e123c327c4f72235192e68e8ccf19c60a4c0d283710c8f05d4303c0b900d229b42df8f650f011196036902d06e20564006846518be3394683900f19a232ac09e830f01720e4c64a839102921e5c69388750f62157e2df81d888cb01b481686f30dce0d0439a8159075a089c36181570fc20dc4034844508ca05242ae81b10abe026c05486070131157e0368159205a1bcc37383410e6a0eb411381570fc2) (q (ReplayFast.packedGroup 6 0x1d9c4394d0f8ab60eba686c02d00ae426413c4d0b8e221c8a624cc490cc9318e63184d69a1336ac0c08d8e9a0f05dc0bc8d7e9a0b05fc6cb4d01855a08341214cfb9e9a043a67cc0c919ee081482b8717054e0b9c1cf82f5060a049419d4cf7854e3c6267ac66f04aa1a5c7fb835c842b084c10a86fa99e7019c148905299e3171c2d84ced81a6327a675c06909261e6a674c29f036a3f22673c5b70b41339667285b70b7e384a672ce750b763842671cce31cee16ec70a4ce38b6e16fc70b4cdb81860a0c0424cd9838205aa66bc0c919ab06ec0534cd3819233460de80a6999f10947314ccd8942106a665c2a5050233261038268998f18cc3168b54998b1884313861b169d330e1b383968bbb17742fe4cc188ce118c6c04cbf86ce0b1c74d4cbd8ba61a0422b4cbb8a661d643b94cb9805a119c0394cb78aca112265ac27700e241b48454cb38c260922658c4a7096d32be84c8070995b02dc2468c9e905700dc4154cab855e029a654cedd1d42329e340864e8f1f109c26a878f00ad329606780d31ae51e3e3c780ee99470c1c79c4ca180361daa64fc04f223532760258028993717ac64cc7170df5224614d81ff061e224411d4c97814a027c121801f00c1325636482d6992706fc06f81229923140c647c49f083531c624c8c70991b06947d5811499170704157838085e3030c04242e985e202741744c898b1e01fc0cf4c8785520e2a642c5551db5320e25f851b09b132061a983aa98ff16143a04c3b8b0a30ea63ec58509d131ee3a1872098f303640b54c758dda3c02639c67d0e8131c61e0841698df1d0c3a044018d0a1b721fbc3f700421002636c04508ea31961dd83f898c71ddc35b4c618ae2170262fc3f109dd317638c833a98b713142764c5987d613c262bc7490bb10ef637a860100960ef41fc4c55898a13aa629c719023e0cea628c5e30b59313e3b686b6989b1c6408f853b0a2d312e1f58ee69893209c26c4c47855e0e1a621c74b0e8112a62f385e500510b6e16d84a88adb15cc2b641efa0c20e5a0efc1ef03be029a61fc20704d520fe41f8c3d90da1c7261dc74d0e8115b6260856c97e301a424a879a97df03040534b058772445a578c45b08be0eec7594ae9893e06dc2858bd703de16aa573cf930ee92b960c0807086eb0a541c9837495b300c405a82510852016256bc5e90b592b562c4819e958b00e40414abb837e037c0b545d78aa617462eb873d0ba12ade072816a95233aec76d81fa951b06c4187810e951703640db818b02d529ee11282f7060921761dc851110b929e6058803508e201d2433c67f10cd0cfe14c81ff06b60c3c19f4a77839216c21bbc5f106ed29d601280db01ba1074538c60b0c1e1bea537c3c507861bea536c06705363da215cc06705360d6c15c4a699e9608d2504c3bf07f10e961d28740940f4164130433f867e09824d5c2a901920e7c17349878b2a07524a0c2eb0e960eaa49fc49f0839249e247879a923307140534907805a1094238805711cf426403948e385560bb434386d10e812366340864a91ab3e4c7b148d38bc61802465c2ab05cd226614e8fc8912f12443cd488f86b60a6c0ac87c7111e0054130488f86b606b40b048898512192c37b8304910f072443748858a72131478848838d56029a43fc0d7024521f602583f890f7180c20b487983aa01cc7f287b290ef0efc1fe48758526181436386a090df0adc76148678bc6192a432c7910ef121867a8823890bf10b42df805b1fd2075242ec49f0829216e238807290af162c27548518b7e0752427c1111ea208ea426c09d01360e1a145c28b0e8121261a1838a908f0ee41fc4845804e0fea41cc42d00b520de14986050d8e3b6411a48318f363d8a415c4d501dd208608890c102c520561dc841c902709cc042481189e6180c20e480d9f7e01623eec4a10772105a3e5c0b5085a1f7219fc33f0f95202e3c986c290130adc27c48038d021d023ffcecd0bf91e0627e87810cc51ff679b80708feb3efc02d47f387720ff23f8c6c30f260e5a1dfc3bf077a1bea3f6c043051611f404247e1835e1e6a3eec6c9092212da3edc2b707111f563a18726867f40142d14337866e1bb419f4227836a089a3e9c1af1ea90e46026839086f3018c1bc47cf80a226aa3e6c05119211f260818ea68133014404c47c380ce4252101c0b704051efe24790e68f770a5487c47b780d243d23d7c06321351eb60d2911c84f3018c13c47a585323f7202cc04d00b10156026805480af013402b405b809a016a2b4c72d0ad117f637f85fc82c301940b0423380a208ca03ac06300e90976033825c82c701940b1416780ca059a038c06300e1112e034844a8477014411d423580a208d211cc0510471045e02781168223013c0884113809e044a08ac04f0229043e027810e889301a4224444d80d21132039c06300e5137638084dc89b71c0426d44d98e021362130c06704c1113e034844e86bb1cbc1ae456d8e5a15b22b5c72d0ad50d7e397835e89af1c0426b47a390de214234ec87d0d391e7643e88148f23219c3c8479b90ea40c23cbc87510151e4e3ff87fc8f171ffc3f647878ffe1f523c2c7ff0f5d1e0e427884c8f03213c4184777909e20aa3b6c84f0f591d763fa885e8eb71fd442447598fea20e23abc7f510411d563fa88088ea7211c42e4751908e) (ReplayFast.packedGroup 6 0x19ac51747a38f4617725c4cb890cf219dc5184b8994a619ec5c44a2f8cde19b45175033910209f2481c903206623f42bd8912a06715f42c18b68920715fc2bc8581120540c60218082a03324742c18b6e980b074480c4bdf980a146c5ef502b8782126422c491f8a3e247a814c2b70db1404e04e809f2025409e31f862713c940960518388a04718b43178b5c83df0dbc0f74fe78e0e3f9a80fc1c1070d40762658028a033428438e50158c6a27e274ac1db014d214e3bb88528adb3a542b6501384e2009c22f50118c522702807c3e71c3d393628f8d189c0338042dd8e4c9657148c2968b2aa01b133437d500b999e3582803c7490ba90b5616a81529dff1fe477f500380961222800c5270a362ce20f7c1ef1d093ff60db80a69f2f0b847cb4ffb8ce21b0a7fcc66918493fd615886d6974714845d14ff1813a026c138802302d52cee29385290a362cea7f7c6690cd624da7f6cc330ce230826dac2b10d75339628c85b70b7e339426a8db49fcf148c68c4071852a01c2536c1ad14d9217e05b885e857306b415c4391816e0e42078c03701e13e8e05b8fa29fc312747ca4f53815a3d4a64ac0bd192933a60288ce89fbf02cc0ea489183622242673c48f19cd29d62508a74906f093441b43a381920e8a2eec66b0bb913fe38384fe830b0d940c24ea7835e3a9a663c61b198d216e058885a99af0aa466b4cf1837a33c2572c03315c93f763a486dc9f8b1a1c36e49078162241a3e1c29b0f851efe05d87be8f7702e43dd47b7892a1eda3d7c02d0f5d348e2c28d22841f083c7e24449891a11220b6c1c302d93dfe0618f7e9eb300cc7ac4f158b1e3c52783c74b1e0d36c61aa8db099670ad465947db83921f6a641c579190509e605582789faf05c4012873102de028c22f81c100d9314633f8c509f17070c7c5453d8e8a14f27eac0ff1cc50b2601c82c897af070c5eb4e8f855a3a3a7e9c4a31f9f0ac40534fcd893e140c5824e798a8e173a73ac1f11ce920fe383883f1cf13f2e29c84e89f8f0a9c12340f189aa03c27e2c31b04890e8e1d181fa9f8708141224cbd997a193a409cf4d00ad0b5643f8154839f206c36482971f9212ec25b81cf08c2204c16a4fc1839216ba36dc1ff0db524062b989008bbb0f3c2ee4d919b223f04339867117113f066c88c1f0cee2e526c8c6690cda19ac5c544ff8a3e12fc27f49018b0215fc4804d059b2234146f54fbd8b0a13aa7dcc0c90ba13ea63178fa89f6f1c6438b84189f6718bc311863918353ec67d886210c7626727d8c9a30c4a2d5a7d7c7190a220cf27d5cfa916a218ec4cd4fa98c7a18e44f54fa78c3218bc3168b56998b2d446628b4a995f00b465743858a160e12437c0bf10dd3e8e21685bf09753e867a88114958b02fc5624f9f840e08927cec1c318f10de6058849106f106162bb81849f371bec1df8f998bda00a27cbc74b0db111261d9846308913e5632c845e995f02ac65780549f17039c0b94f898e860d4c3904f878d0217bc22a85ac9f0b0b9c34482ee9e7316243a48f389f0707141c44f81854e090a7bfc2831efb01140404f798b1e067a7bbc58b09dd3dbe0c680829edb06340b64f698ae6130426b4f5380663d4a7b2c30719153d8e1cd83889b2306040bb8d909ec311841fc4f5f8366043a7aec2c706ce0e627acc181015a01ca7aac5c90b5d057601b815c9ea7060443c4865806602b443247638ec612e27a5c2551cf53d0e383871c9e7f02d412582930f36327c3b4800500a93cf60ff87ce9e770a647eb4f398d121d02799d00504693cbe0d281d89e53006427d4f27853e3112791c58b18a921960c088649e433e4c0874c5f898a162c62f4c8d861e0a7c6464f158d1e01fc2444ced835633b2432c07310ca03ba788c6850c010f4e018805707a61b943b54f0785c20eba1a5c7130696373276fc4bf09ad3b6616683989daf44341694ecd8dca0f42765c28105cd0dd60d383749d530a4c3e7415d816206bc0bf856510b60574754480d901a206a761c4a1082d3ade04f809d0d7d3ab623a8eab8776115a754c0d102fe058a65ac211048101c61ad827700e205840028015196901c63d587a9217a1dec3e1800700e13a9e2b281669d2706d4151837a996b0a4465a48218356034c08b47d1809e06cc82946db853208ea36bc6d70e761b6a3d2c0e30a1a048a3c2c1b1022d0b3e0d580d302ee2082164c0bf00c10b0e034865103fe0b0c3e782350f4a1f14164875d0d410b0e161825d0fa23f6c3ae90ad059e1a82161c2c505861e143504e7d8df60f2624e86550792116273bc7190df539d62c485d49cc70d147854e3f8e7e066c0cc80410109387e2f0860098cb18040258c649c2f0f741f780289c27387471386511c5938463878dcd8e8e1c826d8c7470a9e1c8a534ca6900b136be2c3874d100536ae38787209b531be4182453d8a7a342a6cac1f7029d363e2a485d89a6307dc1d74d2f83ee0eaa331c6630eee135a696c57f1a3134ae34287409a53163c2424d279b5e36a40bc8d7c9a47151c2744d218e7e0a3268fc5850a6e315268ec4951a371a943c2c75320a5062636187850311346661e86649a2f09542218e3f1b9a0c3c70f4cf58e5e0d8c67a4d098e5e33d2683cd071a1134463848d109a0f341c6d8817f1b291f7e3f387de9a2b1d348314d099a1237a2688c3190e3a)))) (q (q (ReplayFast.packedGroup 6 0x2e048ab80291a32037c37d8b370e0618445608ab315d630dc5ce8d1718012b0637e871d10d629341398a3320c61a74471c36306ce2b02239c04508e6238c8acc3e3043644c25b4ce991a322da2471cc6d043e17fc2f0804507720fe474c807701ee45642c7908f20d6238c05282a70f39456634285ff04360ee474c80f7008a0fe403b86d70dba1ac4357873d02d11e7688f841488e717fc2f08685008a0f2c035851922860fc41f184df043e3f4406186d70dba1aa439a8d190df61c0c535871d10d61e745288a65146e292c2218472a2af008c0b951558e2e0bec37d51438bfe156438a85e118da01147ea838300da0ee42808d190df5427e36e903f213d2da607b83048bff2da413980450bfe030c1738085014a0f8420b45ff96d209cc02285ff0436450c63690cf10ce1b5c75b808507c23b0a8a1c3f107c63f4404f80c30dae3adc22b9142a2a700bc02b51518cf609fa8a7cb590c5226928a6c3b91a3144fe4b9897f06de263a867c68504de44fc6285049a19e41228a5c33d01c61bea8a4c2fb0671451e61b825515d5451638c900ca2871a142f191418c96081c89f4b69843e2da4535513f8c961ab4134513b81ee00a250fca210a52287a68cc2f705f200a2527c6fd2162346217dc2fb2275149e5138a4f0a4e290289ec1c702a544ee17e8028a2731afc36b5137856a090a161c2a105853cfe0288f3ea26b12b45b244738af611ca0edc5bf1c0d05a601480a703b605a40cc508f80da3d9c8478198970f2e1c2218bf288e711cc256866d16bd44ce0b48196a2631634741802901f213aa895c19f033a076c0b94b2fa26244ac5974f0d8e323c32898cb65179a149c60b512b8a5614a45a44e099cba392c1c98e08a253064c3a04d2980fe34a274ac0db01ba1bea0f3c1e71d29449e0dd8386a2434484710824f1aa944960b98196a2473ec44d08b550c522d8215cc1ff0571448612682511a9134b637e851f1a591f1e3e387b09d8307ac2eb44519d822bc42288ec8a16713042b990b2a23f1c5430b511d81fe0664030911b99260532558c7091561445e3648762a22b027404d8388a2230ee420c510f8c3a30b2885c6330c6a18b44d0510983d617423d1c66b0afe1e8a883c55318ad42ce85986968aa31d142a885d8a20b027c2d94b7b96f615cc2ba8b6e96f72eb42bf8b7aa20713042618ba6a1ff163427550fd8a462e827f3c6fd1fcd43ee3a58eef075d43e628c8e84a1ef1c5437d8f998bd63e6287ac68707ca11fa836d06d005143c631a89e2a1d70f7c27750e780960fec871c027044943763ab87b89473148c2948a38a1b718d44e850d98a72315286bc63512b143563438488a1a3132c64d4cc3a0de12d23d1c6ff0e561e8a429c3671016330a2eec8530bb941268248bba9ef3042403d8f7897572eac60a50cf8af215c45d750cd8e86295638983470e4115062a0872494a7294c334866f0cd629525fcc72d0e562fe25c4c3e5210528be5178b88a19729bc20e45058a0a145a864c4cb1d31257631d895ca18f0b3450950c5869e412a861c49b08b5430626586faa17f12cc61c50bb8c020f8474c50b7895a2d7a85ac4ad168542ce41d856aa1272bbc1b38a28a0f7155c1aac3551d7532665c08bfd808a06725ecc34d0e492ee62bf8b8297571a546054b9f893611625bac15720f52dae103909296771c1c7264a3d96ea2cea515ca2b0cf619b451e4a2b96d619bc5154b8183320674060808496d328a43138a5e96cf007c01383f896772cec2bd857116cd2cee5b4857517552cde2f08c98949b1cac5fe4a2d949a19b43378a2c949b2e0433d8a4c965f2eec2968b3496572cbc59d8b2b21652cbe5978b3717b12cbe5cf8bb90a4a2cba59bc51f0a562cda5eccb470a3a2f62859cba70a422cca858c7090e0a2ab2857c6fd1a3142ae15290a581860baa851c58d0202428627784c7213b132474c509b813e16aa707c5b70b7e383a84cce0d0b7639b2656c0691959425e0f3819f017e053284ac0a5013e0baa5fdc72d0e562fea849c2a504d5422e0778f4703a9421e1f883bb08b11c9e1aa8726946728cc336866f146d28ce532867b173128c6518866d0cde19a45194a6194c219bc3348a6694c7298c336866f1469298e531867b172d420e2c681010a9a13c283fc61720fb128420a500f8d16403a5fec72d17f941ee0e68198a0f3155c75c50778e5a41325cac69d0ff20e62530cc330cea298a518ca31172a19ec530507587761172518c6730cea28c25a6d0750c5a18e45a65075983e18cc5ad4a53a0ea19d43388a52a0eb307c33c8a6096ef15ec2b88b76a0e7130c2b450718b2a2a6a836c7170bda1bea834c04120cb030c0405063a0c615c42bd8b7ca0c72e1c2ba8bf2a0c318d445e505d8d0a387a5bfc49d0dad24165bf857b0afa241282dc58311692dfe5bf85831259416682c8b870b0624d282cc57b0afa2432828c2c11d3540de34290369f2f1a247cb4911922215c42bb891292232eac2be8910a09f3e1436b4bcf8cf21a72492c4bf179d218e2c089248bf317e443149258ae615e4492504d8982318a5bac5730afe15e45ba50498ae615e45f95045893a1b4a821c5870b9d41062ab8726a07f42ac36e503da16a1b7281dc71706790c262a2830898c71c046315039808602223d1c7a30cc940de3a186d297a7147c2948bd2945f) (q (ReplayFast.packedGroup 6 0x7c42251e9843e0ba2729c4251ca545ae8b58028a2df128c8b75129a25211f43468fd0a3cf02d412886cd2385478602680b505221e22845c0cf034a422a8b4c03922d1379e86483bb00d931362628c4c9a4b17a46924d8da3c2379c6c651e58b1a13ba7e5c4c51f95478e3548ad6a3c306046c651df853e08e28eec0ab00b11c2e385822f062d476e2c584f09b671c042c0869c9b2736146d681791b6536366c981771b19379e0bf8de6985b476461689eb13f618644f951d9a3b2476c4f4862113c9476e30d862d13e1476631486350c763062616cc2d184a189460d4c2d8c3e18c461651d78c6e30928eac303075d474e128805aa3a3034c08851cf8c6a22ea8e6c21504d1472e0e0816ea393126c75551c7834a46126e0c1a71b814716016805695071c243838a829e5b038c0914d8f8b0a363a1afc2f306bd362e03380651b15325614b8f2d19290cfe6bf8d711ae635dc19f8d7898830694620810ea3870a4416b51c18eaa1dfa84cc68d0c01214605d88509c1f383c84c51bf841a0ab412051bd818e0a9c17751bb89320f0420e51b9839646de17a8343008e0c128dac2ab0fd23a8a8c7c67f231d46ce24b86a6a363047c0a951af816a3b5c02c4c618b2a31823b2c7651e8546b620882fb1e1946ae24684b68a831c442a051a99a3246a40144e798b0a1d2473c51a981e60c128d3c35320831d0c820446b868a0bd423587eaa34b041c2a684eca347126c22b51a181fe425a8cfc2af071546761a18f0a875b1d2c1d65081809644723f5c345210115ae3f5856a935f19cc4d74357817a0d5a094c04d02513dce01780d102ee02cc0b18f7300ad083e107841d2196009c1928244a33706cc27b8848a3330f0476e8ca90bd210728cbc5b903523f7a8cac0df02d91e3e017878ea32706ac088519189aa0f426dac6591b69463e2f1864ea31b02d402c518b8ede015a8c4c65908b119760ad865ca30f12fc27e51858166074c7f48056a3070fac7884ca19942016218bc2f306de0c5a8c0c68521eb0fac70f4af188b61a1c5784e898c2644da64ac2971929349633e8d248aa3161c2a84e758b1643d2488c74d1ce9218e431891084bf196412f486f839221ba572c0ad15c934763898e88839f1f640e74227809e089a646c051191922260348d1c8ebf013c3af47d385022222241c0650fa51206241873f090145fe0d28848a2fb10940188056a2f71f043b78055000e08d2676c06519d92f3e37f8bce85b30b7c16c80a68bd717ac20a5179859a3a6a8bbc10722e145d602483f8a2e7048c17c8304a2e315247de516f8556334a2e0c1d10afa170281ed03d0da545b605080a30d75456e8ad82eaa2d70bec8a246eb8dd61bb40745169817e02128b3c5e507c6180283bc57320ed45860cb8c930295457e7b3806ca2af1bdc374833a9ee73dcc3b551318982136a892d127029501de10f8076a18315ec7f350a1836e05ca73bce771639326e38c90c096d3088c5b4446b840a3c3222ec2f51935111e236846b088d01de22e91250216428489a8077033e0fd410d8b69028e44c289ac3e3201b131c2774d258d52193a68bc7152019117689280770d0a349468b845d01fe12146928685226a417430085e50bfd44d603b9125033e06740db8ee502e51176342845d16fe458222ecc650bca117268bcd251a2e1aa436b4d25a24a44d403b868522ae1ae48af84851a4a459682e8ee522c70ee474c4d259eb6458c69286b9082d458e07f819ca2bf1a148af916188be17941f08600a2bf11642f28c64a2bb447c2ae51598c7e189c4fa46b9814a1ae28abd125226a01dc34285e322ae456c778848508aa066c8ac819ea2b70a94155864ea2b3036474c51578bc61cc434287410da2451e6328c50a24b1a1439e86dd224a44d439e8685207e3bc2892c685224a1cf436e514180961802892d13500ee3d6c8a0904b01fe0be48925141a26a3d6c2c6858f22821cf403b86850606065c0b98ee520ba3b8c3694f5b81423d6a8a1c36114213b8e75b88ca8d73027c173446b9dc61ae413b846a90b700d442d513583d21d2c03b9134a2831a142f18c6518d944d686280ff069e0be40cb8f35075544761dd8028a20b0444008879a9093033c088407780ee07a410f80430e961a14424874121f71bcc86248498e96163c042809d0136027c06190fb10920eb2881c65104b94326876806ca13f0f1c22b4bad975a45148644d619ac2392c1258e28a11f071c0a6508781364412840c11f1e1a317470cc2b3048537c615b86be9bd737c41c98dea924b127c20b40779c3201dc82e86851249418e8a38a6a9cef2bac1b78ab29c33010c70c821f00ee417404280c31cab3adc36b4e19843e01dc82e8d1798e231b62f18685228231425d6c2f51ced2b0660b9135173924962c78c7108fd213633789f88c23386473683931ca917fe76186d688e713340744169a20624945d640778d0a01dc3a4821f213d01de022861122b2184416480450bfe11cc1398c6d07720fe42c7884d165600342f0821b00ee3a6468c80f715821bac83f816921021b5a0b4c58f0d621abc0b44ac181ee0c1459b911d031a04bc074484d8bc21a1438a8e991a3203dc26686fb0e6a423c36e461188e609cc2ff85e10d0a011428c91430b1a0fc41f184e509be3f4404e809b013e030c42686d70dba1aa439a826d210e) (ReplayFast.packedGroup 6 0x93c8c9800325194a4e4048d7700a20684018917d251a1da41178f930f3601940088d73021e06fc6b84987901235dc0d080a3014210cc6c0824f130e00c46c4812924bb019c0348d7924ba360a754cd7f1ae6329414f830f1d514a467518d889e9b3d3402d5193901235dc127928f1b0e10c402d87691f7e3e4c6748d7f038a07046b88d7309ee32948c9528d901235dc02881a11f2201946b981bf03824a324c3c24f0542261a10ac21504e14a3e4048d770342071c0e48d711e4e35fa946cc451afd4a162179284a51735d49268d32a4af07140e092571ae14a2692c8d7ea50f10bc05b9285891e04a2941c6c11d4547f62c284ee9d5301943af48098142398c78e47cf8f9e1e6c00391fc8d3f029c65582b3055235e46bb8d7b00ce07fc40480b51d5210bc34f46a58542122c3525281a49634ca93fc4a1083949f60e28122a4f706c493452798192121a93bc32d0df60efc0718e83099d49d624692738766112a938c6cd225d21864308114a4df107c214841707723602404c60510123622923c2ad1af2019c1538d7b056a3624027828f017a12443648d1a90b336243648491017a180c14780a509e6102c42c8d71009e06c48cf8d77055a35e49238cf2a33f06c4027830f109e3f247ff9005002a08ea427c0110026213a42cc41110b10b0e24a82c28acf159c2d8501387361f6a7f8c4f31aea150c6c2814d0b7e14446c3848f0352168277ac05f019533662888d86962f123c58b465b8392467a303c607199635ea323cf8d1af9181e7c5849f039232ac63586071b061574809850f02e6196c77a46078c8e3e2c24f81c9195602a4157804f18d601a4246831302be181c6c28fcd0a06360466084150766112c013864504e1181e054804f091a01a43c486f10b7e181c0ec8175071a33647f88c8b003a00942f491548c8f013c63889251922360c0128d850c8e3362882c81b102e3e3c882526d834e0a543cd526980ce0a6c7e45149a29204dc934926b825e35f2933c08d012a123424784911b06361c6c491bb22de328c6bd4137826e35f28a4c133023e12342488d831b120f048dd855d24ce1c5c309805d229149a66998155064635dc1278d33023e0c1c046848b1b0a31ac0aa8327063a0c846bf842d00b6432c3b486031eea477a933c48b091e12446c38d890782105402f8886993b0efc64e5265a3ea35c2931c4911b11498605b8058a4bf02f436684baa4bb196435f525b864635f2765c2a51d9547ae24d91eaa4b30c7c6be52578cbe35ca92ac3b31b02494e21a92289e7b019c79e52519af2493e6458d72a49b050c6be524b829235f2924c0b9035209b241bc8371af23cec3e2875d0d4219143288f319dba360a41bc49f039232ac0628d75034a3cc46b8469f811618141268f3b0f8a1d7434f865110ea360a34fc6c70c0a0a4c34f426d8d8e181412682931fc6019c0098d79106e08d415782730f8a09b43ae86450d413f8e14980510f9e3f8c0fe81ff04e63bac6bc49878c0a29a44c34875812a0f0424c86c71d42117c2308645096e21d43a9881e94d3000c0098a689947180c0de849f0c2635dc149824d2492029c0628d33085e49346c1924b19454936034848d2259492e20581bd093e07d42d84ca3893e06f492480a7018a34cc3098d77049a0a4c2ae85111ae231147a78d7f194635f2924c6131aee09341498603056e0ac435a8d7f1af2019c0ff8f3b0f9e1f143ab9249091a360c6be855d0a22050c6228d32a49306f424f841f081616c42da86cd091a12f46c18461205531166228d70a48f1d4c3525241a482068c0d48d731b0e49162888c92a48702cc920c12f1ae921661518491082a105c27985110a12180c6c38d85036a1a94673873310b147d60998d7c9c7f1a1c71f4a378cf219dc51b4d8d898a47d2684c36305e63422693cd8d1a4d2ab65898ae306de2ab291fcaa9161e0dbc570523d8a0e140437d42118a16143c108523b9d0a2aa291ccafd161614a458e4a4394d629442948a4283a702cc0e952378a2a1bea62ec2fb18b948d608e8150a467163c23f523188e2118c6c1480d816e2034897522f89423a243098027083948b602583fe9a1b02ac68651ab88c644bc3288819071e112a897c4632355261e150912e82c706ac76887a90de204444c38162a45702dc21684bb21c3129c02b4ad3a0de12da566c1e30ba12a5e54b8acd06de2bf227ecad315360dbc58144c3898613f2461c36706d2230a0b0c0d30ef21dd43bd8f8f02b21bc432f90e102c11c7e3a1867d0da61aa46488c8f0a1e1c7a914c03f00c1489e2c481eb220d489637e8e9aa4471cfc36e4d2d8e0e34b2779c4bf0a3e13626c9ce851de639ea63fc74918fd34166828d92a443151c62b521f87d63f2a90ec5850a8e316290dc5471f793c8e29d81071e45486634386d2a42f1a3c74b4cbf8cea32fa5cac57d06ca1cbc0e88b94a42b05e40ea407182f201c2909cc71090948463458600a41f03d408d853b02a124562be8579122948363958669215d482e1b5857d0d3948262e792078e7e1b4a902c1f70ab1480e06781b3022148061ce87daa3ff3f947ac51fd8ed201528fdc1b1109147e605b917ca3ef45bc36946d58d621b5264ac0bd192947d628b85391d8547ce34185e90c9d47c61b791ef8e5e0d8474d51ed8a0615728f5c3c708bd211674a8028803f))) (q (ReplayFast.packedGroup 6 0x43a46bb89870d7e35e4245809f057235fc02880df1ae60194150849f093212846c38d831b1206bc2b2831302be1edc92a8d33049635f485c8d7a889f43a46bb89870d7e35e406f8d73093e12642508d871b0636240d785650ca2113c4e946bf857235fc35f8d7d0642490235fc49901be35cc8748d770942008c138844f9b06122c03282a100a20c4c0af8fc91f7e1914628844f0aca127c6c3444f8916009400e844f089a0ecc2308d8107f6107c21a8d33049e016a15cc93f094224fc07180e118d629c415c4513812209341278d7b107a34ca15cc025127e3cc44c380df1ae643a46bb80e101c64a2c35f8051012231ac32285130df6195c15c45138a2616ca798c93f130e037c6b990e91aee009407080e325163cc43d480cd004631ac6c3928d1b063a9c1ad8d7904e2195c37d851524fd4a366b9845f00a2191432c82b9857235e2945cc6b24b6361c2498d83246f49fc9459236a4b7144493f4f31927e261c06f8d73035a43a46bb805100ca038c07082a118d61e242478d87091a360c2888a71237524fe4c38d8924b6046c06f8d7300ca0a840d690e91aee014494490530ea624fc6c38605054246cc3228f30927f009449f528981c2037c24b84951b0e360c77091baa4b736248748d7700a2037c3018f31092219143018d891ae606b403282a120a61d4c3534f3181be35cc0d690e91aee01441508025004609c46bc81ff06b63cc43e182611afa09cc32881331b0634cc2488f3d049635ec22f834f0d713cc603282a11fb642b424a8f30a1d3496c8744eeb8c1a185437d4655804a008c65986130caa0bf494742a185424a3494482fd1dd60a840128c6b05460a6c6c48d790c26195c947d14524fd4a36150828f21d3008c1204eeb85420a3c011824105423bac6c482a325113bae25082a1051e43a216fc5b31b0d0a866bb82931af6024414782a1053e35fc05382991af2008c77582df188d0a866bb82a109423622945c49d0caa117a934c75725194976699842d0b6e49749348d7aa503495c1015269930e49a402d8813849e204a934c499091e261c3b9875709761b043629290a4bb34cc21685b7091e261c8e9922f894e497a58bc1b3035235c49358d748ebb06a458b46a58c0a0a8412782350f8a1d7435251df8e2e08f430b47a58046024463591df1ae2048c3d287150411477e24889870bda180c349804f23be48bc6bb820d1af2019c14e86c520a61d4c35086511952360a917d1df245e019c1038d78a45f0a840278491130e07f40488fc9200a08ec1878d7d1afe0aa47b151df836606940d88d871aea35fc24f8cd6a33f06c47df804f130e49a46bc876900221e6c14f8d770c2634028c9c1b1009e261c88191930ed23efc7c98115021e13cc0088fe1245e36228c9c987231b10bc02b51038362013c4c38003000a043c7c78cf70c2636247f0c49105463f227d0c24b2319047620f85bf130e1b3408e4ea9930e360c918848d09693296250809118830aac41e4a8d8166015a430c29d2205204e67b8d7682f705ec1e083b91b021204918924b084649346ba8d850b7e2c842ad8d7b0d9a2c943a492230bb105ee24f924d1aea249420a84f30a0614446c28d7102f635dc3098d890c0e202624888088c0f024414782970c0d20260d2804f130e16fc362842b220a12ea0bdc809093e49346ba809102c605ec14782930c0f20f46bd417b924a180c24f841509e614446b881a502f635fc4c38f3d19da35e43038d72901349346ba849f082a14446b881a509e624943018091012e12446c4816302f635fc15b886102fb0c1c1c5417b861e3e848ef4163849a156c6bd409182c634cc048841f013635f40a48d85245210846c04163885e02464c388091aee02442478d8702c634cc127928e82c702442468d83091e361c0b18d85086e47b20b1c8091aee02442478d87039235fc0e38d71061e06f46ba81c3194a12346c189870b7e2a3462087a102fa1d5c360811da4ae12f2048c1a1012235fc0e281c1039235c46528d87023a361427b81110f421d6c673411d82c64a02048c987023a058c69980911d5235d44048d7700a2068414f87890de205ec6b881c71b0e16ec58b86c103b205f604d80a1071a0e4c1778d7a82f720246bb8051130e02440d0829f1f924014187823b002a1d7a048c987101235dc051806900ca02446c18d73078206fc0e081c31ae235fc6c3919f09e613dc20a84371b09058e4c388091aee058c0328003002235cc0df81c11ae235fc4098a8c82c73aa46ba8987023a20246bb81a118ce31a4127928f225a361c14f82930b7635fc0e281c11ae235cc652805b0ede1dcc37881630eae07640be817b0f7e1b2c74d4ea9930e20246bb81a1037206dc0dd8ea91ae1261e05b80bb2515047630188091aee028c05089871a6649346ba811d086a10dc6c08d850c0a16fc6c4925d101235dc02881a123263f843cd8817251b12d492bc4611d413f861e088091aee0a647f08d78a32720246bb8051034202846c19231076612d440c8817071e1e6c2258299052619146bc8d7b191b081c140826a823b49346ba88091aee028c20b841b18e20ee42798d83090201a4660811d1ae232346bf81c1039235cc6c38565163d261e30180a32326261c20b83b9252636028c9c8091aee0a7c118822d1afe3d3492b49878c0620246bb89871b0a) (q (ReplayFast.packedGroup 6 0x35c415080cd0222327c76880032315045e0908d7105420334245849f0932361c6c181b300d2261c64f8987024235c4027848b093e361c0d982a10932360c034879b0ed2009427984f70832361421984371b0245f469941138226127c6c381211ae2122c0d98987019a0a8424c8d8300d21d7a089c02502be105c30184150542261c1138d870a0636140bd8d330492044c2168d7b0f3e3b4408b8f410ede35dc02b800704750926012815f082a089c6c385031b0a044c768842d0ede0ae2113c987004a057c20b8603082a133427981211ae20a840668c6b0366123c7ff8065109e35cc6bb80e51dd5057e20f815f1da21dbc1248d33044e35dc08b8d7b057302f48e9423798d612446c486551db9045e0118117054e05f2113c2491a66057c768876f0f3e3d0420f82a1046e089c6bd808d022d09260af87a10eae107c9268435086e35d46c08d850b7e3aa408e8d7b022e32949314227883e0a84127822700b108de1258fa1044f001c119415f883e04846b882271afe08dc0458095036606940d581171b0e35d46b98d7b249a03940738d3302be35dc1258249022704846b880cd09e6044a124c1171af60a84012809118d610743018a71047236243e286c90eae159a0afc2b302bd08de0908d71019a043a113c1211ae203340d8810e82cf093c53487cc822f04846b8804f054203340128167054e0aa41528d771afe35e40d88067022e261c7e44167824235c415080cd0122029c41e80a9019234cc6ba81a5021e1d7c76880030ede46320afc091014e04846b8802318d606cc0d281ab1b0e35d46b98ae901ca3bac12140af80ce04846b882a1019a008c0d880af1af6057c6bb82a702ce1d7c0bec4911b12184c1214167854e008c7d6415f824235c40d88067009e0a8418781670916127c25087891b0e36248698e92815f04846b881b100ce013c15080cd004a05f46c1815f1aee0c3c0578117091a3f22057c48b093e12846798d87015e36220afc15f1ae6039c07281211ae206c4027802318d63bac11380a50916127c250824919e6361c6c48307015f02bc749422798d6057c6b980e501ce3bac0be8d8300ce0094011841d089e13cc24a82271b120c1c659417d82be35cc07380e5004a008c635849902fa35dc775841d09e60b7c113c1211ae206c415080cd046e1e120bec49902cf04846b881b105420334012830f022e1fbc1bd41179f1e401408b88110db5057e0908d7103620db412980cd02ae057c0b382b902fa35dc1138d831dba1914126833e844f03340908d710362057c0b382a100ce0ae40be8d77061e089c6c381ff009e0094161841d09e63ffc4108445140d0b0e30182c30db636243e08ca321a60dd46ba42b9893e12646c385651b0505f603382a1024235c40d8804f04a6055c15c87891da233cc3a98025004605f46c4844f0c0618346548d830d8e1944350444f824235c40d882a1019a0094011841d09e63ffc16fc307048905f615a861302f90ae609080250046122c15c8cb30c260bf4239841c8573122c6c48497092a361c6c1919919521bdc770415f824235c40d88067009e0a843d387a91f1e1e240af8d7705720ad493142b9891604846b88025004605f4130c61324c505f6124841d060e13cc410415f8f5602bc85e87a7200a07fc18787c304660b043304121854203340128c6b01be03840718d7300ca057c15c81211b120aac15b82b1056a35ec6bf8d791aee02f41ad805102fa496c6c392371b063a9c2498f6a82fb048485c8d888243057c0908d7b054a0a9c6bc8d7702fa1ef413086031e7647d41278d3284c305f40af81211af60a9c6bb805101be35cc15c806505424a2485691f51afa490c699417d81be35cc0af81211af60aa46bf82a51af20d6c1538d7703fe029415080251fb60984322865113a504860af80a501c60384012802318d605f46bb8eeb083a0484122417d849a02f415c815f01be35cc03282a102fa361c24b82df1a6618149268d7500a202f482987611e7a35e4157844f1afd0b7e15c805101be35cc03282a11f923efc0af80a505bd1a9e2188d8485bf009408d805b083e10520bec49100a202f415c815f01be35cc03282a120a61d840be8d7f05be34cc9268d75089f1b243dd42df8572037c6b980650542057c05280250a22107420a8603083e44b20bec0a5013a47d40be8d328573057c052809d01be35cc04a81af034606b46c38d751afe221c9268cd7056636246998d7b1aee092c0bec0910d3d057e06f8d73004a02448748d7702be029c054844f1b1205f46c186a71aea49e46bd82b9035e361c2888415083e21d215cc09102be029c3538d75089e362493c8d7b0d9212443db80a9057235fc8748d7701be35cc03282df1fc51a9e2278d890922037c6b981a305be05f46c1844f1b1202440af80a7015243a46bb805100ca0a8401290530ea61a9c322845e85bf113c6c490e90c0a35da0bec091057235fc0be8121071505f62278d89092a1edc048815f014e02a415c8d7f21d235dc06f8d730542009420e860302fa0b7a227c091057235fc07180e1004a31ac798844f0df60e2c090893e889f024415c844f1afd42e663580e101c629c2798c15f057235fc07180e118d629c46f849d388be360a0bec065035e05f43e6493f8bd249fa3dbc15f21d21afe2898d76889f0ccc1c5415f889e) (ReplayFast.packedGroup 6 0x35fc1cf832907010c7e04c8d33063e0c8e1508d76863f083c6c4809103fe25f46bc89871e763dd43b480991a6649bc04c805b1a6507fe04c8d330d8a1a940ff826d999635e2107c09102c70aac27c411d8132204c699409982c602646c48ca51af6047404e80bd094249346ba8f191aee0144149820f23ea35c40d2805f18e2106c6c184f3091a4412107c163013236246528d7b023a1b3405e84a1041e017c20b424599b235c2113c029041f0ee41e08d811b06108c897416382c635e404c8d890c1e022c6358d7d007a081c01482ff14dd058e04c8d89194a35ec3098d77049a0a4c301811d017a49346ba91f51ae206941138f3c823b02646c48ca51af612849268d750122029c14782b505620adc6bb8d791afe09340ff811d0c0608d480287d90d9a1eea08ed24d1aea02646c482b71afe069c1588d7900ce32946bd82b51aee0934028828f017a1b343dd87d90fae40143cd85a3091a123c1878d831b0e35c41e0925a8133022c04c86030c0a35dc6808d79130e1244362803d040a3c64014809d07620ee41e0811d1b02360c20f91aa823b018464b85628133026408e8d7b041e1a4c04c86c5023a35ec136924d1aea127c6c385bb048a30242e8843702c6325c6bb42458d2602649268d75093e361c2dd8245181509b69268d75093e361c2dd820f13e2276c122d00704771d24903420f8812156a08ec0990932360c034924d1aea127c6c381a90b761b144c3848b013e1a4c15d82970dae04744f8888b08121d8c9148cc0823b027c052824d1aee3c6420481d68133022c6358099023a35ec1268d771afa00f4102802907860f1417f8eeb0df6091438c820e823b181c9268d750122031c4be883d202e35e41548d7700ce07fc8fa8d7f00a235c40d3830f0476261c8028fe08133024404c8d77023a35ec0639016823b02646bb8205249a35d408e8d7f034e0e4c24886c705761a4c36b888d1116325204cc607249a35d404c8d87035209b46bf83231af602f4363831f0f750c8e04c8d87249a35d40d484970c0e0244063897d1af2261c79e426d892e49346ba8091249235ec154883c8133181c9268d75013202540d381a31afe35cc36288368133181c9268d75013235ec05e86c7063e1eec6bf849104d90c7e028808b0fb21f5c8028bf1046a360c0fe83c1007a00a204cc091018e25f441e8d79055235fc04c830f24c902660458091013205cc6b942c3893a3102108c2a105863614216849f18d635ec18f841d09e614441088d7105721da47c9824504860c1c1598115036235fa18fc2c31b0a10b44c3802707620ee41e08d811b06123468091371af2362436491aa85873f3421785031b0246ec0188d83054235ec12886cd10190a867e382619afa09261838323063e35c48c98d7e846f092c05e87f482f735c40d88c44822f0a9c08b4121835233aa08ec2b3022f49641204113871a1f6a057c0e501ce3baa045c17b1a66045c3018113060e04846b882a1004a02bc6bb830f1afe35f408e808b036606940d58d871aea35cc24f839d1916335c6bc8d7b03fe092c11a8f750ed2016c20f84150a061a9a08ec1211ae2044c0578d771afa0c3c6bf817b1a66047408b8603060e0a84048823704923d8c6bd4249824235c40bd8d33023a045c30182a1019a009405e824b049212848bd8ed1022213cc20a841f14d244b2124c2a1017a047408b860302f634cc1258f3d1af204846b88113061e35fc18382611fc60924032838d249d09863648d88849302f47f182d700263ccc3ec423785520abc6bd8d79017a092c79e40af82f634cc08e811702260c1c0908d71009e008c3099057237e09046c48d7b1af20acc36380bd04a235fc0d880af19e60dbc3b091c282f7045c3018113060e04846b88023249a35d40d2817b046e35fa0bdc17b024235c49268d75034a047408b80910812017c0538987056e0aa41598d891af609b46bb417b8242009400e817b00c2027c20a8ed3099a492c28b411d849204746bf4249812a045c3018113060e04846b88023046f0c3c6bb92470481047608e8d330916024411380a7056e498a113c05f02f6057e2478d86823b04742458113060e008c048815f013a09441278d7b202e35da0afc2410491047608e808d012a122c08b8603024235c415080cd004a016c20f841509e60444768917b04c235da08ec053012a122c0898307024235c406687691f263dd408884f3091a124424792671b0636246c382371aee0c3c127811d1afe35f480980ca823b045c3018113024235c4048830f1e7635fc6558d78822f009408b8417083a044c18381211ae20a841138d870a0604740af8095034a06c46ba8d7f19ae35ec32d82c31af10b7e0188987101a12dc92b8d82858734cc6c28987083e319c63491d30d9a09443b887730ec21d5c8f382d3097612dc33d85bd10a5057e0128117083a048408e8d33130e105c20f84f31ae20a84066811102be32b47688d830ede08dc02d8249849e35da08ec025022e10741138d870a06361420b841f09e604846b882a1019a493421a8d751b0206942df8809022236243d08ca50eae35ec08e8ea8844f261c0128117082e107c20e84cd09e604846b8804f054203342c981b3091e057c699924d086e35d46c285170ba2327c88287bf0b721c4445386211141057e0128117082e107c20e84f30242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c04a802b1ae2004c054809f013a02646998307011e35dc2898f4e811f0814009809d02f9001e04880070117191c6bb4007824202440158d71002602a404c8d33009a319c634815f1af6022c1c680070ed21dbc3b8808f0de21d846ba82d105ae06940e981d90cea1e6c2be836b00ca0622003c121002602a404c8d3300aa07fc0018006811f0e746be408b82be35ec0908091011e001c0ff87690ee63dd43ab8013005635c40d28d750366361c0d58d730242027c04c8d33011631ac5748167041a360436682de841b012c1dc802903fa082411a850f0c0620520b3c02b1ae206cc6c380991a6610940b341ff802600ac6b881b31b0e02a404c8d3322fa016c0b3cd81085a3f346c2400782be35ec090802b1ae2004c054809f013234cc026879b1f923e4479f8769200a001c279805b046a107c34d408f805635c400980a9013234cc0338065011e35e46b98f651e9d057e0908091005635c400980a9013234cc0648d75034a3d3c6be83070736057c033806524a1057e0158d71002603246ba81a50152027c04c8d33009a1e6c7c88769000a00c441c8c9f1b0236142798b048243004c04f809d0a2502460158d71002602a404c8d331afe06c409080911aed04860908137840a004c097c09d048104866bf81211aee04bc09b8d810116019c6bc820d00d242046c14137825e00440018307005635c40d8801301520264699842519f6015a097c02b1ae206c400980a9013234cc026879b0ed204bc09b8d7b15b2360209bc08b18d635f418d8325040a3272097c09904c234ca090c02b1ae235fc0d88013015202646998091849e3c9a015c02b023e024208ec5bb0b410246048812f1aed0246009811d019235d401585111b0e06a424785091b0a16fc04c8d33085a3ee404880a9009a04840af840b13322a1444f813682bf276c54f88a7026f08ac3cd4121802604740648d75005614246c285bf0a223ee46c3809101520264699804d0c0649746c18121045a08c44b3412f9f4a0472048c02b00260264699811d012235dc15087150ed202a40458c6b22fa36047d28205065a3272048c769013234cc1278013005602a404c812f1a6500ae09b8d85011602440919149060e004c054809f013234cc635842d005635ec0648d7502aa09241908327063a35dc6bf90cb053e069c30181668253148c2948af4823b35ec015c09900260aec93580ca8027004c015849f162e361a015c0991a6604740158d770496004c0948d71036235fc0af8091042104a6094815f023a00ac6bb8293013234cc125808b0122048c18382270ed23dd42d18233047235e40038603237620540538d831b020ac40ff8d88844f04a404c8d33023a00ac6bb824b017a0c7c02d8d81083e4462097c50910723612094c1291afe004c0af80991a6604740158d77049602440978d71042306cc6c388870d3e3622097c15f005635dc08e80991a6614242888d851b0e10b42db82371036497a094c013036206d4122401382be04740158d7705260264699824b017a02441ba8d79042236040188425063e04a4534876900d2004c3018f751086360c63891bb046612646558d7f061e35f46b8812f1fe108461ba8d7902be04740158d7705260264699824b017a013404883b904223f240348d83093232ac0538d7f05623624113860310b229a4189c41f0ab9089e0158d770c0a229a108c3751af20474048833f0422105c65580a7082a35fc158885884230cfc24c8d8300d2084420c8603044d084604c8d33009a047405e802b1aee0a4c24c8d830496127c6c38ceb0fae12846c486c905ae0e341ba8d79012213cc1088c471afd084608e802b1aee0a4c05e80991a6601340af84991b0601a4189875b0496127c6c38ceb0fae12846c486c90f76339c6be82111ae90dd60af811d005635dc14980991a66092c05e804d00ce3cf46798fc90c061d4c7df831f1b020ee419f8c711d86360c6c486510d921a8a19fc0991a6604740158d77083e08da18fc031084a4982113c15f023a00ac6bb8293013234cc12580bd009a1f3a0afc48f1b0e04740158d77052602f404c8d330496057c0bd8d7f0922221c6c4415f811602448a481230a22057a108c1471b0900ae015831f056a362408e86c90576026469986d704a210bc4d0402b863e0ad46c4811d0d9212441568d7900ce0acc6bf828f017a0264699808b0122081419f802b1b0e0844301840b047e048c6b881b1248d00ae04c8d33009a022c0da92850f3600ac40b8226867f0264699825102390c8e17f8c9c863f02440538f19013234cc217811d0d9a094415d861308121b5c4d0411d823a35ea107c031084a20320ffc425246220341d992610d2a1da43cb844a823b0264699811d0c060c8c08e80910c0a058c6c4411d813234cc045809118d607fc127811d1aee35f480b8fa5040a0c9418d8c9d1b0210a46c08499081212049188b2883ff083c6c480991a66024418f8d7703fe25f40538d79130e0aa40338f3b1afe40147ba876900b602646998429086236046c28fcd092233a46c3431f863e083c6c48091202e122c045849f0932103c2048d871b060cfc0158029047a1e9219fc069013234cc1538091085e1b144c3804d18d6498440687710ee63efc6c087510eae19043df84bb096e17d46ba85b708c20fdc6c284df1dd604c46b881b31fc2) (ReplayFast.packedGroup 6 0x21125c9d0190b0215fc4854b87807a29ea4a0c0a1013607140dc89411eb51ff6068817f0ff92cee55b8304965317a491e4b17a05a065a58acf35032d2bd6785838281bb1bec18280dd193925c603382911f91259e4b389710a522582346c7490b0e1b7424280c314ad15ae346856b0432385a52bc4851efa11fa51aca35171a19ec52b4a358cf219dc51a4ae9893a3aaa3efc54d044d1c2e49387df0e15057e260815b0e5e057c62485b903092a6e1b78f0f124d29a61f3885894a303140eb4a07a0c224e24e9c49d08ad0e1e1c382a9205115ae300822109510d7e2c0815b098215ac1af48ed85f6274a467c8cf11d927966a381331b8d274e38c8f7b18b926662628c7c930f15ec2c18930927f30e44ff82cd1639249e1b7835e919f0dbc46749238d9a1b1470248f3986a19ac613429f961a19ac58a429b853e0a6c70e42158dda1bcc37c821486bb0d7c1ae879f1ea23cea469c0e124f905c6072817091a31c2454d431b86363462460c70d156522fe3838bd0820b03d408280289013068c404439d8b1a0e72453c1a31ee5168e01885a29143069408a489f80ce47821abc49106ad223624c91988f83118c93a434d8a9a1f02190c34d0641222e14190aa9107162c87544479ee2111a440c0ab238921fe01691dc90eb12746da48598cfe234a429c67d23c5213e0318d8a908743bc03641cf8172073a41fc7011675198e380866285fb0bf48a545df8b0e177a41ec633204d20e61dc900c906f157424248218b5a192c2508fce902703047da481181823dba406c0471e09202605692148f3f06ac8e84099850e02620b3c58702ce17623cec26907621e7c052879d082d1fd60e08caa87430e843a047ef8562196461f47db836a346a218c6e90dee1bbc21847d98b0e1a2c3ebc3e708fd1f3e3a490428f9b041c11847c58d2e3fdc1af47c39dd23d0a3e0c10507da13b23dec70118911ede796887f09d513a61ed84e88f57152477d46cf83521b3a3d4c36922f11e9e3a485870ba91e96251903c84671d2c1194695986230e434a8c368f3f09bc13485e9014a105a3c7c3452352040c785478986d601bc2c1888104fd1e162f180770db70f9c78846d1a3ee1b72367c0672011076e0ed8e5c8d471d0c35146bf85520bac04d8c868d4f03fc0aa46a5806a0f448e080728d47151468541218242185a34fc1c70b61074e28d81d28d372d94349cb490a462cf21d6ceef075919860d281d48cb71b4436787408cab1d1c64046478c8e23041b088be8c8f0d9c1b188d08c3329bc20a460788be12022dec36f15dd168e21385a1a32e3fa4546456790a23d1c415456381a21e3a2a5c493196d144e02380430339137e06e901c892b16942e8448985ea11ce22e906c888b19dc3368c22830b0d94627818488530104041439d873a162c214854f173910a61ce84290a9e15345b2443194de1062214c39d0b0a12b42a78c16873b0e742c58b990b0a30442a690b6873b0e742c584290e7e138c2a68b290c6610c45c744298b0a162c5c384430a9a42d21cec5850b160e7421484450cda29342b7851908e62d2429c8bdb0e0e42bc2c2836b14a2087c0be4473885214642a68b430a7620fc59e444f934a18d45a944458a9a2ca2214c4290b16138c2228633171d11162c5873f0863189c30085e1172510a627184ad0b0a10a43198c06885316142578c1520ba189c605439d8b16161449a890d128610a42c28431128a162c486892b088624d429c839d124510c62c5890d0b0a24d42a58429895a23ea20ec74906490fce68c90c90df50f961f286190c46266a1f2c99d0c5e2792045c08b1f660f94319862718310f967d98c250bea3ecc88743b1804e09a413782b11f0d0e76291883e873735542128e4686f71a2471f437580460074112433f8e5e0d94857432d8d0e1d2474543278cfa3a848f143258e6231ca190c5570e261c9218fc74b0d120b8436e431d8d5a220a18dc3f31eed0c3e34086a924320b7e39e848885a30bd41a28c5285430bd45d64299805203cc731426d85ea0d147864261863608f47c68de7228a3272127c2f50bc22eb2124c2f506860ea41d58cf9067109160fa85d68473160447942378936334211ac73b075108ce17083a8846314ec62a422d86d619ec03785832065089e1f291da84230fac27686f51e2108363c880ee83ff18d44e341d3897e0f3c2bf84d683130d9c5e7417da1e2301a07bc01d01ee2e020bdc73d02cf1cec23f415f8e5a1c0485941378d1e34a2090c6f70dd20ce208bc2b719a902660618043010a419c2c7906b18860baa049c0bb124d02461538fa5233a0b9a047cedd0901022e6628cc71f4e2d82015c45300271a0456b4007800e0c1c04881371aed001e04c808b0026032c0488d77000e35fc1028116800f004c0488d77011e00ac6b880991a66001c04b809301520a8c8818d8900aa1da48cf8f208123001c1498d7b053209b2047c013013e027435f8007013234cc3238d7f052a35ec1308fa48117004c0648d7b000e0a546bf82930115001e0158013015202646998007012204840b3848f0922023c6c38d891aee05ec6be92011afd04860908d7b013234cc125815f1aed059e04c81210196004a0afc08f000d04860488007012a00ac6b880130152027c04e80991a6612446c4848f011e361c6bb8d7d202635fc2898f268123)) (q (ReplayFast.packedGroup 6 0x18dc5ab46118c56187c5a8460d934627ac30e89f28467183422b849d014a09a43274215890614ec2a68ef905f21be418a8107043a00a4441883907821634119873d0e7e0d3c37b8f0b11a6174c1d781f303c240c441082151a41174e2ad8f67029508ce1a78ef9043e120c2a686ed1b6208cc0704483820e3be437c84ed00960d3c17c86ed1b620c54241802907c6174c070460d8b5a192c15891cc842b0abc10a45d380960c7c1124483869a110e8d483db19150c5617b8ef8856b0f9c90842ad8b1a13c2121ce9509c22032113ca39148a147c51d41cf88ce09e20d6c03b00c105ae36286cd1cad04f6562901b0b0e0962097cb4d1842408c61940e181c2442c7d58b4f0c7e27a2070c0e116c2475c4fd40e19f523eac31889a2802700f4102801300c204bc04e8f190e2e398c17a8345024e33043c78f1714dd01c624d909e8027004c09e81cf131a089c07f8cb700e2406c10f8c2c80e3004c09e82271f8603840868205048638648ab80f3014203fc0b583010fd6073c8dd80a5027231a42d891371a02174c65b81ad020e3e044c68071055a38043628b8280e3393c70580b91cc2367c71e80711be90ab634a83a7108a1b1c47f89430a3e3822113c03d0026081407984050051073e09f8012829312440e741338a3e2f8a009c98b02660d3c0998205062a3e340a1803d00262c0c8df824121e6029415a814906a6102c36b82ad0c1a101445a8cbd0b66117c58e82270332163c60b8e0f19c630dc5598c0106de110c5634227928a305c0e889231871058616082cd14cd039e37f8701177d004e0b08133007a039c0e58437044e0ab41028f8d08163a2421a8f150d1e27940a180e1009e107c241801308fe3fac2b78345149a09042d4828f099e2224365863b138a184428f8ce5138d18466358611215e1ff41b488ce91131b5c38d8be911d223cc85744cf8e0e2342241c2051d1204cc7c6840b01c204344468cc1237d0586099814902c1065e2468467096a41bc03a4161899e00f407381cb13ca04cc7c680e1040a0ab445a8161019e034c6d64161886a00f4102813302863e3475088b508163a24139860301c2013c20f816102ea065c1438285068a31ac2d482410c220a3c24787fd1bd6120c05e80bb1c05120e027848314da37fa3fece6f1c1a394436280b90eb9058608681ad158a23f40b08df71b421ff46dc416191fa341448588891c3636ec6d28dfb02c22b92444c6c51111242e47e8d051bf239cc70a8da302c229e247ec0b10176365a444c2a3009e2222267c1331f1a050c01e82050a3222d42058e89055a279438d84cf03321cfc39e858d0da60d145f485a9136a383c31d89e2916b102448544cf8266081417f803d1f1a102420290c91dd63a0c56285190812102c1028e89055a279438d81331f1a050c01e890b068a3e9487986d70b562fa44da8e0f1a0e22d2073c9e50e3604cc21a82ff1f1a050c70f900f10b2417410f86670e6e1cfc8b4819f162213c4156840b080a3bac8158a4d099e24340738be9068a23f468389b5936a13f247ec64711fa12c445a490d8b52133c0738d0512192c460a4813295af1a247ee42ad8266081421a82ff028600f42e88e9f1d1210142048eeb1f162b5c39f873d0b12161c70f86d3158a072c8de82ac95af10d420484050c1a08147448133028600f462b85d9033246f439d8e1f03960ab41428ac51952059a156c28d1d660ab4138845715ad2c0e0998f8d01c2043466049e582663e34070810d198208147d28241056a1b5c58149b58c7625fc4f289b496072c6c31d898e93cb271439783610ce634b2422cbeb16060b344e84615993645aa099c03d10890386102803d0c2a049c0998ca5060a038417a82412352028420881228c2b081465b86151f023f0c70c91370642279409c813d1bb20e9c58888ff1b9d2c466518dc293cb18544c5ce631f85250e5e19011179523fe3638b1111fe2c6230ac03d0c2a050c09c8845860a19262028d188c2b081421a8cc519823e94639803d0482102c64580a50142184c21b8cb700a618543068405219221142d9814f0bae0d4c4a1898b192a27946e983930c913316102803d1f1a10148d44cc18e2e32b265bc205007a3a2436b8cf71f4a101414c4cb3820a13b2656c2f5222519266f186491ba532967e181271cc5328e6eb83931b9d325e0ba816c82bf0d940af4c958b6e2a5c27e851f182d322e74191a498cf07ac2c48198931716ac6f08dd518ce37924a1cdd11bb6319c6ee49358a52270245ac931126618ec45a47fd80661ff222ec3c708b9242e20290c9015f1014057802892031a3c75948ff8c52262a47ec8fd121623fc480883e921b250c48689351256110c6714c818a3e14a44e34c73869e0e9a635c06700d2390a634c5b30bad263675c83211f85255e4fd8957058e2632633c6c917d1317624886c90975313e064839f05d931262ec81bd0b9d31162bd905a988707d40654c418e5e2baa5f4cba518262fa428d8bca983310cc6384c158d0617c4132864e981b3d3408841ad835a06ac0d281b11bd106b660681a3035a3712606cdc11b792e0e5d58c0c930f261c484857d1705304624e918897a302f421192708fc301943f04bcf89ee1e7a5d6c1c1156d237e05a82511dae2b62467c8cf11bd2e662ca8b3c944314ac2948a20825f04bc03048458076) (q (ReplayFast.packedGroup 6 0x13c229bc4ff0bc242ea048c4ff0a6e02442b5802513d5024627f86850a6e2ea404888451fba1d2481f887d05ce3adc57f8858991722f4314893c975313fc3428ba90a6d21f627f86850a6e46dc8ce821b01e6331a29bc4ff043e14da2ecc10522e114de048874909fe1a1481f86dd10fa459c2c28ca305ce3bc42ea85d90a6e421a1d2c3a50ba92eee00e83f51607459c30086f50dde1ba4581487d90fa087c27f487d8e3613fc03b8091070e41741dc85e10e921a1443e8b211f8a1a3435486af20ce2bc207cc0f923c902465dd84ff19160242668c26b054a3fd24c7c8bd06d2263a645c3450446086c6458f1107ba46a2663ce1709521802662c3eb210533063558eaa96e3302c31489e28bcf0fac2a685e68f131bf4294851f123e1e245b84cb7978a18a44e24c8b991604642544bbb89fe02443428ba99c3e2bfe1ee8c3c95ef2eec2918ba8825304a457f851f15ed13c6278915496ff046419e8013001a28b674a8150945728b42948a2a923f247c48946078902181c35c8b7e995302048338e5490fb21f4788409181220e1a652d0310519328e8ce80fb1d31179e8b386010dea179c6594c8b8dee322a64dc2150ab132562548c9d1e21322e37488ec98d7181c822848098d316546054c5381e63a62410c55b104130f610d878e91db0cf478d833a8a0b179c08244f19fae03a21c3d159229d024638d84ff00ee1a1482e8091070e110602585e10e2e0d248b3907f05f608f427880291d0604147eb8440890b027c05181fa870f13fc82e804b07c21c5c2f0809120fe08f4014871b07e22cac2ac8013001a3a5493b834502a1024638b84ff0bc2104c82e804b0d0a047c0489167098a14ec62682fb0a0a072411940918e3613fc048905d0683012c130c41107f1024682e804b07c20bec2f08413012208cc15086850e6a1ce487683870802429c2424233823e1c5c62982610681024682e804b0bc21c5c34280910466459c83f823d09e2422420a4233846645921a4c04b108d08ce82e804b0bc21c5c1f883e10ab22cac83f823d002600a40068e9523390246119905d00961a141a491ad047a004c0489167241e00a2048c3490e2e417402591ad00261d2c1fc8401063e0b9404882751d6908ce209905d00960f8417d8349023e314c476837f04652cb63958d2c85b71a2416d86dc940b14a44de46478c8e2cb41b2836b14093086013802104492b8e0fb91069337297c1b18ae289ff13fc47ec61b13da18a460e48b5875646e409283368c37186c31a89f4907b20f445a883d11fa266a119c74b1dde08cc0534c1b8e963bbc36a80a686331a1c18c868c95cb1d2c2e89209163607943578ae497fb15e42bf89ac97d7026c84d44ff91ea13fa5f4c6fb0e7213aa434cf29088d13c6741915487db0fb421d803b09e113fe319840b09fe21a40e484090b6521a61a282f50e2e2fac19c44ff8c662fac509863308162d445f4871d10d220b41a282f50e2e0cf40868b4f09fe2f025f5c23d080a1e3a5f4c51903fe1d2412286af241111162228b8e9783271431a8bc083ff07fc4db8635170f43f45d849b7936e148c4dc41ff97a6147c29481fe848b1d242a9824524122b345724b83a1ae29625abc98f0c6a2c3a5a8c707169f436c5f04b4d877241f25a5c8ad0c6a235a2f5c617093e17aa4cac9950a3e264a596c3690c8d18ce227863f0c6627b2590c74924312c6e3a48fb92446173a4c6c7490d0e1f3c368898c96231cfc3634b03901a13ba572c6b1014d2b1e0e480a68bef16042fb47c38ae21f0a509ca130c6a18b44fe45f7897e17da55ac67b0f1129f60758e6282430df411f8121074d29b6843824482431c5c15482ab0241299e3958c22948b04640a84a3986fe029a509cc270c7627b2496c9150b0224b24f5c7c91cc526ee5de863b137527961b48db28997132c87b49b5889e2d924ccc537133126363a485870bb1262e0f480ff069e3c1c5c38154928707a407f834f1e0e2e1c0a5419b80fe163c0cd49238e9e3a5a486d1bf22b90e761ce807f0fc523c63a68d30847308e447885810aee2cb235ac6b30d6a029a2dec90b14fa242c2de8ab492172b0c1b78a8891ff15d459047c38a461f0a47ac34511e923f63148b4a91eb041c78548ef91de160c2be8b2091df23d42bd88ee91d31324263821d1d49238604e8eae91a315240fd47e38b1a13ac264912a873b163427584f10992131c1fd839d008a1f8a1cec39d07f5233e0fc80a6918707447ae47c38b2a1f0a331c7070a3e30f22fcc8c311c20dac50945f78bf217dc2fd86628dbf318c36f90ae86bb03fc64443198102008476442398ae608e218bc36105e60dbc3848317107e0d7418c48b58c6a186c4ce488d8e5a2d0a444c67d0db11f8e850819e87bf0f7c3f14109821244ea422c7490da520e61a7874d1a5d0c36345830c90431d2c20047fd8e7a0eba3f5c74d1fb11d9669d8d431a6a35746af815d1ac509fe037827e8d8f1cf436c430386060532271c51f0eca160427145f98bf2318a34ac361124d18ae0d481d48c3b042c6d491e48c2316142e744e38a3e3b7a241c58524410e760248bfc862b3a8c327423383e60eba10ac2151df20be437c8315020e0d3c11984ef009600a489a8a7a846708542418ef90df21bb437b86f3062a1cfc2c584e30c02089401082330739183630686111836) (ReplayFast.packedGroup 6 0x7922bac239119e22bc2ba88bd969622a41b18635118915d646788ab07c215d445e48ab812222ac31a88cc919f0854467836b06ca23be4a486351415233e37188cf069e0f86517874b24321abc1f0836d12990f8637e83e10c6a2b846118d0914b1233e23686e304721bf434e886b11de07947ee86d70e7e1abc35890f90e96315c62488ce83cb1bf434e886b0e960d3c2048eef03ca0eac0e490f915c923be371870908da23bc11c48f783c2054a18cc6870d1a079457883190f4d23be85788af881607fa373c09112b618d453946e38122149236fc7491cf21614624838524351b563958aae8d3726142c089828d2724544968bb08cdb285431a894a8c6702445008635128d17e676e8e748aeb1c2431a8a67215d14ae2948bc08a4b25cc31a8aa888db1cac80a8a66870f0244552863512d908e611c838684c303ec5814241804a46a211fc579215d08e62368241111a098438d8575136a1b5411c86e30a4a176428c852b0e12152411f9093215d149613082410e3615d44da82390a4a098412085750dc618cc048871b136a19b444686d50bf22a0c8578519020e16147de9135213919b62c287cc8c671b8c12085f90aea1c6c1308091136a08e436a888d11de18cc38490af0d261464120871b136a17841308715098a3b9c1fa8955020e2fa2319ca87150212c4542423f847e23fc59f45d98b1a042c89a909d09d514962ec863b0a491766592858311ed15d6120826101221c6c319868500ee417411c916707ea15d410d8e830dc617e426685d915061c6c03b888d11de1a6c85745758aea28743368a228aeb19bc33d8b228a4b22bc2c1899089ff13fc4848575125113fe2c1857716f1090612086de8473178411c424188da09021efc53b098a162c1ef8231820a08c2120c2610a4a18cc04887490b0a1a148b3905d04361d0412081050dce347c27f45258c6618fc04886e312a2149429684cd138d2546319871b0dc609842f0823900ee02443238a4d099a133c5199059215d1b8e10a826184c21b8c5b1884d8c762692410c82106c20d9c5064821942e0d8c55e46e384c21b7e31c863f13f91b5636a8b5b0cde2892295c0910a551b563348675144514ae4ae8a8688cb16042bf890884c318cc10f8261138a18fc59a426184c218cc04884cd08ca14ac28f8b3c88cb18cc130871b00ee11942fc863f131d1196048863304c2133482e83cb0e3601dc36a863f08c91b56267871d10d6209436a85811179133610d905d0096178438a895508260e0c6f386fb099a327236ac6d509af1b8c26b46d58dbe3b7c4a8866f13950f86426895884c30f841308b3488db087c319426187c2098428f8b3d0c66086c82e804b08220d3c8d442618c660f8482e83cb0e3601dc1308465967a138c47d4261812218cc342874b0436090482e88210096178438a82610822104c4aa8e9908be133437d84651e52093423643e187c218fc4e243e18c661a1431f852b04c21d2c82e80910436090427f860f0da509067d286d50481098618f86330826417402583cb0e3601dc048896512f6098434283e108be1a324bdc633149a41741e5871b00ee218c4fc870912f622a4857866f12b122a61b28363115125ee4a488ad12f619bc1b5907692cb25b44a3895b0cde0d8c83b8964932b2c3c6118a5915c209546c949939f32185a4a6c74b129a0ea24aac4111a3125361d581e11ddd050609d81410755189e1f092108c0f26f43148bc2846708cc31486210c4d15c611e83388ad7010c023819e89ff17841dc907e85a30d9c1b089490c762832119c2330ad50a8636d83e70bca181a11fc57b0ae22c7c31c8b7884730fc490842338cd219d452d412182422edc2bd8b6c824315e45dc409191ea024206ece830bb1024604880dd16aa27c206ec4ff05ea0d1410d822301ba1cdc59b83c32351037627f85e10446086c1a282330c0203742a98cc7086a03cc52240dd89fe178430083cb1faa087c11980910242037431c863b047222344c9894d115e265c4ca867506d6413206ec09101ba18fc5b141218bc20d1410f853f05a2047c13682a1047e004c39a87390822054c090912681bb13fc2f0860107961c5c10d82f51faa0d1410f809112aa22ec4ea89a1138216041b5872d098228146318e7f0e6203724dec9bd0c4227024e4c59f0c4226f428f89c88b3f270428f89cc824307dc1d7812105d6027c2cf8414930b269c2c188b2930715fc4584981931226044c18b2d1309281631c852b1381276e5bf89350c4228144ed4935926a277a5bfc63b0c5230242948bc294bb028404d82ea846708cc0488a5d16ab18ec57fc629185d2976119809113e327f431089f4936f1cac4fc487d90fa18ec3148bc30af2302243ec87d0c42276c2bc89bc90fb277c2bc89c08c4f3a044aa456b985619bc52e45378a6e1c6c7d889a10c522d5229bc63f0c72189c4f844f186c6252a220cba50c760efe64089b6846713fc1198405187908ce27f821f09fe1c5c119873705ea29bc61e423389fe178438b80910c02012c11980a5013e0bac0eb82f51faa30f41df80810776111c036423389fe178430084f104663f5422042338822012c17d83f904663f0462644f189fe1784300804b0e2e1c6c1f883e105f613c4595907f0ab208f4014834516fd13c627f85e10c02012c1f082fb023e14dc2668fd501e6)))) (q (q (ReplayFast.packedGroup 6 0xb3c5d28239072e403c10f8a3105e60e665fc90ae872f0bcc07c809102ca18ec31689d913ce26ec4b485290885059617980f9070e1c2414f872b059642bc14f80f902ca3fba165c227126a14a431a8bbc844f089c601429f81f2307c31a89f682cb08e420580f9070e133c4f48c03137636442308a530472107c5d28bdd1d0a21ac4388873104a1e0c3c98c8301d6059414f834f060a087432441659146229460181d10b820e5c1cc859b0b320dcc1658164899f03e431a866b13ed0eb61d686210c7622da266cbe30c522732236c74d03ee177a232caa10a522a4a222d1cf126d0bce07c823912061114179900f0c5a1a4a222c2f30c4211142bc8581125d11165d9857d122d04de232813688871c2490643e18cd226ba1d6c8bb0c5224ea122c091048a25ba1c3c091154e18d44b742e78b3e18d4173435f8c6a309a17fc2ff0c6a277c29189cc867f03e48ec42ff9806148c5ee42f385e6246c2be8bb685e715e42c0893082672724314813317850b9e5de851f17b90b3e3838709153109163148aaa844f18d44ef41ef82aa035c0a9413796da160c48d40f9826e091407c4137847203e409b8217043a110c07c8239026e089c10e82171d060bfc0f7873914e1089e34486d30e7a087410b81f99d0607be2a684eb0a9a13a4082413783de07e407c8edd026d07be07c821f11fa07e411c922701f20c7c11c821f09c2293445786e3178228f45ab83e10e123a141b082f303de21ac8578d110fce2094113892709ba3b7c7b482ce848b087c47e41f981f2087c11c81f9081223f2113c5fb088907fe3448ca483f303e410f8091044e133c07c868904721bf4236831f03fe07e412284e10b26281c3718bc1169e2d5c1f0836905e60d7c28f85f717e907fe11381ff01f20c7c2368a070f122f045a78b5702fa198c271836903a2212c7f38c610bf62fd2113c0f9043e08e420588fc83f31d2481e41dd83e60b9477a41c18436331a094cbd3170d03e609481dd03821a14173823903ba070407c81f9146628f452681290122089c527899b0c5225641b1897e81f31a142c6918307d62eec37a80f909510b9e3a488451fba40f425189111dc5084670b8f1083f307040ee86850472163c76e87d683bb08e409481dd0e9207042008685108a3b8c3a48ae303ee1cfc2eb87a5108907760ee82390382084428c823903ba04a4173905903f10b9e44291bb1ce90846342918322ce1414108426184c213ba150cbc50a52302a0eec129044e0774094823903820b9c12082a085cf240c0fc4241808632a2113cb710a5232da0eec23903820d3c0ee41f9812242c438e886b149a1bf46458a33067e1a741b58a1083bb1a14111821b0482331a0e0c12911f906265d681c118f20c12094c23903ca489c048823903ca04a477e858d031214642fc810b0fc607748b480c101361edc0a641dd855a3f443f1418983ca04a42c68239230202440c4810b21b2133c0ee871d10d61f9c5178a4d0a5605f45c186e316ae0f848578f4b16ed0776048823903ca04a48c08386831307940948b89047104a60f28239244e062411c900f147a04a20c4c23903ca489c094817d0af22f02094c1e50252489c11c410982123464182412983ba06240488a4d03f228ac17384cd02520efc11383670582489436f866e83f302440ee818903f213341d688e32286286a1d6c091099e1c744358a4d0dfa28cc34e41f9949a28bc27081f90e1214ac85741dd8312079411c8091075a1494342840920ba306c1ee8fd103ba086c74c8109226514ae5c1836307c1149604881e5070e08e21d6c09d0136027c0f6838b07590e1e3a590c503d20d3c4a1898b0756150c46942e78a5605f20c4c2e70472403c0c483870aea0d8c336438786ce0d84477418985ce08e480784e103f22d5c0c4817c83f31bf41c386330dce33d41b186e103f106265e0852903110b9e34381e50e9643ec74b41e583ca08e417391810bf222f429242e785ce07942b782390122218c342900f0812417448187491fba40fc7ad83891bce34aa431c1e50f13281c2c08bc085cf08541734525920a18d418ccc45135a15f445842e783ca15bc11c82e715c6240a173c74b24323f1435782e51dde0c6443141e59156191c11c81e5201e28cc04888ab099a133c20491810d0a293429287491fba40fc7ad82e7118a42ba292c4cf0e3614948578a4315ee0efc1608788918b14642d98b1a9157079411c905d07de0f741a787db843646a236fc36f152e14a456e41898e1229348578e8510d626540c4866b14c919be54b85291545125e24b87da8a4b1c6c53f8709247242ba270c091247e18d45ab83e106de25ca1f6c0470051079650382390a4a22ac1f681e50c8e19ba1f6c5470906161436f8fdd0dae0fb409c80fb0e6e10ec307914d09c23e6a337c46d01221bf45ab817d17060f8433781d10fe22e541b782c112e522ae2928239115622f62a381070dbd22ae0f282bb0dfa2d5c0be8b8307c22e54337c6790cde308a292c1e50a4a191c5e0846d04721bf42a9840b131a2d445a78a2f1c9915d64ba8635157114960f2864701222d5c0be8bc103a214a41f081ef0a490f864bf863515c107e623680910e360e1c319866f155242bc31a896683cb0d3c10a874b0aea07941d483af0dae07e4357811683cb233c45e85750472233c455846d07c2) (q (ReplayFast.packedGroup 6 0x14745e6427f869e07dc478883909fe141429182bb1a260c345c98bcd128a2fb426680eb043e09fa28ec51d17d90d660a084ff16ca050428284ff0a46251428c84ff10720d3c47882bb03ee1334075813f04ea0c345c98bcd043e09fc2578b7284ff12fc26c882906b219a45ce8a6b06d609fa291c62f1851147e12a8a408a0b30e427fc34f11e234742aa855b09c105060a08b65217e305a278c4ad173505061a78ebb06960504277c34f1c2105063a3834f09e21bb418284ef028113c63a3834f0e4113be20d84e9814a3fca271c2a90bae07241c544dd89ba2ce4598851b168913861a781f7088220e226ec4dd200214745ea44dd97462ed2266c18920ce349a1f2cef70e8e0d3c7088ebb1b9a1bb4182813b02820ebc1548c3516be13341a78e110c7a0f92266c21f05d6131e04f841a88cb0ebc35f83aa870b161463e87491cf231241c244459f3245521f8c5591c510e1e083838687c30b246a443ada44e01da1cbc1eb0b1203fc56a839703310e761428480873345c4263821701b90e5e8b4911a828f0dbc82f4121820e0a7c090904b0fbe32240a3839c870f0fc414f909d1eed0d7e1678e98867f18741f18b68863702ec84541218df2048218cc3610e150c5e41e860c85ff02f462e42f38e0e230208ec48f02390bc63988dae85cf17b48ef42d18552313a167c5e50c4d039e37e80e685970cac469429f898e220a130ce8f0f3906163978184849b01347c84245891a46aa11fc04d194108e605c926c812706a4049411d83520472119c0c12251089e2938a1f144214b451d419f923e14a4291890e82cb1a2463f413383be0662090c2f7020a0c6a02ec133043e017207cc24d1c9501760b2813300ba03e411c8227033e0482113c2390266059402e80f90c76067c45488ad06d625220b2c133043e017407c88210c760b442788974826703e438d8c2d088a04cc31a80f913f904ce22280f900ba08e40488adf06c20d945868233126d03ee07d88d706d22ae2090c12111b60d8c463412186ca0dac50640fb86c20d94472405d81220484310863b00ba25ac048805d0daa08e40b281210c4218ec09980fb201e102c4b0895f1a5a258a0b2c133026e08e202ec05d02671114090405d824218ec4db8165047204cc87a873f243e0fac80781210c4218ec07d805d0446428c10d8e830732146418c863b0122133a0b2c165024218ec4db4165847204cc80781210c7601740b28bfd137215ec4d34165847204cc09086210c7603ec02e87090dfa1a74435871d08160efa099c239026604de2f3854d020e1cfc62c4133824218ec07c82390c4203ec02e89ef0e561c2417840fb8cd227bc80783e080bb08e402e83eb243a348c07d84c71d310176090863b0c4208e4048805d13ea16240f580ff03322b542b58553201e102c10f80851926468202ec1210c76188402e89f4824303e40908387012203e409981210472091409b8cc508ca2a848078a8f0af60b3a09bc13304c20bca090c12102ca04cc07c8239053e1cac47982270e1208fc0808efd0fbe04dc86082e6847f089c165823f088508ce07f834f218a07a4324840b007a010c8b0412182ca1c2409980f9047208cc66282ff201e0484167840b17490bfe09980f9072e1cac178c87d13b642ba0cfc0ff069e43140f4821f05ee0be41118cc70e761cfc1d583af033e0aa485241658e1204cc07c82390dfa0bc418b8165020e1f7c5fc84ff1b221a74435871d08160bfa18bc33f05e304cc13082f30dfa08cc1cb872b01f20eb409983170afa1a74435870913b61c72099c0f9026608e42058aff13f904ce09980f906be27f2099c09101f22ac411c8553046604cc07f81eb0b1217640cc8ad50ad6324c84b82f1201e087c04242f1847203e42668607072e1cac69684dd1dba1f62099c0f90dfa08cc130805d02660eb430383970e3a16043959054859f03e41198bf9215e03e411c809108160b3a143c28705e113764d8862917210c5e4ef86291811098607c823907d6086c1118e831a46098404883990a720b3c28c8233062e42bc395839684c315bc4c3868b04c10e661f584ed18961794082439781f227dc3148c2a862f08e41f5822304363a0c691823301f217848078c4b130e14641cc423381f208e418b821f04650c5e807821f14610b9e4d88635171504de4e6863517b9017630180f90472024437e82f305ce087c8078a3100ba102c09b863b136e1a6c361878b13020c5c4b089bf129e3d2c4bb43178dfa1b0c3c58767107e258c18b8978826f024411c80f905e60b9c205805d043e403c5588bf9026e28c437e86c3215e1e2c26e851f178e2a4c1cb8af889bb2a645f38b01148e3d2c56742e785ce111631d862d13d90b9e07c82e7088a1604221cbbd0c6a270202ec553069e07dc41c805d0816110202ec839069e23c4154805d0c920c1402f84050f920baa220c15303de49f2173c0f904722fe4205809101f22ac422082e7215d110607c88f2872f28fc7a58ac885e708e42058239072e088c32484430c76403c07c821f14620bcc37e8441069e0c1407589b70cca209c26e8ef3138913764d484b1138d133e37e866510da3d0c857870912c5110607c8239072e1104221863b201e087c51882f30dfa133c3fd86650e56277445c89891186254a267c09110da3d0c7428962888708e4205809101f2) (ReplayFast.packedGroup 6 0x40c07991750052086c09789b483ff05040518c87000d050600382e105ca0b741a780a7128205040aec5d31299050600382e1042a1d2c00685911a56196c4da83f7025e141c280810301e60a9c4c980879842105a02ac04b2299001e1a7800d000e46748db82f5023e137a003c74b069e0ebc10a83a903760e2c15b86d90d0a0fdc1a7874b075e0ea40f9800d09d206ec1c582b70db21a144da867d055e07fc04382b3051e062410a86c109e60e34125800702620154281902b052602dc13f851d091e05046768dec8283369c2fb8dcb02ba36fa02ac0550b5e1d9202ac67d2055001e2f381510a2240ac0a08227000e0152113c2271a7235b46b58d671a8a057469e414182820f92125c74b0db21a140f981ff010e19f4360838d027604942d789b52056179c427839b016e402c12585ec8737089c6b0850513f1089e2bc82268527001c1cd829300a917de2128dde89bf1c6419e820509be29bc77585fe8497179c0a0824b084235722f6c14105260b5c3b0842d084234fc6b4848f0fa1179e2f3842d0842355a2f3ce531ab10a9e1538cb48bcb0ee43ee84170da642522e0c36b00de45422cfc20b247915ee423812f885604ba2bcc4211aa2355c13b8d368aeb268c4ce8621134114b639885e9099514ae10d85e10995149633e86dc8997345c265802889c331c47618c50895b06f4810446588ca12b425989b088cb277c25789ac83cb113c4d1400d83ca0d3c296834f03ca0034232855b0fd511960068c9b01fe0d3c0f2800d233a0c142ad82f903d20e9c93e814e83cb0034232874703c91196232800d19361d340f24465801a11061a781e90d4d04be211812e881f2d8459384b1168d07960f480ff03c9003610a800c878f1aa4429890d1a490dde83a806d1ee23c7c818435180ba167a197d067205d0c5618689b484ff353c2128e30828310b42108d4a801b05041978141001a09fc1a7803d01c2216410d82e7877246a20a0c14105ce03cc081800d0cfa0d440f981e1063e0c7418a435182820b9c0798103069e003433e8f07062a1aac354841a862b0d447cf837706be451a0a0c34f028107be064915a82830c540a09205001a0784270804701e607bc10f821b10b215d44338c5106630ac413441ef862a03820a0c34f02820c54006873102aa07bc0a9830106620ebc22083a70e760ccc070821f06be0ef426e4331828207bc18a800d199603842f1867f06be0cc20a0c315001a156417888f1199605042f1867f066331944334141862a15643a681e501e6011c4788ccb001a0cc40a08683199a0d461bb864e86631d340f2804711e2332c2f483310396089401384650e2e41fa198c3010e6247cc1988a70862b00341a88ebb1b9a38441a586ed0dd20c1409d874706a219541e3846509d2332c3418314878f0d443a383ae866317a434187c9078e192a097c42f1acd0036097800d065f0d3c3a5852a801b04bc00682e7869e1d2c18286ed1f1207940f081f70ab213820f2c34f0a4a0eaa006c34f025e1d2c02380f305ce07840f981f7027604945488b2b001a0c7c0f283a905ba33e4646832f062e34ac1af8590865f1d2c1a783a91dde0e3430186af081e1b4c8d48e990b821a1c5b38ccf13690796097834f05ce07cc09d81e11522011c3a5839f03ca100418b41e5863e0e7c3a58401039644840f289fe85cf0c040798047069e04bc3a58f0723aa0eac19887d502a615e4173832f165615ec6f884a30ba115ee3ea8b2b0e96481c68a432f86661f54006831704363252173c333065e0b74172857b0c2e1bbc173457b8d5e2462173c2e70af50cc61988ccd025e1d2c2f28331047632442ea4331825e03cc1a78f070e9647541d585e506620c0402385e70aba41f43078f2914dd179e11d86d30baa1a1424f8225004e1052198c2e50602011c7d28cf703960cc41bf868520ba15d43468a092112405a2f2c12f069e3c1c02385591c22333481b814087cb0f946a644e19e1617da26ec04704121bec40685e504490f962128e2e82d702b43fb4055816a092c16b910d00a905061128027083104be097834f0282156c4784141825e09fc0a084dd0ab209fc2ad81d700ba027404f8c330d7605aa13fc34f0a5904be2f385ed025e0d3c478883909c20aa41bf82eb013e16cc7dc412f87ca17b41a785e7028209fc2bc81e10bee011c079812f043618343038431222217e2306cb5b133e18ec5ae46078bc217e41dc80288bf3484402e8b97095a303a097c3e5028204ba13fc14107ca17e402e8c3304fe2d722fcd19d01e605041f282f5236e179c26e800d0e2e04bc10d857a8bef45cc0a845ed8bce0d540a0821f025d179e2f3834f0bda0f942ac88f110720aa4175809f16090ff687183fc8bdb050410f812f07cb05041f245e782822d7c2efc34f061917661a7919d05ea46e4095833c8b83354c6a68d4111223592220c34f11e231cc2ac8440828301740a04579888215e41d3459f9f622d822cdc28116d5166604e809b018e0e2c639457b94de00a22bcc15312820b522bad0810776086c1fe452d8e8e14ae5288d0e82bf1c040af452796862e645a44525860a148e165814a8a3b10946cd4007805e00b400345059aa635bc3288d6a89ff02cc0ec44cd888e0ea21acc69120ca1202186c42f0846357213fc63d0c4627ca0a0c14109fe0d645b284ff04fe))) (q (ReplayFast.packedGroup 6 0x1d0c1038ecb04d2151e21f86ad111114f604e8cc88a5b0f9c03b447f8aba444423f452b8e221c92269c46f09a60f5a28fc48d08c6080a28ec0a101360bba144c28905d1144e05287e88a0f032417741038b0e040a208c26d047a10441b2428d988e42341464505964e088647c8a2705822ad210cc219044200a227dcf5b0d7216ca0f7ce910cae07bc867443188624444300431d8cfa0c7436944f18aae001a276c2f511d9114e340809f08a6295a24bc5dd092d13ae42b83fb09d9137e5ce83cf179905ee0bd8c1309e22d821ecc55d10a50e7635a8ca6807b0f6401e845507391176398845d10a50fa603e83e91201137618b83c78bd20f1a03dc58f00f6400a26dc1c30b650be607f834f03d20be453d873d0ad5135e07f834f03d23de46448a7a899b1a1c3a58eec899717d4509805d0c361aa46928ccb0dad12a63548f96870b151c1c24497879e136a090c21f024100f62f7803c874b1d341d241338b1204ca24ad035239911ae151849688cb02ec3ae424587660912223c34f11e1110614b9116881f017c62141978162065a206c4c50a7632ca1fec5e30cfe192c660918e876320941d843e5814a3c4a175ca6d05d50efe0fb85d68763135c34e43af96de01bc52043a98cfa1aa44224363a31e314413480a51d5505ce1b1912b008605ca0b0c16112ad0e6e19e812b1cc50dd63428fdc863314ec62d416182c22c640b0831886cb03cc1f643638a262e021acc9c3177e18c45e542f9a18a03fc0f4834f05f20ebc1d58b15050f010c143435186c22a6a18cc2c514310c561608c0486232f7c5df42f784360842172c3bf13c2273c28d89c2842312a410842e187d6469216ec933123a146c49042d982b60c6216ac85900b90abe57d836912390986895826119310a4e14988eb06ca2afa153cfed0cd63fe20c2c57703090a6637f87fe85270da41b088dc84ff193c30485ef08ad079651b81e484df15a483984c117410986022817283cb2e3c33d8a588283050450c814103c9092663887dd0b5908961248224849f3334369424ba27a0b520b9d12b010a026c0b9424986c60d9c55f4227814a4092112ca0f06c228620f0cbc90a3e2b2a084c10903c2309210ec5ef076200f20ffcadd16160dbc55141ef8cb209ba0f2c369119107863388677173505ee5c2840e82bb153c275873d0e4505563408eb282830dac1b388ea821319cc3388b8c82071cc4401408fa1222fd201ec45511b100363978ae0800f001c006803d010f004c136403d800e00f40308a510b31001e003834f001a07a407f84410a12052a00cc217043a0422003c34f001a001c29e808f00320d3c04386f3060a1ce439880070e9a0cbc2668edd00da457c1bf837d0622175200cc34f001a001c29e8019011f087c18f80e080330d3c04386f3060a1cc4003874d065e3b7400c4087800e07dc0438007069e003429f91b0810f001c1a788f1000e07dc04382e505ba001c3a6834f001a0eac29f8153092a2462043c007069e23c41a7800d000e14f4043821f0e9a3a341448c3b0281021e003834f11e21afc41c8007869e09d4003401980da13ec2238fa50031001e0068ef7000e021c10b800d236e11ac17a90d10531021e006800708d6001c00691b7049e072c1364007800e021c3a58fc5000e0d3c0478c7102aa0c14833810282ab023c04382e1000e1a1c3a5906918e21794240410380aa1202047c08705c20d3c00684131dde25040ae8087069e0b8400684131dde250438a80470602040c11281e10b3e054a043c215000e0d3c0478155010e0c1437b805524220382043c34f1f8644840238c71010e0ee43ed87f2810f011c1a78481010e087c0bd832e810f0794097808702761ff20aac007069e00342088155060a1bdc17c82f700aa346474c821d008626d42088413090204bc284814b03c207cc22f86b504c232f20aac00d011e08541a78047060214ac3f98301008e10443e481cb044a448410581e5247a04ba047c007069e003404783051f4a419c37b82f900aa12041e08c711d3226d488f8227025d023e0038215011e31c4833804709020ee43f98417043e4252047c215000e0d3c006871520ce011c1808155042e087c2968877011d0556180804720ce1c54081837507fa3e6487b8481247a143476e81530d0207ba081c3011d3a03cc26e408788fe120439d868f0d020d648174007800e0034235800d000e0bd48db919d21a209b407982050051001e0068ef7000e0d3c0aa8087060a01541869122810f040c0aa8007042a0034023830118e203cc0ff9095010e12a491e8ea30af631441a841ff869e003410b802914de103416c85070a2a23da0aac103069e003438a81ff060a3e9437b861705561284113815124f20552113c4a105560d3c0068509029603240f080a683ff00340ff85e1008e0c0410d84ca83ff08544da83f70bbd021e84a80868207001c1a781031f8644842328574820700341a78103060a08540a0822312a905061fb83148207001c10a8141069e040c7e1912103fe0c04079800d0952269491e857a83ff11940f24141842a0d3c00680f302060c047cc90f709963a74102912103ca14042bd4007801a3bdc3a5834f001a001c17081410e3209241cf8719236211ac12785d882831d2c1a7800d042a05040ff83ab081a089c18282f900aa3a6418a42278276) (q (ReplayFast.packedGroup 6 0x16fc0078a8d0ed21dbc7c9879b0de20dcc4048fdf022a37b40ba807195763722001c423015202fc06180c11a9238846fe8393034e140c7148391001e000c05a400f8b7e3d5c54640018002032c6cc800f1c4a09440388ce1092212347168e270a16143c23a8e7c80e3032c6cc80711c52174c6a480c11bfa16fc0618e2109f21b3491544f9800a094427980cb1b3203046fe80c30ba635240008423015214446e49121034a303211cc5111b9102d602681a7047202d2128d0870001003e0388e290ba635240658d99018237f42df80c31c4200041e591f90ede1dcc37887570a3e389c007809509fe0e341c98e23222a3ebc21d855c819713e404f8001013a032c6fe8cd31c42174c6a480711c52108c4408d0d0ee609cc13b87571c3a1f2c61f8e2d0cb20944280c48d1c4d13e623085910001032e2e98d49005a00042118a8d0ed63f942808e2509f2032a280c5d31a9200b42118a8d0ed63f9404d847110b63d6428045d3813602fc0628d991bfa177c0ba818102f2174c6db45df817e36642ef8e2508e201c471480c51bfa16fc21180a910b61dec3bf86f10eae12d404a88508bbf031c71080010846027c67083b9086a249420a850b14e21b3436b8b628b23119c71384712392389227cc46108ce083e8e48e26819702a404d8f590a0201ca038c00108463f342818e2500e2366405f80c31a9244847108ad90d9a1dc410787511c4e46ec30186410996190a038c09f00023f347128503084602a423880cb1c42031c6a484f9057638b403891bb1c4e4a0c89742bb89221642038ce2508e201ac00084230152338453880711c4e123425a85b517d501c603891eb02aa2faa065c00100d6338404f850308460aec36685df086e33c406545df991e18645b1860f0dad000604f809b013a38ac24780010b7637f40628bef019235246cc8e210bbe094621180a904a21b3465845df8002026c04e809f1c5616ec6fe8bef1b3216dc7148ce108c2119c2388e271c4a40ac5828b291831167e0928dc889f301e440d419788c23aaa03cc4230b3d017e3b48880800338ac000805f1c4e0f040cb8d990186388414b82911c5a387460880790fdd065e715800100be389c0cb8d49018e388414b82911c5a097c70e419780be389c24784230152065c1fbd2690ee5065e211888080bf123c211805f103620647df838f1fca065c71080c3018e13e46cc41978846338414a82970522388c7168e1d032e366423382070bce389402582511a9203142ef83f71bf9179e224885b0aca05d48e58dec8bbf027c1dc84350052105c769860b1d290946128887e832f108c05f82b91a91017e21180a9096a119c6cc80c324be3882000ce2b091e00046cc80bf01860304710800f1a9237f421180a900b3013440d88171f7e024c0018056801f108c92f40019c56123c21180a900c600046e4804f0366179a000ce2b091e108c054809f013a00046fe80c524f23524710802d001e48bc02c400f9a920944710400180c638ac2478423013a177c27985ed0f2e024c0268001001e35240638e2100be389c2338197089609cc13b8645187e387202fc04d1a92017c2ae45ed884602a43b48817096a11c42338e251c4e157421a91c51a91177e71581a900c6123c21180a90bbe179e3cd88170bca12d22efc1cd084601346a4805f1136227428485d08847108c2158e288a0317546db4423883e027c670842f0846352471280c7017e031401f83b9160a3f347108d991bfa105c28485011c561b342dd81a91b92013c2f382971c5a182c8aa85de8bcf123c03180a90ec6179623084671d42389a2efc2951e3e388a2eec18111aa45fa1c5c09b013a0bec1c545d9826a37222eac17502f2174e63c8dec8af7343413982770fde387227cc8811a910fde7ac8db6816b205c3d880b50b7e07641668fa2877f01b44348f8d04e90b663c283fd10b1050e68191ee825f1d242e7812f077e050c2ce8f09000e2bbc2c488fb134a2a245a18b5905b22b0a0a1c3bf025e050c5b243bf8e92173c39f86dd07ee1d2430887cf1f720efc21d88cb0772012c10f83fe87ef1d242e7873f0ba20314566903f09f104be3a486110f9e174420f83f714a204ba1fbc41f0e9218443e785d114a20fda0a1c7490c221f3c2e88143083e294409783f7844615ea097c41f07ee04ba227c3bf000d050e3a485cf24463ee40a180071196087c22741439f7217443e787490c220efc465821f02860ee4916414388763a840a181390fa601722cfcfbf110103a637a86f701d1166603388988b231b1425b45798f6a3e3c2bac79f09e616a22b5d0ef00da14ae003838289931514295415d820e13240ae45698e8a3a1a29ec12b1ac114962f0870f20fe193478e44c98df23c0216ec0cf1ebd067e0cf82dc87931a143a486d3093a0f247558f1088df02cc02d42e3818240c216fc0bb03aa12ec25a81d906d219cc23782bf1d350ab639d82de854b149489c4261886a387a0f7c36720a1079e2c690ff055a1324130417385c63ff203dc20703ce05cc343807b1f3e1b6c2f18cd082e710fc33e81ef1f3e011c00e820704d2332c0b982b10d8d023e0478be083df081c66581ef0dad079e1038cd103ce1ab415286d683cf081c66885470e7a14f403b8f9f0ad61d2c77886d70d56079a2a7cec30da5151e10382691996151a29ec53d000e) (ReplayFast.packedGroup 6 0x419c6cc4149834a006c714817510a21ecc7f2885b1b32063c2bc8dec8277043400d81cd0137014c0a9401b81aa107c00085190a8604ec09f812b1bfa35246e4804d086638948fc87711f7e1d840ca8e2b01a637b4032801b1c424484366809b0f76366471180410292221c7164195a3f21dcc3ab876f0de202ec2dd848f0cc2080c0b5c17502e1034e24f81c30b55006e8fc876b0ed23e4c01881a5009a02ec0008cdd19be338403280d30f3e197c386816b01261e6c7158491091a38b4713888714ea0f04711830b032a006c0fe83ec832b0ed41db878082d747e43b48f930cbe1dcc3ab876f0de200c40d2800119ba337c147809702d6388c16f85bb1c56127c563416b80020dcc14d91c702ea05e46cc82831e4902663f6809881ab06b414a816b032a07ec06a419584f238940b8c00108c210a42388d9881ab06b40958dc901aa151459e82791c4a13cc0d88107035a13cc09f8d4904f2389401880b300ae1dac372876902d6146482480eb07a212fc26c8823105a157471381951bda05c429384f30a323384715918719222f5c3818a710bd506563cb8f930cbe152c386918682d706b409f8d4901aa09e4712817502d6241c6cc416b82d605d40e6800119c2063c0ca8ded04a201940d18b63027e02ec0008d49009a00c48fc91850ed21dbc1c686f103aa12ac3cd8269851e0afc1778e2084a30dec63740d5835a09e471281070ab204ec09f8dfd1a92035436081fb006202cc02b87730eae140c3df8e2a81ab09e471281ad020e04fc6a48031027637f4059812b1b9215642798519209203ac0fd80570ed21dac7c986e511421eb400b80d501c217d41e983d508c213643bb88711d0a05ea0fdc1ad04f205ac71241ad820e06b45978e28835b06b42d481ad0e3638a413c8e25000213cc6858747084209a46a491f90ed21dbc7c987290a6616fc2888dfd1b9206f43cf81fb031637b20d6c71b000238ac1958251035a3522128ce2b1c5216dc7148e2b09e609e47128031084e0cdc6fe8533024a20cc6e48f9304a10cde2dc8cbb15190cae71482791c4a0cac6a484270a4d0cae13c8e25024e372427b842116790ac634290370e3e1d0c2518dab20790a5609d8dfc84f301240838ce10fe60ee41fc846104f237b4148802301b6035c6e482950bc2345c74a870f16560fc214ac3b918e2106420b89250fba138471384f3014a122c715879f0aca1e641c7844d04e2384a148c04922c61fca13cc10700921fcc06c916284ef48a40a9426b89e613dc20a849f1c55065e8fc87730eae1dbc394852f0a3e13cc0cb4269800206b212cc1271a9109463cf8239951637b2109c1251bf907ce2df85b71bfa38ac0f6c49f1d79073e2408259203506c61d981978aba389a0b5c425022b04fc6a44113a3f2118c1d98ecd0ed503966768dc8819704e46fe40c785364a1a062c2ab093a121a05fc0b115a601ca04dc4710ef2203c40d827906ae09cc13b8e2d1c3a081c3f782b104d6389c322927480f304c46e440758922123c716916f1c55000e23886a48003026c6cc80bf1a92030c71080031c5601d46fe84230152019c70e82850001019e02681a90b76123c0338291113e25c423286f11f7e0764166846e8003000404e80788137000c71580751bfa06a42dd848f084602a406284b5103a1bc40ea80c71b6e01d46fe809b0ba9031623880c51c49031e0018e2b00ea37f42dd848f084602a40198181018e38940628cc300e5031604f846108ce3aac71340758002027c04d809d17de03246cc8e2100ea09cc13b8e1d00f3084c134407580f21de404d809d013e2fbc6cc80c51a9200b40548a79039e01d471281971c4d01e604d809d013e2fbc6cc80c500f23522063c4711986216a001c003210d03064538dec8007000427980031c4a031c6a491f90ed21dbc7c986f10a0614447148dc901821e7c7118ded23f606c40728db701962a2c6fe40cb8b7e325c7ef40c78006389427980010152026c05f80c51b3237f428185111c5237242df81a50bba36dc06387790ef63e3c378879f0cc237b40ba8ab6818f216c0ba817900bf3e746f6400389e6000c04b80951f9a14447148dc900be0cdc0658e230846031c0628435074e16f2065c0010dda1be421180a9013e026c04e8d49019637f45f78cd31b323884890802d0d9a30348d780d304e609dc6f684951c39032e6a485bf01961da43b78f930de21eb43cf8fdf019a325c6f640cb9a92108c440846f1b32030c890405f800614446e48fcd1c52124471684f3084602a40b58d4900be03046fe87a11f1e16fc3ac87b50a663cbc04881128007045400180cb02d7000401f83b90715032e0018d490472017c6fe85bf06da13cc21180a919ba337c0d280c10f423e3c76887570eb21ed43b78fa3096a14bc0ec885108de19cc2bf87a88183017c6fe81a509e6108c05488a10f5a0c1c0028383071a003a02fc4f30002108c04f809b013a2fbc6cc88810ed23e4c02f8dc90f3e37b45d681ed203d017e000832b03e64452001c09f013a388c0018d99018237f40628cd31c420a5402f81b10471017e6a4804d00c6108c054879b00bd030671181cd0182352406383a7019604562818e28819703046a480c71c420e4c14a81a70006366421185bf00c605ac44a840f112503060d380031b32018c27984230152013401685031c52))))) (q (q (q (ReplayFast.packedGroup 6 0x123c029405b8092017c2e88004809301047ce403180622a32016c02d00923522016c05b1b3200b42f2806580be38a421688810ee61d5c3b786f10156010400285b5096a123c248848d1c5638b4713816d0af637b4710880900ea37f202dc05f1c5201040248d49016e10b404c881b1f7e016c8339120809301240008a02805b0ee402f8e29008200142da8001019a035c06c8dc91bda013c03281ab005a3664214806704d604443d08757013202d69148d4881330104000842900be38a400285b5016e10b4046406788ea389c246800119c2107c21a8d49016e023440d88171f7e1e6c02d828f01324482016c0d71b9203646f681ab00ca013c1dc805f1c5200142da800119c2019c20f84351a9202ac440802d0ed205e47c98dfd179e1e7c71584f3037a127c53a80a71c5a0a3c44b406781ae372406c8ded0356033402f8e29000a16d413581111f1e3b443da876f101237f409c8d49085a220202fc00519c2019c02f80b51c4a012427283b905221fcc8ba80db0b0e1a2c41b92130bc2345a05ac05f027e3524029848f091a38ac8f68e2680cf001400080410852161c792813f1a9233848338285016a0a2c7108e1d1c56173405e8dfd085e019a05ac5c30b8a0a2a02fc5530009014e02080050b6a05c48fc84a70405010600285b502ea017c6cc8191031e37f46f681a300a6389405d81d50f6a3efc8fc8d49008204fc714404199c2001402f8d990002010405a80851e72014c71281911bfa063c6f681a30b6a05d405d81d50f6a3efc8fc8d490f721d5c3d88519084217440658ea1096a118c71340cb892212347168e2710de21d48158e231c3a191444740b580a6389402f8d99032237f40c78ded034600142da8175017607543da8fbf23f235243dc87570f623384230832d016a38a42e88167084212d42488e2d10de21d47118e1d111e191476e40b580a6389402f8d99032237f40c78ded034600142da8175017607543da8fbf23f20452029c00100a602569298d4880a7017c6cc81911bfa063c6f681a3000a16d40ba80bb03aa1ee43ab87b51f7e014c217846f02d6023623084750a0212d2007c0ab1102003c3b78e2b0de218aa02fc08d00be38940ba80950009025e6a4842d0a1238a204acd490b6a00b601680ab085e006c440846108ce1dcc71387571d562ba42458e2d0d8a12ea046c0cb000a017c7128001027e07342e8843510ba09da02fc05f015602b40658d4880bf017c714813f02ea241c6a4405f80be372404682591bda00142da842711021dbc3788809042502360c58dfd00be372406b803502ea00142da8ce1011a1184039877b0de207540d481a71c56388c288849f248a0b2c19980fd219629bc7c58444811b062c6fe803502ea00142da800108e201cc3ba877b0f2e1bc40ea80950352069c7158e23093e3a843fa88871c4e384c939405f80be13cc27b8e2b093e001401a81750b6a11c4039877b0de219841008dfc80bf05d402f877b10b5017e0ba80050b6a3b44378879f0cc237b40c58dfc8037220405588e680130a3c0534005803638a400485bf1bfa04946e480d500be3894004801b1c5216fc6fe808d000a38ac24f80b509e63af2046c41f012e0234248848d094a12ac03a8e2d1c4e388421a91211a920ae43b887610af60b4c12d8d9880130014715805f1c4a006c06a8001001204946e4811d092212347168e27086a08dc03a8e2122421b344ef87d50d5a01744f0411d800a38ac004811d09e607b208ec009016b001471581bd00be389406a8001086a127c6a480b7014e0a3c67682388013017c71280d5086a37f40028e2b00be389400d8e2901aa107c6a480ff001236640078153038e1752004c0bb00023c94214846108ea389c034848d096a206c40c8fbf071e2a3402d80090896419c1428e131c42221c05a8e22801f02ec01688810ed63f940398cb908c2083a002c01b1c52035420f85b7091e003c0ba80051b92049c6a480b7023a37f40d4919710be1ed43dc8fbf0eae220425a8d9908c205ae1439120823b167c002c00f02ea006c71480d5083e06cc27b81ad1a9204747c9816b022237f400285a0835b017c712843501a9003e00d8e2901aa003c6fe81251b9205ac09d811d89ee107c08e416b9f262f3c11c411d816e123c2db8769102e20cc02d84bb0c7614ca007c01b00be389406a800f039a10d40a9400f835202ec247801b1c5216dc02f8e2501aa107c00081271a92013402c87bf096a1b042308fb51b32018c0168881001e1da41c68269012501660d480bb1036207402c8fbf0de2220402d84ff1b320af40ca405f803638a406a841f00be38ac2db848f035a37f408e8dc9024e35248fc85a30ee605d43ab81710405047624785b709ee047405d87330eb620743dc84b502d619820d6c23900be38ac00d8e29024a37245e78ed10ede47e409dc1391a91017e02f8dfd027204ea0a4cae70f3d04ee02f8dfd024a37246a491f90ed23e4c54585751bd9017e02f8ed51b91017e0a4805f029205c406a801b1c5216fc05d841f020e04ec279879f0f421d5c3ac840b097a14cc36089da8277052409d801b1c5216fc4048d9901763cbc24f8a771c460e4c0cad0671c4104ee0a4817101aa04ec6a4801b1c5216fc05d841f0f661ee47f28757096a12f4248848d0d8238b471386cd1c420b0c52e827314f2) (ReplayFast.packedGroup 6 0x36640ba80bd0329006e6a480b70035018e322828f007245a4014827304c607f460a8e1d04ba1f1c04d4003800a36dc00180971bf9000e21e806300e638ac6a48e29000a01ac6f6800302ea46540a8406b815600146db817f0ac6035405a8e2480c70254712849900d638a40028db7000611c40bf8ded036e04b46e480631c563a8476e81550b5d018e058848f09ee018a05fc0051b6e025e0c0800280e73524055801a8067127c1e0845f0c8a3a8423080051b6e157420f85b3006a070c0de81c90f621ee46f68dfd1c461d5c0bb888f1c3a097c25a84911c59006e7148e27000a36dc6a4802f085a16dc24783f700ad005e24c8e26801f3524714842d000a36dc01780570ed23e4c8cd8dc9001e1dcc3ab85b7091e017a007c0051b6e06e40df80c11bf9000e00280730006012c05f8d49001e3884890842f0d9a32bc45d89a104e629ec1ee8b68801f02fc0028db7002e033c6e4800300e603b4139800f083e025c1dc90950829003e05f80ed04e63524001804b000a36dc00b80cf1b92002c0668073016200cc000801b110211842338fbf1c4e0eec88e91a3040e38ac70e848f001e37f406282d11c5a388c0da859881db35240028db7002e033c6e480d11bda01ac3d7842d1c5204c458b8aba802f000c0028db70066005c05a80bf1a9242a444040bf812a000a01fc12d1bf9005e00b8003000a36dc0198e291c4e119c01f8d49012b0004929403f885a006a00bc0b1000a36dc01980171a9200fc7138f37197100fe05c8002802f000c0a28dfd026a37240d280051b6e3f3401f8e2b01ae16ec71384671ea5000e0028db700663894483885b1a921de43c880030842005a001ce2510b61de43c889071a9200146db80330006005e71480ed000a36dc06785d88007216c3bc8791016213544158017000501ce05880051b6e00cc0398e29012a389421084d510b6000c3bc8017041902560398e290d8200146db8033012a389c233848d085602fa04ac0b50002025406ac0051b6e00cc92b801a80e70354078803f816200146db8033086e140c2848e2b1b92032c06787991fca3d1442d807301de389423084d1007e211a078c0d50d8202c40028db7006610dc2ae8e2708ce1234039877f0eae12e42da85a91c5616ec06dc1451bf903560028db7006635244838e2501aa006c2338e27017302e406bc4330ab903562178d48819700146db84f30a12480c6e44019800211d47da83bb00323f4205cc433077613cc0028db7016a47b42848e2b1b9206cc42487991da23f943b788811a9200fc0a28dfd0a763d847ac400f800a36dc0c085bb001d02d620f8001019602e405a40cb883e000471580d52452032a06acea1083e157427984990002118423a8d990162123c0318dc92452025a031c063000a36dc00080cf0366327c424828f0f323ff47f28f591bf9032e6a4841f0aba13cc0028db7005e37b4750846108ea025c6cc80b11b9205fc0a480728173107c8f6842d1c51026e15582b71c42388c04cc0b90ac1014e2ad8400805b00040169253005a0ee42da80051b6e352401780b700a61054051848b085e438402f406588c2119c1fc80451b31014e6a480b7000a36dc01785b50002107c21980571db61da43b787731f261bc43ab805300be122c2488815014e38b435a86b100ba0aac71091210d9a27ea02fc0010976497c3628e2102c638b2029ce290b6a00146db80351c5617448cd81b91b9100d60028db7038e06f40e18dc91bfa37b40bb8660805b16d40028db71c4a00b401a81a100a635248fc80b70ede1bc402f848f1c56171c0e18dfd1bda05dc0ea405f9a9247e43b987570b6a01049408e2680a7068471285b5000a36dc21b855d1c4e01a42468463028a37f409a80bb1ea637246cc804f027a05d433088310f661ee41c787570f8212e432286990d8245b47164035805a38942da80530b8e38ac247803500b705146a44035800210948fc80b700821dcc71387572376080c25d8461006a40aa029c02d1c4a16d46fe805b00a6352202dc4370aba17647128e2708c6123403480bb0b6a00146db8001009e06947a98d99027a05d433088310f661ee4147838f0eae029c3e084b909421a6471640538082389c2a9855c808347e4253851e805b00146db8e251c5200b46e480cf008237f42e881a5093e159c0bb84db1bd901060f180051b6e00b46e480cf1c4a38a402080499a9247e43b58f4501e101060fb81eb039a00b46e48e251c5210840028db709aa00dc2da8cdd19be3b6c020805d0a6a2e9c4e18afb055e20d427b86e51c56127c2e4804906b22f2c2fa86cb1db2134c4054049923a263416d8ac5075e3662020c00110b201043a4831c808300041ac8443185a00d636286b51c5900b6016812d1c4a38a421080051b6e13542da8d490876065a016c5d1093e071c2d940058002010402f802d1c4a00146e480d702e2049c6a4806500a63664247848d1e4a38ac71381250a220f044f5824a800b03cc08680491bda06ac02d80991a9237f40168e25008200142da800102e202ec04d8d99006a05e443c409b9e4a10a42c381cf07821f2204cc05f0135016e0168e25008200140008ce1013238ac2e4817102723524032805b1b3102660248ded00be38a45e78ed10ede04ec01691f91c49016e7928e8d085101260168e25009238ac02d81391a92)) (q (ReplayFast.packedGroup 6 0x466c0ec84f3060e38a41c68373160a089c7114019800a36dc00a8e25001600242dd80bb0006389c24981a900d2110471686cd0972206c7c78017a2fe13cc5a64015801602fc6cc80090b76000c713804107c1002e00485bb0176000c7138493000a36dc20f800b1c4a00dc1d98463008212d46a4881b086e20148c88e288017107c05f8d99001216ec0d480031c4e01a40028db7000210d46a4804d0016019c86f400b805e2a347f48fde8013000c713848d001238ac0e6802d002a38b400b8e23034e00247148e2b0006389c03480051b6e00040058d49005e02cc54680310ede0a6c3788fd30b7e00d2005c0151c5a005c71180091c56073400280010176002c019829b00723f4a005c0091c5238ac0e680031c4e00146db804f0016372400c8e2509aa00fa01cc1c7029d00ce71580151c5a128c00b8e23034e002471480031c4e01a40028db700021e6c3d8803302ee37b40e180a7055638841c9855e8067069c0018e2700d21e6c3d88850806301340184015801238ac0e6802d002e388c15181a70006389c03480051b6e00546a4804d005e02cc018cf2b1519005600a8e25001238ac0e68005003310d400c4015802e388c15181a7001238a40018e2700d200146db84d50062352400a804f0016372401c8d99006600fe23180031c4e0ecc0028db7006e0f44403877d01de05d40bb8abb1bd900e62348864802b000c7138069001238a400b8e23034e0a8c0188d49000a36dc00a80331b3202b423491ff215900ce20f82c8802b002471480171c4602ec0018e2700d2069c15180311a920ecc0028db709aa00dc7e490ad17e21e444028fdb0f620f4423084691b3200e4562916902ea09cc04c882b1c42005466d88611c3900c6026842701663cac0184017801238a471580031c4e00146db8001017e02ec2df8d99110e38b400b8d49005e01042168a8d245638943b986c90eae38840468286802f02fc6cc80091c5216fc05d8e2b039a00b400088871c5a07240018e27093e005c0538cab051e0aa470e8e2105fe1b2440f82450ea6389435083b9086a21ea016ce29000a107c2108e25003321740a74009801238aa00bc003000221bc0e48cab1c25004600086cd0d8a38847628e2c801307340018e2700d200146db8fcd0a06389401b83b3017612342318009083e10dc6a4804123f20f4c2da87690ee605643cb87570896034c8978bd10c8a37b43188e210b3603440d18439049a08fc12b8e1c801300142818fcd093e10541e1800923fa00b2004c503093e105401080050002018434f814a800700146db80171bfa000c04b8d988007005c6fe80331c5606a475080171bfa00cc71585bb091e002405d847908ee11840018ce1003205d40ec838d007e004440b84b90d8214fc2a28370807f3a8400b8dfd006638ac2dd848f0176118400183130aba12d421b80591a9100ce00b8dfd0176000c28191010065006600b8dfd017638ac00485bb03a900260048e2500061ed43d88fbf002247e46a484370ab9005e0048e25000200646a4804d016e47e43b484990782005c05382371ffa06ec7158ded1c46123c3f082a305363e5471640178006005c00c8499237615740988dc90c0600247128d4923f21dc43a887611f7e109405b804d0a32337c147854d0aa6412401f8e2122421b3416b88df0c8619041b380910bf6133a01fc0a1000201d4154897d1c4649ec70e401b800a36dc06780788033051400140178012389400180110ed247e402d401180063e4c28180cb1c550026001801901723662001c0031b32002471284751d41002600b8175003600246f680111c5606bc0028db701a238a4415878d1f26466c6e48567007d005e0018d99003600e40088e2b001237b471480051b6e0004041847523b6389421085b709aa005c297853509e613dc38d802d1b92067c09681771bf9005e0028db701a220d44198f451f2620ac8cd8177002d006e0088e2b087a006a00bc03f1b91004600880031b32005c03f80051b6e11dc24d80091bda3384833828b009205dc6fe81bd1ea9012671080031b320044366801700fe00146db8e2908ea389426a91db0002018c48d8dfd15ae0c7c4708236802f00146db8e290006366400884751c4a135401b842108c200246f680d10002005c040817510561e543aa83d70bea29ea00bc0051b6e38a401c80488023126c0018d9900020044042802108ad00460018d9900860044712849b000a36dc0048ded01a2000c6cc8e290002020c0ba882b0f1a018c6fe8193002e116a031c0051b6e38a40048ded01a2068c2b340178d0619140ba849b1bda00140008199046e098c70e888f1c46221c13f4011800600646cc4009800a002471581c3002205d459d40119c52000c6cc80091c56126c7568e25000a36dc26a8037205a372427a818d1bfa16fc18d400980063664714843d000a36dc2db801b00d601c40c68dfd03520f0405d81d50f6a3e3c8cd8dc9037e037c0048e2508ea126400080a700c61162004c0bb0b6e06a40ea87b50f221ec421e80051b6e0004415800b0022005c004809280e301ac0018d99087a006c71485b70b2600146db8ac508ea11dc71291db09aa244c2e787450f9e247448d863b116501ae0018d99087a006c71485b7091e00146db8175158a118423a8e25084201ac25a881b1f1e466c038406b8006) (q (ReplayFast.packedGroup 6 0x6647c5910880b326945b182c5218d015e27791e8809f056c1a84009a0ba10cc004404d8b0e114a024c573226100ae359802a808b1c041d840419faa0e5a01fc57302bd00e611182f6806f0d4c19f403589ba0382004c685006a417429283e3001100d6167852480670f7470f403180f60b6200acfc3002900be3a384f10e4d00b61a9815c8047178c8c1401986620d8a008c0110a9200bc2aa80190a7e00cc34280230dd21804016805d16f605a45fd83cb0a3201dc10f814114c600c2016c033000d008e0118f490022152401780330d0a00b43008ee500462d9c632806d0645008e342802d005e00442a4803318ca0ef429f8035004600dc03686fb0602052c01786850c023b943a4821f05ea1b744a08122806f1a140168601005e00442a4803322820fe463283bd0a7e155401a8023043e01dc04483bf0df63ad4291402d80661bbc00386850bc200643a4821f0dba1d04771823a80230044016403580661a143a4855b0db900ce00880230bad00c66318bcc8023087c008803109f60dd2018c0310022421c44387490046411a008c02f0d0a1d2400c90c30022169481e40118e2a41742f085a7005e1a143a48ec70dba030c008840b0682347c8b3824280631d2434286d2805f008c3d3802f0aa20d4c158402f875a008c3d380190d0a1d2422890670db9008e3428749005e172c81f802300661d0489380308067008c3a48685005e1b742e585c7073e0e94018c3c900d9008e3a48685005e1b4c81f86dd0b96171c10f8ef103e20e94833802321a900be34287490da200b63428749025e1b4a011cf6700da12746f340198e92040c00c401b934622345938a2711f22bb403782c118ee088200cc5e30d0a087c636884515d23c4200bcb1d182e07444a24015845e0002008d05d077e10d4029400f8e262f62005cfc3000100261a48e1e800b100c74c4003869e009401191a88003000c0008e2a8007006471280031c4e00442338d99008a11840048dfd102237b400a8d49016e005c2b2800e800300246fe801108c20064712800b0006389c2338d99102633841dc8045002a352420f80051b6e00bc05b80570ed63d140ba88111bda034407784d107fe08cc3b98757091a005c7148001037a127c2e480a700be3b54147851b01c9004600a8d490016107c0028db7005e02dc02b87730eae000c713848d002e38a40048dfd096a12dc2db8e2b037a004200cc0171c52002c20f80051b6e00546a4802f0006389c26a8112802f002c20f80051b6e00546a4802f001237f40018e2700d200042198e25016e47e4020846307660f4c3b487730f2e1d5c3e08449225e2f4415d86450c623884716859b0ca6128408b8e2b1c46165c063400b802a35240058e25084a006471580170016389400a8d490036032c768876f23f1006e0058e250006389c2318017000a002c6db8e251c52135400a8151023648d40018e27003238ac1d98d49005e00246fe83d110021d543cb87730a9622046f68f6d1b31006600b8015000a14442818150802f000c713800b1c4a00546a4842523f201043b485b50f2e16a42248b991c55002e0028db7002a352401780091bfa0ee400b84f3082a41f4052848b093e38b471580191c5210b42db800b24561b0436481e90a0e388200cc3b9002e13cc20a907d222200246fe801b0262127c71580151a9202dc716848b0c0601340018e2700d237240d9802d00323884364829708d61d7c711830709d100b600a8d49016e38b40018e2700d23874709829d0fa21d4c8d94019893e38ac6e481b3002a352405b8e2d0146029402680091bfa000c7138069000a36dc00c87691f7e3e4c7f082dd1c460c1c1cf83808033127c7158dc9036600546a480b70c0600146db802f009a00246fe80031c4e01a400091530032388c151846b0d8212bc84a888b04e60de46cc4019814602941cf89ab1f0a0a0c1464017800a36dc00a8d49005e00246fe80031c4e123405b842f00ae2cf43b98757002e37240dc885d0a12017c71585b71c51005e00a8d49085e00146db802f016e015c3b48f93021a21240d98e2b1f9a054200ac095002a38a40018e27000a36dc71280370766108423184d507a2200440387970e521f04322805d0a6a14c42da84f303e5005600480da801700246fe80031c4e00146db802f016e010402b8e250ee61d5c25a846108ce204c6cc4009801216ec05d80bf1b3200547128001002e11847da8175008a021400581cd0006389c0028db7077201941fd84d10b1a066400c8dc9211600bc1f0401981be086200bc0bf1b32002c00b804d07c1005e00485bb0176000c7138493035201a40028db7002e3f244188f8f02ea05dc6f680151c4a02ec0018e270012124c0d48069000a36dc55d8dc9019e327c8cd84f31c522c14051816e802f02fc6cc80151c4a011400580090b7602ec0018e27092606a4000828f002e372400c8e2d052e0a747108e1d00623dfc3608175097243740ea401987721f74250907d0e2a182c48c850d07e5005e14780090b7602ec0d480010032388401686c1006238b400b8f8f0f6a43940ec4017800a36dc00a8e250016005a018c28f017e366400a8e25008a000467082a3053a388c70e8cdb050611f423d83a105d900b60028db7019e005471280090b7602ec0018e27092606a425c881b103a3e3c378917f021e) (ReplayFast.packedGroup 6 0x1b6c80783e7059e178c12082ad18d500362658b0f0996003431489ec801b132c02e80471272003450985e9060e34943548b21180e008c0e887c317c246fc88f400d899624e407d805d008e003450983071a4a1aa41298281247e2b845888e7b083a1f9c77f8c06801b132c49c8b8f0b0603ec02e80470dfa29640f280570f0e0034361405780de170413e82c704a63494613404789963072021c22f010900de0948310805b01ac01680370e8a0d4c2aa87230e1e2d6201bc00f000e2bbc043802d0e1e3e24021803716a61bfc4d28a8916c60b3433891f1158500de023802d111a002401b821f16c6412459a8a290e02242c65f404796920e34043802d111a23ec0238b530012087c02b8b6314520164040835319f9011e0e880470afa2694016870f111a022c76c879300f1010e021904881173e245b1408780d62d6203bc6ff0cf207ba023c369008d01ae301800f134a2a24117800f012e00b2023c00715dd010e00e802d96ca01744da8b65109a2d8c010c00f078e0082014c72d0aee1a72013c2b50a6d008602e88590bc61a14124401b8d0a459c2a74009805e43343a183090012469c016400980121672009c5e10036426442c843f0c021cec6d5873f0e6e3c44048900f0e2e008411e8409080a40ac3098029004e011c19480131d3100a62028043207200a405780f6808f1cec11a83ab14ba032480b402782c20a247238e331c92393c6ce84690ca22e5a010c5e10036180439b871705fa101474c401b8e2e10d413a83dd07de0bec59b85e108663a640718a2c80273a54182400f804e004c0078fd5068a008417a8007060a03cc04880e1043e0d7c17490390035009e013834505ea0c1407988f50026003c7ea8021134a22340038091062e2bb4599821f06be1c0428240278026003c7ea83450042269444682f5000e1c5c18288f5008e03cc0488f9915da2ccc380802704422c9c1af81cb184209b483f402780423f5404888f911ea2ccc2c0800715da0da41a282f5060a03ac446821f13d62d4c22e8b4116ba130433587a30f7a2c9c4c684111655004e0138013068a0bd41cd4013868a004c13a806b040a0bd4182804701e60d941e1848880d7009c1a28076804f009c1a282f5060a1c5c3898719068a00844d28007027e041c890855900d60ba410f808a80d71c5c38c80070e9200b2013c0210e321c5c3898fd5068a001c00983351e32027405080270ab2448c0088316804f041c468814a80430bd4003802107723edc0358027010e0d14656833d05660d948924087804e008403583b91f6e0bd41a2811904ea3272013c021004e0ee47db82f5000e0d1408f911922220f942b8406b8772021a013c3b9004e0ee47db800707ca32b2013c417082a08f41364021811a0f1401082f5004e0f04035806d0c2a00941e184730836027c0eb8345061901ae04683c507860084012802705ea001c1a2806b0c2a11cc1f2841a811b0d14186808783ae027c043841480bf017c003403f979a305c4a2803f15d502261138a768107439c18c402d8836333412780a5013e413a00ec02d020e31d2001c01d000501160118c01008a0d2c583802318020114389834718f60e340468a4b043e024a022c9d7153a008c600809516860d4c83c8088804702545a180230e0a028c45f402393ae026404d8bff00ba02545a1821f1496020c5f980230bc621645d790490db60f2c1fe852916fa01ec38e867b125621ac1b58044813718ec4eb408393ae020c4eb8011013318d45fa409593ae025431f8c00812b02543878f890136155404c409b812a1c3c04d83530ad1026e04a859d01332ffc2598bf28127024c5fa4095812a026c5fa4095883e02545ff87430d0a0c24218409593ae2fdc2598bf31a3a0262049c0930129028e2058bf68127024c04d8b428127469c049409b8c6e275a04cca9d045e025e1a9800a812b132c600409397fe18c44eb408d960e275c160827305d22ffc0468bf306a633fc67e8081125603fc7ea8af515b62a741b78e44810319d40e8920b010102364eb83531a3a15a454e870f011300545fb4085869e002a041c63b17fd02063fc8f5c80f31bfc7fd407789da04ac78540758d161cc43c28922807b00f44f5407385ea0d0c8dc8f0c80970df451c401f803e085c1ef401f820e14ec62d8071098a007c02583b909d5012e010804b081901c626291a5098a0d3477e888507b601c410a87cd0b0a139c039807900ea01dc2428ece80ef14e403b4079823600a203ac539081601d4038868307b6221475f80691d42101c13186bd0b5901d644283db00e21f3403984e7098a0d3429c8029023601dc1ed84c5069a221403887cd00e600a408d840b09ce161439e82150d063bf429c848511c23aac03a85ad095a363415281730dd501d675f84f501d101ce34185f104ca01a2038c07100e60f6c1f584c5069a01d4104840b080e17cc1f940759dfa14e403a811b01ea1bac0b781b700ef10d40a6407587b613141a68ea480e714e421a807303760714181815280e710d41ed8217098a0d3477e8539110a03740fc81050052046c907814d05c60e8c7dd8d2080e3221447a87391f960f6c77e82310e6241d41bb8205086a3ca2035c2751e2e0182034c64f13a6192a033c2a7043e2982032c2f317d9018e0fa8d8e80bf111c41c82a905d5016e0f587ab0202)))) (q (q (ReplayFast.packedGroup 6 0x29c35b877700ba010c260815b14fa027c0c2803f00921ef421e81cd0796033428c8166802f011400a821f01ce008c05b8017014e032c02f80ef0085005e00a821f01ce005c04990490046022c05b80bf06c21fc434b8ff7039a03fc0cc81570d2a017a00bcf39244e15aa00ac093009e030400a858700221d240738019012a0b0402e80bf00460c94033803c802b006400a80b101260304824802300ba0254380869d03de1fe484280f7002d005682480930182008c00c805d012a1c0416080151a4a0114129872d04f5005604a8093009e030406780150c3e034200ac05d0e0200640118785002a010c01487f8802b1e145348095002a4212033c5730089013e02780950032010c047805d0e02024c16080bf1569013e04a8023011e024c00c805d0afe0b04380804f01a2024c05f80f700ed013e00c80bf0182013c01ec0b504f5008e01e80230cf60062011c023011d013e2f1807b18da3c44574918e807b008c0478677043e0342011c097009e0c7c01180d10cd6008402c803c809f008c06886790031008e04b801100ce008c003800f008a024c021801700be013c0464067843e019c078852d099a3c42033c0710106199c03a80670a5a3b749194023843e008a04bc0710121020e008809080f3087404b40718ce2034410f86c101e1014e6348be4803f037406d89ec8037014c00d801e80a7006c0388f23020e020a00dc107003a01c468f8c5f018e041c18c853b07ea041c68f807118aa1cf4029801b0e2a104c03c85af037a423a03cc1070d0a459c62a8739098a01e428b401b820e315439e801b00e304dc205801d0a723c0c03880b9042a032205cc01d0a723c0c05380d1019e176c0238071017203f44cc804507961cb414c40fd8a723c0c00e80d1019e176c02380710172131410a80fd0796469207ec5fd10aa1e4c04a80190126005c842409f8e02027a07dc08b01f619dc07e80d081f7163c047408b8ade01142c6809301161cb402e809500321c040f780f79faa02da045c58f011e15bc07d8589008a1cb42c6821f01ce199441380d101ee01ac02e808b03a6102c03f408b80ba2cbc045907681fb19ec10f801881f702341b0809281ef025407ac61f019d03ce30f8094813f15cc2b6409d80d612c40474041813a027c166804081e3006433a809081d7001c075919d0aa6111c41c834f190e07146ca40ef82b60352076c0e3012903a6035859500fd00b6212802c81cb10bc01640e38c6e00b206fc5210059037631e802c81b718bc01640d986c2051a06bc57f092d035639787c481a7003c05b40a7814e010a00ac007002d0036006801481a300346144059801a016201ec00d007900fe006803e80cb00340324067801a019a00bc00d002d033e0068c30819b003426f40cb801a0a4a064c00d0281031e006817a818b003408440c3801a0782060c00d044902fe0068c40817b00340b040bb801a24fa05cc00d146902de0068e76816b003483140b3801a2b02058c00d17f502be0068ad0815b00345b740ab801a2dca04fc00d15e502760068b9a8137003454a4095801a27fa049c00d163902460068c38811f00345ce408d801a2baa03fc00d17d901ae0068c1680bf0034559405d801a2f32021c00d1289010600689b2807300345244031801a270a013c00d179500860068c36803329ac006c00d043e0062006c00d0033006447e400d801a006402e871b0bc600c4013805d0042024c16a4037824e14f201ac21b0f1e00960128039184100ce8ce874b11690036048800d0032026c019801116a900ce006821f0066006410d82232162008404d809f0c52191c00c809b162624f452f8c0b05420c52019c05d001a088c33f802100060702006c0190136132c5548c1d00860032015c83903ee138c22340198032024401a840b0032024401a8037006600ac02f85530081017e00c80910066017401a803707520234205805e806f00ac00c805d064e02740be402b8032132c048803500ba1c6c023807f005600dc91d886b0fca01ac4298a1280d7412421e8045011e09ba015c019012200ac265803508da3b04035402b80ba01fc01585b30142070c02e8019012200ac178808d01fe04ca03fc0190122102c01a40338032017401984a9142500ce019805d00320c9c509403381220e0c00c84cb247e017401a87310e36011c046921700fe00cc3a7885308160c3c04780d7006e16a47364033806600ac34183e903be0254644819b01b23a9204ec4cb171e12c461340338bd2027405082630739006602e867f0042087c80780330032387a04cc22304360262053c5770089028e26b82f8813f3a0c170409b899627b402e8021043e178c16a82b5012502660018211069e017c20191a8812f0f6420c40958b0e11540c140698cfa0bc403440298052011202dc58d0a92016a049c3dd00310236265806a81170f340164015860e00546184087820e0e62042c10b21fe23a40f3405980b201fc2c78b1d01fe3f540ce8ab302ae0d44575403d93fe00f42c3841d0c6230e201ec945008a2c7400b8aeb02b60d44559803d001d0086007802081030bd48db8343039640ea00cc67f0bc6006203cc11b0a2a3c12010c05d006a00b431f8639004227f201ac05d0e3600d2035c00d15510066034801904ce332202cc1cd06b9015e257802c808f041c3ef40238d0a) (q (ReplayFast.packedGroup 5 0x1bc116835b030d008600b80030026120c0e68015001a001406580d10dfe001c0478677014e0e1405f8e7907b61fc41b6802702c9004e00a8007002500560038003002a005e07680d0800f000c00d8025008a03a42d480470b1600140078107053e005c3478217000e0e0c4218eb108fe157420a907d0e9e214c73580a51ce2008432882711c81005e001801b008e003c00b8025000a034406480190cf201fc01480df00d500a6001801b00ca009402280e90e5a005c05380d10dfe1a7403f882f09850096012868f0006011c2c5801b106e01f4043402780da126c8644025802e000c0239177004e03842a4858b0049009e0018107053e011c00b801b009a1052012c6870e921f3c03191eb14ad005e00b805b0005005e0018047004a005c02280070006006c07485a9000a003c21f8383016a390200bc017004b048400140178006006c00b804700f1005e3408731000a248a00ac54d0109004e0068005019603140538003002623d405b4013800a02fc06886ff01763a6a006c0050125001e0698005842a000e0098003000a025431880d1001a0264003400d812a000c31280cf0026001c31880d1201e0272002c0950006087c0144003812200540098007063e0094001821b044646a2001c0950122005400b80050006017c0098007001a10244a64003800a000c006805e8007000c009874b000e102453b831f004a028c0c485471a4a117c05a8def1c7638e4011c565008900160018013000e1d2c18f919d004a00141728fd518a60cbc068803303ba012c20480f4800b004c8ce8007063e025400280d1237200cc1bf861f019e02042048eef006d00160098007063e00d2001c013000e000c0028013000e102c06780f301a1005e009800701220c7c008801700e600aa00bc013000e00ac009800708da004c048831f002230848db8f9f233a210410580690042005400b80d107fe008c01c80af015609541e78e3680470084048801101a2004c07584bf01ae023a00bc013000e004418f8017013646748db80251f3e2104227820b00d2030c677832d015a0ffc5cf8e3708c638e200bc013000e0c1c0154015869e004e00a809100ba005c021809306d2008c05f89e50ff2009c04a8345002618940674013801e004c014c63101a1009e05b905f0129005e7ea808d0126017c00b802920920d8405b801501fe319c0ab86950fce1fe41ca80410afe009c06c803080530e0c05b801501f6008c01480ff004600f410f80e6807b0d8439780d516ea1fc200bc383016e0054011801700b200a605e82e90285005e033805c802b023400b8fd5002e011400a821f01ce034406580bf0046) (ReplayFast.packedGroup 4 0xd540058007003639840078e0a8037002c30182470c0a000200cce5f0b6e3972007c1bb071100362ab80028017011400180a50142001c00885af001e004c00a8e5f00161324006400b8016004e0018013000e41e40028383002f03946ad400d801a08bc029400f8006132405080a5002216bc003800f1cbe00561c18013805e000a003c003005e001a007d0711545001e0018007001e41e4001800705ea0db4389833b0672047c52a87351e32029486540098642003a003c003000e00246d585e10e76086c11182e70c0100260018007001247a489f80131f864482009c003003a2a5c0038009227e00440ff8005043e1504009855705d213f47e1851b01f20002009c0031b561cec1304007a27e48fc0718003000e41e45564011990a000a006c9d10b2a278a002c0050006003400886ed0dee3e24390873b00aa180400f89fd01c6309a008cf010005003600184c9007604fc0308eb9098d001e91f861f227d00161a98003800a000c09b8007002202cc00283870005001e0018005070e000c0028137011e015c0484005800e023c0688677002a010c006806b014e001406586ff017e0234001801b00fe1a5c41d865d0089003600a8043000a032c05380d1000e023c33b8017001a1bfc00180130906073405f808d0d6e1fc43b680210032))) (q (ReplayFast.packedGroup 3 0x141c0ed400f802600344fa40058a56001c0028016801b001c301800d000a14ac6ad800f222200b472c400f801a14ac0058603048e000400380190006180c25086a30d79003600185410006180c005800d0faa003c25086bc801f000c00683550016180c1238001000e0044007808900331814730400f8006180c00691bb06aa002c003800f19263e0c6f98e5b0046397a007c00f001a002c3018247000218146ec8e6909ee399a007c0030c06003c2ab80030016001c00883550faa1af45ed822709460062007c003001e155c001800700220d540448bdb093e3af40ed400f802200345ed800f0b7616fc732400f8006) (q (ReplayFast.packedGroup 2 0x3c002800b000e0004008801d0aae397400b851b1c8a2bf41668bc28023000c83d80048003000c009800d0032003c0058247000201440028011153e08a4115907b002230240038b09059a39148da851d0a260bbc28382e9050239842d880a91c0e09cc71a849117561b3c72f4019800a15040014017800e) (ReplayFast.packedGroup 0 0x60d4c0018009002a000c00290410006004c006801917ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38048 : (runProg 6 (evenMask 217) (s38048,get4 s38048 0) p38048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h40 h52 h63 h64 h69 h76 h82 h84 h90 h93 h94 h99 h104 h109 h127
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
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s38048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),Z5216,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1764,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1764,Z1764⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7434 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R Z294 u69 69),Z3877,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u82 Z1103 82),Z5443,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1972 u104 104),Z6092,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u76 Z479 76),(R Z5004 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5622,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u99 Z2217 99),(R Z6496 u28 28),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z663,(R Z5116 u84 84),Z663,Z663⟩,⟨(R Z1600 u93 93),Z5734,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2367 62),Z6893,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z909 82),Z5251,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u40 Z1829 40),Z5858,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u52 Z2671 52),(R Z7578 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4667,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5491,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6184,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z2848⟩,⟨⟨Z535,Z5027,Z535,Z535⟩,⟨Z1373,Z5656,Z1373,Z1373⟩,⟨Z2247,Z6600,Z2247,Z2247⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z705,(R Z5135 u84 84),Z705,Z705⟩,⟨Z1641,Z5755,Z1641,Z1641⟩,⟨(R Z2426 u63 63),Z7005,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5275,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1877,Z5906,Z1877,Z1877⟩,⟨(R u52 Z2689 52),Z7657,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4924,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1193,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6272,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2878⟩,⟨⟨(R u76 Z588 76),Z5052,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1393,(R Z5685 u109 109),Z1393,Z1393⟩,⟨Z2276,Z6760,Z2276,Z2276⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u71 Z745 71),(R Z5154 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5778 u63 63) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2477 u64 64),Z7179,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3830,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1049,Z5307,Z1049,Z1049⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨Z2769,(R Z7740 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z427 65),Z4979,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1223,Z1223⟩,⟨Z2171,(R Z6412 u28 28),Z2171,Z2171⟩,(R u57 Z2941 57)⟩,⟨⟨Z620,(R Z5092 u84 84),Z620,Z620⟩,⟨(R u62 Z1504 62),Z5705,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2306,(R Z6844 u28 28),Z2306,Z2306⟩,Z3326⟩,⟨⟨(R u76 Z790 76),(R Z5176 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1744,(R (R Z5806 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z7287,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z5227 u93 93) u109 109),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u99 Z1797 99),Z5844,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2631,(R Z7449 u28 28),Z2631,Z2631⟩⟩,⟨⟨(R Z298 u69 69),Z4069,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u82 Z1115 82),(R (R Z5453 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1976 u104 104),Z6112,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u90 Z483 90),Z5009,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1352,Z5633,Z1352,Z1352⟩,⟨(R u99 Z2224 99),Z6520,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u57 Z3022 57)⟩,⟨⟨Z677,(R Z5123 u84 84),Z677,Z677⟩,⟨(R Z1604 u127 127),Z5739,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2390 126),Z6900,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3388⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3712,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z919,(R (R Z5257 u63 63) u127 127),Z919,Z919⟩,⟨(R u52 Z1834 52),(R (R Z5862 u63 63) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2675 52),(R Z7593 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z334,(R Z4904 u84 84),Z334,Z334⟩,⟨(R u71 Z1163 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2036 40),Z6200,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z2852⟩,⟨⟨(R u76 Z575 76),(R Z5033 u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1378,(R (R Z5662 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2254,Z6664,Z2254,Z2254⟩,Z3124⟩,⟨⟨(R u7 Z714 7),(R Z5139 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1654 u94 94),(R (R Z5760 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7058 u28 28),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z969 u67 67),Z5283,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1893,Z5950,Z1893,Z1893⟩,⟨Z2723,(R Z7691 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z368 71),Z4935,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1198,(R Z5548 u93 93),Z1198,Z1198⟩,⟨(R u121 Z2119 121),Z6304,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u40 Z2888 40)⟩,⟨⟨(R u76 Z592 76),(R (R Z5059 u84 84) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1426 76),(R (R Z5692 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2281 76),(R Z6808 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z751 71),(R Z5160 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5784,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,(R Z7217 u28 28),Z2490,Z2490⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z5311 u63 63) u127 127),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1931,Z6031,Z1931,Z1931⟩,⟨(R u62 Z2774 62),(R Z7767 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z436,Z4988,Z436,Z436⟩,⟨(R Z1230 u84 84),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2183 u122 122),Z6440,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z2955 121)⟩,⟨⟨Z626,(R Z5096 u84 84),Z626,Z626⟩,⟨(R u62 Z1516 62),Z5710,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2316,Z6860,Z2316,Z2316⟩,Z3351⟩,⟨⟨(R u76 Z796 76),(R Z5180 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1751,Z5814,Z1751,Z1751⟩,⟨(R u121 Z2544 121),Z7298,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1805 99),(R (R Z5849 u63 63) u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2657,Z7464,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),Z4319,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6132 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,Z2821⟩,⟨⟨(R Z515 u12 12),(R Z5013 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1359,Z5644,Z1359,Z1359⟩,⟨(R u99 Z2233 99),(R Z6548 u28 28),(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u121 Z3047 121)⟩,⟨⟨Z689,(R Z5127 u84 84),Z689,Z689⟩,⟨Z1609,Z5744,Z1609,Z1609⟩,⟨(R Z2396 u109 109),Z6928,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z5264,Z935,Z935⟩,⟨(R u52 Z1838 52),(R (R Z5868 u63 63) u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2679 52),Z7609,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4910 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1171 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2044 40),Z6232,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2858⟩,⟨⟨(R u76 Z579 76),Z5039,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1385,Z5668,Z1385,Z1385⟩,⟨(R Z2266 u12 12),Z6708,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z722 7),(R Z5145 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5768,Z1659,Z1659⟩,⟨(R Z2452 u127 127),Z7073,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z989 52),(R (R Z5297 u63 63) u127 127),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1898,Z5968,Z1898,Z1898⟩,⟨Z2735,Z7701,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),(R Z4966 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1203,(R Z5557 u93 93),Z1203,Z1203⟩,⟨Z2136,Z6328,Z2136,Z2136⟩,Z2913⟩,⟨⟨(R u76 Z596 76),(R Z5064 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u90 Z1433 90),Z5696,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2285,Z6821,Z2285,Z2285⟩,Z3317⟩,⟨⟨Z774,(R (R (R Z5164 u63 63) u84 84) u127 127),Z774,Z774⟩,⟨Z1734,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1734,Z1734⟩,⟨(R Z2502 u104 104),Z7239,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3525⟩⟩,⟨⟨⟨Z268,Z3863,Z268,Z268⟩,⟨(R (R Z1075 u69 69) u93 93),(R (R Z5423 u93 93) u109 109),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u40 Z1937 40),Z6044,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 Z2783 62),Z7795,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4992,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1234 u84 84),Z5601,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2188 u122 122),Z6460,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z2959 121)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5100 u84 84),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1555,Z5718,Z1555,Z1555⟩,⟨(R u62 Z2351 62),Z6884,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3357⟩,⟨⟨Z800,(R Z5184 u84 84),Z800,Z800⟩,⟨Z1755,(R Z5820 u109 109),Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z7349,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z897 82),Z5245,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5854,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u52 Z2667 52),Z7483,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4467 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5478,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6160,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z2829⟩,⟨⟨(R u76 Z522 76),Z5017,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1364 u28 28),Z5650,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z6572,Z2242,Z2242⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z701 u94 94),(R Z5131 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5749 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2406,(R Z6961 u28 28),Z2406,Z2406⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,Z5268,Z942,Z942⟩,⟨Z1859,(R (R Z5872 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u52 Z2683 52),(R Z7646 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4917 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R Z5515 u93 93),Z1177,Z1177⟩,⟨(R u40 Z2054 40),Z6252,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u76 Z583 76),(R (R Z5046 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1389,Z5676,Z1389,Z1389⟩,⟨Z2270,Z6727,Z2270,Z2270⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z736 71),(R Z5150 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5772,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2461,Z7141,Z2461,Z2461⟩,Z3475⟩⟩,⟨⟨⟨Z164,Z3822,Z164,Z164⟩,⟨Z1038,(R (R Z5302 u63 63) u127 127),Z1038,Z1038⟩,⟨(R Z1920 u69 69),Z5988,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2761,(R Z7733 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z418 65),(R Z4975 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R (R Z5563 u93 93) u109 109),Z1210,Z1210⟩,⟨Z2159,Z6404,Z2159,Z2159⟩,(R Z2928 u104 104)⟩,⟨⟨Z606,(R (R (R Z5072 u63 63) u84 84) u127 127),Z606,Z606⟩,⟨Z1459,(R (R Z5701 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2289,Z6835,Z2289,Z2289⟩,Z3321⟩,⟨⟨(R Z783 u12 12),(R Z5172 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1739,Z5800,Z1739,Z1739⟩,⟨(R Z2506 u104 104),(R Z7256 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3547⟩⟩,⟨⟨⟨Z289,Z3873,Z289,Z289⟩,⟨Z1080,(R Z5428 u93 93),Z1080,Z1080⟩,⟨Z1960,Z6060,Z1960,Z1960⟩,(R u62 Z2790 62)⟩,⟨⟨Z473,Z5000,Z473,Z473⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5614,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2202,Z6484,Z2202,Z2202⟩,(R u121 Z2963 121)⟩,⟨⟨Z654,(R (R Z5106 u84 84) u93 93),Z654,Z654⟩,⟨(R Z1578 u63 63),(R Z5729 u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2360 62),Z6889,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3375⟩,⟨⟨Z804,(R (R (R Z5189 u63 63) u84 84) u127 127),Z804,Z804⟩,⟨Z1760,(R Z5832 u109 109),Z1760,Z1760⟩,⟨(R u52 Z2563 52),Z7384,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R (R Z5221 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 Z1793 99),Z5840,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2613,Z7440,Z2613,Z2613⟩⟩,⟨⟨(R Z295 u69 69),Z3878,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1105,Z5445,Z1105,Z1105⟩,⟨(R Z1973 u104 104),Z6100,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5005,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5624 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u99 Z2220 99),Z6497,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3018⟩,⟨⟨Z664,(R Z5117 u84 84),Z664,Z664⟩,⟨(R (R Z1601 u93 93) u127 127),Z5735,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2368 62),Z6895,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5254,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u52 (R u40 Z1830 40) 52),(R (R Z5859 u63 63) u127 127),(R u52 (R u40 Z1830 40) 52),(R u52 (R u40 Z1830 40) 52)⟩,⟨(R u52 Z2672 52),(R Z7588 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z331 71),Z4681,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6188,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2849 u63 63)⟩,⟨⟨(R Z545 u67 67),(R (R Z5028 u63 63) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1375,Z5659,Z1375,Z1375⟩,⟨Z2248,Z6608,Z2248,Z2248⟩,(R Z3120 u122 122)⟩,⟨⟨(R u7 Z707 7),(R Z5136 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z5757,Z1649,Z1649⟩,⟨(R Z2427 u63 63),Z7023,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3441⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3750,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5276 u63 63) u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1879,Z5918,Z1879,Z1879⟩,⟨(R u52 Z2691 52),Z7674,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u71 Z363 71),Z4925,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1194,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1194,Z1194⟩,⟨(R u57 Z2095 57),Z6284,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2882⟩,⟨⟨(R u76 Z589 76),(R (R Z5053 u63 63) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u90 Z1421 90),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2277 76),(R Z6769 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z746 71),(R Z5155 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5780,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2481,(R Z7192 u28 28),Z2481,Z2481⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,Z5308,Z1053,Z1053⟩,⟨(R u40 Z1925 40),Z6020,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2770,(R Z7744 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z428 65),(R Z4983 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1224,Z1224⟩,⟨Z2173,Z6416,Z2173,Z2173⟩,(R u57 Z2943 57)⟩,⟨⟨Z621,(R Z5093 u84 84),Z621,Z621⟩,⟨(R u62 Z1509 62),(R (R Z5706 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2308,(R Z6845 u28 28),Z2308,Z2308⟩,Z3328⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1746,Z5808,Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z7289,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5229 u93 93),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u99 Z1799 99),(R (R Z5846 u63 63) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2651 99),(R Z7452 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4177 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u82 Z1121 82),Z5454,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,(R u126 Z2815 126)⟩,⟨⟨(R u90 Z485 90),Z5010,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1353,(R (R Z5637 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u99 Z2226 99),Z6524,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u57 Z3033 57)⟩,⟨⟨Z679,(R Z5124 u84 84),Z679,Z679⟩,⟨(R (R Z1605 u93 93) u127 127),Z5740,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),Z6920,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z922,Z5258,Z922,Z922⟩,⟨(R u52 (R u40 Z1835 40) 52),Z5863,(R u52 (R u40 Z1835 40) 52),(R u52 (R u40 Z1835 40) 52)⟩,⟨(R u52 Z2676 52),(R Z7594 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4906 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5500,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2038 40),Z6212,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2854⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1379,Z5663,Z1379,Z1379⟩,⟨Z2256,Z6672,Z2256,Z2256⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z716 7),(R (R Z5140 u84 84) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1655 u94 94),(R Z5761 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2449 u109 109),Z7059,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3447⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3760,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z976,(R (R (R Z5291 u63 63) u109 109) u127 127),Z976,Z976⟩,⟨Z1894,Z5956,Z1894,Z1894⟩,⟨Z2729,(R Z7693 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R Z386 u104 104),Z4955,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1199,(R Z5549 u93 93),Z1199,Z1199⟩,⟨(R u121 Z2123 121),Z6308,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u52 (R u40 Z2890 40) 52)⟩,⟨⟨(R u76 Z593 76),(R Z5060 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1427,Z5693,Z1427,Z1427⟩,⟨Z2282,Z6810,Z2282,Z2282⟩,(R u126 Z3305 126)⟩,⟨⟨Z754,(R Z5161 u84 84),Z754,Z754⟩,⟨Z1712,Z5786,Z1712,Z1712⟩,⟨Z2493,Z7219,Z2493,Z2493⟩,Z3521⟩⟩,⟨⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R Z1072 u69 69),(R (R Z5312 u63 63) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1933,Z6032,Z1933,Z1933⟩,⟨(R u62 Z2777 62),Z7784,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z440,Z4989,Z440,Z440⟩,⟨(R Z1231 u84 84),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2185 u122 122),Z6448,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5097 u84 84),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u62 Z1520 62),Z5713,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2318,Z6870,Z2318,Z2318⟩,Z3352⟩,⟨⟨(R u76 Z797 76),(R Z5181 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1752,(R (R Z5815 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u121 Z2547 121),Z7303,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z5235,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1808 99),Z5850,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2658 99),Z7465,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z314 7),Z4421,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z5470,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z6136,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2825⟩,⟨⟨(R Z517 u12 12),Z5014,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1360,(R (R Z5646 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2234,(R Z6556 u28 28),Z2234,Z2234⟩,(R u121 Z3048 121)⟩,⟨⟨Z693,(R Z5128 u84 84),Z693,Z693⟩,⟨Z1614,(R (R Z5746 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2401,(R Z6936 u28 28),Z2401,Z2401⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,Z5265,Z938,Z938⟩,⟨(R u99 Z1846 99),Z5869,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u52 Z2680 52),(R Z7633 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4911 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 Z2047 40),Z6236,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2863⟩,⟨⟨(R u76 Z580 76),Z5040,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1386,Z5670,Z1386,Z1386⟩,⟨(R Z2267 u12 12),Z6713,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u7 Z723 7),(R Z5146 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5769,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7078,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3470⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,⟨Z1023,Z5299,Z1023,Z1023⟩,⟨Z1900,Z5972,Z1900,Z1900⟩,⟨Z2738,Z7708,Z2738,Z2738⟩⟩,⟨⟨(R u1 Z398 1),(R Z4968 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1205,Z1205⟩,⟨Z2147,Z6336,Z2147,Z2147⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u76 Z597 76),(R Z5069 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5697 u63 63) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2286 76),Z6825,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3318⟩,⟨⟨(R Z779 u12 12),(R (R Z5168 u84 84) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1735,Z5796,Z1735,Z1735⟩,⟨Z2503,Z7244,Z2503,Z2503⟩,Z3531⟩⟩,⟨⟨⟨Z269,Z3864,Z269,Z269⟩,⟨Z1076,(R Z5425 u93 93),Z1076,Z1076⟩,⟨Z1949,Z6052,Z1949,Z1949⟩,⟨(R u62 Z2786 62),Z7804,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4994 u109 109),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u57 Z1248 57),Z5606,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6464,Z2189,Z2189⟩,(R u121 Z2960 121)⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1558,Z5723,Z1558,Z1558⟩,⟨(R u62 Z2354 62),Z6885,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3359⟩,⟨⟨(R u76 Z801 76),(R Z5185 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1756,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1756,Z1756⟩,⟨Z2556,(R Z7353 u28 28),Z2556,Z2556⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z5246 u63 63) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5855,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u52 Z2668 52),Z7485,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4477,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6168,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2831⟩,⟨⟨(R u76 Z523 76),Z5018,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1369,(R (R Z5651 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2243,Z6580,Z2243,Z2243⟩,Z3071⟩,⟨⟨(R Z702 u94 94),(R Z5132 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1637,Z5750,Z1637,Z1637⟩,⟨Z2408,Z6963,Z2408,Z2408⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z5270,Z943,Z943⟩,⟨(R (R Z1870 u104 104) u116 116),Z5886,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u52 Z2684 52),(R Z7649 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4918 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1182,(R Z5517 u93 93),Z1182,Z1182⟩,⟨(R u40 Z2055 40),(R Z6256 u28 28),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u76 Z585 76),Z5048,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1390,Z5678,Z1390,Z1390⟩,⟨(R u76 Z2272 76),(R Z6738 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z739 71),(R Z5151 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R (R Z5773 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u40 Z2463 40),Z7169,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3498⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3823,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1044,Z5303,Z1044,Z1044⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z5992 u28 28),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2764,(R Z7735 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z421 65),(R Z4976 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1212,Z1212⟩,⟨Z2161,Z6408,Z2161,Z2161⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨Z609,(R (R Z5088 u84 84) u93 93),Z609,Z609⟩,⟨Z1461,Z5702,Z1461,Z1461⟩,⟨Z2297,(R Z6839 u28 28),Z2297,Z2297⟩,Z3322⟩,⟨⟨(R u76 Z785 76),(R Z5173 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1740,(R (R Z5801 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z7261,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3548⟩⟩,⟨⟨⟨Z291,Z3874,Z291,Z291⟩,⟨(R Z1098 u18 18),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1968,(R Z6064 u28 28),Z1968,Z1968⟩,(R u62 Z2792 62)⟩,⟨⟨(R u90 Z476 90),(R (R Z5001 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 Z1276 121),Z5615,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2208,Z6492,Z2208,Z2208⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨Z655,(R (R (R Z5107 u84 84) u93 93) u109 109),Z655,Z655⟩,⟨(R Z1579 u63 63),(R Z5730 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2362 62),Z6890,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3376⟩,⟨⟨Z808,(R Z5190 u84 84),Z808,Z808⟩,⟨Z1761,(R Z5833 u109 109),Z1761,Z1761⟩,⟨(R u52 Z2572 52),Z7394,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5222 u93 93),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u99 Z1794 99),Z5841,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u52 Z2620 52),Z7443,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u82 Z1108 82),Z5447,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1974 u104 104),Z6104,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u76 Z481 76),Z5006,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5625 u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2222,Z6500,Z2222,Z2222⟩,(R u57 Z3020 57)⟩,⟨⟨Z675,(R Z5118 u84 84),Z675,Z675⟩,⟨(R (R Z1602 u93 93) u127 127),Z5736,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2386 126),Z6897,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z5255,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u40 Z1831 40),Z5860,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u52 Z2673 52),(R Z7589 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4683,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5495,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2032 40),Z6192,(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u76 Z573 76),(R Z5029 u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1376,Z5660,Z1376,Z1376⟩,⟨Z2250,Z6628,Z2250,Z2250⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1652,Z5758,Z1652,Z1652⟩,⟨Z2432,Z7033,Z2432,Z2432⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5278,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1885,Z5930,Z1885,Z1885⟩,⟨Z2719,(R Z7688 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z365 71),Z4931,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1195,(R (R Z5534 u93 93) u109 109),Z1195,Z1195⟩,⟨(R u121 Z2112 121),Z6292,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u52 (R u40 Z2884 40) 52)⟩,⟨⟨(R u76 Z590 76),(R (R Z5056 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5689,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2278 76),Z6775,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5782 u63 63) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2486,Z7193,Z2486,Z2486⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R (R Z5309 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u40 Z1926 40),Z6028,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2771,(R Z7763 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z430 65),Z4985,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,(R Z5581 u93 93),Z1228,Z1228⟩,⟨Z2177,Z6428,Z2177,Z2177⟩,(R u57 Z2948 57)⟩,⟨⟨Z623,(R (R Z5094 u84 84) u109 109),Z623,Z623⟩,⟨(R u62 Z1510 62),(R (R Z5707 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2310,Z6852,Z2310,Z2310⟩,Z3337⟩,⟨⟨Z794,(R Z5178 u84 84),Z794,Z794⟩,⟨Z1749,(R (R Z5810 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u121 Z2541 121),Z7291,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3663,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R Z5232 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1802 99),Z5847,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u99 Z2655 99),Z7457,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4179 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),(R Z5456 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6124,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u126 Z2816 126)⟩,⟨⟨Z493,(R (R Z5011 u63 63) u127 127),Z493,Z493⟩,⟨Z1355,Z5640,Z1355,Z1355⟩,⟨(R u99 Z2230 99),Z6532,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u57 Z3034 57)⟩,⟨⟨Z680,(R Z5125 u84 84),Z680,Z680⟩,⟨Z1606,Z5741,Z1606,Z1606⟩,⟨(R u126 Z2393 126),(R Z6922 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z5261,Z924,Z924⟩,⟨(R u40 Z1836 40),Z5866,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u52 Z2677 52),(R Z7596 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4907 u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2041 40),Z6220,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2855⟩,⟨⟨(R u76 Z577 76),Z5036,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1381,(R Z5664 u109 109),Z1381,Z1381⟩,⟨Z2259,Z6692,Z2259,Z2259⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z719 7),(R Z5141 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1656 u94 94),(R Z5766 u109 109),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7064,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z977 52),Z5294,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1895,Z5960,Z1895,Z1895⟩,⟨Z2731,(R Z7694 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z387,Z4960,Z387,Z387⟩,⟨Z1200,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1200,Z1200⟩,⟨(R u121 Z2125 121),(R Z6312 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u52 (R u40 Z2897 40) 52)⟩,⟨⟨(R u76 Z594 76),(R Z5061 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1430 76),Z5694,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2283 76),Z6814,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 Z3306 126)⟩,⟨⟨Z758,(R Z5162 u84 84),Z758,Z758⟩,⟨Z1723,(R (R Z5788 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2499,Z7232,Z2499,Z2499⟩,Z3522⟩⟩,⟨⟨⟨Z259,Z3860,Z259,Z259⟩,⟨(R (R Z1073 u69 69) u93 93),(R Z5419 u93 93),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨Z1934,Z6036,Z1934,Z1934⟩,⟨(R u62 Z2780 62),Z7791,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4990 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1232,Z5596,Z1232,Z1232⟩,⟨(R Z2186 u122 122),Z6452,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5098 u84 84),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1553,Z5714,Z1553,Z1553⟩,⟨Z2320,Z6878,Z2320,Z2320⟩,Z3353⟩,⟨⟨Z798,(R (R (R Z5182 u63 63) u84 84) u127 127),Z798,Z798⟩,⟨Z1753,(R (R Z5816 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R Z7322 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z5241,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5851 u63 63) u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u99 Z2659 99),Z7475,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z315 7),Z4441,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z5471,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z6148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2826⟩,⟨⟨(R Z518 u12 12),Z5015,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1361,Z5647,Z1361,Z1361⟩,⟨(R u99 Z2235 99),(R Z6560 u28 28),(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u121 Z3058 121)⟩,⟨⟨Z696,(R Z5129 u84 84),Z696,Z696⟩,⟨(R (R Z1628 u28 28) u64 64),Z5747,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2402,Z6937,Z2402,Z2402⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z5266,Z940,Z940⟩,⟨(R u99 Z1848 99),(R (R Z5870 u63 63) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u52 Z2681 52),(R Z7643 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4914 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5509 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 Z2052 40),Z6244,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z2864⟩,⟨⟨(R u76 Z581 76),(R (R Z5041 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1387,(R (R Z5671 u63 63) u127 127),Z1387,Z1387⟩,⟨(R Z2268 u12 12),(R Z6721 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),Z5770,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2454,Z7079,Z2454,Z2454⟩,Z3471⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3783,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1032,Z5300,Z1032,Z1032⟩,⟨Z1903,Z5980,Z1903,Z1903⟩,⟨Z2757,Z7727,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4971 u93 93) u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1206,(R (R Z5559 u93 93) u109 109),Z1206,Z1206⟩,⟨Z2151,Z6340,Z2151,Z2151⟩,(R Z2926 u116 116)⟩,⟨⟨(R u76 Z598 76),(R Z5070 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1439 76),Z5699,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2287 76),(R Z6829 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3319⟩,⟨⟨(R Z780 u12 12),(R (R Z5169 u84 84) u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1736,Z5798,Z1736,Z1736⟩,⟨(R Z2504 u104 104),Z7245,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3534⟩⟩,⟨⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z1078,(R Z5426 u93 93),Z1078,Z1078⟩,⟨Z1957,Z6056,Z1957,Z1957⟩,⟨(R u62 Z2787 62),Z7812,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4995,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5608,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2193,Z6472,Z2193,Z2193⟩,(R u121 Z2961 121)⟩,⟨⟨Z652,(R (R Z5102 u84 84) u93 93),Z652,Z652⟩,⟨Z1574,(R Z5725 u109 109),Z1574,Z1574⟩,⟨(R u62 Z2356 62),Z6886,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3372⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1758,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1758,Z1758⟩,⟨Z2560,(R Z7361 u28 28),Z2560,Z2560⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5247,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5856 u63 63) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u52 Z2669 52),(R Z7568 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4485,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6172,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2837⟩,⟨⟨(R u76 Z526 76),Z5019,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1370,(R (R Z5652 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2244,Z6588,Z2244,Z2244⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R Z703 u94 94),(R Z5133 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1638,(R (R Z5752 u63 63) u127 127),Z1638,Z1638⟩,⟨Z2412,(R Z6982 u28 28),Z2412,Z2412⟩,Z3427⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3735,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z958,Z5273,Z958,Z958⟩,⟨Z1871,Z5890,Z1871,Z1871⟩,⟨(R u52 Z2685 52),(R Z7651 u28 28),(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1187,(R Z5518 u93 93),Z1187,Z1187⟩,⟨(R u40 Z2056 40),Z6260,(R u40 Z2056 40),(R u40 Z2056 40)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u76 Z586 76),(R (R Z5050 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1391,(R (R Z5679 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2274,Z6744,Z2274,Z2274⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z740 71),(R Z5152 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5776,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u40 Z2465 40),Z7173,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3500⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3824,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1046,Z5304,Z1046,Z1046⟩,⟨(R (R Z1922 u69 69) u109 109),Z5996,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2766,(R Z7737 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z422 65),(R Z4977 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1217,Z1217⟩,⟨Z2162,(R Z6409 u28 28),Z2162,Z2162⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z615,(R Z5090 u84 84),Z615,Z615⟩,⟨Z1469,Z5703,Z1469,Z1469⟩,⟨Z2299,(R Z6840 u28 28),Z2299,Z2299⟩,Z3323⟩,⟨⟨Z787,(R Z5174 u84 84),Z787,Z787⟩,⟨Z1741,Z5804,Z1741,Z1741⟩,⟨(R u57 Z2512 57),Z7264,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3550⟩⟩,⟨⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R Z1101 u18 18),Z5431,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1969,Z6068,Z1969,Z1969⟩,(R u126 Z2800 126)⟩,⟨⟨(R u76 Z477 76),Z5002,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u35 35),(R Z6493 u28 28),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z656,(R (R Z5112 u84 84) u93 93),Z656,Z656⟩,⟨Z1584,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1584,Z1584⟩,⟨(R u62 Z2364 62),(R Z6891 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3378⟩,⟨⟨Z811,(R (R (R Z5191 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨Z1762,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1762,Z1762⟩,⟨(R Z2585 u18 18),(R Z7413 u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5224 u93 93),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u99 Z1796 99),(R (R Z5842 u63 63) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2626,(R Z7444 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R Z297 u69 69),Z3881,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u82 Z1114 82),Z5451,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1975,Z6108,Z1975,Z1975⟩,(R u126 Z2812 126)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5008,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1341,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1341,Z1341⟩,⟨(R u99 Z2223 99),Z6512,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u57 Z3021 57)⟩,⟨⟨Z676,(R (R Z5119 u84 84) u109 109),Z676,Z676⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5737 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2388 126),Z6898,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5256,Z917,Z917⟩,⟨Z1833,(R (R Z5861 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u52 Z2674 52),(R Z7591 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4707 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1161 71),Z5496,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2035 40),(R Z6196 u28 28),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u76 Z574 76),(R Z5032 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1377,Z5661,Z1377,Z1377⟩,⟨Z2253,Z6660,Z2253,Z2253⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u7 Z713 7),(R Z5138 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1653 u94 94),Z5759,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2434,Z7040,Z2434,Z2434⟩,Z3445⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3756,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z968 u67 67) u84 84),Z5282,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1888,Z5942,Z1888,Z1888⟩,⟨Z2722,(R Z7689 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z366 71),Z4934,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z6300,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u52 Z2885 52)⟩,⟨⟨(R u76 Z591 76),(R Z5058 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u90 Z1424 90),Z5691,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2279,Z6789,Z2279,Z2279⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z749 71),(R Z5158 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5783,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,Z7198,Z2487,Z2487⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,Z5310,Z1062,Z1062⟩,⟨(R u40 Z1928 40),Z6029,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2772,(R Z7765 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z431 65),Z4987,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z5583 u63 63) u93 93) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2180,Z6436,Z2180,Z2180⟩,(R u121 Z2954 121)⟩,⟨⟨Z625,(R Z5095 u84 84),Z625,Z625⟩,⟨(R u62 Z1515 62),(R Z5709 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2313,Z6859,Z2313,Z2313⟩,Z3339⟩,⟨⟨(R u76 Z795 76),(R Z5179 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1750,Z5811,Z1750,Z1750⟩,⟨(R u121 Z2542 121),(R Z7297 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3665,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z5233 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1803 99),Z5848,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u99 Z2656 99),Z7458,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4313 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,Z5461,Z1129,Z1129⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6128,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u126 Z2818 126)⟩,⟨⟨(R Z514 u12 12),Z5012,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,(R (R Z5642 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u99 Z2232 99),(R Z6536 u28 28),(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u121 Z3046 121)⟩,⟨⟨Z683,(R (R (R Z5126 u63 63) u84 84) u127 127),Z683,Z683⟩,⟨Z1608,(R (R Z5742 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u126 Z2394 126),Z6923,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z5262,Z926,Z926⟩,⟨(R u52 (R u40 Z1837 40) 52),(R (R Z5867 u63 63) u127 127),(R u52 (R u40 Z1837 40) 52),(R u52 (R u40 Z1837 40) 52)⟩,⟨(R u52 Z2678 52),Z7608,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4909 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R (R Z5505 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u40 Z2042 40),Z6224,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2857⟩,⟨⟨(R u76 Z578 76),Z5037,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1384,Z5665,Z1384,Z1384⟩,⟨(R Z2264 u12 12),Z6700,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z720 7),(R Z5144 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1658 u94 94),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7072 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z980 52),Z5296,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1897,Z5964,Z1897,Z1897⟩,⟨Z2732,(R Z7696 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4965 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1201,(R Z5556 u93 93),Z1201,Z1201⟩,⟨(R Z2131 u109 109),Z6316,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z2908⟩,⟨⟨(R u76 Z595 76),(R Z5063 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5695,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2284 76),Z6815,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R Z3315 u127 127)⟩,⟨⟨Z768,(R Z5163 u84 84),Z768,Z768⟩,⟨Z1729,(R Z5794 u109 109),Z1729,Z1729⟩,⟨(R Z2501 u104 104),(R Z7238 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3524⟩⟩,⟨⟨⟨Z267,Z3861,Z267,Z267⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5420 u93 93),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u40 Z1935 40),Z6040,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u62 Z2781 62),Z7793,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4991,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1233 u84 84),(R (R Z5597 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2187 u122 122),(R Z6456 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z2958 121)⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z5099 u84 84),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1554,Z5715,Z1554,Z1554⟩,⟨Z2348,Z6880,Z2348,Z2348⟩,Z3355⟩,⟨⟨Z799,(R Z5183 u84 84),Z799,Z799⟩,⟨Z1754,(R Z5819 u109 109),Z1754,Z1754⟩,⟨(R u121 Z2550 121),(R Z7333 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5244,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5852 u63 63) u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2661 u116 116),Z7476,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4453,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6156,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2828⟩,⟨⟨Z519,Z5016,Z519,Z519⟩,⟨(R Z1363 u28 28),(R (R Z5649 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2238,(R Z6568 u28 28),Z2238,Z2238⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z699 u94 94),(R (R Z5130 u84 84) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5748,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2405,Z6942,Z2405,Z2405⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R (R Z5267 u63 63) u127 127),Z941,Z941⟩,⟨(R u99 Z1853 99),(R (R Z5871 u63 63) u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u52 Z2682 52),(R Z7644 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4916 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1175 71),(R (R Z5513 u93 93) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 Z2053 40),Z6248,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u76 Z582 76),Z5044,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1388,Z5673,Z1388,Z1388⟩,⟨Z2269,Z6723,Z2269,Z2269⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z733 71),(R Z5148 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1669 1),Z5771,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u40 Z2459 40),(R Z7097 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3472⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3799,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1034,Z5301,Z1034,Z1034⟩,⟨(R (R Z1919 u69 69) u109 109),Z5984,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2758,Z7729,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z415 65),(R Z4973 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1207,(R (R Z5562 u93 93) u109 109),Z1207,Z1207⟩,⟨Z2157,Z6348,Z2157,Z2157⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨Z599,(R Z5071 u84 84),Z599,Z599⟩,⟨Z1450,Z5700,Z1450,Z1450⟩,⟨(R u76 Z2288 76),Z6831,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3320⟩,⟨⟨Z782,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z782,Z782⟩,⟨Z1738,Z5799,Z1738,Z1738⟩,⟨(R Z2505 u104 104),(R Z7248 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3545⟩⟩,⟨⟨⟨Z288,Z3868,Z288,Z288⟩,⟨Z1079,(R Z5427 u93 93),Z1079,Z1079⟩,⟨Z1959,Z6057,Z1959,Z1959⟩,⟨(R u62 Z2789 62),Z7837,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4999,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5610,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,Z6480,Z2196,Z2196⟩,(R u121 Z2962 121)⟩,⟨⟨Z653,(R (R Z5105 u84 84) u93 93),Z653,Z653⟩,⟨(R Z1577 u63 63),(R Z5728 u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2358 62),Z6888,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3373⟩,⟨⟨(R u76 Z803 76),(R Z5187 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1759,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1759,Z1759⟩,⟨(R u52 Z2561 52),Z7366,(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5248,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1818,Z5857,Z1818,Z1818⟩,⟨(R u52 Z2670 52),Z7572,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z322 71),Z4487,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z5489,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6176,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R Z2847 u63 63)⟩,⟨⟨(R u76 Z529 76),Z5022,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1372,(R Z5655 u109 109),Z1372,Z1372⟩,⟨Z2245,Z6592,Z2245,Z2245⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R Z704 u94 94),(R Z5134 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1640,Z5754,Z1640,Z1640⟩,⟨(R Z2425 u63 63),(R Z7000 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,Z5274,Z961,Z961⟩,⟨Z1876,Z5902,Z1876,Z1876⟩,⟨(R u52 Z2686 52),Z7654,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4923 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1191,(R Z5519 u93 93),Z1191,Z1191⟩,⟨(R u57 Z2086 57),Z6264,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u76 Z587 76),Z5051,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1392,(R Z5680 u109 109),Z1392,Z1392⟩,⟨(R u76 Z2275 76),Z6756,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z742 71),(R Z5153 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5777,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u40 Z2472 40),Z7175,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3501⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3825,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1047,(R (R Z5306 u63 63) u127 127),Z1047,Z1047⟩,⟨(R (R Z1923 u69 69) u109 109),Z6008,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2767,(R Z7738 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R Z5574 u93 93),Z1222,Z1222⟩,⟨Z2164,(R Z6411 u28 28),Z2164,Z2164⟩,(R u57 Z2940 57)⟩,⟨⟨Z618,(R Z5091 u84 84),Z618,Z618⟩,⟨Z1470,(R (R Z5704 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2304,(R Z6842 u28 28),Z2304,Z2304⟩,Z3324⟩,⟨⟨Z788,(R Z5175 u84 84),Z788,Z788⟩,⟨Z1743,Z5805,Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z7266,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3574⟩⟩,⟨⟨⟨Z293,Z3876,Z293,Z293⟩,⟨(R Z1102 u18 18),(R (R Z5442 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z1971 u104 104),Z6080,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5003,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5618,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2213 u35 35),(R Z6495 u28 28),(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z657,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z657,Z657⟩,⟨Z1585,Z5732,Z1585,Z1585⟩,⟨(R u62 Z2365 62),Z6892,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3380⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1763,Z1763⟩,⟨(R u82 Z2596 82),Z7430,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38048 ok38048)
