import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s30980 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035937872303685643) (lf 90117) (lf 90117)) (node (lf 12282388643) (lf 8486403093894271664182) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 1130525563669954602) (lf 136904298930377) (lf 136904298930377)) (node (lf 893021) (lf 7969930299621600002122) (lf 893021) (lf 893021))) (node (node (lf 5435957257) (lf 7896071240443822080028) (lf 5435957257) (lf 5435957257)) (node (lf 141300197744801) (lf 1035930175990972474) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600517664) (lf 999873890375745544) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490077)) (node (node (lf 15944730714125) (lf 1035930175722176552) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852041) (lf 1117002666804592712) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365787996326) (lf 1071957876451164182) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3260753)) (node (node (lf 10920940892388331913224) (lf 7822284272944942678060) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14295916691) (lf 137998104690700) (lf 14295916691) (lf 14295916691)) (node (lf 1657385143260479568) (lf 1071957878195994672) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3219847))) (node (node (node (lf 1089541) (lf 123152416636939) (lf 1089541) (lf 1089541)) (node (lf 101717107859607) (lf 8265123229802647207990) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 138002669437008) (lf 120410684874907) (lf 120410684874907)) (lf 17249018049)) (node (node (lf 46731190509587) (lf 8265096193911231774748) (lf 46731190509587) (lf 46731190509587)) (node (lf 15235375299) (lf 954868681233039424) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005191840) (lf 104463000043532) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244331)) (node (node (lf 2080595991) (lf 1035937872303685672) (lf 2080595991) (lf 2080595991)) (node (lf 1044949476249731208) (lf 8486529211176512684116) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8121032777) (lf 6493992592248802672672) (lf 8121032777) (lf 8121032777)) (lf 3473755)) (node (node (lf 26941055082509) (lf 8265096202707324796972) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960776315076) (lf 1130494776001740822) (lf 120960776315076) (lf 120960776315076)) (node (lf 2023651) (lf 107764891713604) (lf 2023651) (lf 2023651)) (lf 774704900767711243))) (node (node (node (lf 319495) (lf 1026906483658653724) (lf 319495) (lf 319495)) (node (lf 1531963) (lf 7896071256936496496698) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 138003608223814) (lf 14832853149) (lf 14832853149)) (lf 3178761)) (node (node (lf 14563942551) (lf 8412724189696705167388) (lf 14563942551) (lf 14563942551)) (node (lf 15369576645) (lf 1026926275271098432) (lf 15369576645) (lf 15369576645)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331)) (lf 3440955)) (node (node (lf 2886000675) (lf 1008926169741606952) (lf 2886000675) (lf 2886000675)) (node (lf 14832771213) (lf 9150611998930776129622) (lf 14832771213) (lf 14832771213)) (node (lf 13355938164705535475786) (lf 1044939577892864032) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3457381)) (node (node (lf 1450155) (lf 8412724198492798189612) (lf 1450155) (lf 1450155)) (node (lf 1108007568621101206) (lf 1130525562596212762) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8121147479) (lf 1071971072872398928) (lf 8121147479) (lf 8121147479)) (lf 7113867275))) (node (node (node (lf 9887652997286160605194) (lf 7896026204447548293148) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4094009373) (lf 954865382698156090) (lf 4094009373) (lf 4094009373)) (node (lf 105784551419033653416149022) (lf 7231916385199915925512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326223)) (node (node (lf 50031738740763) (lf 1035922479140667432) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535120453701) (lf 963880278534307912) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062977070777794724) (lf 12752191508) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342661)) (node (node (lf 1026915284114751620) (lf 7084369473998944649260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 1035951066711900256) (lf 7449862223) (lf 7449862223)) (node (lf 909419) (lf 1071957877524906022) (lf 909419) (lf 909419)) (lf 3441009)) (node (node (lf 4362477609) (lf 837769593363054646) (lf 4362477609) (lf 4362477609)) (node (lf 123709622509781) (lf 101166210785318) (lf 123709622509781) (lf 123709622509781)) (node (lf 13872496543863466164312) (lf 1044953873557291096) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1116992771199516683)))) (node (node (node (node (lf 286731) (lf 1117009263874179083) (lf 286731) (lf 286731)) (node (lf 12416606373) (lf 8043735279319965663286) (lf 12416606373) (lf 12416606373)) (node (lf 9150593986187843240136) (lf 138001461411888) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2105595) (lf 8781695128555888640080) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 864776897476165660) (lf 1204243) (lf 1204243)) (node (lf 1153027620231119024) (lf 7896107289032050409536) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025179345) (lf 8560226073697495678984) (lf 123710025179345) (lf 123710025179345)) (lf 3244321)) (node (node (lf 33537319477261) (lf 954868679756480552) (lf 33537319477261) (lf 33537319477261)) (node (lf 119311039013061) (lf 8486466160781729382484) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500755045) (lf 828750302701420570) (lf 66527500755045) (lf 66527500755045)) (lf 3424597)) (node (node (lf 10994736873683535806474) (lf 8412580083304722071596) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14698569923) (lf 1130496974353940492) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 882802288686039088) (lf 974965) (lf 974965)) (lf 3441021))) (node (node (node (lf 1409392645) (lf 1117018059967332363) (lf 1409392645) (lf 1409392645)) (node (lf 9076626847213796245654) (lf 9150566945342316298294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 138004682702958) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3187075)) (node (node (lf 1243039678052057092) (lf 9150539909450900865052) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 55531042054213) (lf 8412679173491640680512) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 936825693675880460) (lf 1859683) (lf 1859683)) (lf 3440941)) (node (node (lf 53330676293661) (lf 981901273039798312) (lf 53330676293661) (lf 53330676293661)) (node (lf 12175328513094792527882) (lf 9150621005030519259220) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 128108608659657) (lf 7674638256163890004000) (lf 128108608659657) (lf 128108608659657)) (lf 3211615)) (node (node (lf 90673421238059478307651596) (lf 9150539918246993887276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232775720983) (lf 1130514567211335702) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 122058542874718) (lf 2056403) (lf 2056403)) (lf 954848888546885643))) (node (node (node (lf 79791760605864921497911300) (lf 6715389547731715719196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1414163272302936090) (lf 864793390150582330) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1810645) (lf 1130525565817438282) (lf 1810645) (lf 1810645)) (lf 3293449)) (node (node (lf 12416458889) (lf 1026906484061798428) (lf 12416458889) (lf 12416458889)) (node (lf 14295801989) (lf 1116998268758081600) (lf 14295801989) (lf 14295801989)) (node (lf 59930162520133) (lf 1044936278015803404) (lf 59930162520133) (lf 59930162520133)) (lf 3195197)) (node (node (lf 12013838499) (lf 1117012562409111592) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472298791052) (lf 8412724223781565628506) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1941613) (lf 855780697229885476) (lf 1941613) (lf 1941613)) (lf 3408231)) (node (node (lf 1400999) (lf 8486529189186280128556) (lf 1400999) (lf 1400999)) (node (lf 48934106603593) (lf 1130500274231050272) (lf 48934106603593) (lf 48934106603593)) (node (lf 974903) (lf 1044957171689521246) (lf 974903) (lf 974903)) (lf 864785690750451723))) (node (node (node (lf 11611119757) (lf 8486322014807327686684) (lf 11611119757) (lf 11611119757)) (node (lf 12819325111) (lf 9150548933142830039098) (lf 12819325111) (lf 12819325111)) (node (lf 15034212570) (lf 104465953783816) (lf 15034212570) (lf 15034212570)) (lf 3277077)) (node (node (lf 120409073885339) (lf 954863182198259752) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933703852103) (lf 8486484168583169130568) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 114361960628244) (lf 57731273252903) (lf 57731273252903)) (lf 3260743)) (node (node (lf 10847144912192706764806) (lf 8264961094718503436332) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6510223377) (lf 9150621013826612281444) (lf 6510223377) (lf 6510223377)) (node (lf 7449960527) (lf 104465954062378) (lf 7449960527) (lf 7449960527)) (lf 3359091)) (node (node (lf 12953460909) (lf 7896071254737473241142) (lf 12953460909) (lf 12953460909)) (node (lf 123709622509769) (lf 137999849930790) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956299961) (lf 1044942872669372484) (lf 141303956299961) (lf 141303956299961)) (lf 102261695397899)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117010363385823243) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1507492) (lf 954863183674900534) (lf 1507492) (lf 1507492)) (node (lf 52232909840411) (lf 1130517867491098672) (lf 52232909840411) (lf 52232909840411)) (lf 2105565)) (node (node (lf 5570207763) (lf 8043681221830785957916) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 8486403099391829803072) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 675616911396077580) (lf 123710025113761) (lf 123710025113761)) (lf 3211559)) (node (node (lf 87971467575436) (lf 1035933474257109032) (lf 87971467575436) (lf 87971467575436)) (node (lf 119310502109321) (lf 8412697198885266473044) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274537) (lf 828759098794573850) (lf 7047274537) (lf 7047274537)) (lf 3424599)) (node (node (lf 1417261) (lf 7896107278036934131756) (lf 1417261) (lf 1417261)) (node (lf 51133264076869) (lf 1130525561656688652) (lf 51133264076869) (lf 51133264076869)) (node (lf 974947) (lf 999895880608301104) (lf 974947) (lf 974947)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 136347495776267) (lf 9463472261) (lf 9463472261)) (node (lf 16711622839) (lf 9150593966940080570422) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 138002669486160) (lf 6241869853) (lf 6241869853)) (lf 3252619)) (node (node (lf 10256777031044682629126) (lf 8486466129995403804700) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97926681115941660810297348) (lf 8265123235300205346880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778806307) (lf 1071933684510261260) (lf 6778806307) (lf 6778806307)) (lf 3178801)) (node (node (lf 12953329821) (lf 116555346772008) (lf 12953329821) (lf 12953329821)) (node (lf 14027415749) (lf 981902373625217110) (lf 14027415749) (lf 14027415749)) (node (lf 136355080093924) (lf 936849888300892192) (lf 136355080093924) (lf 136355080093924)) (lf 3408225)) (node (node (lf 95119232770189) (lf 8486466138791496826924) (lf 95119232770189) (lf 95119232770189)) (node (lf 65427317907479) (lf 1130496975293464602) (lf 65427317907479) (lf 65427317907479)) (node (lf 1728691) (lf 936856486981271620) (lf 1728691) (lf 1728691)) (lf 1035913683047514123))) (node (node (node (lf 106507) (lf 8264916049926136627228) (lf 106507) (lf 106507)) (node (lf 1126004372998078634) (lf 8043681238323460374586) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690034775) (lf 1044957167193227358) (lf 53332690034775) (lf 53332690034775)) (lf 3244301)) (node (node (lf 101165808402568) (lf 1116978477548781596) (lf 101165808402568) (lf 101165808402568)) (node (lf 56630687899719) (lf 8412670170690432434248) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 7969903243938975268876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440961)) (node (node (lf 10773096719422698307588) (lf 1117015860944044072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436465223) (lf 8486529214475047567450) (lf 5436465223) (lf 5436465223)) (node (lf 893029) (lf 104465954029606) (lf 893029) (lf 893029)) (lf 3391851)) (node (node (lf 1958055) (lf 9150620983040286703660) (lf 1958055) (lf 1958055)) (node (lf 66526426882121) (lf 1130514567882424352) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 114361960628294) (lf 16712130791) (lf 16712130791)) (lf 1035922479140667403))) (node (node (node (lf 647199) (lf 7896044218846057807900) (lf 647199) (lf 647199)) (node (lf 175926223011888) (lf 981886980462428218) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690051161) (lf 1044936277747367944) (lf 53332690051161) (lf 53332690051161)) (lf 3227927)) (node (node (lf 119859250954395) (lf 1035927976698888232) (lf 119859250954395) (lf 119859250954395)) (node (lf 48933166964745) (lf 8486511190180933402696) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798886) (lf 1071984262045827092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490121)) (node (node (lf 57727112241189) (lf 9150404810258172526636) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 1130488177992351752) (lf 1728595) (lf 1728595)) (node (lf 7449976913) (lf 7969903260431649685546) (lf 7449976913) (lf 7449976913)) (lf 3375481)) (node (node (lf 3691405347) (lf 8486367065097252634678) (lf 3691405347) (lf 3691405347)) (node (lf 14564384969) (lf 1130525563401519142) (lf 14564384969) (lf 14564384969)) (node (lf 1153058410315186392) (lf 972891874627551302) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 963875879145439243)))) (node (node (node (node (lf 1335443) (lf 119853881704459) (lf 1335443) (lf 1335443)) (node (lf 1396180759362289686) (lf 8412679167994082541622) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12765561280206010400794) (lf 1130534360165761072) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 25636552814)) (node (node (lf 14161207443) (lf 900805694495195164) (lf 14161207443) (lf 14161207443)) (node (lf 5570617411) (lf 8043735284817523802176) (lf 5570617411) (lf 5570617411)) (node (lf 123709622460577) (lf 747674506507747340) (lf 123709622460577) (lf 123709622460577)) (lf 3457321)) (node (node (lf 120957017759884) (lf 963880277192015912) (lf 120957017759884) (lf 120957017759884)) (node (lf 128107132035209) (lf 8412724220483030745172) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258153) (lf 1071957876719599642) (lf 7047258153) (lf 7047258153)) (lf 3277145)) (node (node (lf 59926672416811) (lf 900814490588217388) (lf 59926672416811) (lf 59926672416811)) (node (lf 990910679573217476) (lf 138000118136852) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 811059) (lf 8191327243009885143088) (lf 811059) (lf 811059)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 900805692213231644) (lf 13221601413) (lf 13221601413)) (node (lf 1581241) (lf 9150620988537844842550) (lf 1581241) (lf 1581241)) (node (lf 12839366271999406669852) (lf 138004682752110) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3449251)) (node (node (lf 118209782145171) (lf 8412697168098940895260) (lf 118209782145171) (lf 118209782145171)) (node (lf 14295802051) (lf 9150566950839874437184) (lf 14295802051) (lf 14295802051)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779)) (lf 3424567)) (node (node (lf 123158188531868) (lf 1026938369496236072) (lf 123158188531868) (lf 123158188531868)) (node (lf 13624713357) (lf 1008923971389489238) (lf 13624713357) (lf 13624713357)) (node (lf 61030211084331) (lf 1071957877122252832) (lf 61030211084331) (lf 61030211084331)) (lf 3539297)) (node (node (lf 1062946280693907620) (lf 8412697176895033917484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1108007568621101266) (lf 1130511268944838682) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 958549) (lf 130854232637510) (lf 958549) (lf 958549)) (lf 94560953106443))) (node (node (node (lf 1155085) (lf 6863008536317934354460) (lf 1155085) (lf 1155085)) (node (lf 4094124077) (lf 900822187169611834) (lf 4094124077) (lf 4094124077)) (node (lf 6510338079) (lf 1044909887320129544) (lf 6510338079) (lf 6510338079)) (lf 3211535)) (node (node (lf 118759605141640) (lf 963864884028997672) (lf 118759605141640) (lf 118759605141640)) (node (lf 98531217821732469624815622) (lf 8043744296414825070664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 792723697592205332) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)) (node (node (lf 11611185285) (lf 126450951569448) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 9150621008329054142554) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 936849888703545382) (lf 15906676909) (lf 15906676909)) (lf 3539307)) (node (node (lf 3288703017) (lf 7822257256844736544822) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769417) (lf 138001058660388) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 999913479236993104) (lf 16577781943) (lf 16577781943)) (lf 900819985864507399))) (node (node (node (lf 3288473613) (lf 837755299711893532) (lf 3288473613) (lf 3288473613)) (node (lf 1441187618913386528) (lf 1008908578226700346) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332689952801) (lf 7674728314962298044424) (lf 53332689952801) (lf 53332689952801)) (lf 3277083)) (node (node (lf 18143888236565) (lf 954865381221548072) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120437257) (lf 1026930673317609544) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365787996386) (lf 855780696290361366) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3342667)) (node (node (lf 26940786647049) (lf 8412553061706957799468) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839151123) (lf 138001058430984) (lf 5839151123) (lf 5839151123)) (node (lf 7449747505) (lf 104465954111536) (lf 7449747505) (lf 7449747505)) (lf 3473785)) (node (node (lf 1532083) (lf 7896107283534492270646) (lf 1532083) (lf 1532083)) (node (lf 15101272277) (lf 1130511270018580522) (lf 15101272277) (lf 15101272277)) (node (lf 1153058409375531192) (lf 1071975465952673862) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 1035933474257109003))))) (node (node (node (node (node (lf 286725) (lf 109958276907019) (lf 286725) (lf 286725)) (node (lf 12282388627) (lf 900819988146356278) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 101166881873968) (lf 15101272265) (lf 15101272265)) (node (lf 892989) (lf 8191327260602071187536) (lf 892989) (lf 892989))) (node (node (lf 3288604689) (lf 8043645193033766928412) (lf 3288604689) (lf 3288604689)) (node (lf 141300197695649) (lf 9150620990736868098106) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944728738600452128) (lf 1044909887320539144) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522845)) (node (node (lf 51129237069845) (lf 102261695397928) (lf 51129237069845) (lf 51129237069845)) (node (lf 57729796874249) (lf 8043744303011894837332) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846502) (lf 936853186164686870) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342673)) (node (node (lf 1400875) (lf 7896071249239915102252) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 1130488178260787212) (lf 14698602707) (lf 14698602707)) (node (lf 1657385143260479536) (lf 882809992380973104) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3375485))) (node (node (node (lf 872488965) (lf 1117015860944044043) (lf 872488965) (lf 872488965)) (node (lf 105015642841239) (lf 8412697182392592056374) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675210) (lf 138003608961118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17248821441)) (node (node (lf 46731190509573) (lf 8412670146501176623132) (lf 46731190509573) (lf 46731190509573)) (node (lf 1017928978064244931) (lf 9150539929242110165056) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9445746397716005126304) (lf 882782497342128140) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326251)) (node (node (lf 6375596059) (lf 109958276907048) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874766045320) (lf 1026937270387376212) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8121032745) (lf 828753601639006240) (lf 8121032745) (lf 8121032745)) (lf 3490139)) (node (node (lf 59926672416781) (lf 8412670155297269645356) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761367) (lf 1130496975025029142) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 12752191558) (lf 2023635) (lf 2023635)) (lf 819740897712504843))) (node (node (node (lf 581639) (lf 1035913683047612444) (lf 581639) (lf 581639)) (node (lf 32439015923739) (lf 8043645209526441345082) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 138004682096710) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 12416376969) (lf 8486511165991677591580) (lf 12416376969) (lf 12416376969)) (node (lf 125908377215173) (lf 9150611986836148224064) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 104465953816588) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 3422904355) (lf 1026940568519524392) (lf 3422904355) (lf 3422904355)) (node (lf 15906414733) (lf 1035945569153761366) (lf 15906414733) (lf 15906414733)) (node (lf 13355938164705535475754) (lf 8781587015776552484896) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3506533)) (node (node (lf 1450151) (lf 8486511174787770613804) (lf 1450151) (lf 1450151)) (node (lf 1108007568553951382) (lf 1130534358689366042) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 999917876880851032) (lf 8121147447) (lf 8121147447)) (lf 136347495235595))) (node (node (node (lf 95118293049477) (lf 8043600157037493141532) (lf 95118293049477) (lf 95118293049477)) (node (lf 11658630518499585654812) (lf 9150539925943575281722) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 123710025195735) (lf 792708305905909768) (lf 123710025195735) (lf 123710025195735)) (lf 3178773)) (node (node (lf 85232590831888008332066826) (lf 94565113888808) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166964805) (lf 9150548940839411433544) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 114361557975060) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 1368103) (lf 7379517379178834346028) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 9150621011627589025888) (lf 1712209) (lf 1712209)) (node (lf 909415) (lf 1044939578295517222) (lf 909415) (lf 909415)) (lf 3457393)) (node (node (lf 3288670225) (lf 9150422830154240180278) (lf 3288670225) (lf 3288670225)) (node (lf 119311441764553) (lf 138001058676774) (lf 119311441764553) (lf 119311441764553)) (node (lf 1693419988264583272) (lf 1044957172092174430) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 864793387331960843)))) (node (node (node (node (lf 548875) (lf 1008923970718318603) (lf 548875) (lf 548875)) (node (lf 12349489316) (lf 8265096208204882935862) (lf 12349489316) (lf 12349489316)) (node (lf 1794139) (lf 1130511270421233712) (lf 1794139) (lf 1794139)) (node (lf 2056429) (lf 8781650096957661364312) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 9150449837458353291292) (lf 1543675923) (lf 1543675923)) (node (lf 1153027620231119008) (lf 8043681241621995257920) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345490649) (lf 8560262102494514708488) (lf 141302345490649) (lf 141302345490649)) (lf 3277089)) (node (node (lf 33537050976269) (lf 963875879145439272) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107132035269) (lf 963886875604074580) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498665) (lf 8781370839695903424538) (lf 57731273498665) (lf 57731273498665)) (lf 3473749)) (node (node (lf 12550774955) (lf 864785693569187884) (lf 12550774955) (lf 12550774955)) (node (lf 14698569875) (lf 1130500272888872972) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 7674728336952530599984) (lf 958563) (lf 958563)) (lf 3473789))) (node (node (node (lf 4630618117) (lf 126450951569419) (lf 4630618117) (lf 4630618117)) (node (lf 9076653868811560468630) (lf 8412724203990356328502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 138001864179780) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 1243039678521843716) (lf 8043744272225569259548) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 55531042021381) (lf 8486466149786613104704) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 972854491231715340) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 10625612834976808796176) (lf 1008922871206674472) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99740291233317385788735498) (lf 1117009263874359380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 8560081971703559094304) (lf 136904835915977) (lf 136904835915977)) (lf 3277151)) (node (node (lf 90673421238057828838834188) (lf 8043744281021662281772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106488855) (lf 1130525562327777302) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 127556101013608) (lf 2056371) (lf 2056371)) (lf 963856087935844363))) (node (node (node (lf 9740205152083120300038) (lf 7379472334386467536924) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1414162721943142426) (lf 9150449853951027707962) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832803997) (lf 1130534361910591562) (lf 14832803997) (lf 14832803997)) (lf 3326217)) (node (node (lf 14563942537) (lf 9150611967044938924060) (lf 14563942537) (lf 14563942537)) (node (lf 15369543813) (lf 7896161336625625464904) (lf 15369543813) (lf 15369543813)) (node (lf 59930430971973) (lf 909831587729326092) (lf 59930430971973) (lf 59930430971973)) (lf 3350935)) (node (node (lf 15235063971) (lf 1026943867054456872) (lf 15235063971) (lf 15235063971)) (node (lf 1062970471896088716) (lf 8486511200076538052698) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 893035) (lf 7969786163542802956324) (lf 893035) (lf 893035)) (lf 3424615)) (node (node (lf 1564843) (lf 1026915280154820652) (lf 1564843) (lf 1564843)) (node (lf 66526426882133) (lf 101165808132128) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 1071978769453793374) (lf 7986798679) (lf 7986798679)) (lf 963864884028997643))) (node (node (node (lf 94568470126724) (lf 819740901202378780) (lf 94568470126724) (lf 94568470126724)) (node (lf 105565935583414) (lf 8265123232001670463546) (lf 105565935583414) (lf 105565935583414)) (node (lf 15034212566) (lf 882806691161735176) (lf 15034212566) (lf 15034212566)) (lf 3326229)) (node (node (lf 120409073868947) (lf 981884780365135912) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729796874311) (lf 981894677043822664) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808365639) (lf 118760007204884) (lf 61029808365639) (lf 61029808365639)) (lf 3293511)) (node (node (lf 126456052375714) (lf 8412535047308448284716) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396644407632502259728) (lf 1117018059967381604) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449927759) (lf 936849888971980842) (lf 7449927759) (lf 7449927759)) (lf 3391859)) (node (node (lf 12886352044) (lf 8043645207327418089526) (lf 12886352044) (lf 12886352044)) (node (lf 136904298930391) (lf 1130514568285077542) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956185305) (lf 7969903274725300846660) (lf 141303956185305) (lf 141303956185305)) (lf 1116994970222805003)))) (node (node (node (node (lf 1204357) (lf 1008926169741606923) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 9150539923744552026166) (lf 1499191) (lf 1499191)) (node (lf 12765570287955625001034) (lf 1130525564072607792) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 1941725)) (node (node (lf 1812127763) (lf 8265042150715703230492) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 900825485704495168) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490593) (lf 693631310173995020) (lf 141302345490593) (lf 141302345490593)) (lf 3227943)) (node (node (lf 120957017759898) (lf 105560230330408) (lf 120957017759898) (lf 120957017759898)) (node (lf 128106595131529) (lf 8486484175180238897236) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500754985) (lf 104465953931290) (lf 66527500754985) (lf 66527500754985)) (lf 3490135)) (node (node (lf 26941055131685) (lf 8265042159511796252716) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 137999044263956) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 1071953475719970864) (lf 974931) (lf 974931)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 774704900767809564) (lf 11074084997) (lf 11074084997)) (node (lf 12953526455) (lf 1026920777712959542) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 138003206357080) (lf 6510321749) (lf 6510321749)) (lf 3260675)) (node (node (lf 84023517546408279781031942) (lf 963856089278496796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953940565910847266820) (lf 8412697187890150195264) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7181492323) (lf 6272586616372495335436) (lf 7181492323) (lf 7181492323)) (lf 3309873)) (node (node (lf 15100813469) (lf 1117009263874179112) (lf 15100813469) (lf 15100813469)) (node (lf 14832771275) (lf 9150566962934502342742) (lf 14832771275) (lf 14832771275)) (node (lf 128108541542600) (lf 972878685319921696) (lf 128108541542600) (lf 128108541542600)) (lf 3440993)) (node (node (lf 97318390243469) (lf 963864885371519020) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 1130500273828397082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1126035161941164210) (lf 972885284000301124) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 85769020735495))) (node (node (node (lf 221195) (lf 8412490002516081475612) (lf 221195) (lf 221195)) (node (lf 1126004372998078618) (lf 8265042167208377647162) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338139) (lf 1071978764957499486) (lf 6510338139) (lf 6510338139)) (lf 3260685)) (node (node (lf 118757994446984) (lf 837764092583575592) (lf 118757994446984) (lf 118757994446984)) (node (lf 56630687883331) (lf 8486457146985404858440) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076771388835266596) (lf 7969930265536739541004) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473729)) (node (node (lf 11611185315) (lf 1035953265466703912) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 1026940568922259546) (lf 6376005711) (lf 6376005711)) (node (lf 892973) (lf 882806693175001126) (lf 892973) (lf 892973)) (lf 3441003)) (node (node (lf 1958079) (lf 1116987273641803820) (lf 1958079) (lf 1958079)) (node (lf 53332287332425) (lf 1130525562998865952) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130775) (lf 127556100358214) (lf 16712130775) (lf 16712130775)) (lf 94565113888779))) (node (node (node (lf 9961593097067841011718) (lf 8043618171436002656284) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 175926223011872) (lf 9150566947541339553850) (lf 175926223011872) (lf 175926223011872)) (node (lf 53332690051105) (lf 1071957875511640072) (lf 53332690051105) (lf 53332690051105)) (lf 3277079)) (node (node (lf 981886983818403986) (lf 100062672109608) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 57729259986953) (lf 1008916274808094792) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608643239) (lf 6493992586751244533782) (lf 128108608643239) (lf 128108608643239)) (lf 3162443)) (node (node (lf 26940786663433) (lf 7379535393577343860780) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 1130491476527284232) (lf 5839167571) (lf 5839167571)) (node (lf 7449976881) (lf 8781559999676346351658) (lf 7449976881) (lf 7449976881)) (lf 3408249)) (node (node (lf 3691405331) (lf 864791191127326774) (lf 3691405331) (lf 3691405331)) (node (lf 16711885015) (lf 1071947978631921702) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315186360) (lf 999913472794427462) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 981890277923356683)))) (node (node (node (node (lf 1597587) (lf 1117012562409111559) (lf 1597587) (lf 1597587)) (node (lf 1396180759362191382) (lf 8486466144289054965814) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12765570287405265141786) (lf 16845881528) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 25636552798)) (node (node (lf 12013756563) (lf 9150485866255372320796) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 8265096213702441074752) (lf 13624713411) (lf 13624713411)) (node (lf 141302345441441) (lf 765688905285664780) (lf 141302345441441) (lf 141302345441441)) (lf 3522857)) (node (node (lf 2214846491) (lf 981894675969933352) (lf 2214846491) (lf 2214846491)) (node (lf 128107668906121) (lf 8486511196778003169364) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738633) (lf 936853186433122330) (lf 66527500738633) (lf 66527500738633)) (lf 3359067)) (node (node (lf 33538124898341) (lf 9150485875051465343020) (lf 33538124898341) (lf 33538124898341)) (node (lf 120960776315090) (lf 16845881364) (lf 120960776315090) (lf 120960776315090)) (node (lf 679987) (lf 8560262124484747264048) (lf 679987) (lf 679987)) (lf 3506559))) (node (node (node (lf 13221798021) (lf 954848888546983964) (lf 13221798021) (lf 13221798021)) (node (lf 16711688377) (lf 1116992771199942710) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 1130522266879852612) (lf 15101305051) (lf 15101305051)) (lf 3482023)) (node (node (lf 117659959222418) (lf 8486484144393913319452) (lf 117659959222418) (lf 117659959222418)) (node (lf 15369543875) (lf 8412724209487914467392) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 6493992581253686394892) (lf 15369789635) (lf 15369789635)) (lf 3522871)) (node (node (lf 1335331) (lf 1035945568885194792) (lf 1335331) (lf 1335331)) (node (lf 14832722061) (lf 9150593984532266614870) (lf 14832722061) (lf 14832722061)) (node (lf 59930564976683) (lf 936853186835775520) (lf 59930564976683) (lf 59930564976683)) (lf 3375461)) (node (node (lf 1062946280693907596) (lf 8486484153190006341676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 999917878962176150) (lf 137999044624410) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2023543) (lf 936859785516154954) (lf 2023543) (lf 2023543)) (lf 105557411561483))) (node (node (node (lf 80999653353768227677749252) (lf 7084369465202851627036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094124061) (lf 9150485882748046737466) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 828752500516749320) (lf 6376087639) (lf 6376087639)) (lf 3244303)) (node (node (lf 1269787) (lf 981879282806915112) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 8265105225299742343240) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062977070778040516) (lf 101166210138132) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178821)) (node (node (lf 15369347237) (lf 1117019159478976552) (lf 15369347237) (lf 15369347237)) (node (lf 7449731147) (lf 1117012562409242714) (lf 7449731147) (lf 7449731147)) (node (lf 1941677) (lf 972878685722574886) (lf 1941677) (lf 1941677)) (lf 3285391)) (node (node (lf 35737416605713) (lf 8043618185729653817398) (lf 35737416605713) (lf 35737416605713)) (node (lf 12691792317210438565960) (lf 1130496976098770982) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577650871) (lf 1044949475510779984) (lf 16577650871) (lf 16577650871)) (lf 900819985864507403))) (node (node (node (lf 5435957261) (lf 9150422815860589019164) (lf 5435957261) (lf 5435957261)) (node (lf 106115691389105) (lf 9150593969139103825978) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332555800609) (lf 8560172030501967134728) (lf 53332555800609) (lf 53332555800609)) (lf 3375389)) (node (node (lf 18143888236557) (lf 981886979388424232) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166948361) (lf 9150611991234194735176) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266394278) (lf 8781442895090918227990) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178833)) (node (node (lf 57727649128485) (lf 837764095804915756) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430150867) (lf 138001461084168) (lf 14430150867) (lf 14430150867)) (node (lf 7315726417) (lf 936849889374634032) (lf 7315726417) (lf 7315726417)) (lf 3506553)) (node (node (lf 1466531) (lf 8043681236124437119030) (lf 1466531) (lf 1466531)) (node (lf 136903762026697) (lf 138000118366250) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056411) (lf 1044957166320730182) (lf 2056411) (lf 2056411)) (lf 105560230330375))))) (node (node (node (node (node (lf 548869) (lf 1035944469373550603) (lf 548869) (lf 548869)) (node (lf 12550824099) (lf 9150485880549023481910) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 138001058758704) (lf 16711950553) (lf 16711950553)) (node (lf 761917) (lf 8560262142076933308496) (lf 761917) (lf 761917))) (node (node (lf 5436088337) (lf 8265006121918684200988) (lf 5436088337) (lf 5436088337)) (node (lf 141300197630113) (lf 1116994970223198266) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944727638820388896) (lf 7969930263337716285448) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178785)) (node (node (lf 18143888187405) (lf 1116994970222805032) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745161) (lf 8265105231896812109908) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1044939577221775382) (lf 1908841) (lf 1908841)) (lf 3375445)) (node (node (lf 58827831877675) (lf 8043645201829859950636) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 1130491476795719692) (lf 14430134467) (lf 14430134467)) (node (lf 1657385143260282928) (lf 936853187909517360) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3391869))) (node (node (node (lf 1409359877) (lf 1035953265466703883) (lf 1409359877) (lf 1409359877)) (node (lf 135802505322647) (lf 8486484158687564480566) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675162) (lf 138004280049768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303889002688)) (node (node (lf 1243008891726479364) (lf 8486457122796149047324) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1613893) (lf 8043744292016778559552) (lf 1613893) (lf 1613893)) (node (lf 9445746397715736690848) (lf 76970511728652) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3375405)) (node (node (lf 6375596055) (lf 1117002666804314152) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 7674593220167616217120) (lf 7047028777) (lf 7047028777)) (lf 3539291)) (node (node (lf 90673421238059478307651620) (lf 8486457131592242069548) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232775721043) (lf 138001058545686) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023603) (lf 114361961480272) (lf 2023603) (lf 2023603)) (lf 837755296490422283))) (node (node (node (lf 9740061023700435124228) (lf 85769020833820) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1414163272303001642) (lf 8265006138411358617658) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1843421) (lf 1130517869235929162) (lf 1843421) (lf 1843421)) (lf 3227913)) (node (node (lf 14563860617) (lf 1008892085552283676) (lf 14563860617) (lf 14563860617)) (node (lf 125907571875973) (lf 1035933474525855808) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930430972003) (lf 936849886958714892) (lf 59930430972003) (lf 59930430972003)) (lf 3506491)) (node (node (lf 11208532131) (lf 1035947767908483112) (lf 11208532131) (lf 11208532131)) (node (lf 1062970472298791108) (lf 9150621006130030886998) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13355938164705535279146) (lf 828753601907441700) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3539301)) (node (node (lf 1564849) (lf 1008900881645305900) (lf 1564849) (lf 1564849)) (node (lf 1777753) (lf 1130494776672829472) (lf 1777753) (lf 1777753)) (node (lf 974951) (lf 1044953873154637912) (lf 974951) (lf 974951)) (lf 819749693805658123))) (node (node (node (lf 10537246853) (lf 8264961085922410414108) (lf 10537246853) (lf 10537246853)) (node (lf 12953575611) (lf 8265105217603160948794) (lf 12953575611) (lf 12953575611)) (node (lf 123160269373654) (lf 7674638242969750470664) (lf 123160269373654) (lf 123160269373654)) (lf 3195157)) (node (node (lf 102814874558611) (lf 1116987273641295912) (lf 102814874558611) (lf 102814874558611)) (node (lf 57729259987013) (lf 8265123239698251857992) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 118759604551700) (lf 61029942616135) (lf 61029942616135)) (lf 3211591)) (node (node (lf 56628540153895) (lf 7822239236948668891180) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510223439) (lf 1117015860944126048) (lf 6510223439) (lf 6510223439)) (node (lf 909391) (lf 8781695105466144456742) (lf 909391) (lf 909391)) (lf 3482023)) (node (node (lf 4362477585) (lf 7379562420672666271798) (lf 4362477585) (lf 4362477585)) (node (lf 136903762043093) (lf 138001461329958) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693419988264583256) (lf 1071984267414585448) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 981886979388424203)))) (node (node (node (node (lf 548883) (lf 1035945568885194763) (lf 548883) (lf 548883)) (node (lf 1507506) (lf 8412670160794827784246) (lf 1507506) (lf 1507506)) (node (lf 52233044189211) (lf 138000521019440) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056413) (lf 8781695132953935151192) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 7822320292945868685340) (lf 1812111379) (lf 1812111379)) (node (lf 1153027620231053472) (lf 8265042170506912530496) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025179297) (lf 8560289124092278980616) (lf 123710025179297) (lf 123710025179297)) (lf 3227941)) (node (node (lf 85837127663781805736280076) (lf 981890277923356712) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912455598217) (lf 9150548947436481200212) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032807) (lf 828753601236353050) (lf 8121032807) (lf 8121032807)) (lf 3490133)) (node (node (lf 102815948431523) (lf 9150449846254446313516) (lf 102815948431523) (lf 102815948431523)) (node (lf 1744981) (lf 138001461116940) (lf 1744981) (lf 1744981)) (node (lf 958547) (lf 936845484885590064) (lf 958547) (lf 958547)) (lf 3506557))) (node (node (node (lf 2483200005) (lf 1117019159478976523) (lf 2483200005) (lf 2483200005)) (node (lf 12953526455) (lf 8486511180285328752694) (lf 12953526455) (lf 12953526455)) (node (lf 6510321755) (lf 16845881414) (lf 6510321755) (lf 6510321755)) (lf 3219847)) (node (node (lf 1237015) (lf 8265105201110486532124) (lf 1237015) (lf 1237015)) (node (lf 11953868501719538221060) (lf 963875880487796800) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181475939) (lf 999876089398591500) (lf 7181475939) (lf 7181475939)) (lf 3506477)) (node (node (lf 10625756950164884652048) (lf 1026937269984591912) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14698504387) (lf 8412697199984778100822) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899593) (lf 8781442900588476366880) (lf 136904835899593) (lf 136904835899593)) (lf 3318163)) (node (node (lf 90673421238059478307602444) (lf 8265105209906579554348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641470535) (lf 1130491477735243802) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859795) (lf 130854635896942) (lf 1859795) (lf 1859795)) (lf 981870486713761803))) (node (node (node (lf 13490004101) (lf 7822194192156302082076) (lf 13490004101) (lf 13490004101)) (node (lf 105015911276699) (lf 7822320309438543102010) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810589) (lf 1130522267685158992) (lf 1810589) (lf 1810589)) (lf 3178765)) (node (node (lf 14564139169) (lf 1035913683316555804) (lf 14564139169) (lf 14564139169)) (node (lf 125908377182341) (lf 8043735289215570313288) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 1044939576550686732) (lf 57731139018789) (lf 57731139018789)) (lf 3375425)) (node (node (lf 1351717) (lf 1035951066443415592) (lf 1351717) (lf 1351717)) (node (lf 1062970472298741900) (lf 1008926170412744794) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7315742821) (lf 828755801064947750) (lf 7315742821) (lf 7315742821)) (lf 3457383)) (node (node (lf 1958059) (lf 9150611975841031946284) (lf 1958059) (lf 1958059)) (node (lf 53332287348809) (lf 138001461280800) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798647) (lf 1071984267011932264) (lf 7986798647) (lf 7986798647)) (lf 981879282806915083))) (node (node (node (lf 253969) (lf 9150404801462079504412) (lf 253969) (lf 253969)) (node (lf 1581121) (lf 8412697184591615311930) (lf 1581121) (lf 1581121)) (node (lf 14967062742) (lf 101164197134344) (lf 14967062742) (lf 14967062742)) (lf 3162391)) (node (node (lf 102265051635858) (lf 1008906378532012072) (lf 102265051635858) (lf 102265051635858)) (node (lf 44535120453641) (lf 9150566955237920948296) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 127556100358164) (lf 61029808136231) (lf 61029808136231)) (lf 3342663)) (node (node (lf 26940786663461) (lf 8486322023603420708908) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101206729) (lf 1117019159479009382) (lf 15101206729) (lf 15101206729)) (node (lf 1958118) (lf 936853187506864170) (lf 1958118) (lf 1958118)) (lf 3506547)) (node (node (lf 1466419) (lf 8265006136212335362102) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 1130517866820010022) (lf 15101272279) (lf 15101272279)) (node (lf 141303956185273) (lf 7969930296323065118788) (lf 141303956185273) (lf 141303956185273)) (lf 900825483422728203)))) (node (node (node (node (lf 1335429) (lf 1026940568519524363) (lf 1335429) (lf 1335429)) (node (lf 1396146124410372118) (lf 8043744286519220420662) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 12765570287955625000986) (lf 1044931878425788464) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 140754267504860)) (node (node (lf 10403111059) (lf 8412616103305648078876) (lf 10403111059) (lf 10403111059)) (node (lf 5033730115) (lf 9150485886046581620800) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961617) (lf 720652908340871180) (lf 123709890961617) (lf 123709890961617)) (lf 3309863)) (node (node (lf 990879889489084556) (lf 1116998268757737512) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128107668971721) (lf 981901274113589332) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121032805) (lf 936849887898239002) (lf 8121032805) (lf 8121032805)) (lf 3178841)) (node (node (lf 33538393350187) (lf 8412616112101741101100) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400632900) (lf 137999446966292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 7969903263730184568880) (lf 974899) (lf 974899)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 819740897712603164) (lf 13221568645) (lf 13221568645)) (node (lf 136902151184567) (lf 9150611981338590085174) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 138003609010270) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 14429642899) (lf 9150548916650155622428) (lf 14429642899) (lf 14429642899)) (node (lf 13490495683) (lf 8486484164185122619456) (lf 13490495683) (lf 13490495683)) (node (lf 6913024067) (lf 828747003226963980) (lf 6913024067) (lf 6913024067)) (lf 3359031)) (node (node (lf 123708011454621) (lf 981902372551442472) (lf 123708011454621) (lf 123708011454621)) (node (lf 15906513099) (lf 8412724221582542372950) (lf 15906513099) (lf 15906513099)) (node (lf 136355080093896) (lf 999900283084193824) (lf 136355080093896) (lf 136355080093896)) (lf 3490145)) (node (node (lf 130303739076749) (lf 9150548925446248644652) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151126) (lf 138001058578458) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991349) (lf 1044942878038360132) (lf 991349) (lf 991349)) (lf 85769020735499))) (node (node (node (lf 352267) (lf 774704904928591900) (lf 352267) (lf 352267)) (node (lf 1126002723126591642) (lf 8412616119798322495546) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338135) (lf 1130534363252768862) (lf 6510338135) (lf 6510338135)) (lf 3326221)) (node (node (lf 118759605141654) (lf 900814488306286632) (lf 118759605141654) (lf 118759605141654)) (node (lf 98530627489893313900199942) (lf 954873079279550536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304034852) (lf 101165404733460) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3506497)) (node (node (lf 125905692565667) (lf 125351439925288) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 9150612001129799385178) (lf 7449747535) (lf 7449747535)) (node (lf 7315693613) (lf 101166210400294) (lf 7315693613) (lf 7315693613)) (lf 3457387)) (node (node (lf 1450033) (lf 7084387493895012302902) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 1130496975964553252) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 130854635290694) (lf 16712130743) (lf 16712130743)) (lf 1116987273641295883))) (node (node (node (lf 1140957193) (lf 8264979100320919928860) (lf 1140957193) (lf 1140957193)) (node (lf 1441187618913386528) (lf 8412724206189379584058) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690018385) (lf 1044939576282251272) (lf 53332690018385) (lf 53332690018385)) (lf 3195163)) (node (node (lf 119859250946194) (lf 1116992771199516712) (lf 119859250946194) (lf 119859250946194)) (node (lf 48933703852101) (lf 9150593976835685220424) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777063) (lf 828753600967917590) (lf 131407277777063) (lf 131407277777063)) (lf 3195211)) (node (node (lf 57727649128487) (lf 8043618180232095678508) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107603027) (lf 1130494775062216712) (lf 6107603027) (lf 6107603027)) (node (lf 7449944145) (lf 7969930282029413957674) (lf 7449944145) (lf 7449944145)) (lf 3424633)) (node (node (lf 3959840787) (lf 9150449851752004452406) (lf 3959840787) (lf 3959840787)) (node (lf 123709622493385) (lf 1130500274902138922) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153058410315055288) (lf 1044949469739221062) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 1008911876090232843)))) (node (node (node (node (lf 1597603) (lf 1117012562409111563) (lf 1597603) (lf 1597603)) (node (lf 11437512780695877238806) (lf 963870382929657910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 16845832262) (lf 122610245066907) (lf 122610245066907)) (lf 25636487262)) (node (node (lf 14161240211) (lf 7896161312436369653788) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 8412670166292385923136) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005191888) (lf 792710503452540940) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162411)) (node (node (lf 2214846487) (lf 1008916274136809512) (lf 2214846487) (lf 2214846487)) (node (lf 1044953874766045380) (lf 1008922871877861460) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66527500738601) (lf 972881983452151834) (lf 66527500738601) (lf 66527500738601)) (lf 3391835)) (node (node (lf 24741897609229) (lf 7896161321232462676012) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761551708356) (lf 138003205521428) (lf 118761551708356) (lf 118761551708356)) (node (lf 13651122103079349665842) (lf 8781623053369664536624) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 3539327))) (node (node (node (lf 73735) (lf 981870486713860124) (lf 73735) (lf 73735)) (node (lf 2039993) (lf 7379562422871689527354) (lf 2039993) (lf 2039993)) (node (lf 14832853205) (lf 138002265882694) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 10805764233) (lf 981870487788011548) (lf 10805764233) (lf 10805764233)) (node (lf 125908377182403) (lf 1008911876761583680) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 828753600296828940) (lf 15369789603) (lf 15369789603)) (lf 3359035)) (node (node (lf 2617548835) (lf 117654858416168) (lf 2617548835) (lf 2617548835)) (node (lf 15906463885) (lf 8486529212276024311894) (lf 15906463885) (lf 15906463885)) (node (lf 61030076604459) (lf 972881983854805024) (lf 61030076604459) (lf 61030076604459)) (lf 3391845)) (node (node (lf 1062944631225090188) (lf 981879283881033772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 1130514567479771162) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991351) (lf 972891881070067792) (lf 991351) (lf 991351)) (lf 126450682626059))) (node (node (node (lf 9887580933094851559428) (lf 7379517370382741323804) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362575917) (lf 8043735281518988918842) (lf 4362575917) (lf 4362575917)) (node (lf 6376087631) (lf 828753600028393480) (lf 6376087631) (lf 6376087631)) (lf 3260687)) (node (node (lf 32437539397651) (lf 1008900880973791272) (lf 32437539397651) (lf 32437539397651)) (node (lf 98531217821735768159698950) (lf 8412679177889687191624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062977070778040484) (lf 101166881308692) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3195205)) (node (node (lf 125905692565637) (lf 136347495776296) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 1026943867457142880) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 999900283486847014) (lf 1957999) (lf 1957999)) (lf 3375473)) (node (node (lf 4362477613) (lf 8264979114614571089974) (lf 4362477613) (lf 4362477613)) (node (lf 12691900403601495457864) (lf 792724801734443046) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1117028512710705334) (lf 1071971073275052112) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1008906378532012043))) (node (node (node (lf 2214731785) (lf 7379562406379015110684) (lf 2214731785) (lf 2214731785)) (node (lf 106115691389089) (lf 1026922976736215098) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332287299617) (lf 936823494653034504) (lf 53332287299617) (lf 53332287299617)) (lf 3391773)) (node (node (lf 33537319477275) (lf 1008908577555300392) (lf 33537319477275) (lf 33537319477275)) (node (lf 57729259970569) (lf 1035937872572366920) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071984270166999206) (lf 104465953898518) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211601)) (node (node (lf 57727649128457) (lf 9150422824656682041388) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698586323) (lf 137997836664840) (lf 14698586323) (lf 14698586323)) (node (lf 7315529777) (lf 972878686393663536) (lf 7315529777) (lf 7315529777)) (lf 3539321)) (node (node (lf 1466515) (lf 8265042165009354391606) (lf 1466515) (lf 1466515)) (node (lf 14564368585) (lf 1130514568553513002) (lf 14564368585) (lf 14564368585)) (node (lf 2056379) (lf 1071978764487606342) (lf 2056379) (lf 2056379)) (lf 105560230330379))))) (node (node (node (node (node (lf 155659) (lf 116555346771979) (lf 155659) (lf 155659)) (node (lf 12550824083) (lf 7896161326730020814902) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 104465416757296) (lf 16711885001) (lf 16711885001)) (node (lf 1711431637323710524) (lf 8560289163674697580624) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5436219409) (lf 8412580074508629049372) (lf 5436219409) (lf 5436219409)) (node (lf 869299194036617376) (lf 7822320312737077985344) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212113) (lf 8191291192222633558024) (lf 123710025212113) (lf 123710025212113)) (lf 3211553)) (node (node (lf 33537319477269) (lf 900825483422728232) (lf 33537319477269) (lf 33537319477269)) (node (lf 99135754527527676485877828) (lf 8412679184486756958292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274597) (lf 1071961174986047510) (lf 7047274597) (lf 7047274597)) (lf 3391829)) (node (node (lf 10994520700901422022666) (lf 8265006130714777223212) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14430134419) (lf 1130493675819008012) (lf 14430134419) (lf 14430134419)) (node (lf 1657384043480219696) (lf 1071961176730878000) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 125351439925259) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925142) (lf 981884781439172662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 130854232694894) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162371)) (node (node (lf 10182981046450943836164) (lf 954848890023739420) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042021443) (lf 8265105220901695832128) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746396616225063072) (lf 909804095509004300) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3391789)) (node (node (lf 1318945) (lf 963886874261880872) (lf 1318945) (lf 1318945)) (node (lf 12175256455500754599946) (lf 1035944469642133588) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835916005) (lf 828759099197227040) (lf 136904835916005) (lf 136904835916005)) (lf 3178845)) (node (node (lf 90673421184014633310388236) (lf 954857686116761644) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232775721031) (lf 138001461198870) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 118760007991384) (lf 2056419) (lf 2056419)) (lf 864776894657298443))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548240924) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1414163272303001626) (lf 8412580091001303466042) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101304989) (lf 1130522267282505802) (lf 15101304989) (lf 15101304989)) (lf 3260681)) (node (node (lf 14564139159) (lf 9150593952646429409308) (lf 14564139159) (lf 14564139159)) (node (lf 15369674949) (lf 9150620994035402981440) (lf 15369674949) (lf 15369674949)) (node (lf 57731139264581) (lf 972878683977744396) (lf 57731139264581) (lf 57731139264581)) (lf 3522875)) (node (node (lf 11476967587) (lf 119853881704488) (lf 11476967587) (lf 11476967587)) (node (lf 990906280788394124) (lf 1117010363385987158) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13355929156955920744490) (lf 828759099465662500) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3359079)) (node (node (lf 1958065) (lf 9150593961442522431532) (lf 1958065) (lf 1958065)) (node (lf 53332287348821) (lf 1130496975696117792) (lf 53332287348821) (lf 53332287348821)) (node (lf 974935) (lf 1071975470918910040) (lf 974935) (lf 974935)) (lf 837764092583575563))) (node (node (node (lf 11610988677) (lf 8412535038512355262492) (lf 11610988677) (lf 11610988677)) (node (lf 12953575607) (lf 963872581952913466) (lf 12953575607) (lf 12953575607)) (node (lf 123160269373654) (lf 8560081958509419560968) (lf 123160269373654) (lf 123160269373654)) (lf 3227925)) (node (node (lf 120407060603027) (lf 900819985864507432) (lf 120407060603027) (lf 120407060603027)) (node (lf 40136939708425) (lf 8412697192288196706376) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 130854232637460) (lf 61029942616103) (lf 61029942616103)) (lf 3227975)) (node (node (lf 10847144904496058220550) (lf 8043600165833586163756) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6510223433) (lf 1035953265735155812) (lf 6510223433) (lf 6510223433)) (node (lf 7449960551) (lf 855780697632538666) (lf 7449960551) (lf 7449960551)) (lf 3539313)) (node (node (lf 11215908654132547092496) (lf 7822284278442500816950) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14564384981) (lf 1130511269750145062) (lf 14564384981) (lf 14564384981)) (node (lf 1693419988130267224) (lf 936856480001867844) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1035930175722176523)))) (node (node (node (node (lf 548899) (lf 117654858416139) (lf 548899) (lf 548899)) (node (lf 1458340) (lf 8486457137089800208438) (lf 1458340) (lf 1458340)) (node (lf 52232909905947) (lf 1130514568956166192) (lf 52232909905947) (lf 52232909905947)) (lf 2105581)) (node (node (lf 3422724115) (lf 7896107269240841109532) (lf 3422724115) (lf 3422724115)) (node (lf 1153027619828400288) (lf 8412616123096857378880) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345490641) (lf 8781695088973470040072) (lf 141302345490641) (lf 141302345490641)) (lf 3162407)) (node (node (lf 88521223397517) (lf 1026926274868150312) (lf 88521223397517) (lf 88521223397517)) (node (lf 128107668906181) (lf 8265123246295321624660) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274569) (lf 8781415875692177211418) (lf 7047274569) (lf 7047274569)) (lf 3359063)) (node (node (lf 102266125508770) (lf 7822320301741961707564) (lf 102266125508770) (lf 102266125508770)) (node (lf 51132995625029) (lf 1130514566540247052) (lf 51132995625029) (lf 51132995625029)) (node (lf 958515) (lf 972874282441424944) (lf 958515) (lf 958515)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 136347495776263) (lf 4630683653) (lf 4630683653)) (node (lf 1515703) (lf 1008906379203444790) (lf 1515703) (lf 1515703)) (node (lf 6241869909) (lf 138002266832970) (lf 6241869909) (lf 6241869909)) (lf 3227907)) (node (node (lf 10256632915856606773254) (lf 8412679153700431380508) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11953940559313576148996) (lf 9150548936441364922432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778806339) (lf 1044912086343385100) (lf 6778806339) (lf 6778806339)) (lf 3522861)) (node (node (lf 10625756967207516225552) (lf 1035944469373550632) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14631395522) (lf 8486484176279750525014) (lf 14631395522) (lf 14631395522)) (node (lf 1117020816129425608) (lf 104465953980448) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375457)) (node (node (lf 97318390292621) (lf 8412679162496524402732) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1130494776270176282) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 107764488126532) (lf 1859763) (lf 1859763)) (lf 1008892084880637963))) (node (node (node (lf 13422895236) (lf 8043555121041219354652) (lf 13422895236) (lf 13422895236)) (node (lf 105015911211163) (lf 7896107285733515526202) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1130525566220091472) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 14564139145) (lf 9150620974244193681436) (lf 14564139145) (lf 14564139145)) (node (lf 8412670170696942895236) (lf 8265096218100487585864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280644) (lf 7969876222341210996748) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 55528357437477) (lf 123152416636968) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 9150593986731289870426) (lf 5436465227) (lf 5436465227)) (node (lf 7315742765) (lf 828759099599880230) (lf 7315742765) (lf 7315742765)) (lf 3359083)) (node (node (lf 1564839) (lf 1035922479409578028) (lf 1564839) (lf 1564839)) (node (lf 66526963769431) (lf 137999447277600) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 936856487383924804) (lf 7986667575) (lf 7986667575)) (lf 1008900880973791243))) (node (node (node (lf 647185) (lf 7379535384781250838556) (lf 647185) (lf 647185)) (node (lf 35738221944865) (lf 8486484160886587736122) (lf 35738221944865) (lf 35738221944865)) (node (lf 1843297) (lf 936849886690279432) (lf 1843297) (lf 1843297)) (lf 3211543)) (node (node (lf 119857237680274) (lf 1026920777309929512) (lf 119857237680274) (lf 119857237680274)) (node (lf 57730333745223) (lf 8412724213885960978504) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798918) (lf 1044949469739221012) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408201)) (node (node (lf 22542605918217) (lf 819749697295401004) (lf 22542605918217) (lf 22542605918217)) (node (lf 15034097864) (lf 16845881461) (lf 15034097864) (lf 15034097864)) (node (lf 7449976937) (lf 999903582290165802) (lf 7449976937) (lf 7449976937)) (lf 3252619)) (node (node (lf 3959873587) (lf 8412580088802280210486) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043081) (lf 1130522264866586662) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 8560226106682844512324) (lf 136904835801273) (lf 136904835801273)) (lf 954868679756480523)))) (node (node (node (node (lf 1597573) (lf 1035947767908483083) (lf 1597573) (lf 1597573)) (node (lf 1396180759362289702) (lf 8265105215404137693238) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12765570287955624935450) (lf 1071953476190060592) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 210014640652382)) (node (node (lf 12013723795) (lf 8486403079600620503068) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 7896161332227578953792) (lf 5033746499) (lf 5033746499)) (node (lf 141302345441489) (lf 738667307118788620) (lf 141302345441489) (lf 141302345441489)) (lf 3326247)) (node (node (lf 120956816408716) (lf 954873077803057192) (lf 120956816408716) (lf 120956816408716)) (node (lf 119311039013001) (lf 9150566961834990714964) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258185) (lf 972878684917268506) (lf 7047258185) (lf 7047258185)) (lf 3227993)) (node (node (lf 26941055131661) (lf 8486403088396713525292) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632852) (lf 137999849668628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 8560226095687728234544) (lf 811091) (lf 811091)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 837755296490520604) (lf 11074117765) (lf 11074117765)) (node (lf 16711622839) (lf 1035927976967716918) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 138004280098920) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 14429905047) (lf 8265123215508996046876) (lf 14429905047) (lf 14429905047)) (node (lf 125907571876035) (lf 981890278997311552) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913024035) (lf 855768600991186956) (lf 6913024035) (lf 6913024035)) (lf 3408183)) (node (node (lf 15101075617) (lf 1008923970718318632) (lf 15101075617) (lf 15101075617)) (node (lf 14027415693) (lf 8486511197877514797142) (lf 14027415693) (lf 14027415693)) (node (lf 136355080077512) (lf 1044936279357980704) (lf 136355080077512) (lf 136355080077512)) (lf 3514795)) (node (node (lf 792728653582860428) (lf 8265123224305089069100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881943) (lf 138001461231642) (lf 122610110881943) (lf 122610110881943)) (node (lf 958565) (lf 114361557975110) (lf 958565) (lf 958565)) (lf 1116978477548142603))) (node (node (node (lf 614411) (lf 9150359765465805717532) (lf 614411) (lf 614411)) (node (lf 4362575931) (lf 8486403096093294919738) (lf 4362575931) (lf 4362575931)) (node (lf 6510338127) (lf 630578715964833800) (lf 6510338127) (lf 6510338127)) (lf 3162383)) (node (node (lf 118759605059720) (lf 954857684640038952) (lf 118759605059720) (lf 118759605059720)) (node (lf 98531217785703672605851654) (lf 9150539933640156676168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 101165807435796) (lf 130307766132901) (lf 130307766132901)) (lf 3522881)) (node (node (lf 15369281699) (lf 1117018059967332392) (lf 15369281699) (lf 15369281699)) (node (lf 5302214727) (lf 1035947768177016922) (lf 5302214727) (lf 5302214727)) (node (lf 1941733) (lf 909828290939273254) (lf 1941733) (lf 1941733)) (lf 3506539)) (node (node (lf 35737416605737) (lf 7379535399074901999670) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 792723702222815268) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 972891881472720976) (lf 16577781975) (lf 16577781975)) (lf 864791188308672523))) (node (node (node (lf 2214731789) (lf 8412553052910864777244) (lf 2214731789) (lf 2214731789)) (node (lf 175926222913568) (lf 8486511182484352008250) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 882780298453483528) (lf 53332690018337) (lf 53332690018337)) (lf 3244315)) (node (node (lf 1286173) (lf 900822184887795752) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 8486529204579442917448) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805324288167) (lf 828759098526138390) (lf 135805324288167) (lf 135805324288167)) (lf 3244363)) (node (node (lf 57727112241161) (lf 8264979109117012951084) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107619411) (lf 1130496974085505032) (lf 6107619411) (lf 6107619411)) (node (lf 7449944113) (lf 8560226092389193351210) (lf 7449944113) (lf 7449944113)) (lf 3449251)) (node (node (lf 1499315) (lf 7822320307239519846454) (lf 1499315) (lf 1499315)) (node (lf 136904298930389) (lf 138001461362730) (lf 136904298930389) (lf 136904298930389)) (node (lf 1121531562716496056) (lf 1044953867785797702) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1026926274868150283)))) (node (node (node (node (lf 106663500726404) (lf 1035951066443415563) (lf 106663500726404) (lf 106663500726404)) (node (lf 105015777091735) (lf 9150548930943806783542) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 114361558278224) (lf 122610245001371) (lf 122610245001371)) (lf 17249018081)) (node (node (lf 945853788618670227) (lf 8043735265026314502172) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 15235326147) (lf 8486457142587358347328) (lf 15235326147) (lf 15235326147)) (node (lf 8302034753247350751392) (lf 101164465160204) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195179)) (node (node (lf 6375612447) (lf 1026930672914726952) (lf 6375612447) (lf 6375612447)) (node (lf 972891882211803272) (lf 9150593983432754987092) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 57731139051561) (lf 1044939577490210842) (lf 57731139051561) (lf 57731139051561)) (lf 3440987)) (node (node (lf 33538393350181) (lf 8043735273822407524396) (lf 33538393350181) (lf 33538393350181)) (node (lf 120960574963908) (lf 138003608223764) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056439) (lf 8781695110963702595632) (lf 2056439) (lf 2056439)) (lf 85764591550475))) (node (node (node (lf 188423) (lf 1008892084880736284) (lf 188423) (lf 188423)) (node (lf 16711688377) (lf 7822284280641524072506) (lf 16711688377) (lf 16711688377)) (node (lf 1810651) (lf 138002668585030) (lf 1810651) (lf 1810651)) (lf 3383707)) (node (node (lf 12416458903) (lf 9150566931048665137180) (lf 12416458903) (lf 12416458903)) (node (lf 14295834821) (lf 9150593972437638709312) (lf 14295834821) (lf 14295834821)) (node (lf 15504007363) (lf 855777397084340236) (lf 15504007363) (lf 15504007363)) (lf 3391803)) (node (node (lf 2885984291) (lf 1117010363385823272) (lf 2885984291) (lf 2885984291)) (node (lf 14027366541) (lf 1026938369899003990) (lf 14027366541) (lf 14027366541)) (node (lf 58830516477995) (lf 999903581619077152) (lf 58830516477995) (lf 58830516477995)) (lf 3424613)) (node (node (lf 1062946280693858444) (lf 9150566939844758159404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108004270019068054) (lf 1130517866014703642) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147495) (lf 1044949475108126800) (lf 8121147495) (lf 8121147495)) (lf 7113867271))) (node (node (node (lf 9887652990688889487364) (lf 7822239228152575868956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362575901) (lf 8265096210403906191418) (lf 4362575901) (lf 4362575901)) (node (lf 6376087583) (lf 828759097586614280) (lf 6376087583) (lf 6376087583)) (lf 3293455)) (node (node (lf 50031738724379) (lf 1026915279751708712) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 8486466154184659615816) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 104465416192020) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227973)) (node (node (lf 15369281669) (lf 6863008545114027376684) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 9150612004428334268512) (lf 7449731143) (lf 7449731143)) (node (lf 7449960551) (lf 1044936279760633894) (lf 7449960551) (lf 7449960551)) (lf 3408241)) (node (node (lf 3288702993) (lf 8412553067204515938358) (lf 3288702993) (lf 3288702993)) (node (lf 12691900407449987481672) (lf 1130500274633703462) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2039929) (lf 999917877283504216) (lf 2039929) (lf 2039929)) (lf 100062672109579))) (node (node (node (lf 3288473609) (lf 7822284264148849655836) (lf 3288473609) (lf 3288473609)) (node (lf 106115691323553) (lf 9150611983537613340730) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 972852292208869384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473693)) (node (node (lf 51129505521691) (lf 1026922976333217832) (lf 51129505521691) (lf 51129505521691)) (node (lf 57730333810761) (lf 9150620998433449492552) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108013067185963174) (lf 936849887629803542) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3244369)) (node (node (lf 10920940892388331929636) (lf 7379562415175108132908) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14295916739) (lf 1130531058946473992) (lf 14295916739) (lf 14295916739)) (node (lf 7047094321) (lf 1044936280431722544) (lf 7047094321) (lf 7047094321)) (lf 3187075)) (node (node (lf 12550856883) (lf 8412616117599299239990) (lf 12550856883) (lf 12550856883)) (node (lf 16711885013) (lf 1130517867088445482) (lf 16711885013) (lf 16711885013)) (node (lf 958557) (lf 1071984262045827142) (lf 958557) (lf 958557)) (lf 1116998268757737483))))))
set_option maxRecDepth 524288 in
private def p30980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc76d864d08622114030806917192eb61388e9f0d792ea62e384550c352e8e617835b18712e7e2848e42973b00945cd4b9783de091a5cac7930f223ac2332c6650f02190a5bcc1d318522de42b088e297272ec429e8bbc96f3074c0e78c2916e62f8c0b6817302ea2f645bc8c251e2230825c2c0e108be2f025c1cb8517262e0407c8b829727041407d8b92970b2e545d6810117092e1e5e8811d17512df65e3811b023a2ec47698ba296ef06240398ef50d3d1a763bf869c96e717f41178ee48ad715ac5c38b888c630104039865b0c621a4c2b18f1696e31dbc349456b8342065c5ea421f8bfa087c768826b04da072c2b580c31e7515ae7698f070ad62f1c7698bb10186031c5bb8b9916fa2dd4322c6890c531dbc322456b9da618a40618b710ad62e4c7738b748c53030c063856b0c5219043428b7d16e62dd45ca4b7d8bf604ac09780f908de2e742348477173d15ae02086570d1e01cc1af8b7d02e615ac78b4b75808205cc79b46719852073c2fe8f451e7a3d0c3388ed3043e3b445d7826b178a09b408d80c316ea2e5c01e80f91ddd19c60e78f431e7a30a42fd8ba10ce204740928bc517e2393c2bc8bec9e8701540e58bda9e7b020c7a18bc48ce3073c5d08f3d007e30a47a285fd00e6195c32d86290c621a143388f47178a09f41358213015d3d1e79e803f0bfa17ec05780b104260e8c135826d025e11bc233845517e13d161af8be8816700fc0398f0d01653d0e03f80c916e93cf604480931e793d0604380729e7f1e4c35e4f3d9d762eba79dc08300fe2dca79cc56315892e1e0c98b869e6f00940224c3d97d613b461e4f358f02193a799cbaf09da2eea722c59d0c0e39143b44f318c363cbe3038e450f2118fe31f87910c353cb6716873a9dbf167476f873a9e5700dc035469180aa01040a08f1703121a443c0869e9e173c2c3494f2980823c5a793c07300ba195c3bf864c9e4b00c40354f238bfa15845404f218c1a00c408b4f0986b60d7c61e46378dda01cc31b86608c6b1a3c34a86290c6a19043758f089e3f18c478ec65b00e53c6e03986570cb618a431886410dce3c2678480489e331dbc3734c238d2a1cb43754bd397a63b446114f178282059a78aceff17913c4e1af8c0c9e2300cc72d4c218af23082787c76f0ce13c363388f0b8ede196a359c6350d652eae090812317553c2600282d69e0f014c02a8bb09e0b1dfc336462d807e18b2765c04500e63b2c32046798eb619e2781c5fd030a159c4804f0187262c1277fc10f1dd93bf62d5820c9df71dfc34746758f0219d277cc60b039606ea371c77f0dc53bde1a88043024601cc32b865b0c5218c437d86e706d6114416a4ef58f021962779c6291de31a140964eef825601cc76586849ddb17f42fd80f09dd70714147462d812601cc32b86590cb618a431686310d0a19d4338812d01c611440584ee98cda3b9e3bf86409dcb08e41354ee38d0e3b863c0866498533b8411c8c289dc317f4135822f18513b7e3c987689dbb18d434a4edb84ae181a76cc7951daf1e1c3a84ed58d2a01cc31a865e9da717f42fd8ecc9da317f410f827d04d53b3e32886310cce0292766c09501e91ac60f380730d623b2e3bf86569d930d746214ec787da0ef2762c7990ec7160c31dc63b0ec53b0e2de86191c5e1782760c03506193afe30685a905860e6275ec36306893aee2fe85fb01e938ce2de8e329d730afc35dc449073118f631e86ba9d6f14ac2f84eb58d9a09ca759c0b704513ac62de861a9d033a0435e46398eea18e4757c6d104e13ab62e582d107653aae0fb820c9d53175411885f49d4f175431082350be93a9636a82729d4702dc1df4ea19cc6007a74fc63f0d993a761bd83e507353a6e2e4861a9d3309cc10c86cd0d6b1e4c35a4e9783f23a5611e820c9d270dec1f38e9188960e6a747c38307ce10f41cd4e8d84720832745c1f904193a262da85e49d0f10fc30a4e858ba60fcc741c621047617d2384c7770e111b1639187370d891c6e3c9871a9d031e4c3b84e7f8c721ae410c470f8f261c3a73ec5a71c9139ee30b85811cf31e443c9875c9cef11fc73ac7750eee1cca739c4db0c260e62738c5c9042d39be2dc83c906e60e52642c2530396095263fce6f190a0bac63f45f98c3e17e2737ce6d19120bbc63e42558bfa0952736c2ff05d2320a735c6e90ce71d6c3394e6983f2082a733c5b709aa3996303873f0eee1e22731c149029616ca730c6210bf1397e2e885f69cbb11141a64e5b8632013a72cc55b0c29395e29b85330ba217d430485b29cab0c4c0274e538efe1bea728c59f077a39421e0c3c10b460eea243c48f090e1852728c5fd14cd0c36186804e9c9f12442344e4d8c0e09c43c287870d9d392e0af8157003d392622686149c8f181c38d8e458f261e0a721c5b50bc61344720c7730e7b1e1c39e4e3f834a181c35587650f1538f62d48e3b8ab638e622286149c6f16c41064e35885a1052719c5e31c631864717c7711c5b1e4c3c84e2b8c3e08dc714c4050be9389e04e80ee9c4b16b42d184ff1c47074427c4e218b6a170c2f24e1f86fe0e0400f4e1d8aa607742c34e1b83de386612b82449c2f10b422883770825385670a83cf07a22a3270aca8907b22a9a709ce1313f20f6450b4e13879e0f444fe4e1183ba154c0d24e0f82ca05fa2f0c5b50bc1) (ReplayFast.packedGroup 6 0xb6e1af85fb08da0e8c234803d170a0a4414b8c0b187a2e4416d4c0b8bf60cba5c2c35f0bf611b41d18469007a0b5416e82f109da2e125fdc1c718722fec27681c517c92fee01e86310bf611a423781c718720bb4600835f0b3e169c281805317f63c8a600c35f1ca52ffe37d836a97f703840394bf18af230325f7c1cf0af230225f3cf2309da15e45ef4bc98bf62f247278c1097a70bc41738c3a97570be41b54b9185e20bb4623848918891d463a8878717131e5430b4b8597de12245f6463198162e243188c4117e22e4461a8b851756046c5e94b8598aa2e141af8053007a05040e284ed17ce3b525c8c07501022e425f8cb891802072c61a4be782e6304a318cb890c6201fc60981c5186918c66058b8918aa31241ad8c350396300429e8631170b073c5f8463198162e2462a81cb1802014c06d85fd038a304c0b98631170a240a5c4cbe7171201d404081cf17fd2e265c48c0b17ce3b240918053007a01cc32b877f0c9a1bec77b81cf181230b45fd8c4b17fd3bde0e18be69897065c02f4be798962f9c03f807501022ffc0e28f1e97cf302c6258b89187217ec197829b05223b240918053007a01cc32d876f0dce3c2c0e28ef717ce13b43384f0b981630e401e8c2d17ca3c2c61546718ce22f8a77bcc3917d23cec6064bfb85da3d325c4cb890392073c5fb4b89981630e46258ec90246014c2fd8b89039607041978c2d17ca302414d84ed00fe05cc7a88c2a97132fdc5fd8c4b0bf60714197829105363bdc5c44f1f97160cdc608405f8046017a625c41118163b24091805318963c7c5fe8c2f039e07147a78f529e3f104478f4f4f80fe3d3a7a9cbeb181e3cee0b986309e3f072c6174c0b98163cea627c03d05da0b5a605c0530bf6048c20881c703a2074c0e68f5317ee30b46178c0906620cbc03f829117ce2fe6271856c97cf00f41ae8f1f17cd2e2e03f807517152f9e01e86e70d260b5c1738be7181605040b981669713048c029803d17122fd45fd8bdb17f201d4011835d02e6313a7a9c1d3082217ec6168c2f18620cbc1488ef6989f0b9c62780729ea30b9c78d4f4f838a303a7a6c45306d53cee0e98c349def014c04082ed1ded313e32d86290091126624c836e97232e4419b8c4e97ff30d46188b8d08223cea5c4cc0117122ffc208833717f93d2e33080729e9300f40584b939d6a2e4c5e1432b8a7a0caa61ccc2918713d1e31486fe9e3700f478d4f099e12310c1ab8c4a9e8707245fb4f3d8cae01ca79dc337185d3c1e7838bb102823b52785c4ed1e153b5676a81669e6f1e1c3b5859c9e170b9c16b4ec986c23b2277ecf0b02d11b7e3b786de8ddb1b2c3764ef58cb201ca729c36b1ca6195a777c66501493b9e01e807500b6011c772c6290ca13b6e216837708a210520c3c055030d3b465da817f0d321de25dac5b517693b1e12e81d704f13ad603085ab045e083274fc25704e139463ca8c218f0e1afa5ecc5fb08d906ce0d98f2a97ab07145d94bd1974e1b425e3c14d041d2f062f187758c0e1dcc3c387848d331d9434c427b878603041dc41f5802600c408c80f281e339d424040619dfa17f40fa85fb0b56018413d8bb7041e08e411e8a8501e218343ba8119036607aa3bac60d0bfa16a4066813318660e6c53c83d514c109ee2fe827b04d501862fd85fd03ea29c403085ab0b52083c5b98ba516de30240568239047a292454281d712f6056c53e851d176a1dc43c987911d62113c22d845314ce39441f68a7883eb07d43ba822913e52ed62de85e28eeb07d42fe8775045209ac60d8ba5015a2dbc2e48061047a2b245da844f1d621e443ca87930f0e1dc435f85e3172e147412c8ac102b6262a5dac5fb156e167c2d48c3508b6114c5568ec7157919c63388bde8eeb16ac107471d8472082a35ec7950bcb1e1c38e422984723bf20fac0610bfa09b412b826b174a2dbc0568c1b03ea07bc12386bd0d821b1c3c987770db21b343b886b90f3a08a411e8e9b0bf62d6c2cf85a9089e116c2298b471d8e2d92114c5c30bc6085c0ba827083eb17ec51387df00c217f4136826b174a02b45b782570b3e16a41148a3b0b7a2ed41238249028607d45e086d10dae1ddc36c87750f3a179475883c5089e116c1de8a1c978300fc138827303ae04740c480af177b3c3c3504bb58d7a1e4c36687bf83c209c2114c5fd04da09ac11e8c1a80c317f44818061024e2ed44898257045223cc1d8cb970d7a1e4c75a42298bfa01844818bb51226095c3df80ad024e16ac2cf82290762089a114c5fd00c2240c5da891304ae1efc05681270b56167c0e78229076309cc36787870d7e0ec25dac061177a2edc13e8bb4977b01842fd85fd026203c25d3c7770ee91efe5d387be8cbf197c0394ba796e62e965db8ed3174d1efe5d28ed317691c1e38987370f3502ce3c3870680c301845b98efc80c3182403081d50166244c11c828a81672edc76985fd120616ac2cf825701662e5c47983b1044d02ce2fe890304ae2eb2030cbcd0c120a34604891303ba302460d826f01062edc7698ba7023a17ec4a387c11736022c1d886c700c21b643ce80b2876317f44818b97045e23ca059c6190c3a17241d8845d0165018636386d90f3a1c9435e87930f0617ec4a3806106c20d6c30d8593083501864718b6f0bfa240c2fd89470f821efc03986570ae6)) (q (ReplayFast.packedGroup 6 0x30240418041186a0d64039865d0eb61cac32b877f0e4e10442ae8609051a2dbc30685fb0bfa30c4251864f08f22ac4535846104de171c30c87910f2a1e4c3c387830d7e1dac1218e1b045e2882121c53b0a7e090c303859d01fe0dcc21c46f588d211bc09746958a1e39ea347c65d00e519c61a78f408c6303845bd80c918350d5620184a6843f0d540c1821e86ab2fdc0e38b930b3e18c407085a916f630bc61c853d06aa104461a8c1b019e0efc5ec463197ee071c3188b928c9f30d45e6860d0bf618242518c3108f22d32318c631017a167c2d385030c1a17f46178be5185a30e439684ed0a7a2a0406f8113119918c65bd80e18c9e073c2fd85fd0c622e7432780e10ce2072c5d846718ce203845d98baf02e618c45dd868f00e201b43278eb5007a169c2cf8b8b1852140c7998f0311c23c5c77c8635066e0bb45df46318c9e072c3188ed30ce2193c0708eb5171630a45b986951dfe3be45bc86f50a7a065c5c746f58bf617f407a80891dda03dc338868f00da2e6437a80251ddd1d9e05286698eb619a234ac68f01c23ad45be853d170d1a3e3278695039e1a3a34ac7670c9d1a3e34a85fb0bfa1a3c5cec0f51723006c197468f8d2a19c432780e1007a2ebc5dd8bb302e61a3c614835f09da072c78346958c9e073c32786950ecf2e440e28766972301fc32780e117a91a5634a864f01c23ad45c5856918512e2e0e9864e8d2b193c0e5869500aa015c5fe469581c23ad4338864f0396074c5b98c29007a01cc32b877f0c821bd429e8f3b17d518c632781cb03a618c2338c1c50c9f03842fd85fd176e03d400d867101c23ad43278be503922fdc29e81d1187119b61ab8c2c8c9f015c0708ba5176e2e6c77680f70d2a1d9c5ce8c0916ea190c3c0864f0cda04745e68eff00ba2e32336c695181203845d28bb70bf617f407a8b9b0ece2dd4320877f0cda195c02b8089007a01cc0588359074611b461a468f81c200f40e68c0b00360a6c75d8bb917662eec5d78bb1004e0b9c03f8173009219043bf868f17bd2dce6078bf50a7a30623b3c07d00fe3c545c546f597ea2e645ba8bda8d2b038475a85fb0bfa071c5db8c3901ea006c10f853d0ce30cbc617463181c22e4a08ac6e30c810386070811500fe02043388bc91822074c3188c0c8ce3045403f8c1286ab2f9461c85fb0b4e167c2818c2d09da2d5a195c7670db21b5c13c411581c22f24195811506aa30a40e786711e8a05cc5c8435583a604566168b7306560d5407080db0c1a17ec1ab835d186a30bc2348be71c9e0cdc198848906da04545c68bd301f62242338cf1318310cae5e480e10d2a0cac37a8c29039e19c45c8c5fb0ac2251a37ac1d3065730b45c88bf106aa2fbc029803d0d2a01cc32c87810dea195c3bf864d01c230c461c832b185e0cdc6258b8c97233d0c5c84bf183a22e46616859f17e2169c28180e10bf62e425f8c35517e22fbe08d8be717dd2fc660e869500a600f40398be50cb61dbc349803d02e62f7e5fc8f1696e70d5461846959792304c5b98c048c63073c5ef8c190bf6169c2cf860b0bfa13b42818b5714de18c40c1853d030a303c4dd8337037518c60e58bf486ab18c41a883551886074c1a88c2c8ce305cc33846318c622f24600869517e230a2600c1d30d2b30b4318cbc901c217ec2d3859f0d2a30040e78c290a0615e43188bde98032f24600869583a62f240e885fb187a2fbc23683a30d2930f61768053007a01cc32b877f0c82304c5f28173009530760e68bf698272f246044c01981215e461c4bfb8dda0b525e4c1c317910b6e03982db0cb10cae14b832a97df048c61a4bc9838a2f225f4c5b51c652f3e77e8072979303840e38c2d0e5b30e45f285fb0b4e167c3964bc58f021bd25c8cbe50c6230e2396c5030c6313b42b08b5685b71e0437a8326843f07045fb40e18c62038403e807f01022f9c0e28bc881c32f145c880e10bf618c4234846d05b61cb45f78c3f1c9e12242cf85a917d22f3c60683bf0236087c60e4bef838a1cb216dc2db18712fb60e98c38978b073c3964b9181c20b6c61c872d038a2fc2396c0e118591b9e0398f0d01610b6e07081d31859038631885fb08da0e8c2348053007a1cb407081d11872073c1af8bfb17ce0bc408d80730cae196c3bf876f0c821b9c023800505a903863968b910c62014c01e85fb0b4e167c2fe8bef1872140c1af82db0dce1dbc32d8073023603845e48bed1c9e2f14276817312012fb62cf85a70a062fb42768f2297cf17ec5f34bef8e5a17ec318846918022e443968bef06ae18c42fd846901b6183430581d3039a30c46048c2f17ee0cdc7278b8d037604545e6836d01f6065c4254bef8e5a18c42fd846917de300617881d317f730c42448c3297df1cb45c886310bf611b41d18053007a2fbc03986570cb61dfc3b786410dce0b541488005052e302c0248c0f02e62faa5f7c6310bf6046c0e98be79862393c5e6472d97221cb40e88bef18711cb61768351172217ec318846908de11b41d18053007a1a5461c872d01c23004039472d8b3e169c2818be68d2b0bb41a8803d03a607345fb8be5181205040b9869505aa0a4414b8c0b185d1a56375872d0d2a2fe40b34b91838618c4029803d038e30e41af8bfb05b61b9c3b7865b00e6046c5c881c517992e462fd8e4f038a30c25c2ce4f0229) (ReplayFast.packedGroup 6 0x10f46154c35885610b440b837d18570b1c1cf4bd597aa20042de8c2b103e0f6474445458a9e195c3498544844f176c1134bd58b7a2f54615881f0b7a3a241ea83cf100a2034161837b073930ce16183a09863193c3588546985f0dec1cd4c2b888a2f9c1e28c2b10020f5c40282c7074130ae5f383c506da0b0418e8505176930a634986a4984714743de4c1d858e137a60dc6230bfa38e260cc44f0849304e2b085449823188c09a828a981f11046004c0d81661154604c73108fd3006074842497fb0b0c7394bfb897a007a5fcc453082d2fde029805706e20df420c881697eb1c241cb4bf187aa2fbe2de8e8917d716f431fc63f0ee12f9e2de8e888a7710fc29d4be5897a12ec00f4bb7886a2eda5efc6930cad2f6e1ea8395054a04641a6812706c612125ecc37d08451bae21786ea97a32f441394bd5878a3a225e9c1dd03512f3e0298057085610ec22188170dd620125e6c7750bc12f260fc8250977f155c41588251747015c02a8ba297732e9c3a94bb780a601445d9c25f025204325d5cedb0e3e2e965d38e88974712b42a34ba18c461852375c3750831002602086eb1e323b7478e800902cd2e6e21f842897330cbc14d8e5c80930b5c08a80489727111c08c4b8f812a03b25c6c55b06951296201849f894a184424f4b8b813607e40764b87806a39525c1c3830876118c2114b7f82c207ec1064b7d80660c6c0274285850a18525bdc37508252de60fb820a96eb0d4c3784b6f80460be45b74b73863603525b7c785008d1e4e22486148f230f8c1bd8eb88f1f0a4c16a4687825a017479a86868f1b0a74167478b8cce19423c4cf4706d51e1e328805c8edf1dbc05247858c863cd402e478388920e6a3c0c1b50c291dfe79f86568eef398c0b0476f9e0a198a3b6c6f11de11dae1c980a68ed319a400847658dae181a3adc5510cb11d5622681128e9f0b042ab8e7d09b51d36365859c8e97198c05247479d9e016a3a0c607053f1b5c139429d853e0a742d9473f8cb61b8423f473798460b5a316c1230c591cd60208ed48e5b01045e74635808618d2395c08117551c9e0288ee68e47141463f47198bfa3212057c11d015d1c5e08e8f488e270d44627405f80a2017a388c3011cd9012601e8048808b00f40224047807a011a025c03d0095134e2db84d2831301540c440e380a6038a16cc04305b10b5e02182d680b7014402d432980ae0ca216ac04305a90b7602182dc82cf01040b34169808205a2058c03f01610c9e02b832680bb014402e43978b720e5a2f1c5b50bc5179e2da85e6872b16e41ca470d84ba384226ac5b709a9133e2db84ce89a316dc26847038eee1d2a37cc7770e211ae63bb86b88deb1ddc39f46598f0e1962353c7870d4d19f63c3867c8c5f1dbc31746f38ede1c5a346c76f0d19199e3b786668de31dfc79e46278efe189a36cc77f0de51b5e36c86d68d8f1b6436346af8db21aba34dc6d90d351a0e36c86828dc31cdc39a46dd8e6e1c8a365c7370e251b2639b870c8d7f1cdc37846818e6e1a02358c7650ea91aae3b2874c8d3f1d943a046318f2618c2349c7930e9d1a2e3c987468d0b1b2c38146718d961b82336c75b0e3119863ad868a84c71e04131462b8f0218aa32ec7810db9181e3c786068cb71e3430346598f0a181a32bc7830c0d193e3c586068c671e24303459d8eda1672318c7690b39098e3648262802318cc008462f8c5e0042315c62b0021189e31380108c13112c74e456b80763952129c5fd04a510962fd8424884f17ec21344298bf610a2211c5fb084509462fe825081c303845bf412b8d1204aa29dc5570c29128e312861489231d94355430d80fe2dd2137c6231c71090e3118e3a8457156c1a2421f892211920fac6cb0df101ce60d80e1048603841378b7b019e30cc10f80db174a2f341158c09010630bc02b80e116f607d408e803f1dda03dc2518c31009e0c3416f853b185630b4039829507562fec330453b83a23c22137c22b043e3b4c06d80e1174a2dec6178c0903ea033c776860d0b520e6c6198bcd17362f940708b7b023a09bc2d3859f01ee013c2518c31061a0c646158c37185a13fc1df839309d20eac58444a38106015c338847d1de6195a057c08b015d08ae0e1821f185e070406d8ed30b56167c115806117ee14f40e38c38887311f41b541f58c1a17ec2fe81f484df00fc0208ba0843f306c21c821f03920384305853b16f630bc6048bf703a230e429e826f0946013c01980311e4206e42b58b8310a9128e61c8c0901c22dec18c84a284df087c29d81d104dd14fe0a281608a77070c10fcbb70c62087a21cc0e1048703245bd421f843e30bc0298bcd0236090c5d1853b18122f340418be5008201cc32c87810d3e30e40708b7b04de14fc21c8bf68a7f03845bd860d028214f40c48191032e2e340898f248a7730e460484a38aee30da21cc60b0bfa0c64788804f002a00c40df818e84df30e460485791861090e60d8c09179a2f94121866d039a2fdc041811b0082014c1378072851b00cc027426f8cb61dbc34986570efe1a14041811b0bf610e437a4243979a046c304828d00a630d41ac8411048607346048083008201cc32d876f0d262fdc1378439808207845ef426f97ee03845bd8c09008217ec30585fd14862adc0c289850d6206e40ba8f11186d090e5e6811b00a6))) (q (q (ReplayFast.packedGroup 6 0x49c06a4f6783de3c4a7b2c65919af1dcc2f34cd599ae335407d8c9e9e773cec3034f638a3a390a7b0c3f507313bbe2218eee9ebf2e9431947758b6a1dd27aec4ad09a11dd63ba8f5b8a46178a7acc375072d3d5e35c8f55815a08627a9c44f1d353d46327863b0b013d3e35886c29e9b1d8c3274f498c9e1a7c2674bdf97be150a7a2c2190c7a178a7a1cf2f0c313c4e12c8f129e83193c31d85849e7b16bc1074f338b863cca73fce7f0f2d3cee3638b969e670864744863d8c7a1df2791c1410c4d1dfe06f877f048d3b96229841480bf008c0238ee500bd3c862e985f49e3f18ec3274bf597ea18ca73ece7d07292f362da8bcc998f339468b8101198d3c5e2a78f158ace19643ca8f029e27153c0c286571e7e0912786c48d08d53c2e1ad829709da0b72784c0930dcd3c1e02b83590de13c0e2e286189dff15445e74efd895a390a77cc51509aa3bde72085e29de709741394c0187063002778c4471ddf0f846174ee7895a134a76ace2104ba1dd2764c25d03ba393275dc5831d6b18ec3bc421b8d7a105210ac2150b2a086a739c53d065139b633c865300b93956772805a9c9f1b8432d476b805e1daa332c2fb0726011c33280a69c23026c07a46e7807e1b9a700c03b003d37b625f8deb8bb216ca6cac13f032606226bac35f09ca0b5a6b8c0950175334e36e879b0e421ac42b085410b22185a2b4c45d0ad2185a31fc63f1c41334622680690231321628885829897181441684550e0a31267168616988f10142fc4bd5888a12825e7c4ab09a120b61b983c7072d207e775828a902f11545d4880d89022016370879a8ff3101422384a08fcf08f414547b18c421852384c44317411b2e221839884fb0e0c212410d97aa20b413e87b10e1204320d7c5610c3104366248757021a31243ab8bd5105a187c365880d103d04363f3868100a209f43d88053021a049c36e81af0d971f9c37086cb0d922f5441683c5102e207c1ff840707e61fe440241af835e203440f8bcf104b0db4253480d8d02203240bcbd5080a20b2406c27d0f622f544168c471003169474a47f99002203422a83731cde209423f47e784fa1ec45ea882d086e10d42188805103e205c1fb837d1d7206ba384c25f04b61fe43f3823b1d1509f613e8757189109f638481af04fa205c02980570dba1bac4028c4b1d7131362cf861498870e642d684da977f0afc1d04825878a2f5441685c707660b8420388008e1309f440b8bd5105a1c24202881e8e130f145ea882d00a6015c216845317f21c7c2f287090df21cc423f83ff080e0fcc4028801101a0dd473785c705c20eca3e8c37d1d711ef61be839884fb2f54416827d0f7a207c219880507fe308a3dec27d0c0211042fd8bd5105a187c6268615100a3954400840106da156c5df84a70fa21d6409a86af18861fe213ec4410bf62f54416805300aa209430a862104fa1fe408b811901d2049c3f382570492308436787bd04e920962ab88250b6e39b2626c3f7184509f6220827d00d21f425fbc257049109f65ea882d0c421fe430f881f00a201542a9827d03ba06a435286af0e36181c2db85b9104a2fdc4024c4797aa20b45db8e830ff130ee26785458dea1d4a0d7ccd1100232144028e4f103e15141e98e1117aa20b402b805518760aa44128557189a311c6b88b8d0c2a06bc3108d950ff21ef60f087bc989b200464288051c22393c40f83d30a8a30ec15488250aae0d9c6268ccf86de0d32626c33717aa20b402a8d75189a06c430a84e10bda084261dc801190a2014727881f07a6015c0288deb199e0d9c19b8dec8a8b200464288051c9e207c1e984331c2216e45ea882d00ae01443e88545104a0aa42aa8cd1187637ac667833d0c2a18843fc825d03ba0d9c28b882b8c9e18ec2c34545900232144028e4f103e1f442198e110b72155c2a2882b19a6334426d4cd380a2015428287bd06ce154c0ec8587034e1a9c3af482b97aa20b402b80550952169c30a882b0c42153c2a387f90eb21abc3864cd1900232144028e4f103e0f4c0288cd106720cc41b38cd299a3015c0288cd1067e0d9c700454597aa20b402b8055029a3ad4739862110561fe412e85610a893ad60a68bd5105a084410785ed0b561852739c5f10b421372727c801190a20147088bd5105a014c02b861f1c9e1bac40b85fb1ce6185274ec5af09bd39f6364865a9ce7200464288051c22015c0298e4f0dd6205c2fd8e550b7239b62a4855b177e1f44358827d0c9d39563008e55177e155c4158753104a12b437a85170552133a72acbd5105a394e30f86149c9f1c843588c4980ae01546244e119c22111440f4e33847a17d2708c05300ae38443758e329c233844719c43f102d38462f2873107a610ac229836708fd32162248c23102e0e6c1bd8c4b101a1b742e3845b0f36186a63fc45318ab10b42404c23887a0df41cd4bd598aa1dcc5da8bd51846209262acbd5104a3b5c4158ba38a9a2e8a627c0b30e7a133c2cb83949897014c02b837106fa0dec40b880d0837116c20d4bd580ae01545ea87731dae31264158c138a96304a622c37d073d310e300860500a201545e94c4182b6083a61fc15b187b07e4107427d84ba098412c87f90f621f9c0fc80e9041a044c13e82529873056c61ac239042130ae21f806901d2045a5fbc05300ae30d45fb8bf9102e) (ReplayFast.packedGroup 6 0x140a85ecb4d079e2cc285dc0df112942e62e3845b1e6142de402847e9ceb120473a85e0a16b145428b8b00a1671124164839ea16316f45d250af87b20f4459c503d8b8240f2604c5e51811421e2a89086a15b0f545ed85e69863152c61850ab9ca2186a854c3670a4a1602853c5ad09f142960938cd0a1470a941b18ee6a143172430c509f81b6045a5edc44d0ee61dec05986e117b542762eb83b8a1371b1437550418d921d0a7d6d0410b1616342a38fad0831410632b8c310e36410284cce470dd52ee62df8bb91785425e2869081200a1e5a84ac387003d424e1ea83d715e542461608f7ca11f158c2868ec2a11b0254077508b87963d7a844c7730bc5421e28a8f649fe7149c7f94e4f86ce393a842ced721071d7c2c050818b8a158c30b507f9776160c0b684f0a0fb158c593507b81f23462581c45308aa2c0a565c3cf07b22b2a7cbc3751f2d1c461c385b2860b0c14388507988b62cda83bce2d1d351d962a68aba84eb1d9413a404988aa0f1c0948ba9100a012283ac2a91cdd41ce1b68401093941c616084dea0df1584761506d9826158435887990c3141ae5e88e2082bb057426f50698cb2419e3b98bb4a0cb04a472750638aa2181a830c54509a1417e1e983d515f541761e983d51601416e0f0882aa0b3035418880d0a0af16dc82450558a2e3e92829c3d307aa0f1c57150518b8a059480c504f8ac22fa2826cb972097394430c50498a9a12b461850478b7a3d7a822c55116d540f61e78f5e8c7f172431f40a9805e02a27d4c5091f513fe603b8ff889df1714277501d80fa04b2625c5c718953fae1b18fea9fff01047ff4c7985e631e2669c56119a53e962a68fa48ff304cc3fc4ffd80f6017220dc37708352fe62168bf896df01ec5b7472780461c9a7b0c4431ec13f6e1a7901c9dff00a47fe4ee7889a3f6a600c54d1dcd2f0e2a58f949777141c77f482d886620b25d8c441180102be01f80ae975f014c5dd8055176207245d781cd1786169c2cf903c87d7187c1f540318062013a821c4ed000541062cb8418a07f10942d88254a07b13b4281810ca0771a9c0d450399dae40de3af858287830fc41e050358a16053c2aa8bce81530e4c0544ee9828a05aa5dccbb91d111c5e04580250e2e3ba4023463583f2094a16cc29305b1000e0018634a067095c12d8880a063154c4d3502f88860e6a814c517205140b628b850f0a422da27f5c2ed05f9322e2b1856115f91c8e286852312410c1618287228e230c14644871119150c167f58304a05740a457d8523123d40a6292852112ad409e28385170a2a2bfa72ac0231ca940967c28582883b027420e5023828e0582810c37d0849407e2d9829d0983130400f4c498b7a312280ec295064d395603a8e550089406e11e85f2a033158c30c87970d721c0c10b859909e13ea62df84ab1f52178a0b3c4ed02cd405e2268118a02b11241cf5013816219bc77080a8872b10bc1ba83949ff300a47fc50118bde14da807c6390bcd393e7278484a01b107c077500b891211aa804c44f1eb1401e13986d1200b2e9c5da50038aae39226f4cf0f0161332619f8cc8892b125c24a86149bcf04941d780b085fb379c17c82fd1be9379e6f383031bd1400621f83489d9f04147678ffd820a3ff27ffc055028218aa7fec07700b93fee33386769ff30414343478b805201dc3c54ff789b63fd62d6839e98f30bac63c4ff38972136a7f8c63b0dae160c301827089df158c2774fef8ac63c0a7f6c5c11d113fae17882ed05e638127f4c1410e693d665f58bb49bef10bc7ac4c498bc231243b84305860a0c041818df6860b37c41828df49fcf12241b740078dd23c643398f1d000e02c263cc2e518f13f96256854d09a13f8e25c84dc8a0314dc29a84b909bd13f628085a109f93f862248c2e8f1704143c54fdf8b7a185a7eec41f08d13f6e2ad8069069918de31b82dc85b7015c14b82da9fb3112c1cf4fd7852e0c9a784c1211e111e2e02e878b014d31b66d78c6c809310cc2404003801e000c0244f798aaa3de27eac42d1e6136be17682f91b5d3f4e2ea82351f01323617682eb19193f461b983949f9f08ec7e6c6210bea16947464fcb83c209e27e4c65d05593f1e4008f809f8b3a6c7e1c2711f831b5c3ce4fbf888203a40894fbd81161b9a6a3c17302de351a7ddc55902b63a7674e820a9f7312e427f4fb79f3a3022756c3731d5a11fc387872e8c6b18d40b34e9982423a627dac44102313ece14982e305a9107620e80f485430e1415085b29f632f442f34faf8c9e1ac42a04fad8d621c827d5c0db048d3ea63b9873d099d3e9e2fe86149d730fec75c4fa585523e8e25684ce9f4308bc7554cd38a96114c66985970b263e7e3a8854099a7114c2a58cd31f2d3e762a8843307a6145c7cdc2a9189d3df625c8f7c987715442b084ad187615027ccc1fd041d3e5e216845308253e562af84b30a813e4e2ad806903753e4615b82c5003d3e3e2aa825d029e075c0d64f8d87f2308a7c5c14d04213e2662e8d5305ce35527c3cd4d1aae14f46b04f858dea1d827c1c5d11f0318842f94f7f8b6a0f6421a8f5e9efb14a426d4f67886616e47b34f7b89ba16bc1054f79829e13527bbc5d10be53dd6727848087d70fac7904f73826e0a3a7b8c13705153dbe71686188b3b16747b6c6c907293dae22683489ed3)) (q (ReplayFast.packedGroup 6 0x13f2909c43308a63b9435e8e9aa41f46c490752118ac2464476c8542a41f3a5c58f89a91546097490485b7238a2c5c21684530cb21e5474d8fa1142506562aa85b7032a196432b90c50ebe1a4c2c1819323cd066e564825d1c9a075c4ae4195832a1d7c39e8ed71eba066c8f34e41829e39042f34f63841e3d8c46b520d8ce20ab2905c99f1532097472681d7125148262aa854d134d481e2f08e419c823d72902c5e10ee6480e39e8bc71eb9480612e89649edf3dbc3ae50df8ac2437a8ffc54d0b6e475c7d751fd8a9a14640f090251eb947be2e3837708b6086c30d41ad895a15343ca87990e7a1a9c76b863b180206b42a091ef0b0947ee22d8e9aa3f3019480b51e3888203a419691e29f6f0f4c7db51f7840e1c628fac5610a32185c7968f5ca3cb10b48f251f38b2638d28a8c44b22a1067e2dc819ea3e307848f8518f829a082a830c3ef0bed067e229842d231d06562568583032a067c83091e6a3e314642c151d7864a077412e85b70c0e1abc0d680590e1a193c34f8c010a7a0a948eb8f40a263152c89851ef80b20a9419291d6a03f03942fe81f9203e0e7a87fc43321fd47b621990fca3d7172479851e987fe0e6a8abc45322ad479e2568542a3c7478c10251e58b8e4372732ce651f45478e0328116a3c310cc2168b10a3bf47042c3432b8656161a8eec1dd1c3a476e8e08270a3b33e142c34fb786ce3eda8ebc363068d3e767ce9082a3ab12cc2e6855f23a7059427851d19db61b7487451cf857e45628e6c6cf0d4e06928e5cab304ba26e210ec041043a1f628e4c5b72189410682084d4a38f03a438c50e98a9e43a28e2c0e9238707e438c4e319c623a228e0c63b0da546fe2dc84331ec92eae2e08baaa37b07740ec8908a37707844bf51838aa6460a75ec3251d7946e67468abca30714342b191829e83077412e8f40a36f07740ec890ca34b160c8d2875ca36b07642c151b397d6179a8d7d1af236307e474651af9d2e18948a751ad84ba2e944a786d122f546ae12e9068a3530c943754bf188a62fc28d3c325054a0d128d2ce2d22bd468e0ee8f4ca34308c4755519f8e361052730c15f041d30361e98c0d1cdd08fe203823f1cc1467622a9080a337078446d51998ac242828cbc1dd0b05465606681128d171a2c3ae519383ae3f128c8c5610b92185a5c4c6591711463e32c87950c3946363bc86ab09e1432625c90c8a27f036c89f518b8c4e1b6c157508b8b82422a8c4c3751c6937ae25c8dea9dcb0dd477250318a9640c28c3c5c30b7e283a00bc44d0aae005c03282cb22c146160ec882aa30707648a9518183b2069280cc5c9203145fe51883d3140945f6219842f169d45d68ba8a9aa2f7075c1385179969e0dd458f517587b22a1a8b8ca0b07ae27f28b7c433085e2ac2829c03101a12b2e8b89053159645ba8b9c20504a145c68ba917322e145de2168b16a2eb2c1458f83d1159d45ce1e583d715b530262168c08a2e32bd41e48b3aa2df2c341e68ad698133b6c2288c08a2db12cc2af8542a2d716d47af51698b623a32624c5611891376610282529a7f26fc76d89b49a7734ec6ec847d1a7d34ee23b84751a75377e69e8dd708f2377a102c205040e007a8b3c9f3178627c24f4c5c30b8227a28b2c3671c39458e0ee89d2a2c30cbc1a54ee3814e3b8c0964fdf8ac23f7a8a3c44b228d385e2288c091c2d457e2b38f02a2bb152c2a989bca273152c89c515b88aa0f3c85b8fdea2b3112c1fe83a0a2af115455251559f8618628a9cebb176945461bd83e5073142462ab9090a29f155c87a514d88aa0f3c624514b88b6185a8a4c0db0831451e1ff83a0a28b15842a091438b2218628a0c4910da609c289fc127022544f62038e5ea2771b3c13c43219e4a0c8289cc55313a544de219842d162944d616884eea26714542908af8a263154c2a889caa25f114c798512d886a10b445e512b879e0f6457051299192155442a4ed183ae3b42893c4531d3544965aa842d16bd448e22d8453167544868908b4f0862231a890c42d086a22fa88fca2b085a288a88ec51b07b2444c268511b885a20f288cc883085a221288bc0f11d114456152839ea22739042f05111957e10d4445510f831a06f2886c5d70b65442e2a6854f10a543962a690e49d4b1a04752426983fe09a4128510984e63f0474d50779c4241ac3b8847320ed441e21e837d220b00ec1cf510383ae3932880c5671f2a3b6478150ff941210b450550fd933e10b44d050fba1f610b421888a0a1f72c3c21a889e9cef39dc2f350a7a14e0ee277bc54d1dee3e8a7b1c14d1ec543c67ca8ed921e13db62aa86588e873e8c7b68742a1ef10dc87b44c7898e391287cc42f08662d3287bc42f086622da87ac5fd1c9143ce37a86d0a1e3159c2e28616a1df0dd473e50ed829e390a875c5bd04ba3d7a874c25d0cb5439e1ea8a2aa1cb153c4c450e388aa185a870c43310c92e7e25585bf173d2fee27084dd05962fea86fcfc32141437622a8f309cfb16e473e50db87060ee2865c5bf219543662ae90a0a1af04dc250503f8c2240fa86ac3cb07aa2cd2869c1290e8143460ea81b8a19f39042f34cd7989e335a866c38b01d61092865c5090bc543262eb84f89bdb17f40ff8dec853f0a7c3ce50c787962ce2862c4ad0a9a430e73284d09f5f12b42a68faea183174428150bf8bae) (q (ReplayFast.packedGroup 6 0x97451485c921fd43b655c842f1e4e245269fcaa313522cac2b08933166b053c8fe41ad9d2e3a340d64707a33e195a266c5c70e0e185a0d6c81b0b6e06b459589d3168e2b2412e84cd238e2d6a266c42f217106b640d819b088e06b48e3911d166a10bc2b084cd0b8e34fa266c9b5155e43b4266511d9666171c4df90eb157243fe2b081dd22a913368ff8e7d099a0652867c5c70b92287a0d6c19b088e2c344d48aa30b8e09748e38b1708b606b40a78932835330a40d450c59f82186283bc605053e428275bc5d11d6d1d0e15485170e853ade30f84011d6d34fe22d821b0c2e036c3ca8d3f04a9086e2e3845b06ee086c30b4f5f8ac2065259fcf2f1fdd0d561b68354966b0dd41bb8b0c80cb01940cfc133202d066e8d78e970336067c5af9077167e3d7c7498b349ebf0f447af4b3fa0ee2cfc0cd91af033e3a5c5af8b1921aa10bc5a480e907062e6c8f191c6a16307ac29b8d9aa0ef066c0cf91af1d2e2d7c2de8b5d1d1240f63b88e2d035d2cfe0fc8b3e9ebf473c5774b3f833646bc0cf8b5d1382153c74b8b5f0b6a3a3455d894b0e970974881419f833646bc0cf874b1ebe2d4c74b8b6b03f21c6406d8bab1d262cfa7afc44b06fa03a485884288e9746bc74b819b033e2dac59191c517e22d4a0cfc1f9033d16360e781c91791067e74681f90b1a067c749819b235e471c8f0419f833e3a4c2c6419f833e066c8d791c71ebe153c7d0903d0e9643fa7afc9a317e226e23a5c5c30b6a3d7c1ea874a8b1b3e842c6503da19e472c12e8bf1134516360cf819b235e471c2c68605223e10b45599077165916368e3819f033646bc38c80db218a16342a789af23de26e22c6d03d165a163450c4b07879e2c1a87fca0d17e2288a867ca9d17e22aca81ec5b5207943168e58bab155209744d7419f83363a5c8d781f90e3203a48928b5501b627342a7819f04ba163485ecfa11469163622985c91d361e5479885e50b1a38d20cdc1f9033541de1e79076a163112c1cf8339022d15a62eb85b3098312fc26041ad8ac207740d68616833715a40cd85bd217a42c44e291b9089646b41e28c2f074242bc15f8af2a17b3a342b490b1138a155458e819b0b6e2af412e91c7129e43e428e906884a703a412950b1895a15340cd85bd041e053428a8e42a03f116c5f54f6385720e7a7aec01d02c1066e0cd820f0e3203a474b8569029a2d3c5b2881b1eba2cec2e3912323ea2542383c70707693d76107814d089612b41bd839f054a00ec269873b1c5a457c5b185d7203d3abe2cd84149a7f060c76b91e6842b12b42a682149893433c268499d886624a249ecba921621e5a48dc3cf07aa26722b4c91b033615a47468c489237083411c8d3f041e1c6406d891b1756114c216814d08963e84749893d11b214747ac493d8b7a3abc49e8aad143a3bf612e91929dab15349034eaf8aaa12b477e8eae923734fc107871901d205342db8fa11d26246c4de8ab7144e42f42aa825d20ee3b52757ce430a3a242a5d5c3cf1755246e749891b0b82170c50a491b895a1534721911d0a3a473c48d4d3f841a08e475784531d2e083c69f8ac913a6257412e81d71f8a3e8451d4d3f885a3a5c40d871901d2036c0a685b7095a34fc26890c50e761c6c87f4d3f895a114c216881b089616dc7498d3f1ec63bf428f8aaf152a3b6c8ac871f054a1bd42694efd8b6e097487486330dba1bd420a8c0106e24452757c20f0e3203a40a68e9721d62d6c4df8ab9103625240eb8eaf0dea3d7460082a51df944be28c8948a1ff3b6c74990ed955e09744da50eb957209744df4d3f9d2634fc472871f0a3e1bd44cd84d3054a45627b1c91523a224fa77ec9490a3e45645764c4987aa471c5f88efd137a2adc2aa825d237e14746244efd87aa16f42a692050a9a471c5f8851d11b6312621983d5238e2fc42da90eb121915a674691c72412066c2de85b50ad22c5455089a7226e114c12e8f308ad3471c904819b1f4212b42de856918923d8c77e84711eb13bf62de85b51dfa053c8d58908989316f428e89091ec609743a5842d12511d2e2de85b5225e1d2a2b4d0ed0e96114c87f8569189143fe31f8964a1db181421690ff20ee2a622b4c51d0ad11d2e2da920a8ad316d4494890911d210b476a42158a3a43b20f9c6270e9507c60e981cf09f9066e0fc819a833f3a34561419b83363a5c8d78b5f033e076e8d88ac2833f2c945b589cd0a9e09748e38b550ac2067a0cdd1b11d2e066c5b284ad138e206c90785b7157e09748e6917d169e45e432c879522be076c7d08a3083b7097432c87950d6e208c2e48e9b1c8a15a472690b908be07c40f981d703b61cd43738214a39b3a5c0cd89c7157e09740fc881b01d209540c18951029e075c8e68270a21b1a9c367419b83f23a340cd5049870a12fc8864f278ac214640ca419b9d2e206c7d0819a903715542a689d2833707e49078e97238a066c4df89710c6b1164909419b9d2e483c8e2843303f216dc0cd89f5147628a487486dd1dca116606d8718833710cc2db819b238a10cc2db80f7242e18d45e480db03061724908825d0c0e193c8248f31187a484c357869f00ae116422b814d103606ac0d28f27180148462568ab908a64842793c07900563c9a90bd1c5086607e42db8c3d029a1c6406d81d3039e484c55c825d1e2e43145ac92158a0a) (ReplayFast.packedGroup 6 0x24842af89229cff172473f8e9aa4b7062c0cd5171804a023407c807d01c645c4023525986a20eac7d9525786ae0a5c16a5255811a046c071525388ee047c80e5251812a4032332c0250cc90a061408614a49f0a4c17183930559408621e90209f3b0d9c2a88f9c8ddf02cc377524d9f8246fa7d5c1ef1f550de604583790769492e06f8edaa4930dcc1d952478c8a011a6f7c2e71bdd445e21983d5222d3ad675a85e2a3ff0ff48ff4dfd87520eac6fe524583de085a921d0fb029a060c0dc524181663f4283fc4ab0aa21e543cb87990e7a1c0c31d907ea47f05b42c1523d8a4607642a99152a47716f40d751ff85861ef2839c44520e547a622091fe971b01a45c64ba58a9a2e928f3c44b23d143ee2a691e6a1ef43dc87d4fa38a9a3e8a60ec55718391fe630f87f8a43710ec90d52258ab248923dec43d0f7938ae2ea8e2a9d33046c74c462d80a618b2003c03f000d1cde276873702cd48e608e91aea46f0be401380469e13014c7844ea180663a827b6c5b71ed948d68238e94a46711fc402861aa46316dc32c522f83c23932916c0bb03fa0832915c14d09a948a61fc902e97a32f442f15093825210d42404eb3a1262b541ec8b1c981b10cc6064387840a007c07283871d65489e25d82bd09b543be21790eea2e319d43214d63a2e2358a8b1c2cd22c5489625e815509b9488e00f80e51bb148861c282a29d6702d404f41ff83fe3aca90fc15f235948760c281a4a0ab41541e583d71511486e231827ca433013c0695217832609c270bc42d1c2d484615e837f073d1c462eb8710a41f039408b520b930210cc4c35205886612128ffc0e7022d47d62d184fe9b1b30846c651e384ba45527fec02b1ff9051e0a3818ea3af0a6c00f4e079c0e294c1eb8a5e9c0f0f5470351d19256059458d51af811602c2605cc0b00e545c68b883d9235d45ee12e917a881f308479b840f048d473608780d8a3970ebc7844f658b6a3d928dfc25704e546e612b8b969b1b09645cb4d8b865a0d12632cc651b160b9c6c651af93ee27f41ea8a04a35b411c1064d4794f611545344c5b804a011a0bcc17918b6351c6a24e0787b229326fdcdfb191a381a8cfcf3d09b945fe4c983d5131d411e0fd81fd003d080e2da904684030804101517581ea02d40684b9987062cd20bcc1791731080e101801e9c6316f47184b059b4a11f46974b0396062c12728c2570c3639441245163857a44767cc820f03f6007a0bcc17902da3172876c25720d531c66388d7f02e6357a867c44b1c3e0e6a7d4c0f5022d3ace2ed8eb29ed701a47b54d63a2fe284a62fcc5f152a2a8c1e98abe98bf45d41eb83d515192c3e099849e960b2c1422d8b0e9733353c6a38c5e972b111c729449d8b7a433a0bbc49d1a9e05dc62f4b8d889a2e3259ac441084520960b28d628e3f07847e2449d82ea05f462e4391888e2e820d6c5611cf501968d88064829716f42db8ef7072241a2032cfa1033607e438f85df00ca06b489883c5093a2094099820f172614dc28a8031029a16340b080d30296051c0568bc903a6467c2de85e31c861dc42cc84ad09561ad410c8a36904b066c0d6871f2262127459a81f900ca0f14223836d1732127c412844f0c1e083c0a6858d02c200740a58147065e2f241a281d3054a3ea45ca84d51802141428e919f12b12e565ca873a893b066c03283c5088e12741b6813321d943a687483d707962b82874cad507a22c2a82aca8707a22a5a69fc375085e1c1a38fc71f21d23a5c69f911d13a625c482a899aa23b06b4898871f21d2458c74b8d3f03362cd42db911d16b62b242178ec8a23b07e40d6871f21d2458c74b8d3f03362cd488e842f00ca14dc107858d02c2052c0a38bc903a6467c8138f5ea33f175c27d5163878a066c2238b9900ca43b6089804f1ae2034a874c71f03f206b41e2819b06da12745cc8e97093e34fc227871921d2274c51d8ac922c609747e250e981b62cd487489bf085e0dd42b090eca1d316dc88e842f06ea105436e879b21d246444fa511da23a2ae25ccc133033512760fc819b093a127c38c80e908d912760fc819b088e1c64074810f08da12743078b990691464e6b88112977f111c5df511f8a6e37122a3c1830a8d39560d08e548a8f0c942a34ba5895a15020d6c1ad1f421c7e0fc871901d2066c778871f08da07e438c819b1de235c422383a10266034c760849e8e3f0fe40cd41ad83f23a340fc9131035a471c8d6871f085e2e9421786050a2a467c4de85e703ba18e25d2d19f156d1c7e8d7819b0a2a467c8c989bd0b7a179c5d2877317d61c7c627845b054a0aa44d9911f133146be0cd8515235e2adc2f3877317d61794627845b054a0aa4556911f152546be2de8515240946b68cf8aa1134e14540ee825d201d46ae2b08ebb0bcd467e28a906ea32709748bcc5b7210d06b60fc81ac904b0fa441250558ac2415479690a0966b118c5d841ad835a3a5c8d88b34a1071cf48414b35903616dc0cd91c71a7e2cd44e98ac916b60974217865721de1c6c15282a91602447e1f4836d0e320d1e1ba842f088e036c20a86eb089e0c9424f810f068d2cd669f91c7166a26342b088e5178e47f2876c0db12e242843ca85e5082a04cc227849e966b206c2db819b088e43b488f8561166a252288fc42f21d21b74107814d0e32036c8eb86eaa23b))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2c98381c3193905ee0e48c9b02da32bc0e18ee9193a06dc64b817b0326238224cc16d0aba4c4c27e44659e1605b665292ff192205b46549311192a126498682e786a2047417483ab05ce002c97b42e785d204741d580068443047c64a4175819a327a04cc11f1e0d003e652800f01130d7c091400f801e4c4c64c8ca5260a32c42768ca1038a072c64e8c9b02ea15e47948ca90d2e1bb4653400f801e4c1c98c400f994a026464883ab19560e8c0078cad011204747868c9481134c4c64c8ca5194207140e581d3193a326c6588055028213b40ba8734801f003c9898c98801f4c6404c8c91024a32941d78089260e003c65886e700aa073464d400fa60e02646488125194a0ebc004c4ed02ea002400782dc82fb0d748e541678912119204cc09902474c146584099a63232940b38c99260e4bfc62b835f0032025c04c817d193e0254649812300a60064110816b09c64c0478d417d970205f46578c9f044205ac27b928e82cf05d498d8041260e048c04a8c9300a6197c76e8ca10396326c0a081671949048e04a8c93013201b4091811b195a325465081d3262207140e78cb118ae327464c8173194a3cbc98482f105ce32a46558ca3076e0cc45cd846ca6370d7c6524737869e0daa0b6c31902d90bbe03e804682db4c34652816d195e0bbc39b9305193a32bc2bb8cb08e6f32bc65281c3038e326439b84fd263624820b6d3191d823c446528ca305260b8c64f9311192a020c0ea8c970186324408e83ab000e0d7c65881d1039a326464d81b702da4c72003c00705a94c760c988d4a63705c41468c96893302040428498a62b0b843c74bad84ae2eb2983c08300fe126664a931118ad0c5618a8498a5fb047498a4f0b8aea32ba653cf0b25fa4c1c6535319993a07146505317994232941af81d31961380614e8e00a62b327c1108c90a627073c6504fe980aa3fa295bc11f023a32b46488489076e11aa396c1690e5a3bec00092b6a623032464f530f9e2215dc657417582ea05b40b98caf192e315c2bc8f1119514c36655930b819e327a984c08702e60bb479753078662328a982c1d319414c0e80b9250a603030c0638c5705e232aa97fc0c3193d4bf6276829306be0b7266ac3d512c932d665a8cd4a5f711341a24d75852635d297cc3d51295419612f9064a5ef1b9c0038c71801a0b520bbc17718e14bd6219843510754bce04d80ec931f097c12b886e9097263c21b884aa5e3097412f884a98f70bb41708c7aa5df00d40274c87990e0bcc6f952ed829a4bae1178b78a5d30dcc1e58396a5cf110c1fa8c329fc30f9c7f052e5847a4182971c5b917114b862fd92df887618527d7c5b71f5d1b162ad8e4888331b1420c52dd8b4a16bc27c4ec98aa63b2217ec50505e60bf213ac43504b604a413a405f80ea017a832c43520c94b6e07d812ca5b30db41914bfb8aae2fea96bc56124794b562d2820aa55b155c26d4ff589724ab260ec449058e3fd460e52cd8a36170496652d380360e240768b9aa5a311ac2e98624a59f2a6c21a887ea59b444c7d152cb915210cc46352c9886a10cc45152c7869a0d2415283251875446688c843508622ac28b9ceb9057e0dfc8b04dd99bb206348b94dd9803e03ac6ec415d8ab20b340ae52c5897a055460e512da25a23142188b4ca587152c8b550c5a18a46fa960c261086a196295fc55117994af620f8464a577062c1284ef98aa23be295cc6e30e29045608a9256894304d42504edf9dbe133a95bc641008948de04092369ccb15347324bd18b862f4295ac03101a5493e017924ea567172412d8f429e5b06bc7968fe4a3a717348e952b1897e16ca868c2571c3609c40c190d0a55f095c726524383aa490a956c1c90a054aae0a78fe4a43b096490e52a9839e140a953c18d04a94a960fd820aa54707ac950c55902b63f8a8ecc55909b90e6622482c707313a8e8ec84d48c7b170c2898ea30c7a2ed294fc43f08453a8e0b292448bb7176c751529b87f20e82771c08b023a3b8a7adc1ef048934262e18f5a996b4a6c6848cb4a53b155c2704e7b8a0e158c2e28e7aa537041465a5043865a0a8a797c35f2085162e2a5929b0d6215048a2858b1e5d4a6e3cc864f0b1218625d6cbad1c3547ce2298e2d0e3647cc30b529988920e82678d0a11f823bca65cc5b9086e196239bc4e909da33c209ecca3193232941af813d05260b8c39b4cb5997203e465a4d098202342294ad297252a255c283895a9d6b3ad42c352978a4614542868952a52b14642888b68a527024c05852918bbe14da947c4f30b654a360118046a517154c2a88994a513170c2e089f8a50f0c942114cb380aa014c65944a79d82129a32ac6710ca94a1644984531121377e30f84a69a7734ec6ef52838972149c26e400f8016003c39a4ff18ac63fbc28881e10f323fc43ce443985d210e2940c60f0371115e2b284570c2d31562288c54a0c3174c830493d879e24f293fc1f90b6549f628a85510b6e2f342c890c2a4f70ff41ce527984be09ca93bc5b10b4a0ef233ac46101c619d439452758ac614345f452738ac2420c7f252718d561e62937cfef1e5a2eea936c403161d49ae1168eaaa4d310c4933c25b0cb149961168b78a48712b434f86b124861342743c5fb1d0d42168428540a4c700ec8eb52618e621e5423f85750c2d497e3628414a4bb) (ReplayFast.packedGroup 6 0x65c6b5932d83963692995c2f11b6d4ca647688f507aa23a214fc29f1fdd4c9e034855b22c1206e40d89cd0a9e2daa377c3c91cde1bbc183532587fa2e6a3e8c3fd0fa14c8e2db855124cd39962db8e6487330f941cc4e3598421794123859b1c693e7628b8f9c95cb10c45724df787aa37da990c5291fc52dde0418b7697df114c5f7506586ce41928e9c4b323a54c7e28a902aa63b1544915531b8a9a41a292fc43701be0dd492f8b968d13037c2188688a1a710d486953198cae3cc479f859525b54c5e53d843510f54b3e09492789e0704a48df4d439c5a3c0a694d2cf1a5215dc6a152cf8afe15d46964dad9b4a35e42bc8dac910b4b3c21b84331109431609490c49f5730847d547658eca2af21ddc44f015a39fa13ec38304fa2e3c1dd43bf8b4a0efa98ac5150a42295412d8894a527025c05d40f3813603ca8cbc11b252545c62a99196995f175c65750e3823645c276ec0271db90b9e04282e698f7171c87142eb85d631ea969c32d25a548762a7921c9cf7154473d51f58b5a47d2032c4c300c92efe1fa8bbe976710d45d94fd786ae3f5a250c6230941089e11b8226a6270d4498a53118ab63a1a27cc5d709f13d8e2248f62a51b01d4946525581f24952839c61f20e52f6621e8bd899670144659414b8a9a052a845c5b9211516762dc859c8e8715343a1421d807e08728eec25d23b945162a591449e83154c7a052db84ae091a6c5c43f1b150d562228354a3db11bc8f64ee5885e3b9256ccad908aa2b92949c07725b535d6090929285cb0b946ba4c6d98da36da987c4450aae0db41608344a61b0c641898ee6a6172f1c26a530987fa30ca919c1d506c6161a8c5c45524653fb67f6819aa1eb11548ed4fed8ab643d225bc4ab096e462a078c0f11fd93b6e05683c28e1f3b6c07e8c5482570dcc2e083d508663a2488b87730ee21dec059870f0dc24ba47e883b506f211fc017811d014a0214333812aa60f15e469c53058af209e2980c3fb0fa11d9e3b3868ea3b704a48ed4e238972388c7dc4fb788663eda83fc56320fe42025fac5b917e94bfe2e38e9f1f82186a608c6231dd6304297ec3f91d211c1e21880df0e0d3aee75d85e2a14f175c8534e798c3239e42c252cb8bae0dec1dc52b98aa641a62da90688943111c25052b78ab63e9a947c4ab23a5494e13085530c651dfe0f7877ea457097c917520784be18ca8edce9b1f8249e289ec52b2279441e2fd837d220e1dda8e5c5271fa546062a99180a357152c8d5517d8ac2158c5b651778a9a15544c5516d823e46ca652c1d9194944ee2db85b915a1420e2a8856121063e8a889cf6f0b01324e2b18c9296ef01545bb4b05960a369a278c5631fde49c4278510f8392073c1284f758a2247525bcc23116f13dae10585a50be93d2e1fb85f89e5f03e47ba4f21886a213232ac82b0cb211f489d42ad83de3cda02ec1e111a900ae01582ad0caa017278dc20317ce2fbc3be84730dae46fa785c3f31e413abe1e792068ea315843a847e7823a04b238ac6210fcd1bce160929c8d133ac43ca8c210bca3abc123435b84c2096c4be400f86b6003a1edc56121f501be1ed87150de61b8c34482d500e201bc0964f0786ba11dc1d382d525720f6a77dc6e50c860b54037804681570e4c055446186b211dc2304edd85f6494c32282ee8ccb02343324ecb807a05cc7654c57830a315a739c5431e9e0912736cbe502b62e0269fc15b223932c68238c0b0b6532be1f883be995b32b4283850f123d32b6490851712a5146e24c851b222532ae00e818e99530f545e64ca78a2a2fa207dc02b00ee03ec73680e2803300640098160994b14642a98563204a40d2651c25b22d532860af8c3c844f101c2ea85f6817307dc105822702b202e400f44f9897e13e264fc2a51f7532768ed85829937056461e4c9984be095c4394c97886e224264ac36d1cb92cbe59784551695324e2a88507095616047c284ce87330dec1cc43e787ce30ba648c1fd1881315e2a5916c97370afc94c4b818ab2137a5bac21907523a6a39ac2a5064a2e32396c18503de096412246978b4a168c7ec865f841e13f6152922a89db053460044998a361352232c153221d08860ac820e836f4b2c21b8435163d05ee00f8e1f05723f620bac55b033505c68be9177163d05b6308860f00d60d2a0b4c5b91a7d04f62ad8f6a8247020c78e40898c220462022c08516e9003e14a8e728013123495e4003994a4c5c9898c9901124c6409e8c5702e64c1c007800305e232ac00480450426048c64880bb076e03041108cac8247002409e8c5726324c4c64c817301124c1c00182f1195604740ba8c94808b4c4c64c816d1952022409e8c57263205cc0b48efb0c821a5c3768009260e000c1788cab008a001495b82dd192a0e8c0608c91024a3c346564009a62632640449319027a315c0b99307001e05c400483a30176084c396408989da048a004c08926324c4c64c93070012048a0b8c123027a315c98c9313193232440b68ca902e64c1c797835f00120bc41d183af1956402c656416da626326409e8c5726324c24091413d824605b4657813d09ca329209ec16d195e11946548ec1261632ac0bd8c99036e325c0b8813c836f1194654930f263105ee24c810d194a0d7c0b68caf08ca32a47608ca305ca0a4c16b86ed00864c4464a817b25fa)) (q (ReplayFast.packedGroup 6 0x25e2db85b9164901ce70f839e807f00fc1b68097007e00cc0e781c9038608f411c90910a7e156c0dd8337068201cc251403f83ce00fc04b80cf063900fe04b81450066082427a84f309ee0c6c18c81cf019200fc05681e70392070c5e48747071601bc23684a5013a13e405483a90c9237f40438dd505ce0d447848d0a8c9319a469643a98af20ea469d8cdf1e02360a1d4c3ab07523642054c0a907560ea46f940a98c9219bc7708ce9011602a46e7409d813a03d227cc4f509ee025c0e78145006600fc05687470a520824279806f08da0c6406484a5038613e429f417d80a605f227cc31b06324c3427c8d3d1a7633ac68e80f91159025e04b84f50632070c0e78dac89f313e41d78e031c1615e46cc44f99be237e42bc8d8e812f07cc106403f806600fc3c080c30eaa083404b81f7235a074427c80ba8f0300fc0e781c303a21e023c3cfc90dc91e066828d070aee33e201fc03f0eab3e8477442b1872600bc15841118b823aba037c5fb00dd00fe01f84f5039e070c18c81108717387c93d406f8b660e2c0374747995e0e1484a469d99fe33dc2bc8d008223340c67c85791a0d01be1c4801e807f00cc294853f09ea13cc2958b7d0632079c05e81cf01863e84745820d0392070c04b90470eaa02ec910803f261a0a442d58e8b05be4bcc19d878100de0044088869d0af2344407c8cdc8d3b41ec6734111a60e349a037c3a30c4a11bc6708da71a5e36846d1839300dd00fe08892f319c235a46898d79007e330a04ec01b013a32c2126c55b1929079e18981e7049a3ba411382c125290c361e583d5126d093618981d125ba1d1c12681c303ce1a74189830c8d3b3b04188869c8eab08e4143474781920832359c25f0e811a76694857f0aea36742bf857519f619a61738d92849b0c4c12646499aea346a186cec1061a073c674430d861a079c7608fa103863ba40e892dd041a0324694454391ca077448a430d849a0c4476081c90386073c0e88d030116340c6c28dd11bba35b46eb811d01060d7c02a83ab0dcd09360618eab041a3ba40f9c1d125b9079e0e88fa103ce3ba40f992dd041907ce0e780c31a09079e0f381cf1a8203246d541e78622079c0e78de105ce374a0f3c11d06223b046778e051bea022c1d581c9038635dc6cb81d100aa020c373835f1c1106d65f680728327178c3b98ed71d76064c2a14141828206220cbc52d20c1061e2da8bc082e703ac1c5809e82930d3c042809917fd043e12692f2820727f451682d1142d03ce22d925e80f3388471790a0808309ac1028718807f00a403c819702e50046671803f1d16040c5c78d15042208340a481fd002235ec0d981c1038633146b58d59005204040a0804101e60a4400f803b1b620a4c6db40f3811a014c0f94011841a08440818e8b007e2e3c68a8ce31b4a043c0ac81cf208e356414880f3002201fc041818718dd03ce6718025005e31bc6d882b5009d00460208191011a014c0b98cc5036235ac0a08fff0022190c334830d014a31bc0798187817a34c20b9c08d02021d1a087c1031b4a0844671803f1d162e3c68a808d0f0e072c6628d6b0052040403c81970e8d040e01f8e8b19c633fc0458755024e32ac6dd8d7b042208343c3819103624bcc0878d6b1a2a36f40da8c6f00fe009460f8da5039e35640a0830d02e6190432186490d3a3b843598187031202940f3825b0a96040c3a04cab99564cca6ddc1c51b4932ae9968cc519c600fc7458d6b1956040468a80ed01360832655c19700f2338c0148cff01161d1a3c3c03f1e551d566718cff1a6208443aa8cc5021e36f40da80d08eab022c0148ece85cb0294333878682233ed4088403f9b4a00fc10681fd04223a2c3aa82e50cc51d560888119088203d2331ce8b1d5609aa01fc03f0ea90b960e28d7b039e08340fe85af0b4a3a2c01b8131051e183c3088621022603d40e990471b820b940ad85771b7e140c29842e5806e2dfc15d832d25f506d601880cb1a6203cc5be8dbf01160c446d88db7005e029433186e305ca37040e98da481e73a2c01b80f701f23c9468a81b5041a46b401880f30ed30ad46c5410f811600dc087803105be46b414882b51b6200bc0548393241a19aa087c3c5015a035a01fce8b19c603dc7558211041a02f467f80cb011636f401f8cc5265e00a40c880a50cc6199c782865100b601b48d783ab1b6d00fe0658dbd017a33fc045803f051a0b7c0fe81490066043c00f8d150522014c3b481b11ad632ac6d892631b7636dc1d592571cd635d2655c053005e02a433186271e4605046ac47698066007c14881611f2242446558db102d635ac01780a91ab205043b4475598de4cd46718025041a07f410881491d5603dc3aa8d71021e03041d18cc51b7a4cac94686410c861b8c77080ab1b62498c9988dbaa66b338c637802501ee33fc04580a50cd2191c7918d59061a4cce6d281c51af53c8e0e78da48eab338c68a808d00a6009401e820d03fa08440a480f7014a198c3aa807500fe33146bd80370386070400f8d591ad60a44791475599c6009407b8d15011a02943348647008e4cac6de80c10ea94cc692b8db6a65f083474593332662338c662932f023211047085333998a338c08880bd19fe4cbe07b8131265e07ac6bd533199fe02f47dacfb51d994cbe045807900520294333865100b6) (ReplayFast.packedGroup 6 0x308489d8b97081e2b3431f840d210d103e0f785c30bc21dc4716913b0c7e34142f0877301660e54217840f099241a2528ca4d1a1e294264bc7730bca02cc5688ae7085e0dd41ca8f65054a325c9454c11a27627fc096908692c70f140988211051a0362250c1351821104e079896315ae281452d8aed0b9209640f783751336342c3ca87970bca333435c8219015a104c2504d1f829a30d2685c5c919c706bc5804ccd95ae0dd457d86050c0617946278c75854a325a4cacceb1ac5258e5da87710d6a03cc4b18c750b8626540f78219015a4024250c3c509422b2c93b8e8c932b0f144ca8e0698eb0f146b1899599c63d624b1cbb50ee238b44ca877312c6170c63a8ccd1a0b06bc5754ccd8b862ed43b88e2d199a33b60d78ad4999b44ec5da87730b8609643028603189e0dd415282ad095a1dcc2f28999192f11346984c75835e29624b1c5e50c0a180c4fb89d713f6313c12c8375089a0a946988962932b16f4448c1af15f103ce18e80f28e2f42ec57340f381e6132c33a877f099644ec5da87730cb2154438b477f992e37d44464717a2762b445478a5513fe2b9c4ca81ef1a1519d689d8ad715f6281452d8aed1136325c2a8877e8cab15447b240f384d603cc33a83c5063a44ec6f78c5f0e2e2bec4928af502e2154432a4717976a3d648038477132519d61e2831d0a6e37bc38b40f384d60c7429b80f30746378433a8daa8e2f189461b86c512e519d606680c7019e35046828c7519da01f438b457d812619d2097c1dd04e104b64fb842f13f503ce29b831d025a132c097869b0afa03cc502457d878a132c13590550b7a178c3be86d704e6125e0938ced020a03e46668d1f00622e3c069412f8a6e0c7409684cb04d630dc89d88911be237846fa80f3081237cc6d6846f25161df42228e590dae122c24b849b1bc6376c6a0811f010a0d4c1b587010cc204bc2be8270825b09ac0968de11bde2b2a079cad714b62bb40798ae29c072bb485c8ae29bfb27ec85c89f88d371a6c4464df9940a401c4f24df5886e10c45664df38cae196471687731b5a2bb48fd8ae29be328144fd8df113f1224644d8891111e37c622d91b29bdf111c0998b93022600c476680d2825b03dc135840908de111c0998b93022600c47668c7519da34146a0807d004a04740964ddd8b6e3d226ebc73b0d2643ea6eac2a51df137462658a8f112a2bbc0948d92813f027c859801e947b217421889fa873f0e7c644838106fe05640a9801e8997263c2658a3c90fb21f451e92691515373e2a88dbb8a962be26dbc44b18460e6c1c08fa882f7112c034811701ca326c61e815302f536c69198ee693271df436b87731842294c546899313f936b694485e09b3b295412b8a8e9b3301a47d44d03830a2eb24b9cd03147a09744b94d97841222da696cd2d14b5364e57d8a8f17a227fa6c8c5ad0a051d16077801918791a6e44d83cb111d162e0a7903503ae1d1434d858a8e933b5c3a4478d82523f2a02ecec900ba393232ac1e10ca90a860fc8c9b0f1a2e3415093269b1f4bc443e826112fd361695b80648b3b075c90e44cb84ae096c43e44c7886e10cc44944c58b820dcc0f78d85098e1314265859c9b0b17041b98bcd0bc21dcc05982ad09923f426c1c773189e0a941b78ee69327386c138818303aa07747c989929af739f42c9916a9aef156c3d84d6b880a04cc6ef4d3d9c0e296a69dd05f15dd34c60348b8d022e0c948a44c97885e325a4cacae7151e26542178ec886830d047f24d2d8a2a2952694c2ad09920e5268ec55b00d206f268dc63b0aa2490c2c1470d830a1c3268ac1e1123d344e28a8a049a23145454a4d0f885e421a685c2570ee61df461086d7048e091413880df030607547c9889486830d043a24d07829a2de2681c25904ae25fa67fc14d187933ee0ee88d499f33bcc8e0917099ef155c72e46bb85721aea677c15b0ab23dea675c2390c463dc2674c55704dd0efe2d883be99c7113c2504c899912083a66fc20f0b623f6266ec20f0b620e6a662c25b24bd330e0b28511203131162d8902e887b10f46224cb181b646e2655c35105a932262d8839e9907097490b8e1a81e30f3c0784c6f8b86061a31cc6391a11310e0ea8c1f80d2156c0df406d80da011a5fec77d0dae4b3a263c4c71cf904b6923812c84a707e41294bc19c6e3f625c2c1e11af12df6255918c935b153490144b78a96157c2c044b5896a12da20ac4ab0a0e133a209c069089a102c22786050826105419280db170a04f23c0c25904b6215a3aac7811d1a07f42d88755186a08e4224839f0076007c9088b7e85d70bac6448def1be9246e22a8e748f033a340fe85b10eaa30d40ac878083e716bc2d281f309fd1e0e74685b10f0522de01d8b7e85d73fac1758c828f033d8c00f475583f63a32334c557058e11247fb464985824ab21fdc52d05860fec2f8860f0c22310a2c5c50b1c1d151622583a08a7f032c97783a089f316842d183fb17f9051625e814509b913de48d89ad0796268227ac545174913ce45b845b1159128e792844504550ea689990b516d50d06357921c863b4c7c814902b0a32249218ccb5508a62d7a01fc5571fc5002e019803f009d001e97b800b000d0b9e02a80531a1d0abe2b0856316c1052623c814883cf037c8f740a98ac2162a01fc03f0ea90276337865d055d))) (q (q (ReplayFast.packedGroup 6 0xa9425485990a8a3f64738901106f6058c27f8ade85430c7401081f90d1203dc2d48bb50ee61de439e85e50d320a845458a870aa20dd42178bf126162fac80f8a8d054a2a242238c3d1a6205344bf8537120e07ac0ec83ed026606046cd8edd1a550a865da87711c5a170c0d78aeb0b861dc471681af1fde154474d877d0dae449c22d82a104e231bc0f0842f122d0a8612e89990bfa2bcc57e844715c2175c1504689863a2fa42b08af88ceb18947f6465587f215122d4c9ff1a261dfa265c25b224e114c06f8e350f2913260ac801e895f17ec21d8ba0892f131c21a8ace88f709847b6447186ea34a2207cb711e51062612c8f6c81e72b64229845b15b50086079802115f6281452d85b70aa2062444d825b02a22bb41a18657086a3e3457a43439c5a3cfc74d844f06862e5a0c4c0f30eaa062210ec4531fa906260108a9501e6296c0c4844b15f615442db8a050b9208741be8fd9081a049c08c81130672036c5ec8b97089e42aa206d1090762113c1a1c0db204108765768e931c0610b457a83f91bdd062612b8755152905be07c8b9680430c7407987550041054606f84311e7500860c4816f004203cc0a883c5043a15441e28c2306863d64834847115ca4a121a1c443205e0e842d882a50b862f1c77c421d84d622546c98537092d05460c485c302de054401080f30bc21dcc3be8c210dae2e5c06d821d2366113c81085b50aa2423c43e87bf08f508766e88f8d0e2d06260b78151004203cc4ff85511a26103c1e2885d0b6a308c4fd8a3d0d12114c6fe8eef13f905be18e80f30eaa0624079802102a205bc225821d078a308c1cd85451b6e16a41a18def04971894724421d8b86112c2f0877318422e5c06d8113024e41ac8d98551089e3d94810840d15150626079802102a205bc689821d0aa21d540c4421d88960f146118c2f1bde384a0c4c5e70efa1b5c7618565236627943ed87d901ee37e478d8e9f023e07943b6416f863a112c3aa89ff1b262ed409387731f56044a0a8ca55194e158452c402181e600843aa84ca825b01a46db402181e6112c26485c30c061954096825900420f1433a402183de112c2e185150bce46cc83787730ee2113c39e8c211c5a1ad410e869b15d60df4611902117b23f6406d829b06720a94125811909aa133c9858055027e062406584af208e1a84010868d0c5e0544799821702de022c29b8c588d37449c22d8af31de22b82096c0f3099219542e18d2d0d360f14096469b889619d666e8545029a375232ac7551b39132607989d704ae1d544f244138c463dca207d06f140503ce89d80f30826103c57d8a0514b62b5c2e486550d8e132232ac79d19c513262e48b9701b613242198af524362b8c580857d86e606bc25682ad0f2913262a886571c5a338a207c31d081e104c079913b0afa16f433a84c915a227dc44685510caa1a6c363879d19d91a6e4468f5b0d3610d4567862315aa4c440c2884a8d374acc2b08ad48cab27dc5438bd118de03fc5ea8b96899303cc20784130afa19d42de913b0796132432a85bd0aa21a6c363879d0c0e06bc21b88988d370f545cb80db0d3610dc834469b8d36486c4494655878a358c4fc843b0ca9132620984c90f2a224233ac3c5149a381c1e5843b149e1956231827c8afb16f42f387730ee238b42648ced0bce1dc471687730b7a15440d78cb91131132656888951b9e32e2207c31d081d11ee0f785bd00f2388483587730ee21df431f811f18421ad436b83611eb6085c74f80831fd1103e07984410cea0f145288675099203dc20980f30816103c2de865513ee2a1c0f7855117a231bc5f48bb51eb211ec08f83610ee61dc46108e2d0d6a2e5c5ba857d043119560798675079619541ea841309922f545cb80db1822264c5da4c11888204cc0894bd5a00a1b0232ac3c51ac619544fc440f878a2b446c98d3b07963d640938add089e103a33ac4c901e6104c33a85e70ee238b43b98c2108821dfc5cb8e9b01b6113c8b484248eff413c50146758992104c2f3906f211e1dcc3b8877d18421ad436b85bd1526280c7ad8271248a07840ee8690899303cc5268d2d0ce9104e3bf841314b6096c44d44138efe4c543bf84cb01e6132412d888d08260f1434d83d5112610ec311846321ad2b362b08d1a8eff1dfc52d82591336095c54a8995826233424b1c561035e346c3cc477f863a03cc220877f04ae258c1e2899514a304c411c8c350232044c14691cc932b0f1482a865518bd258e4b1899520de2b524cac6030bce181412c82570bf641bc54989990d8a188c6c14963a0de2be23bfca4d0ceb04b41e283cb1c0e293c32ac13308c6103e5c18b93066e127a096d06f14b103ce20780f314b6226c12d867481e70c7432a840f0efe03cc89d812d12c6265452885bd0efe154432b8e2d1e7e06bc5cb8aeb01be2262528c3c515a22b9c44a8d3b0d12188c227813717a92656079840f0caa04b46b189950c4608e409b8eea92c729542a89068825b1dfc09685c312c62f342f3877318422e5c2a8871692c74afc52a4655881e4c5420784c904b6413c44c44c9a09e2962209cec30ac22262207c31d2276104c2078ad715f6281452d8aed0b9215440f78375085e195c31884ad1601103e20980f3081e08e44b1412d93fe04b432a440fa27630442e185e1192e29442e185e10ee6) (ReplayFast.packedGroup 6 0x145403c88f111fe13fc0fc85df252a141461e8133172606c40f8825089ff145429185df252a0e7446f825d09fd23c629185150bbe4a541ce825709fd16a629185150b520e7227fcde1121d01e627f85df252a148c28a839d0a0a25544bc8de1121e23c412b88ff03f2326c61e8153138235ec03c49c18bfa175c1c38e25256125e629185150b5316a412d825f11fe46c44874959918209844e0487792b221dc130897892b3096412d8852929b268c13088a28d131a2443b825f148d23c60cd8ad48d13095c12d8886873b3e842868523073a23c401f9091073a13fe29185151f4223ba1fec56118f50e761ce9325007d0e761ce83fd1ada0ff41ce85150d1213fc29185150866252a25fc4bf056a0e2482143fd929a0ff41ce85230a2a13fc4aa8de107963754487494d873a25321f4c3e91b592536291851512aa01e62b080788d130e742e185230a2a4b0c4aa43fda52e0e7601f90910739074662f81d121910e7601f8689073a0ff43098c328d13148c01f850d12b21a242e1894c92b3152c84889588d13337401f92e70b86148c286803f0a0a1a24223813316e23334848895912222b4487f88e095a348946488f911cd91a2629186891b6e2b4465c879517ca42824a6cbd9129a45aa5b8c2391d1a04c461a81fb03fa057c5b8860f103d2f5666f8fd902be2f52666c2c5199a4a7266ec03f0a0a424466e815b0de52a362608a8c8e0f0ddc22d870687c70f8c96543c38bae0f0a344c03f21223e846c78de10a4614544aa892d108223bc344890f086e422c6eac9391bc6237c6ea8dda9bc7170c87f4de18472376e28281f304193756282803f03e6100c6ea804d01861d1c0a9820e9bab141496c803e9b1f00fc8488d8e9b3714140f94d8f9b363e8429185151296255427f88ef07aa363a6e8c12904e536de2868523108536b61c18dab88c642721a6c43f0ab60d3403382651bb12cbe6d58b2f141536ae1ea83cf140d366e01f8d9b212214543464d9d90be0f2c4304d9b8a1a366c21984371185366e58d84351149364e09b80d89b1f170c9614d83945610d4433415184b605426bdc939079e252a6b6c5230a2a4be427f4d41941a0f2c50c4d3d8b82170c50c4d3b81ca007a687d25b1791342e1ea83cf16152cbe1e58a1695b3342c5064ad59a1e2b52528cabb08662a72507d0d514a127c6597845320f1017656c805d110d21a64f88a0f098e21a2516ca2d07aa283a103c0eb23ed05ce1038172821f043c1064d3184b22912695d091007d344651784331421257e688825d04ae257a688c9d504b22582681c85b086e279a653cd2b141610d442f4c7d98fa25ac2a6896e98fb153c2aa8a3298f345dc8728ac098ef442c8944c5f8bae3ee2346d2c90d1a2c62391cd3125ea24aa01fc03f0e452fae0948ec692e7006c8d6403f8a4200fc7d085df0a0a25cc0794bd582ae387a4c9c3811c95262632b8e2d1d3611dc3a047938ab61e4a17ec2fd18f231dc17b8c7c92e712e4653405d84c2262201fc5051a224a8401f85210a46245a01fcd110972148462f805d007e264c4b949fd888e392c0998119022600c404a80d29327111c0f58fa10a0a4ab46718e4b02660464089833f01ca051c5f5826b1ada15fc6b349739f4214144fe819b12e626649568993054a10cc6bd405d8a42317c4cc8d8f0a4620e421b85b500ba2f5262fcd11186a057c11c84b90a0a338c8d6403f8a0a00fc68849fd8bbe358c7598c5f22fe066c0ee8d031a79264e0cd89fd132638824ccc54b0aa62662698c437086620fa696c239235934ae21b90e09a53253c48188450996251a689c25b04b220ca688c5df0639343e12b825d12f1342e2178a229a0b130427d4ceda3da43f421789b699c70aec9564cdd8a1a30ba666c037023124462918910994f0b1c956456f886a15ba64bcfc3035d31662ac8ba0985f152c2a989ce9823387c9144beb8a42148c46a8923030a23da5f2c56117c92b46286892e894f129c06c494d8a461434568894c8717055c0af838a922314344884be58a1a25625ecc5230a1a29364a68433125d1c8e2908722861b0c345264bd58a46241a5b8c5051f222f9426d4b07858645621cec2c307fa0e72005c00b1f710e7628284db0b5a0e72576c75508112bae22a909295cb14143344ad984ba097c4294ad5931209645234ad187aa24ba438c25f10e12a362fd837d0b6529ae920879494a32c1c58c4a4d924e0f3c49549fb84ba25da4ebc4491c3e224616483a090fb4bbc069484b885e10cc535412b88aa04aa3edc1d71d3d1f66311813706a91dfe21b842f11711a6e12b869a8adf11542da856e8e2f053460f469b97ce1df436b8e310aee09c22bdc93d155115be93086590af615bc8ad468da59210dc46046898a46152c4aa45a98a46210227fc5231259131e12f8cb8892f0e142b44473898e125c44642a183f21c72079c02103f23a342d485c301e62a3c68882a081e70c740798689176a1df436b8f5917d22e9c3b985b50aa2158427f8605200e09c423981e10d1a1a6c7c68af28d3722642188aea8d1b181444c8cb9122d13fe903889885432ed43b88e2d035e2a4a079c02103f2471c18e8021176a1dc471681f90542083c0a68e8b0d1216a42e18e9b1df213fc15283a30a8a0fe407944ff976a1dc435a8e2d0ee61cf40a685c30aa23fbc77c86971c86)) (q (ReplayFast.packedGroup 6 0x334408b812701b601848dc83870c062f421c3cedf025a334409981270ef61b843b9873d007e2c2c1c38c5514fa29e41ea84331662428c6274c559dbe33440998127089a01a408b803f1936039461e81f9029a054c736801f06c6125c5988b5d179e2d82598c3d524092c2e6688127089a01a408b855b0ef61b845858b311856299c7b18a7896633b7c034855b0ee6179439e8ba7007e20dc5988e1506ea31d47b64b31969a3d8c5984b0b96162c7471b83cf18a90e1e7498b23070e298271bca6101d22c521c3ce930bfa30f40fc8c9b029a054c5e783871c6e2c9a7b6cb5d1c064c2c12b81f914f12f6e7948f591eda3a4c55085c3007e2af41ea84330bc21dcc3bc863b0ab601a45ed85971a623b7c5604d318e7a15446278d3109a13db67ac8aad1eda3ca455e4f6d9eb2170c01f83cf0bc2156c034812d15423d8e1b98bda9eb3170c01f85e30ee238b48cc4f53826611348fc811307da17f40fc80e5070e0a6c24b853506da3d4c5874e119b5638427a4cc7507293cee67f8fe49e5704a45e84f2587064a7a791c03118b93bde2a68e2e9c23384407a8019041d0b1621b82c497172e2c1064edf82b6264a717c5e30ee63b5c39e8e2e9a630a946984e2f895a3bdc7108fe49c2b0dd470241d18a5207426d5c3ed1706118c19b8b0e992b056c1f68e2f187a083c5c085351bde16c46d549fb8ad214d24c3c98704ae27ea644c16516a12ff60998b93022635c423692b497f7155c2fe8041092a0aec97d406382b631040318c3d1c212cd62e18ad597fa178a55dc5fb0495264e2ab820f11e316bc0fe81fb09be0aec165801e910f23c48f0842f169101069118041003d21f62218133232621f2440c449058e055c0af807282f72d2421888c0825b381c4e0820d02f63344066812c8a7f155c20182c106da3254792831e894f02143b6438188860fe41c083a10626129a162c42f11050ade0ad8fbb04160adc1629046894f110c1fc83a1070214fc2534765895a1cf479b8fe503da463a387c15322390e061fc902f01ae0e0405d4689895a3b7a2bdc2c7087914061638c1d1c0e264c80a44a59c2a00fc34484a518f2061c280805c894b00fc2528e15154e2a2455488810a9a14047bf44a5807e1a2470a857b09491a2688c843d054a3bdc56a44a5807e129466f457b8bc21dec37087730bca140455d88870d121c3c7458c3d19362acc0a98c23018e05cc703801e8a03180c2568ef718920a940a68449191112962a6857b0ec9039e073829b094a136479144a58aae083c28082bb208d0a6e6718e4b17f5018e2fd84470ab2056c620861500c6447471785010b62122c14d8b3488db111c0998113261e0db4252841f08d921f609983f910fa1512794c13319a13c8e2ab85fb01ce12546c58e4a9b63111c08980db0bfa3efc24a8345064a1bac4c292d7121934c60a68db09923424454f42cd888e04cc1fc9309022615146b882cd2431261e69889869703056c6488c410b5e07ec7c88b809c0b01a47024f09858e2f52780c19b14bd3be616392989a7f056c1618d3e9dd745ec4d34ee79906240a76ec7bf1db904be097897a9dbb04bc4714ecf8aa22552765c7bf12613b0e15d8d8a916f2f0445b4e418a9e3902759c8e9098e20d2724c8ed1c9220d2757c1e1235539d60ad8c1c8f7b0b1c3de4e7183b2260a60fcc1f038234725e0cbc1057a378a0dec1bd038206fa020c0e5008139b677391d7027922de10888b71781392621a8f649b6336c460f4e378036125a6e3c56d1b8d38be2ac919e9c430534152854690b3097c12b88589093097c12e88489c1f153c9604d3f9f3239b45c085af044113862ac922709c20b3469f4dfda60237f24e0c5b1138103ce2ef80f29b0b11346c24df58b8a37d221cc08508712fee6718bfa9c17458c5ea4c5f8a52317a20ac551082935ae2238d6a89f314b427c460d8c1a0462671c4bb19c5025e2da80968447088c9494e0786fe3d8a702c43321592dd62e38b7497b710cc5ed4e038b6e18ca03fc07f1d9532a62198ca89bfb11248b94df98a9642126fac51920fd02ae01780aa88c3047c2304045823e01126f9c3d1259910e61a884389be3154493945138a26413a6f1d21f042137862a8854b1465151e68e85471719375613089a692c32584130825910f125864bd825b10a921c681988711ba9216e42d826112c1376e4c18261110127564ea825b10b537568198a409b6f22cc5d488c49b5b36444c582591491364612e825712f5363e6c7898b04c222226c7c25d04be21526bdcd2b1492096c4444d6d8b463642695c25f04ae21e2689d01f156d33be2eb85af0a05337e5e68c6f1c2533761528fa28c6316d42568ef7071e18c2666cb1d086a229a619c14d222a13525f2c42d086a22e25eccbd9086e10bc4314bd9941210c442f4b718b623d8c4e04ad5910e10d455d4ad190ce10c45114a5d941a10cc5154837a1f220da523c849086a25a24e0d0b3208d25e6508842f144d244652e842d14bd23c68f08b18906f44dc58e44ff8f2a06ba1cec86b086e28420f8c9651972212203ccc6f007f01e427f803f0a0a08e4677403f89fe01e41ce803f106e07c41308b711b6d20de69580788b53344c41b826111a513fe03c803f09fe1564282815b09c20b1456844ff80f20e7401f9091122209740f8c50d0a46238203cc5a90a46) (q (ReplayFast.packedGroup 6 0x68c0b983d504ee04a476390ed1205068e6e888548333170c01f85e30efa1b5c0cc89c522f6253a0ccc1f90b8600fc2f1877d0dae1dcc33e871901b6066403c827702522ecc0d1827884ef170c01f85e30efa1b5c8bd8844833300fc795885482e7229c4d38beb126103fe04180871eb202c46c785c3007e262c55e85011542154c65440dd9316363c063c553054d02c67ac8083010e170c01f819b1b5a02c40638abd08663c2455040b1810e3d640cd8dad0b8600fc05880c78bc61df436b8edc8163021c7ac819b1b5a170c01f898b0127154c0c34083810e3d6404980dd1b1e020c46480c70161038e0cc8270818f10dc2188b231f1a2d4a058d13100f1020e0438f5901ba024c2e180c7007e178c3be86d70ee6308439e80b1226203fc21580e302e60d8421b808282e70fe41d082a509aa3de477340ff9eb2021c06e8d8f00f102c66c785c3007e178c3be86d70ee61cf489880b10856038c07f917b108a10dc49840ff87f230f427e83a081c7215421b8431134e3e344de40dd8b86031c01f85e30efa1b5c0438f5901ba272c8bd895481bb031c2e1803f0bc61dcc61080930266111c08980db23722e4c02c86a7010e3d6403281728127170c063803f0bc61df436b80871eb2037404988c913962d740948ec712a9024e6c785c3007e178c3be86d70ee21ad43b98c2104ee0e1c155912d081611c40f791b91c36491413982191d3203fc049885501c6320c8bd8677173e103a238c879086a29e21c3c03f0aaa31dc79589c48557363c058c5c3016109de6c785c3007e178c3b9873d04ee48c4215912d05563334263843311890aae1be8c33187909de2e1803f0bc61df436b855518ee4b3c4e240dd8b86031c01f85e30efa1b5c3b98c21010e3d640cd8d9101ba29f44e591b91c363bcc13880db0332049c0c3842b022503760438f59018e066c6c885c3007e178c3be86d70ee63084226827701ba18041558361086629e48dc913f1de50d862e1803f0bc61df436b8eeb12610aae01f89c51952269a06ecf59010e031c13b819b1b22170c0588555241227141ea80dc816300fc0584277889a066c2e1803f0bc61dcc61086a70e7a177c7f091cf1c0e00844e090af041a083c0a6801901ba180434b84d5220e0a947d483a100b2465406d91b902e725ec7c7890281bb066c6c89178818f3d64560808718f2262c06381731b1e22242e180dd154210dc15341739eb2170c043898b01ba2a84222803f00ca04cc5248b930226036c0a0842f156e36ac55683cb0bc236343b941419eb2021c6d6807881bb3f841fc9325155a4a644898a93054a053c1e8851a818f3d64560808718f2262c2e1803f157a031c550843307aa17843b981891492066c6c78ca8818f3d6455e808718f2262c2e1803f0b6a3f84992912b0bc21dcc06392c11111031e2e1803f1eb22af4560808718f23f84992912b0bc21dcc39e8e071382019434b820f1b5a441c66f842d156d02c62f18ba71c05021e76f8f59070e021c05880c701b9020e2e18f59007e178c3be86d70ee21ad47168773184221e40f791b9237e2fa474d8e9f0432020c1b0862c81bb170c01f85e30efa1b5c23780dd04be3b2c0a087bf12a905062e1803f0bc61dcc2a884c681bb170c01f85e30efa1b5c3b88e2d0f661ed4464884521423a6c2a8856503c23ad413b811f094d02c61c38f591112021c0638aa1086e2b040588d7b0555031e1fc9229013e00544eb40b19eb2156c22283871112326c0fc89131a1215443b985e5013e2a8421b8b0b054a0aa4549836d068a0c9438c80db0dd62adc6c580eb0e1e007a04fc3f92452381c38789d6810f0e1c0c88f59010e031c695809f016212c42e1803f0bc61df436b87710d6a1dcc0598c2115aa2c7453c81ef2372386c922821904e63a6406e814101f21a849748de8816334ac2e1803f0bc61dc435a8773184216d446488a7118a21e41ea843303de46e470d9245098a086474c809302822ef4058409f8b8600fc2f1877d0dae1dc435a877318423f840b98ad51c0e11242ad8a79073e27040f791b921a20b2410c80db02a602b470f809e82e7170c01f85e30ee238b46db40c7810e3d641c380c702e611c4258c437086a2c72238c25f15aa2d74155c551054f00fc83441739192154445388c503f2326c2e1803f0bc61dc47168c3d029a054c5cf8e43119a12a40b9806f17e222f20b9c5d71b6d031e0fc8c9b0b863d6401f80870bc60e1c2248fe11d1630f470381531c3e007c1cd80c7013e05cc06d82a7166a2ce480f8b4c854f23144598bab1179021e7ac83870b8600fc2da888915822af421a8087054e29241558aa107aa32a426285e1155a1dcc3b88c211c5a11c455b843f07062e5c06d8c190c3511c6059847085572af47f0893d15590a9e7ac83871582021c55e85c3007e178c1538aa10aa232a2153c1f919363f8461e8e07155a054c00f871901d6344a043c889157a10d43fe87fb0b8600fc3018d7b03f2244c2f187730ef21dc43bd873d01661a6435a86e10cbe2a841ea8c4f05560a9c5988107014230f49029117029a0d4c7218599096218ac32192370302021c77a812504312cc655083970b2e33fc268465f8892197c1cf4ad58b8600fc56a4b0b9112170c01f85b50bc61dcc39e926709aa33fc52443879eb2170c01f8bdb0bc61dcc610844d00d2) (ReplayFast.packedGroup 6 0x28bc1e7803f0b8217843b98a33016a25bc0cd818913c102d62ad8069025a020e7b18a1080c7018401f80830332068c03183ed01ba180421580b517b217ec2318b83070609f419280d30972175c93f40d38b7a422476b8f9510d102d60a080dd0856020c03183ed0332177c09991f9202e044c0188993239a034c4fe8209016a3b4c1c289fb19c5050606e80610106018c0d1803f02820fb41b68bd908c6127c0938d030c0a401a0a0c0830b7a0db401f926d089e178c3b88e2d1fbd03760308199007e0374041806307da06642ef813323f2405c4c98dab028227f46f7801b070a338c2fe81f913f5050603180830bbe066464a8133202e36ac223811300c2152c1f681a3007e4244160930f06da16f419281870bc60b343b985e51dae0d1c197916680c7018c0cc8083034601840a0803f1dbe14fc681827912ca06040f84063828210ac0cc808300c200fc2ef813317fa046408983c50806018c1b0842f23f2039c4b391b723550d8601f8141085606640418bfd078a04cc20181190226177c03181a300c2279c0f889648303281c1e889f682830d840cc8061007e03760a080dd0a9641a20a0cc3f0b7a05040c04361834606640418061007e177c099844717fa044c08c83c50806036c031854b1eca179c4af8773194230f407480e50bca055c725855717f60aec19282cd1b621bac197c25d12cd0b3690089e684f310dc6ce8eaf106907c60ee91aa834714040ccc08300c20664215827903460fb40f88a0d15b210dc2318b8310ce2c3c0998337023107c601f80610106066413c81a3042a0aac2de8d030c0218145da81f10ee50aae2de82aa842b10ac099811302323ca40328e1083470184041819904f2068c10a8a0d086e219a10ac0610106066413c81a31a061804302803f0b7a178c3b982ab03e307c410a8eb28557178c3bc855b1599068e0308083033209e401f81a3143235042e0903d0bc1068e0cc808300c209e401f8f29095a18042da85bd0bc6390c3b98771029a38b410781ed0c623cdc50381a3074a3ac213cc42b07f23e3477783a1054a09dc5689325147a37cc50a843110c109de7778bbf10f90666030803f033237848344199810601840cc89ef04be09744338f2912d50666301808300c200fc25680b1028207e42de8bc71c8502c6794806512bd020e058808300c200fc2ef8501194e3b7c4c9819b029a09dc3548ba70bce06642f1427784ee10cc4f689690e1a277213bc96513ce1c344ec414b92ca10cc4b4412f90ca10c451040b181061814030803f016204bc0888a5d0296020c0308111194e066c13b803f0bbe25944ec9329029e075c1a0412f807e018404180b1025e29740d1843312d2390447641a392ca3904474412f807e01842f38773010602c43008605025e360c5238e411c9104be70386a70e7a066c4e0820f029a3f944f788ef12d616744ef40b1816204446538a5d0b7a3bda088cfe1264a384a058c42b0bce02c43b9812d0e7a360c7d180bf854a0e7a058c5e70ee63b5c39e8601194e29742568c491c423e8a041c061007e177c04185011dbe021c0588d63212228b42df81870a9e0442058c061007e020c76f80870a963d92041c061007e177c05880bf010631f40978f64810702fc0588061007e068c98d808284ef27b41ea89e6834702c4030803f0bce3d943be854d0dae27bc51581a31ba2219a0d1c9ef0efa1b5c668812704e502fe0588061007e3f849928e130bce3d943bd854d18fa1b844f78a2b143204b457588668163018401f85df0c06021c05881a301062cbc6b1827707aa27b412f825710ca27746688e2f193630f474580bf0b7e054c3a38a2c84ef180c4f3825f04ae217c4ec8cd11c5e326c61e8e8b017e461c0a987468347179c3b9873d034627b451582571fca33fc4ee41a38bce1dcc39e81a304ee05040fc827904be26b4433427983f226b44f742778ab6381470a85931dee27bc51182571856277a0d1c9e7141a095c7f28cff13b1021e04380dc81633f84301812d016106666b185bf212228b20c0c54b030d05ce1638449171a484421e832e828321644ea412f81064724994814f022333544b440dd9092216a058c061007e02c442c825f187a21844328867029a0442058c9e9264a1292043c19b12bd020e8738a0c80c3170c030803f0106178c3be86d70c0a021c7ac8edc8107020c2808061085618140588f59154210bc21b8ab7111204cc7df81131226292406d8d091d022e5a03cccb1022501860438f5900c203746c7812f0aa601e2097c5c3007e178c3be86d70f7e238a06ec0830a0202c422285c300c200fc2f1877d0dae1dc471687730bca30840438f590bbe04cc08991f91326036c0ab91b901ba0974765812f1f7e3d4c5fe8c6f17f646a48ae40dd8b8600fc2f18773184204cc222811301b646e43b88e2d0bbe25ec7df8f53137a407c4d940619eb2018404380dc80c33d64043898b0162020c2e1803f0266111c071811312262a8406d8061132647e40a681570bc6154c0ec91530ee61de40a08eb51e7202cc34c81f91f7e0394020909103022adc24b8a9321d20be41ca40e39dde0b32058c0831eb202c4071850101ff333421984371189038e0438f590162363c04185c3007e03fc2f187730efa308436b8501033231bc0b98a79138a038c70d41738b8600fc2f1877d0dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c051c1c72181028611c85d103a608342d792a880ff08e47e3401180fe15b474b82390ac2309c6dc81030a96004423992b314a5004611c80a10472032c1b78c7305da004203fc56d0c4208e4235807f0e2a0a245c5820d042203042d885ab0b4a16bc0fe85f30a66392c26b84d9050a0504008836706d2322c6808d191b7205f46e5407f84723f1c11c810f08d615b4299810901460304065836f04fe322c0e78ce718e6072c008869d1b020b9c6b08dcb004a0d94092807e8213188411c881e814708e4065836f0422004426c8c6d1b5e0b8463540a18c421c540cb828e80e701cc08482390eaa02840d188d11656028c0cc82b703e225744e9826103b232e43af81d116da45f46424199814602840d188d1208a2dac3aa8b2b0b7210dc1e282391d1608347558211150a16c451d814d04b618cc37a8bbb16da427422791ea81471d5405081a316562d1c1e380a2814308e40c480a107e2066415b895d13a607646be8eab1476070c6ad816302ca317c5b6419981420fc43aa8189165616e4468843704722dac8228ce51d16083410885b1029a06644688a8504b60fc431986f517762db484e8b8b089e3cbc68b40a18312234411c8b47014207b415b895d13a607646be8e8b041a08440fe81b301da331a0f6c18911a208e48228199168e08e47558a3b0b9e23447458a8504b61d5459585b9086e4372051c7d916c902863aa818916560dcc2dc88d1086e20c4417823905be085415b81f113a6098413780a30142083475581ed1476173c73e8e45096a42445b6426f8eaa2cac21b8bf4842b06242018b650eaa2cac2dc88d1086e08e48228e8b1d562a1451d825b0413173c86e41898472188420381890be9042603982390eaa04240d188d1165641740ccc19916c9068e1e28fce822308e46c9410982e62c0411c81a3021204446e241098a0a08e40b9810911a22cac0cc81f1086e16e45808b6506ce3b7c4e98261105607644ae41a3847204240d1820d03fa0a6a0d1c23902e604244688b2b086e16e40d18b0107da2d941b3850503e225747458211150a056c12d918513a507c676f9138834705cc46882390812066609b841319d6065e108810f036632d2084c17304720ea488f8173160223445958437075241145b58f9b0e620aa411c8537184a36d40cb83ed16ca0d9c0738dbf240a0424664419796022cac5b582a90752411421b8b47081241d4137870b0ab61a7c4e984d5029e25720b9c17307fe1e0a0b9c2391f8e08e40b98fcc8313169410641739d0a101407f817303122bcc44c8ae122762be42a885c71d2e296412d90dc831305cc20280ff0a0a3a1411c8211029a0dbc008836716722c745ae855103030aa4820907482e71414293926b02e6280c57e9051124505ce293840501fe14147428621047205cc43588c51166229c42288cd0b9e0d9c16886ef054a3eec42a85571d0e154c0ec88bd0b0e11443b086f9249105ce29384050c4208e474b820d042216c42d585af03fa136426b8ee91c9618540a0801106ce253c5b08a2f14f2059474392f31a1a037c5a6414186660a8a088c52512b9039e2dc864f0d3e0aa426785971cf901ce5648073078a039c11e913d158a15b479c8111157a050455683c708aa2a846e587d108cd050655e81971582244c6fa8477027234e2088c23d227a2b1430f8e2b0bea27cc2d2891302ca3584774820a81cf01cc54980e7157a0f4c1e68aa11fc22ab2073c23d078a187c71583eb0bf22ab41e48381154101ce039823d080e44f4073407380e6187c11e84050bea1744073cf391b8d01ce5498889157a10d41b380731582244c29285011dbe2a846c7898b0b7207642a9882a80e72a4c55e83670b6e15440398aa11f6e0aa47ce844f181a114c79c8aad156e1744071c3f321b501ce11e8889086a0ffc7458fe1184635ec8ab873e80d7307416384490aae48448b0803700e64b1403540dd907a10bc41d40d390fe10c454c40b58e7a3b5c7d191a7174902c63bf8b110862228a049c8c308622d2a043c83f08622502041c04305320eb431b40638b820f3c5e6406180c2018c0418087012614041ce409380c60184043808310d600fc2da8bb50efa2e9c36b809324a625ba049c9f3187e278474f81e111e5021e043806100c6020c4358093073a10c47c68a268127018c03085bd13e6020c435825f007e37840c3408780c2018c51789f3010621ac21a8129010e28441ea812904be00fc7d84087945e00fc7f08111143a170448d408380c2018c2ef80830266111c04380e3012625e480b811323f236ac5fe846d01cd024e0308063010616f44f9803f1e5225bc12e8092810f018c0308083026627cc01f8a33010e09dc7948a11042a405c4b78a1d00b20f2c2f387730d4e3e3c479408780c2018c5198083007e3ca40588c7d20d1020e0308063007e28bc0418a1d1d26284468883d5016a25bc04385531ec902d676f806100c628bc0418a1d1d2628441ea8d11146602d44b7808724fa053c47940b587aa00fc2ad85e71c0a1dcc3bc85970c7634c2041c06300c228bc4f9803f0b820f3c2f087730ef21cf431d80830c02344421691cf144e280c21e8367054a0b1c2c38e1d146607544b787170931020e0308063145e0f3c01f85c10bc22e9c2da80b5010625bc2a980870c65020e2ab806902e6020a05ac06100c6) (ReplayFast.packedGroup 6 0x40f20c9c561032518de3ec8010825f04bc21a86368cfb114c88b918901f237da043c087086a446a32fc65f085a10c4428465f936e10d44274637885a218a318cdf71dca03e463f462b88aa22aa30dcdd5114d17e65e78d430e75179e0a781aa89f3158c27c45c399ba10f22e0c4ab226913e6285928e802b0054387437f86fe1aea1fdc4f907f515be2e3856e8327153c0c9459d84ae4c622bec44d1b3115ee12b8f1a80170c4c00545438b8e462a07dc11b01f5127e31f849f089e3b6a29fc01b2239146e2d68fd8816f02dc06a43d1922e0f44493408386ba020a06bc0bb01ad140e975855700c2004416082391d3913fe21d842489fb1d5403044f591ba10cc46b4497892e150a270c54b1d9d13762ab84e109b913a612f90d2892f078424b44e784ba0694886917a89c341c429a44d983b2069a26ac55307d913166eb8fe4896f389c38c44b583f21d1412a44b194f6298c1e38a68894f14644ae44a59266146459243b184ae0ec21c2cf65070a061a24fc5c303de3d1224cc5b90c9d125e0ec898c88e7056c69f853509c111c60b28a6e88db241428c8a7e88c714a495040f5829e03d2209cbc30e923dd20b5c16b1dd24a92035c57b00d5103e8638b1c88132d7c46581291585037606e8431086e24a2186c30d12a224fc1e3893287db076475d43ad83b20d020bdcbe502f50e9628b80e68737234421a8b6486cb0e6c445825b14950a2e2a9836483db319414581ec8743152c822439f965610dc468439d961a2ca41688ad6865f0cbc5b5439b84be095c43d4395896e3af45dc438786c602d21c0c381086e10c44cf43858b7e170c5164381909a10bc4274369948a10cc51f42c5954609744d44287850e263414382c486cb09748d143619592095c542424d80d20ad4126435b9592097c4684347a3ea0e6a17ec30305f90cbe53f818513990c0e12c825d14950bf64be825713190abe17c8433055d0be62b0907c822316c408842eb990e0c0c6468c80858b097c42b410f821e2c5c21888a881a70b1406941a387f2068a147c3ff073618442fa428988764332143c26104ba222a13dc551167d09de30f85f48347311410640f58b6e430a051d2d3003d01ce45282611349004611c826f1f4201cc11c84a1002226540394037842205648d64011a36200447428073026201cc11c80371bc6006c051828f06de183c30881131d8603d2051c239006e378c00d829b0472004410681c30a6a071c67740379d1a028c0398239002207e40988211051203441478089076e184401b8113208e45d41968b9881473a3461a836f1b2e070c2d285af03f208e40d18537014614ca0d1cf8104ed01ce039823900220fb46c9407380223a14935807282c31e041ad887a80e709ec11c8535186a01cc01d815f1d1600841b781a280e70dbc3aa827b0a6a30d477482391d1608340fe829b208e05840bb8021060a0f14010831d25a605340394161847208340fd81e902c101ce87b828700e616f42a58ed5179a210412d88fe850f24cc4a8895722fa3e720cbcdff032e323a13dc239041a08e461a80110b5e07f40fc81f30a6e057c72592d305d600442eb8287255209ea143c01103a609ee143846904f50bae0e181c705d509ee10685b10b4a09ea175c5d70982140a173cc4102b616bc8ec40e180760382166c711092e007a14cc08b20250a2e17c82ed1b11008e00d82ce802308e4137801105161884011428b85160044576862300450a2e0088289847204c406c428588aa247213fc2a91819008e098802280231d54008427984f2317213ec27d09ce13a46dc427d9aaa13946b042799aaa0bb46ac4277834600820d8c5531945067611d92d51f0106660d88254804708e4011828a80ff351465e819d1a9901ce69488f2802308e4108828d002208e4935922d01ad004661a823900fe0664039801101c206ce67191ac82e7104c0e28cea81c33d74167401180e600440ad817308120ea431180e082e70f14008817280e701fc008826d09b24a44039413784b61c1a03fc23904fa01fc11c81370bbe4a442048413036609dc67b4137802209b40394011847208441468279026e00442ef8acb007e41ba13ec40919d604dc011427984720364008803f078a41ba070c0e11c7509de0e28ceb06dd09be1468210842b13d47f24023841a088c0684003804a008c00141ed98c20b8463141a385fa0baa0ccc03b0421065e1768e0882fb2d0422d8b548283158488941118b5e0a8a081c56120490046008810319d608e420981370222065c44d41118022152c08182390826075408888b50ac2171c30c87990c76160c2928846822333ac11c8413026e065a087c437085e22fa081c2390c4610147b5828d0221004611c8011159610240818ae315ea11542358dc28207152c0db8acb0206231c58f8b3b06e615843a18b5f1dbe271c4a882610a4a076465c903682071024565836701430dbc6de401184723f349358239002202847c185270a0a152c0818865114222b446085c90b720dcc3b284fe8207043c74b8102821f0d9c2b085810eba38b463d889d1f3a22ba081c85d111e2234437913b112a17242be40a1802208e42b680a11126230c456856105a236e2050c56d002208e4235836f0ac2372c6e0836708aa223a008c6210472004408180a10021042611c86210142040e144820d0b5e)) (q (ReplayFast.packedGroup 6 0x95c1e5855d21421e7436b87bf12311476396851d179208f448c81c117091cb60e983ca89ab246428e84d515ba15441e5855d0a3207842c1875f0eba1cf471686190b22341c268451d89aa14722f9c5550a3246d226ac3cb0aba135448c872d1322468491e8ae289ab1cb440b84d515c61cac4c8891903b217444fc83cb0aba08f412e85530be6187c56d85c919e23f1423c8e7889ab1cb44c883cb0aba4a2448c852309a9205e39689910aa60f2c2ae85050a4e2464571928907d91cb60ad92a10a4e140c57145d9a0961cb21e5c01112322a242ec89f9079626445708733a3323f048bd472f8da22e9c68445d980222a2448c8ae10bb21cbc2938add0ac2341c8fe472f92322b8c39792d713211766570873315c600fc5da87730e7a176456e92ed1fc917662ec80111512246425c92a10a0613ec4c8814d02c63b42399c0111512246411881e10ac236046e681eb0a324a8456e43cb923200444fc8ae100c22b8c39992a115ba14640088a89123207842b083cb038a367a399cae100222a2448c85050a4e2b742a881e10ac23b148cc472f802201842ef92eb02b61476571891915ba14745da87790c761cbc2b08ae08e5f1544291858303c21cae0088a888e0f16c474a40038006011a37cc45525fd1a6648391db1071026e2d98e630136498a2fbc909218a23e2272c04300ae0d5c78e43cb8a3215846f2400b80163df21dacf5707790ece231801085a73e1495540af84c21e0204ec3730b8a10cc22a83c718f61a6426687950f2e1e6c05986f90dc220b41d98481005e02bc169809c83470fd45cd40b78ba617da044c923016e1414044904f124902de0448925007e34da044c1a31a6e02dc48e808910720ed46998e5f0bee174c656870715ca245a1dac435078a0fcc40b89188113068c044891704ef0ffc8f385a30bed022605b891d034634dc0448d330bee174c383408988660f141f9891908aa171c1b984810e661cbc37c8e2d076a0ecc63d80ad09ca215449080891eed068e0d180b7880a02da0d1c277123e247439589191d0a068c2a883cb19a220e21e5ce85120e2f2c27442778a4e09da0d1c90703d623540ee8d26816f068c05b82779242158c69c81d31a5d02de69980b7079624942e88276816f02dc00883eb00c22492395c3a308de11ac22a8d34869f0d3c395435d9e0a1b8c1d7835d18e2379a013c027008e48dc03e8d2490ab101c829485190a223640ee890a90a3078473844e783ae139a14fc907053e2482426c61f1c75008e009802284a3071412840ef81de1c62424c5571c7120fe4838cf911a920d66aa835d1ab906ee0e581c50375201629385f282bb18ac82c84da82ab05540ae8f608ff7019c0de462b96e603422d6c4530c5515c62968fd282ab156425e815509bd05762d6815d1c3d018e031914d079e15c473b47b38bf610fc6bb44f18b8a13c23c1c447058e4a6a190c36d0aae0b041908e5c85d70bac6fd4761865a1d8234bc3670d2d1dfe2a985110ac61dfa113c52d044d1e062a9877f9e3e46d23bec45508fe201484046958ac61a5234bc50f0d2d1dd62298ae68ecb154c2a588e284030aec16582008e8f4a54298849703d61d1a3b0c389087e11ac2114749922a097c42347478ada45f46cf47458a32211a3a1c951086a211a39acb2b08662d9238bc951086624ca38ac715125610bc4a04715885a2672387d0830e6a37e2386cea70e17101c0084707878e0f4c48c45979cfa165c6ee43d787ae268421b88508ddf154483245f98ace180c2fc46bb8b8e2e2235ac56117111aa62db8551093d1a8644890ce8d3b3dbc8b843a58aa20e9234cca6b18f51a5e2b18f50893f172c2b1845517110f5e2198f2087a345bc24f43cb87a20f2c1eb89188cfb2a842198abc8c1b3a4c43e430580620c1227cc47b00c1127e54c842d153503360668cd0881f342c207447b81fa115e26182ce870f01a43118e3b026a18321a6ca8104b2273a167c239026208448fc8cd116fd0afe2b081af02820e1c3ca42ab81ca044a07ac55501e9099606f8ee484c7053c71f40fd81fa01820f1c067059d03f628a80fc82ff0afc3118e3d1ec103f60bf82ab236203f20c9c1f904ca4aea07ec1e30c6e064c5da877301fa1d54896834d0bca02cc2de82630cfa115a07ec75500222ed43bc86ab0ee602cc07f834d08ae08e499185bd1206154427c8775150203f45338455105a041c88b40fd87aa0e0c1f88b8b213a345c22780fd222d115e23d825b14c10d369918a788327130c31b819304b646c44f0426394e22c5421b932283c705fc4358755176a1de435588450ee238b431b88c509f223342de84570aa21ed43d9801103221dec370863b0ee609b42db80ff114e19641ea812b19ae22cc15285d7093e21e41318bf1117a12fc1a683630b0e48140f1916d1de9127e5da87711c5a127c8938383117911ee2db80ff0eb5064e5178de1086a41a20bfd04f02fe064c2619131176a16dc3b98771236225ec4b0926919721a5a0c9cbb50ee61cf423d84ad03263f9223dcbb50ee6130c898817f04c232e42db92c108f6004431b912d0fa22c7234bc97b137a25bc1a189a6832716f40c9417f976a16f40bf903d10a905fe2619131176a1de435586990b7a1a5c435884509f2053c91e81d9119a390c0bf855d0952058c85f88b30c6e24f446246978b7a) (ReplayFast.packedGroup 6 0x4d433e42af8fb643cc81a406f8a4e01ba122c5cd0ac6455209ac245026a04f68488010826b04f409a927514990ab60c28200848b0b3c07f413d855e04d491e8102826b04f438b8011048a040c156813521220b2c0a28734855b1c5c08185110ac61cb43af8ed718ae1cd209ec0ff085604f42fd82ac848b04f42fd80ff08560914156c7b10aae0b3a122c103032203fc0cd82ac840315843008605048905d647e843311f105c607f81030322066c530843314f1052e4ec843313b904f62158715027a49940a5817502e211ec281888682eb08ec3d885ab0415052e08180ff0aae05d441b8887040205160ec814f028904f638a810301fe053409e855702ea20dc443820103b2051628c8340827b1c54215813d0a0a05142918170828b188411d8c4d1f0104f638a8011020603fc300813d110e42440a281710b7a0abc1f641458c4214b43a7413d88ae03fa081c10301fe265409e814b007e413c0a2413d820603fc09e86210262207a09ec23b0207040c09e82d31f4213e407f855b157605c2169cedf03ee0b2e592843316bd0ab6531843314f5085e109806083ef3e84030414b935210cc4e34103820604f69058fa1029613d430287bf0d9a38b48cc814482070b4c76f8605020604f452885c903ee10cc49681e1192e2c8a0fbc5c91dbe18144a581e1192e2d7209ec10301fe471430085ff0c0a04f40fb843311fa07bc2e4894f095a15840d782450f2a060c39e82ad1a3a0e3c27641f781fe10ac8e2813d020601a48f4855b0c02181447c85c903de0b2c4988561057e091428285070306293468e8f930ba205640e18d04827b040c07f85fb0d8a1804302851903ee078416587bf0d9e1b44369873d0d7218ec1eb85830b0e12a42c88599055e0d8c10b85d1027a058c19683d109f507de2ad842b0c02172415f867c820703fc0fb8edf09a2297408184dd93ce10cc4f644d191d210cc476410381fe07dc0f08519020634420fbc06923d217ec2ea8b7903ee08c40a98e01006e0cb45c6410381fe1804256810307af13440a68c1e87a317b401b42d399da0f4407f8edf110e01a42ad842b0c0a20dc16992c7159a0d8c3698df104e2053462142d39dbe221c28c87148597071c0e68f928403212c48841b78b563a520a2c9c50866269a07fc1451f42080434680fd036e43dc2fd842b01fe0b2c4428d7707ae1c8c2f9851905a50b2e7d08ca721420b2c1eb855b04021a3407f87991a36146439142cb8f3a1b5c8bd8722840308042ab842b059606dc87b85fb0f6105b6725832d02d90b2e7d08ca70b920b2c0d780fe85973e846538797174e34243914201910a3e8465385c90c0a1c8c0f09155028b158407f406f8aae17542fd8ff309720b2c10085b300de05148fa44738ba217c21edc54b17bd094e2968010833306642398a83187e094a0cccb690aa204d45638199119e0f6c59484370b72097c917895a887b04d45638199119e2d8c1ed8b290b72097c5b6854d21a50f6e1ed8e7504a50f6e22482530ab62da42a883db1472172494a82bf16d90f6e5b4855107b611cc1348a8284a706644678253086e2ca42188b59026a10f4163874686ab110c94d425393a2094c5b48135158e256c0eb8199119e097c0f5855306aa053460e8b2907c316e4726435584a62da409a8ac712b6075c76485b917ae2204594425389860d520ccc4731506094c09a867481cb326c0fc80e5241e066429f425388e62a0c0fc8253188204d4563895b04a627442a983e1030613740a684e687c311cc541825312b607e409a8ac704aa03948bd829b0da6141431d917d0e590f6e0c18b6912b604d4563929516da45f40f0903907b5094e5b484731506094c03282eb8396098e0e28f9284a711cc5418b6912b604d4563825317922d640c1852f05d62ca4217826303162742131c55103c216dc12e826285d7111c35083e1168a116c175452f831a0192175c47315062da46c2860f0bfa0fd424a848b15fe409c29782eb019e3722239c95b0a62053423989d1029e2da426ecf3d09b911ce298814d08e6307c467447392b604d456382570f7e11cc5b4886513a2156c3699295159a2db2239c86508e62742432c531029a256c09a8ac704ae1f6c0a786cf16d230745948cb90a9e2db22ecc45301be38d2239c135158e095c4ad87bf0d9e11cc5948cb90a962db2298c53112b604d456382570f7e1b3c39e85d916d24a547f28b6c8bb30b9c5c085348a63274409a8ac712b6075c3ed86cf0d4e48745b641cf980e4aba0d6c54b0b92114c0d64135826a30e49358b6916da153451c895b252a14c48be856d0b9206bc6f28f2d0f32073c31d923f1ac904d63aa8135119e18dc5b189d124d628e459485b90b92154c9608795035e2db21aac95b16d23c9c5b64135826a2d8c4e8926b14722db40cd8a8306aa3d9c594435580222c1c1aa8b68875b17242ec435592b6053c2619295075904d600881350c460d52430c92d264a247a42ec5c70ac2452a42dc54b03591db603e876c84a307e4128485988aa42dc63d45bf8b7e2df486548558816119a416c22d1d15091612286c70f3a450c73948178022018205bc3f3016d0a3e383828e900b187c714472d8aa646d2299c5d10a651cae2e888048a3b49345d444d582b6140a1e5c011151224641e58ff115bd0f2e39583cb09aa27e21e5c51d149e))) (q (q (ReplayFast.packedGroup 6 0x88c6868d51012a35c40e982251ac20a74275801f0276189c04780910e9a0de2022c0011aae0d5c02180570de100d6013800325dd003666d8105001900a603b807d1e4632f2013c027000600d41b740278002355c6aa8357052e00246a980350052190c021812700ae3564013808505a6317201acd530002355c6aa835719b611bc2448d59010a0d3c1b58c5d0dfa1c0479a86611dfe32f425180f7018a1f9c67a4029978a00046ab8855064d00266aa80011aae00a466d40039aaa00046ab8cdb05be0024201800300530e8c1db925700e233d2004c2df0002355c6aa829706ae336c1848311061e356462e8d5f010a009402386410dc60112001d00b1aa600046ab8d5900060c6c62e92370c821b6442a8fda8007357c01a8d588003000465e80031a46336c082800d0296354c017802901f6017c62e400180023552003c0c518b900060018d23066e356466d814b1aa600046868053011a046c07c83510086021401787668003000419b8d590296354c17083510006348c042833d067600a45f1861509164af41d183b719ea04740034001866e35640a58d5305c20d440018d23010a357423c836b0dfe000478c800918b901c67359238801313d49894003800632f419b8d591aaa00a41c783510052002403a814b1aa601c462e92370c823c143148081007a379c6ae848d257a343402981211e3901d666d808b071d01c606580288013052c6a980290012190491b84e680130e8c0a583691aa5000e01480cb0012016462e807518ba0e8c0a58d530052336c6aa8f89000619043718f050f1e01c441a91af02e1017e7c481768013052c01480cb1f1200a40a58cdb0012343408080cb18ba354c0178176801301440148cdb018233d404580091aba04946aa8835075e017c373402999b600a465e8d5b066e0ce46ac8d5300f6317491b86430cba493c6aa407b805232f419c8d53066e35646ad8cdb1aaa493c36d86df0dc61bfc92c843905ca33d202dc6df0dfe10e2014cd5b19b60164014805b1a4601dc082807f001a357403d8d0d0662354c1c9930319ea3b8c2378fdc80f7016c6918cdb020a003409186670a61016e6ad8cdb00f6317403a805b1a1a040433284fb0019016e03d8c5d1ab63554178928d0c8e19b4321865d0c821b8c192805b1aba336c20f810b0662087c6a983a307260a4c7d982d907ba0ac41af85090b7d042e192807b00b6357420f8c5d1ab6355417880751ab2003407b925108d2045467a407b9ab635540858d5306623564174807a821735546ad80bd19ea0b8c6aa829319b60e4c01483ab02163ecc038829882170e4c014878680f735546ad8cdb1ab2003403d80f70202343405e8cf5022a3f746ae847502150456237810b1aba107c5c8900c82170d441ae8bfe80ff336c0148d5b00ee047c08284770d0d016e62e807500b5017e03a84e680b7356c6ab8cdb18ba009402d8d59060211d41a984ec80b7356c62e805b19b600945f1833706660cc419a8cbd1aa60bec0bb80f7020a348c09c82811aa1016e1b18d5b19b63174012846f06da0cdc1989299197a354c17d8393008e05dc02f86430c8e041408585531b2619743368a8705660f7c0ee85150655013e08a8046805700341a08456801b003413c800d06823172006c02b001a35642b58d5f006b15d42bf8d61038e353a006c0591a8a003403f81a10382353a006cd5900f6336c014805b0ca23c6417a8d5f005605e401a81cd001a013c16f8d5506a2011616b804504f90bd60bc8b87005505e60bc8c5d04f21c9a0bcc05902f2070403f42e5817a348a0e6cd5919b601ec01482e48057356466d80291aa62dbc7fe8c5d0ca2199c01582f5039900ae6ac8d531ffa19443338b6f18ba336c014802b039b356c0528cdb01160732015cffd0ca2199c03d83930ed60034015434199b600a40bb417998ba35146a781791ca9052e2688d5103a607141a040a799b60414014836319ea022c08e852f0296199c0538eff1ff219341e386d918123f5c6aa452f99b6059e045810500521dbc91c40fb864a0cc419b852f1aa632f432886531e6a014403b8f0f0cc203ec0b38d0c81f7336c1e28363011a465c07d8e171aea07320b3ccdb0a7e107c0b383a3076e15e691c8cf48a7f35540218d5d106a047c77a453199b603e40468d5b0ed613ea297ccdb066e141e77f8cbc8247048c6a781c51aa1048e0228d611aaa046c029804306be048a27dc3311aa513d61d383af039a356a276c789008d139e0658c5c869f48dc7a3834e89bb169440244d18662356222bcec118b9012e19c804a82ef4a3403a878480971cdc6ab4001810a0002002cd5f18ba3c643148047009600140bb8713038e09f21f6c33f19790f46178811525190e3e0608cf4844704746a8822319e90da637193131aa9052e328814a808b074c6a84001807a1bfc37d8629008a000402343419a9e15e46b042d39dea04740e6c0c519e905d61788d5482e30edc67a414b9dfe336a09ac5b70aa2195a081c4ad00d24b1c1b1870e81ff03fc08181910336052c09a81cd06d205c43998174839b052c07f81030322066c109813500c209ac0e681dd175a061439a82cb83d60ab611e8d78839b052c0f78103055a0b2a0a5cfa101fe040c0c8819b02960b4c09a826b03d6077468881850ac2359c0e68d8685a73e8409a84dc8597) (ReplayFast.packedGroup 6 0x1ccc53c40e7948a277453d80e714ea13544bb872f22f5039e27c8a7a81a3277452281e101a218e453d40d18ba2034406bc23d051d034652281e10aa216dc01340cd8a32277453b8165095613c2063c5d1018e032e3858e82818f29144ee80c5078a0ffc20383f3001a03fc5298a65018e29d42a8851701ce06044c3825f029a21d40668210818f03141ff800d07e629942038a5301fe08f4395860f1fe60a9473787051c5a466453c40c5847a397a060c5630a1a454a053c56110b102663be86010d29025628b85510ac61704345858081230784957408f8a5a4b92046c52708e502162b391d524e2428203fc199127e0b44492407d837e4a04033818d003d01ee2b0844d0ab6040a03bc01108860fd475f8ba080eb0d9c28b885a80e3171c22a85b91e6101b67c58e6680bf06141008f1280030594000405b916a0b4444d403d86ea3d22006c03d001900d62a8923100531b3c3df400d941600d48e8800d005208ec027c16b00010116129819c806b00a4084800d941600a400689a1008a2c642ac815b250600d2025c1f9047a082a022c0ff153624ac0f085510b6e4abc52f8e8b047a00a2021c54b1e9900f68d080288073154417d83011d4500d64958b1b0a22474480c402980522c6458f802d9f4213e2014cb1f001a13544d0400d801a2c7c07f8029018d00360068a9b005200b47e98505046a2c7407f8561032a2c648e5892b0ada309c3c04029832200a2016ca0b163a003454d80ff0ac2042411d892b163615b48e8816b0a222fcc3c0402984c2096478088a0801b154c49581d7001a2c7c2da825d004f03fc726400d81fe08f40ee826d032207ac6018ec8801315842e39154800f09740eb9154800b152c2a989c4800708e44b94001800e00146aa80031a4600046ab8cdb0012356405e8c5d04f20094040804e8013001c0018d23000a00046ab8d55052e336c05e8c5d018200946ad83d105e232f477d833f0cba0022003c0031a4600140608007074600340098eab01ad00361d180051d5625cc05d40078006348c05e80059aaa000c6918cf5000a001c1d580cb1ab5001e0008d571aaa33d4006925705be0a5c1ab800519b6022c02180571aa20a346a2802d000e0ca437b862f027e072c6a6400783a60004003400d8002355c14b83570dca2f141948d5103a6001e0e58f86800b33d46aa80011aae336c62e8025000e00340029256801b31746aa80031a4609e417882f31ab60c546af400799ea35541d183af075635746ad80031e1a348a002c6e90dda19cc325806d235d000e003800d197a0014001803d1e45000e00180071ab202140008d5706b2047c02b8cdb02923c746aa802704f233d401a8fbc804f001c6ac8d55005209e41748026805300046ab82970c523c640038d59010a336c655803518b63172002cd5505be001c0068cbd0006356423c80850002355c14b80391aa600146ad83a719563c6401440398002355c14b8003000e356423c808506b20d3c1b58c5d0dfe00d478c8caa800b0b7c003800d197a000c6ac8479010a0c44187800500531bfc02540078006047c0008d5719b6001c6a9802f007200a416f831718ba355403e80470c521392014c039000e000c08f80011aae336c6aa802909ca016c787804480b7336c0038d53005e000c08f80011aae00a42728f190c52011c92b803518b901167c480c509ea15e201cc0011aae001c6a9800319b6356c1c980391a1a016c205805f1ed201148468ecd0a8a01c41718d5480e3000c6ad847707962b3c0ff83eb0942018456b405f8002355c0038d530006336c1c9829505be3c1c6aa405b9ab600046ab8003000e354c1ac8295008a11843948bc5064d01161d38d548073023407c84110ed63fec92a403589ea000a015c12701b1009e0628d5a800f049c0038ec101a1001e00382df004e00046ab800306b2047c02b8ec118ba00f403e802b1a1a00d46af80451ab600e46aa840b052e4234766876d09ca11bc2288f1905ba138c29a85eb1fd9011601e80011aae000c1ac811f00ae11dc3b640399aaa00046ab8ec118ba01f401e800306b2047c16d403585e63552015cc5d00fa336c01e80011aae000c1ac811f00ae104492a86790d1d001e0158d5b006a001c0008d570006336c01e802500fa011c04c8640806b00d40008d57014e0fb201ac02b1ab6000c0008d5719b6023420890e324aa317433b8f0f018a33d46f38d548057009c001811f19b611dc22b802505de191480e402799b604141f6400f8ce219aa004d24f1aa5000e6a88003024e036400481d31ac100260138009039607140008d571a9a14f46a98d4f00563c446a28d950d4607d4007402b9a9e15dc6af40278012115c0018d5b02ea336c004833f197a041401540098006356c0008d5719b63564006808508fa32f40048c5d004a0d3c18082ef1aa6192c342804a8013000c6ad8d5919b635540048d5300b6493a004cd5903a635842ba8d5f0626003401340039aba000c0048035001a009c13c40359aba000c7f34027806232f2004cd5d19b6009c01a8c5d004a01f402386431e6a002419f85068013336c6ae803518ba009403e80470c8235540048cf5023a0112004cd5d004e003465e8039000600241e58d550002355c1ab829719b600d462e802500fa011c32086e305ae172c02183c500ae2f845f180450236)) (q (ReplayFast.packedGroup 6 0x10d40cc81b317521e540ca816f260200845b38367079a029a0d9c0990292096c21a84550b8e06d459081b316cd06d612d843508aa171c2db8551171201c417c41a180420d9c1e6854282df02640a4825b086a17940ca924b16a1027612d8063086a17940ca924b16a9026604c919d0f2a02cc610843504b61aa42b1879b0dc202742f2924b02920084271806308aa0e8c237856d037e2c8c5a9930116d5052612d8435048211542e384c302920b7c848816f0a5a0fec2b681a1036a158c8ce87950f36308405986e1013a0734113823f14222a8438f85f6839b158c22a83a308de06fe2a581cd093d06d629690910ada0fec12d843508aa0e8c23781b518f61e540df854b0cb207362358c52837f2c9c024823f158906d684883fb04b610d42b082f90b72012479c85710f6628dc6178208834305240b783fb2122096c21a84550b8e06840f38b57162606ce2a5856125c506861d1846f08ce0524848816f0ada0fec16f84c304b610d422a8563233a314c3ca879b1c5a195c61080b30bca1b842a5924b013a2c520b7c14921220b7c261825b00c606642b1919d0f2a1e6c61080b30dc202742b6909104b6018c0cc919d0f2a179492587970e06158c21a84550b8e0e8c23781a102de06cc8ff8b2b1eea24ca0d9c46716b6314c2a58f308343424412d8063033246743ca85e524961e7436b8563086a11541d1846f1e0606842338ab90466372a0d0d0910332158c8ff8b2b1546152c1198c27093d05be51491ff1425052612d843508aa2ea43ca879b0dc20524849854306ce00442808edf150e25fc2a98cb882932ea43ce86d704b61e542ec83c5078e0f34781801115161ef45434063886a11540a48062813b096c21a8455078e0dcc04e839702de120204cc3cd013106766238533100906562db875a831b054c0df41819f0a1cb207cc0f91fdd05e60ad8b7882ef00fc82741758b4638ca04cc3670b8e115404c413f8b6e04fa09dcfa1027505c62ab88f0800f1724003400b80164c820aac2c302a9049612e812482d73e84306414b885e2dea0a4c3cf0add05062d884b6827f1534344413b888e2ff2092c55317a504862a5814081770fac05d40d58802004205dcc47080a38ac6ef80d91cb6035400980ba8113049411e81250112053406380210022241c7d0926f1242174447385510276035c74b88050cc623dc48e80ff04ae08244c483cb07e6369a044c12111aa307c0444121824a2de44738011120e09740ee90df1245031e092823d0422049404481230022241c09d815b11aa048409f850509ae149c06381eb180a2e5407f925d051504fe0af8121036504ee04481250b6e16e40108917024708f45e040898246239c0448b790249048e0088907107204ec48e8129024a172409f891702920f2c2e983e506f6048c34c927909d2113c368858f0769052641c813b123a0044483828523b504fe0088907107204ec48e8129086a16e435981238022241c109883902762474094825f024a0a7c2a88123004104ee09284050c3e022411e8f6a811302246e7815b0aa62352090c23d024902260088839024a0484282813b027e245c11e81251e9604e4044413b8022241c09281290276247209fc011120e20e421b85b90d6504ee11e8c46824300444838839024a0484094891d1c56101411e88e7188e20142d185a50b42174472b892102b6039c46a41218022241c41c825f029a0494090815b0042248c2b091c9042a10d4192891d036a2132090c121107d049600881f71249048e29385d102464a0c307901a8247239c2e481210022056c48380c723c62352090c5611245047669d8718823704a428e40218042046a079c5d101ad00867d080f315f63a5c010410b84623a2a010cfa114aa095c4ff80210b9207bc6dd812101ee042c08e80ff227618cc30392af0e823d0c79886b90d8e07942b282190c5a2e5a08ecaef0c120f2c68a86f8821729540108dbb0216048c2e8811d15ed04864ff8dbb112a047457b85d102422bbc08581238c3e406a090c25723b613a40948775081a44ea004c1e1001104767f8891e82370044547411584d60ab2085c2570a0a2be42b08d151939040e2c491548203037c20c8bf6807b02cc2f2803c81f312ac2a885630f2a1e5c3cc873d0e0618ec20a84ef05c21602073c5cd0ac61a72068c1850085032e8bd825d20761b3a063ccfb120d010e0218a45018e29ec0658a75019b49ac23d40cb818e29ec068897711fa4b5c53c40c7808629140848a77047623f438689dd000305ac000404384da3e840218a75018e29ec06688fc818f010c0168a7480873e8413688fd01ce03444bb855311fa075c1368987018e032c02140d1808613540ad8a7b0a5a1bca065c3fb07c20032063cfa104da010c07f83fb00c229ea021c04314f6294c29080f901fe0344008850302b625dc4c392b88087031c53b8103020200445228987008629e2063c8fd020625dc0ec810101a2174429380cb018e07ac11b8d7e820b149c95041039dbe0342080ca530a4a23f207dc23d0421010e07c800d0b7203fc47e81e10abe010a07cc50101a33e8447e801101ce23f40088a75234203360668a790ac203e453a8519148a078407d8a79095a15348fe8583029a1d7c39e8ed701a2133c12f82a50a8e21d207dc98701f2034453a40f98a4e4a844bb8a4513ba) (q (ReplayFast.packedGroup 6 0x45c0d38077109a1fd20c7c05700aa304c3ac86c70396045c0d3805317ee2134021410d8396045c0d3884d104101be0e58117034e01dc02b8055087e156c95b8e5300de1fd43fe854b182615843a986b11dae1bd43cc875f07fa1fc42e983830f7642a410387ed031e0fbc0478769097e0ee43fb8363021a113c73d418f8a96156c0e580770f7642a43f6808f0fee14647f28583029a075403e406f839610fc08b81a70ab6394c037838306fa03fc0c78821101e11542e38200831f03fc02b8055182615843588799031e097c3d78c7b0f55063e02b80a880df072c21f8117034e156c729805700aa081c0c785890b2217142e4810d041201bc1118ded01fe30c43ef406f840e063c2e485c5021a08242dd85910b12072c21f8117034e156c729805700aa081407f8c3100dd063e0ff844f039610fc95b8117034e156c729807700ae015410f80ff044607a40f28dd9083e093c0e992d11ae608140c7422386fe0f943b0421f822e080602b805504021d4460942018f6a208412f8129044507fe0e5843f022e069c2ad8e530402087c0ff87b51042097c094843504472edc33d86830d0238b439c86d50c2e4c14241421f887e045c0d381cb0ab6394c8668423065a01542c485910b7617142e4810d0412081407f806f0ac20f6a037c1cb022e1ed441087df176e01bc3419063104d080621f8117034e072c2ad8e53219a108c1968057040216ec2e285c9021a082410280ff01521ed4410821982523a945db420583d2081454642098396045c12f91a10f45080621f81cb022e069c2ad8e5303fe1ed4410825f025210d45db84550d06203c39c820110060d9c24283d307ce201a100c791100e16e43038551011e209a0ffc05700aa41b20f4c0670ab610fc6fe82c9199d072e08b805700aa1edc0e58435086e208c4048eef1022171c83688308397072c03b87ff022e1edc12f805100aa07a43ea8553024a1ab42488681176e208c7c68499101107a610081e903fd08062db85b9105239d440441ff80ee1ffc08b87b704be48bc3e141cb80ee1ffc08b87b704be014c02b8055103a10c441881a98a963eb208bc1a90d4a1a4c08b805700aa304c41841a9822e072c3ea807703521ffa0e5c1ff022e3b7c4148209103a072c39086b10401082603480e9031632ca0ffc1170fd607fc36186b11dbe20a4100cba31061072e0e5811700a6015c37588091dde106c40841ff80ee1ffc029805517ed072e08b81cb1f421f820e5c077022e1ffc41180550f8606ac40e81cb0faa075c77e8bad089e11543f58bb11021072e08b80770ffe06ac40e8053238a1fac0ddd0a50761045e03b81168357014c02b8bf90d7a449a08bce97022d06a602880550249045e08b91a1047a09ac02a8d68822f045c06a418f8ac6043208bc057022e014403480551982072c6654117822e098c034818e822f3a5c08b81cb173a01a40298051196d063e0288055197d045e034818f0882045a0c7c5fb23d2156c36281bb031e108419680370bd2307c73184c8831f015c0288cca828f014c02b80550fea204c021800d21362fda06ac147031e07ec1074077835601dc06a8fce834f3bb45d7407780ae015441881a700ee20240ff8757182501de0d581a91052069c03b41a9834e20c40d58ba30eb21d5c363820103fe1fac40485fd0e11069e309860b0a9220c40d387b70356015c02880550f8608244148c590faa098460981d9035108263e185491062069c3db8ba30eb21abc104855b0fa90826028805504c2179a100c1a70f6e014c02a825b049107fe0d5862300a6015c36e86eb25c220720d3c1ff00ae01543ea88310a9e1f0c100875d03b2158483681a722021cb42dd8829021a1414711420180ae01543498c12834f153c0288055029e2e8c61481a683ff0e1c0d5c1f1035507d67a78c1283e31c2c7e741ab8f8606ac3db805700aa1d5440480ff0b7220c40e18c130d62193c0f888291dbe1f540cd82590fd507c6793851900f61f520d5c823086a06ac3ea883103e220a402b805520ae096c0c987ea83e31f0c0088057056e118c116810d0fc2104c41841ab8aa6098421a805100aa1d5440485b90c0e1abc68f81aa83d3152c41841e784ae386c92287bf0d2106360f4818c83cb007c10292a6839b2454423812912a100ee48a884709d22542019c03b00660c7a0e4c4ab0a1603d20e1c1f1074106e60e481c3037106fe1e38dc280d71e0c03541b583ee18dc0d985df081e0c347d084f9141e135496b84f6833f1954099819f25fa3ca419f811300ca107458741b39f4213f20d0c7d903ed05be3ec806082933e8407e411b98063932079c08903b246ea04ec15b0415026608485272545006600c8fa880c708f489e404984b610d422a85c70292026402480f300c6152c2b081a10b6e2e22031c11b009301240a4825b00c60e8404e879507fa2dac0538b5a81e703cc04c411b809202640a48435023615440f38b528237042408d8ac1156e029e2db81368093096c21a84550b8e01242db85511e61012604c814904b6018c21a84550b8e029c0b781a1164601240848ac0834310d422a85c70a9615841fe8b890f3a16e436b8109125a1e3454e416f96d60e8404b86b4814f052412d8063014e2dac1d0856107fa1e6431d895721521f4401040a7829210d498081a0813302640a4825b00c6) (ReplayFast.packedGroup 6 0x8f42fa859f0ba200ac0868ae8805708cc10c80210c3e08f420285f50ba200445488fa11402022444b825f1e160f2c0d5845b00564422044c021022a08640db8b9480433e84008809913ca1724063821902e209ac079810500422a4c04481150a32258a079c21901e60b2a0b8ce970431046e7e586d7031d02660448219047a078404c826d0236198c6bc411b843208f413681eb06de072401b81c5003a006c0e08e6d131d02660b880c70432035c11e808901fe078408d8e4d013244ea0b8c999018e373c0828218818f089407f823300222a4406380210b6e08640448551245e095c74b8a56824716dc2aa874a818f00441198af102e20f2c22a821914022a445d491db0f2a225c05980c7024608f477e80ff15a6265c1e38c9f1fa105c610c822701ae08cc10c8621152203fc56985b91d92265c0ad821902e207a2113c227043108ce119808900223e847f889e48467022410984e302160862113c23d1e15045610c8e970ab60452112c0d70431045600881eb01e63e8400881150431088e00881f684333e8440b8218843f158410442198112004454a821904ba095c4cd8a5b03f2083c580814d02b615848fe802084333e84502808900222a540f090df160108263cb8618840b0aa41e9859684030a9473741ff819e09ba0fac5ad09e503361ec83d3162d009e0668b3d004e056c26a8171033207a611e809c819b24ec0668aab0aa23e8450d8b43030346642b080838f3218ec8f840279362009c59e893b0a32053c0c086cf0e7a3f945a14027819a2aac4d8825d004e07742a9808303d610140668aab047a035c09d8c03161222c421b8e4c804f009c0414181927603348bd8aaa804f26c4066893b03d608f42a980cd1556075c0c088b104ba300c0f4850504ee009a0f4c0cd1556075c6018553166e09746bf852d07960d9c415850101fd06060c0893a835b14948b24181819a2aac59b81291d8e1b3c06b8b090b72383c5a140cd83e206640c080cd167906060cc84d5127626c496b8b4281072d0c0cc893b01062cf426a92d71361020e016819880eb3e8403a8a9f01062a8c4f3810b1211020e04185df09aa07a2041c075153e26042a991bd018101d603a8061154501d60fa8a9d0302003455089e70b92020c54383670a2e12b403a8561035a37e4227845515320c947928a96830307d454e89091542279c2e48083150e145c2b0844503fe26040c092aa83ff15442ad82be83eb020c54381d5001a0d9c484852513ce17240908aa083ab187c11e872a8107020c2b08aa0810707545518083011e2a5c0fa861f001a24244f38c7b0f2e1c0c6488f75154107d60ea8aa30106101c29685f10b4219220eac9090106140c0ea8a9f0ac648f40ad898083ab4244041ca9d010607520f4ca9d03ab13e45514083880e020c54f80c58a560312041c9e719862422028c0510105002612b800883733ba40dc41cb9dbe07aa0bac2c702e907260ac8210838307045e441758c3e0fdc0ba86ca8357101430f828d1ed5035e40080d68353114c22d8a168027004c00141a796a23adc5a44147a36e466c4c24119847a2012050c23d0141045e11e819c8217059411e804e81c708ec084804e8197172482640bb85860e2c60e40778ac22342037c2610391015e28891a480ab0a0c08c40538a961962028c05300a201542f1803f00a501562de805280a301bc03b877300aa014c23d882700a6135402840559dae015c02a8c1280a31dcc76b805700aa304c029847b0ee61a9c41387d30aa6014c28187c1029a014203bd26b00dd0146028805509b101be7d0806100a701dc029806f0fea042c0e5406f80ee014c0e580bb0fae032c03787c904c2015474b87e31eb6132c36387f30f3a2ea474d87f1089e174c07140bba342072a029c0cb00de072c12f81170f72014c3e28e2b0f9e2edc09486810daa3f2a029c06f022e072c11e80cb00a6051c09381290f9e0fac05d87cb085610ec8f787cc828f045c03781cb00a60ec474b87c6822f032c12f805100aa07748a081248197045c03b87a70f3e01bc3d081d700a201542a980ca821708f4080c4dd1d2901be08581a700de06ac0a3800d102610c403b87f50396014c02b805507fe06a40218bf7020247bc36083710b26166c40586b91ca2174c7d0844f077a3d543ee41a99d2e072a0a3c07703960e3474b8146834f072c30f81ab00de014c02b805503d21d643ab86c70dba07d40ea81ff08621bac0d3825f0351069e0e5861f022e069c03b87930fdd07fe037807700a6015c02a87f3102a097c5fb90570fca10ac95b41e980de015c02a81e9182607d6029805710321bac20d88071dde203a0f4c05700aa1c6c0ea8c1300de01dc3fe8819104e097c218813483ab072c30f8117034e21220d5c10b022e015c02a87af03561c843588c130f6906ae0e5861f00de045c3d681a700a6015c37587930f51042e037811700a6015c0f487ad17f206ac39287a30d8e075408581ca83d301bc0e5807703d2097c3f991a103561f5a0f4c06f039601dc10c87f323423a5c3eb84cb0fc5063e2db9062821b187c96f406f80de045c02b8055021a063c3da81f503a9063e029805700aa10d40c78bb70cfe19ec3588f3f18262fdc3f4418f80ee015c3f187fd04b602a2086c06f031e04320eac11700ee014c02a87a517ee1e9a0c7c18f0396))))) (q (q (q (ReplayFast.packedGroup 6 0x24c09180b11375012e060800301ba012a060c0d7006902c60498015000632942b18985018202c2073c88301ce3e8443140e7907a024c42781d7010e22e42aa85b7006a00540018efd0b16393422788bb1d6e07d41f180fe812700d411e8035002a44f401a80150312038c01a809313d624340858ab4812700d411e80928163154402581950ebe47c2049c0b1006a005400180930b8a158c073814d041616c42d58eb9109a03fc30c8e2d0269024e058855101c616dc01a80150006251445d8a2503c21c7c72684e9089e41cc04940e7a4de02c2071d1a1006902c601a8015010e22e4058870d04622acc89e89431fe22d42058c943144602740858b50813b138c084852b034e2acc96790f523b61b34596844f1c5a0fbc86c90a6809716dc13d8944806b012c04e9121010e2d542db8949000600d44df8555029e193c2489181030612d4539818516b500d6025808716aa1544025809d22422d3c01a8ab900061d5458b80b100e22cca058c04b0006021c5aa809d224200d455c85b70cb208e401b879516b602c453985fd03f241248af81988163012c0438b55117e02748908035157216dc5ad926b14521584959409d809600d455c87d9002900d60258949010e2d5445f8003006a2d3c890806d8252046a01ac04b010e2d5400a8003080601b401a894880db2e6c08740158042012c0368949010e2d5428f801115723e8451488bf013a2c5c0589121002a0d544df82a522f643cc7bc40b1813a2c5c4a48123137e00567038b711fc200541108b33182243d45a7409d929216dc21b931c80db0084043800301ae08f404e80b107920f4c071806d165a0fac5a440e3926a0fac4a0406d8042147c01082a9047a067407f855100d902c611e80d700223e840108087000624a458880750a3e16dc05885d1100a03fc006855106ce416a04ec23d01ae00447d08021010e02745888075113e02c42db85d1100a1bbc00640b1925228240858b12813b035c0108003013a02c406e83a4816302740088021000602c444187bf0a3e1b3c39e8fa5117902c621b8021013a000c1d2409d847a035c0088087000622e455980b1013a049c0948b49080a06ac06c409d80222acc7d08a230b721acc93c86cf0d9a308471690a11d2e29b40778f5a810f3b7c0258003010e02744df89490176043c58b85b90efe42440cc409d810e000c29683fb011e4244190915d01fe119c04e85b912522c4c581851118a1027604e8027126a1dfc4d5409d8cb21e5404e8b4b07fa2d5a04ec49f12821dfc4db40878022012c00180e3010e027406980d715710276001804b01c6021c04e8501021d027600881470006038c0438fa10042149404e80e702ea2f641c08733048a2d5a073c65f01fe04bc073839913e21c7a04ec52703aa0272071c0111f4223ac486814721be251a043c0110042012c0018087130a2ae429281470aa6035c03a85b90efe20ac55a836703aa2ac2043c04b010e038c2808b1681c7155c00881eb0042038c4cf8ff1058e3fcc4dd40e383ae14947648ff1182a300c29385ef1df22c4a043c5b9010e213c8ae922a810f16e4764404b8096000c043915d054d021e079808701c60372079c04b029203cc1118045a1220112079c17b0162038e0d1822280973e8407184d50096000c07e8a2314da250c10b863d00222d44079855d020a3d6c07782a702fe02c2082c1ef0b7a1b043638ba70d721e745f385e31d360f145ba8505089e429c59640f38a462fa2077c53916a5038e26a804b1f4203f45118a6d1692085c0f78011127a2cb43c88b1107aa18fc799844f015a0f02060c65f03460e02025c1490096038a04ec66901fd012e26a82230bfa000c8ae82a71f420184848804519d2021a022d15d01e6076496b80c116ad000e0018045013a097c02591b11565038e01f8bb50ee238b491d8b528097011474581490096027412f82391571027602588bf0006052445c404b8006012c45c81f11106027430180e30462218c0c088bc81c73a2c022404b9f4207c4001825f1566027402289eb156e17242b0851904121bd47f2814d00950276486825f1079011664c804504b623ec521809d14e61c34071810908e2276a04ec04504b6000c5368c99148649ac07e40459932000c44188b9008a052445f4045907a1c34071810910c6059445d40038006326404e84d502b603bc12d8883008a22fa077ca43008a29ca04ec09d109e096c4ba409d84b209844394003813a000c427883d04ba220c4168863020a03bc45f810d02ca038a082c003107a0274427825d110600440ec8603018242440864003813a000c13089bc813b000c0fc84d5013a22f45ad825f04762ada001c003022a05e408283b3117e097c55c4179822a000c0db825f02f2252455c819924d605c4514417983f202740bc823b156a24340b889ea836f0454001883d117622fc0bc886302e3144404241158006180c077810d0ace0454427883d0283076402b411584c2097c4df88db130a1c34071816512cd03be077826104be26fc084898481df213c45f825d0212220a001c1f90bfa16f428184d5007e057c07781410bc61dc4716915f021a37ac0018060821b26ec13088ba81e726f44dd851311b5031e2878521033102662b08b2a81131584542402b8882156c034832d056a0d2a010c219022a08cc010861f080a) (ReplayFast.packedGroup 6 0x29fa050d2951b3615a2015c011005600da03ccfa1146a01e40508a7e80f302c45af826d00c62734060800308820e0c03c844f084a036c0dd40799d3601e488440c196be09b403189cd0162114c8529108814328d40588b5f01423f14884895703ae42944e640b196be095c53f81f91d262c947d08a35238a18d4001401f96d6070c2b085fd03f2326c2328957003e078402b90490331028e7788096814311bc227845506322ec45a0409d81b647ca04acb6b0d9a38b43678ed7035e45142e3832517062d02049c003011a2b0a047cb6b011e2b0a03cc1270f2a308403c408f84ae255c0f08c96811b255c5b58257074200242b081e10f7e2d048aa86cf0b12014c934842f11963bc45924063958609740c8846f12ae075c8bd86f90d9e2d04610808d0aa609d432c80631195023656182410b1e0cbc70c40799f4201e451a40878026064c051408382a61c72025c0690022156c01591e9009501be0f091df0f7d01b6037855900da2e542d581e880df01b4041806e80f701bc036807b0107260c12c8e97148101ee03d8edf155101ee485806f0106290443882591306146403d8aac810701bc04180651bb5020e03785190bfa01b44268aa7155a158406b823d00ea39a47ce814d004217e489e802680df01bc554806d1216020c04390731d6e113c6fa8026810f020c992806f1552242c28c85510b6e03fc319864f0dea021c4c192ab1559021e48585190ab62b34556408380de2aa448585190aa200840418aa7010e01d407f8204810f035c0364083822e01b2037c06d155a158411e8edf03d621446c08de30ada149c671406d955e088c485806f130601b455490912306009a036c51500da419a037c4d5005a2aa2036c14f0a321cf47f28aac80b321b42e788b480a324fc27c89388097063400f4035887e000a011ca1110be383c4b24019a20a1dda00bc6110846122c235400380de006400b80231f4227ac01a80210006012c558861f080a1fe46b5808d089e0d8c2e48ab51dbe1a542a989848097005c0378019009601d4011803500420d9c1e984330aae014455284551d5a11fc55a87311fe602cc100405180de00642378035002e012c03a802107a60d9c1f980a08047005c0378019000600d4010802306c635ac1b38ab0804701bc00c8ab30046014401a8017000603ec74a8e9701ae01b4070405180de0064552801700a22ad42e880350042000c8a3807504fe04645584023804601bc00c8ab3002e00d4010805900ea0aa41f9823d00de00d40108019002e0fac6d983d31561008e01a801700b2000c01180fb1d2e15f40704059802e18240014051802e01bc01a80210032000c04a805119260164552406f806a004202cc2a522a201d2028c03500420aa4649403580b2000c00b803507de3f3c00c80511566243428c807b156d018e74980fe80b3005c01a83ef1f9e00644c280511566243465280c51569014600b808f006b005c01a8eb7003210047e78ab50c3e3aa4486810b13d500d600c801708ce00d45528ab108aa035c11e8407037e01d201ac189002d006600b805100c6006401a89431f42288c02c89b91dfa113c00180170ff2006401a894300b226e48bd86d30c7600840d68b4880b300840018f29003200d44a185251f42288c2e48b4906ce04845a940519f42006400b823d009e014401a8c89144500d600b823d04da3e8474b826b006a03ea028c26d1f42005c74b826b047a03ec00c8943006b072c0ad81471af100667d08035002e006474b89da80333e8401a80510482000c2db84c304da23ac13589670aaa075c0a787db0e961b3c21586a71f1e07ac02c80191a910146120805080db07f42be403584da084c00b803504d601b40a382ca80db005c74b8051800601a4226805103fa3ea2028ce95002d012e06b8016808b020c85040359d2e005e00b81f7006a005c0258051128e0114008405182ee005a025c4d5002d00d61678002802f00d45aa8017058200840258003006a2d5476f80170576155c16382c100a217f40cd839115722d6c2b089bf22e21d7471691991f4228a2028c2a516b615844df8a7300a22fb460540518042012c12c8b170b721584001805107222ae402f85950d39005e5ad8561000600d45aa80171dbe26fc2a98557089a01b425485a70b5e12ec25e84b90a36458408e8199162e01645398c570b7209640c2875917be1abc07f812507222ae2036c03516aa155c26d850509be05345ad856100063b7c4df855300da17f40cd839121d62ae40ee91710ebe1d743538e2d034a46640c18269145101b65ad8561006a2d5476f89bf14e63e841d68a2880a32c5c2dc8553169e03fc1b380cd0cb61a5c7278e7d10561cfc35f811f03be0144183404b8a4a252201ad12f000600d44df804b14e625240a28b5a8097000c0328003006b01ec5ad40158af638c434d8573201d000e00a8035031200d406b8087002a00d407380e3009601bc2db8eb70126000c48688db1282155427440038006024c07380e3006a00540258eb7010e01bc07f806d130a3c9c55b406d81fe048c03689b680df0274511404b81c6024c04380030096250c4dc8ab316a2288c0eb8244809703040738093009602c455a80d300de2612058c04b0182038c07380930162259c5128bd900dd02c602580c101ce024c05884370702162c58940b18096)) (q (ReplayFast.packedGroup 6 0x28ea016c005009600b45b2802b007e234400891b1150a0074001879102aa2d1c053801e805b001400e8003007e2344218801123622a142378049168e1e4459585b9005900ae0028edf0741007601585fb0096090c00e402d800a0174008804b005a0154231917c80bb00144ae801100960e8493584631476330c0cc4055800a0044468804b005a4acc0ad9265147500ae015804b800a00fc00891b1150a012c31b802c809700143aa8b2b0b7200fc1cf895d13a646c45428259027a1dfc0cc403f800a25740088fa104723a341678a3b000214a40f9403d800a257201bc00500ca453c00f402d800a00b49928b2a805b00141cd88d104b6007c09a871b032a1e545b28049168e09940018383006e0fc40164037800a0e6c468825b003e06543ca8fef087900b6002909d0bb6113c74d8a3a804700142b089d2802b0df4001400583ee1d5400280c10059001601e806301fe00fc00a800524ea00dc6178bb5070a1dc41a68e2d25ae1584850896c800b00b426a802300c600b401f80150b6a066c5da8773000a180c02a805d2306012c4e2405d919a273c9608b6080ab066c289804b25ae270a002c19b01fe16d432c8005009717f4111850301462fc416080030a76081c0b64023807a018c07f803f002a16d40068bb50ee61de435580370336008c17c90310cb201cc8e9861a807b49ac0fb403789aa00b61119325005a00f401b806100aa0054043804b04461f6402e4061810e00dc01f8015010a41a400a803d006e00b421b8060810b00b404a404b807e00b407f804b129a41a2025c02d00c23e8407f802d007e41a44ac887704c20f542fe81f9139625ac5f3804b010a1dcc3b8800313923b5c71683830bae16cc2548fdf0ac2113c2a0843f250d021e01b913080ab00dc01e8015005a015404f9131010d027e935805c810f06d401f8f65005a021c21b809593464b5c5914087805a018646492d710a501560da8037007a00fc01680611a7a09b42f087730166021c07f8055226241a202ac02d12b2253404a826100aa26ba04ac02d025622ba043c16f102d00de01e802d0bbe05dc46481b31646018c5ae804b00064c44312801d8472072401b801d010d018e0d0822280ab10d422a80f1020e4ba2015c441045201a43628055005500f67d082cf00c1005601e84d50029012e1ea8be70ef61b843b985e5016618c200ac03d002a027c237804b0aae018c001819b087e00fc5da87790c7606cc41d83d504460b0404a83951089018e01e809f08a6018c05883d900424c948489097125d02c65f7809e80c72fc404f404b8eca027c21a82a7007a09840588222807b00b401e803f20de255201ec09f005a0f641ea8860802b06cc04f802d00c6030c42088ff125a16f41ea8e890ee6005412b8259121e237c114803d0d8a000c015804b050647e200ac09f005a0054167890e8187031404f88f907aa2f9c3bc863b00c6030c1118557089a42441608901007e0e5448140c580c6030c26a80c504b2235c04f83d517ce1de431d84d50446155c22690910582238401f839511c503162de84d5013e11bc07f803f0eca061a061c4d5013e11bc07f883b0b5220cc1ea85530405018e01680f700c616a412d84d511fd018e04f846f01fe00b403188ff11f213541ea82030aa6234a031c02d00c6030c060892c8187027c23780ff07aa030c27082028187018c060d0910445018e04f846f01fe00b493a8953125e018c2de83d5036102c693a909100c5027e7d080610162135401f863711ba154c3aa80ff20d246c404f40b1844600b43ec894a8147057c281409f84b2010a04ad0911085024e2ad834903c60d12047c3e90005021e98880870c4900f621683d500790236211800280f3112c1fc819e80c713544704031806208f418e853718cd00c60108031019e030c064828d197633646a58cf31a42059c04583c90f1500a68f78b46803f00a453f801f15860044031807907e249ac51a81ef0c6e0c6473f8e8d015a0efa03cc01f15860234031817d0006007c561802914fe1d545928cc5059e232a031c01f158601e45a08239005229fc03188cb011e007c0b98ac2811f01245af4079803e2b0c03c808da4d628d203cc957003e2b0c03c8239000101e60148a7f03de007c561801107060fc484e83bb195d00061098001033100a60ed801f812a007c5a0895700f200a44658447012602340f080e51936027c0018b6b074221742b08799043618ec06d858303ca0934815401f80f200a4465844701260234072855b00d2007a046c079012a000c0468a7e80f300a4465826d00f22d042e380a3011e29fa051c029119601e45a08095224a000c8f780db2385024e4ab8095139a024c18c80b08127273401488cb12ae025404f8093014605f4058cefd2179027e01488cb012a000c2178b25264a05aa049c25d1036440a014c09500520c645af91db217900a61d0825f01620254136809314fe326c04f80288163255c04a89cd103602c404b8fa11dde28d40be8efc81630254001843104be02c204ac0950742018c465825f1f1a00a64ab8b25098e00a2058d10312ad0256031826d08122d7c465825f04e61b347168ba916820e842748e8f012d018e4ab82cf1586018c0f091c5158629fc04a8e9e80c70b3c5618b5f00c601e48528b410a3a471453f406396be0b3c4e6819b00c6) (ReplayFast.packedGroup 6 0x182023c2df008d03a616f82d480430bb401040e785fe0082072c51f0041038e17b802081c30c0401040cb85a20082063c5250041030620584688007109400140b5884e000a059c429000502c60758002813303a400140938712000a041c441000501f61c1800280e317ec001406f83f6020a035c55123e101a60f6802080b7152c15f4059886601c2024c03d1f423a6c051403d826a06141244039895e000a014c3b3030100761d9801e802f005c00e8039003a005c035801f00524c94010803d0862012404283771f4200fc0f78517000a007c01e8059002e007409f82a506a900a600b932500520074215858d07f2140429b8346807b3f8400b4029802e4c940108181005240b407c801e802f00f400e8017003e00a484880210a4a016c08785fb0c021814034824300fa10dc037808680fb1804302810b00df078464e4069803a005c00f805b021e17ec0348437019233a47d0810b000e034a034c01d002e007c02d810f0bf603f46748fa1010e001c01f4017800a01a40a7801701fa10dc0644017803a043c2fd824300de156c002842b0c0214642b0801723e20db405a875e80df021c21b8074802f00142b08519003a043c2fd8243095a130c30080210a6e005c192854118763b5c154875f23e2042a00bc021003a043c2fd82430ab60014034814d08562e0c0378fa700fa0e242118017091e0c14800407d8ab63e9c26185fb0126121c144818b04a201f2037c0210a32130c969809306c6420c154809f023600240854069821e17ec00e85190ac23f948fe873d0ebe1cb40348437010e090c07e40698192090c03a405b80ee10dc04c403d821210dc01640298052140409385350042031c0c0801d021e00142b6803d170637fc0bf843700b500f60c084b30a6a008406383251bf237fc1b182e9032e07fc706402983020074300930f064a4404002401d800a158401e80ff264a00447d0801d02a241dc014403d803e01a401e8fa1187a00a40a685c91e5a0012034c01f01fe4c9401081210c0a05b40bd851f1f4200a41a180050e76170a014c029016500f607f93250063145c0104029886a00fa00ec011031a00a400e810d020a097c3df86cf1972140400640298aa63b7c06280fd0252030a00ec0111dbe04ac0c680210a4a0d9c0b0806f0022063401085250b0e1d7c0438cb90a02042a002c005003a39d4018401d806200140968005023e007c2db801d01f600a405880f309d2039c77780e1026e00e67c68002805300740aa80fb023e0014224801f0b6e00c495b86251dde038401c8029000500e6002801d089200c495b8f8d0c4900c601c8005264a0084060801d01e647741b38030807300149928ae5075100c607383f9000a4c94060801d01e6077477c8031063a42c2018c005264a0084060801d01e6077477c803d063a14dc0f5801f1afe053c01c8030805310c485c4005830e00f400e80f301e2001407d84c70d9e05543df4005800a03c42dc801d01e600a40608fa101de032c058806901fe038c0eb803c81c7172400e80f304ba000c13891551f8a1b3c368855d089e308435c8b97248a036c0b184ff1ada049a065cfa101de172400e80f30052030412e8005000603a401b8065003e077412291551f8a06042ae844f181e40fc2d18ff480d30074079825d0cb21b3c3ed803c805300140018441003a03cc01480b102be00f476f80690f7e007c36781770e7a30841eb8599213e091a014c005238a000a002c0f1000a061c7d080e70b72007407785c92426087406d91c302bd00160028125003a03cc00280c104ba03c421785b90cb21b3c8bd803c800b03c401480b11f42032c21785b9007a07e4077801d01e617f49158cc301f606042238c9b01ca083c2608153059a116400240cb987e047a014c0291e5203ea014c01d01e6095c0c880f101be00a47d080ef2372032c61086cf0ae63a7a014c0df003a03cc12b842f0b72038c2ce84c70cae117c22e86cf1e7e2fdc12381431c9a2ddc8df4005800a00a204cc005013100060028000803f001400f4059800a0162044c0050111064e0028d4680ef001403b418d800a073201dc0050075061e00281c280ff001403f405b800a016a0c0c005033105fe002839c82fb00143a2417b800a1d0a0bcc0050e9105de00284a682eb00142524173800a11b20b7c005096105b6002931682d700141b24167800a0b120b0c005050d057e002836082ab00141ad4151800a4442087c005021d0526002881a828f001417e4135800a0c0a097c00502c104ae0028496824f00148be4125800a44e2091c005224504860029120823f00141d0411b800a2c3208cc005143d045e0028a68822b0014525410d800a2afa085c005154504260028846820b001446340fd800a215a07dc00511a103ce0028ac881e3001459540ef800a28ea073c00516c9038e002882e81c300145a340dd800a27d2069c005142503360028950819300144d440c5800a271a061c0051319030600289d28167001451840b1800a2a12053c00512f9028e00289e2813f00145314095800a25c2043c00511150216002887a80e700144824063800a26d2030c005127d017600288e480ab001448a404b800a23d2024c005116900fe002886c805b0014499402b800a22a200ec0050096007400191b1150a00fc468802b005a2cac2dc926b02a2))) (q (q (ReplayFast.packedGroup 6 0x7401a80290056447400d8093016500ae0038029003a00d40058325002200ac11582b51a5900ae0ad801f029a001c004806f0082156c00e803900e2001400b818706c637c40b9929502fa14640ba8d9b006e096c066804b00b208b41338061209202e2014c55b02b21fea00ec00700221f6400280410012061c00e814d02b6007c014817302fa14640ba80df04b603342298168805315840208009002e156c56691c90f3200a4229861c8053010c12d8104803b002c19280070ab600440de8067003a411c15a8110803b1c74003400b8056002c047806d02b6007c0ac814d000e49ac2ad8039006a01c40028215174a146435880cd00961e641fe919100a2113c03e80990141002e0048017000e061c00e80050ac2002c12d864f1f5e1ac400f8bc30051002e0028561003a001c2ad802b007200d400480170022061c005803f00fa014c2278003171e0f0c08540538ac2001c0c390f103020ecc00f84ad042a3e7c0a685c924ca028a01fc187022e064c35d8043013e045c0b78193189631ec083880c806f061c12d80ec803b00240848007000a01dc00e803f24ca05340ad801f02fa085200ec007198617240c080f9003900ae00480070022010401b87d90056001c08284531f2e1b743cd8e9b24d600fa020c55b000e306c04e40378012001c31b8017030e00dc006809f08a6096c7238040806f00dc12d804319a6001201bc1870cae01a438d80df006d00264ca8007800a014c2b08009010e001c2dc8017030e015402f80450186015c0578f2700b6031a02fc561010e005c08a92b31f42037202dd091003d014e00385b90012005c0c3805b00a60214048810880a7001c02d80050b721584004801702d6014c3ca90a100be3e84051405f8012005c0c386070d8e014c3ca80a91e8618741928595089e4b6c06d80df006a02d202dc0050ac2002400b80070b720014022816100a61d7c3ca818700d602c432d86c9025616142c1805b00bd01ae02280b1000a007c03580eb0b8e06ba02fc0e3018e039c7e8806080b701140f5812b0012058400b90910175001e00280750ac2016c02280c9005a001c7d080d280b701d4004802b04be005c0c3809f005a07840818090801701cc0b9851121220602004cfa1030e002402d800b014601cc0f0800501121ccc8cc80a70f3203bc3b1405b8012002c08a4009801201d406e80550b72017c02d40ef8a0a1464173801e80b71724120844d030e03b40a3855b1dbe007c28c805b000903b62e48f43011f1584002405f81ba07bc03a85b901fe001402f8f29018500260c3825701da034c02587bf03c216e47f880910da6060407f842f0c7603bc2b080090b06046404780c681db0904135818701da03cc09581eb039d03ce12b818703223b7c00f80970b9206540c78f43167e1adc36786c70ac2079a076c0ff1e5204ac12b810c816703b405940f188b6009a036c2a1008b30fc08f8005003e03c47d080f30ac205e4036825f008a00fa036c01f01e205e428c800500da1bd479d40f39f4230fc00f8005023e16dc07880170cae38b40788017035e172401f80dd2456012a036c06d01b902c600580b080af049c09280050302005c0a0802d00ae16e407d40b1816203cc935811b00ae0484130810f007d048605880f30236015c9358120823702c4079926b02360174090c10f0129046e7f080b1030203cc9358127002e046c090877f02ca16e406941218aa6171400b8fe10241046e7f080b10aa6060409385c503f2443c00b811b024300b408ec5b91e85046e3bf81d917ba071c5f9410f8472000207dc1811e2e0012079c0170162058409581eb017706040028125024e15b460b8f14816317f40fc80b109721c448248e4b187902c600b8fe1003e025c0a480052362058432786590d3e18ec3ca806b016246647d0804a81631464955406b80ba008c03580c2813302c4001406d8b92087a02bc05d04c20422020c14b082e037c015403780863e5c04f400b806e026402080fb085e16e42fe80f103360e440c3806d0cae38b40028fa10016466406e400b80ca026402080fb085e3e84002818700da16e432b8e2d0176015c2b0919905163d0400581810efe012a005c3630a0a12e42eb84db054a43bc1e280e700160c8a05dc85d01e501b62fe80f103360e440028fa10132010407d842f00ca015c12e81f91cc2083c06e805502ae1c642b08171023a036c0c0821b209201b2020c06503f239845ea8e0b1f4202ec15e815700220102032c01f01e20192067c079003d01a62179098806f183c078803680af03c402b8065003d015e02b810f080607e408780f10bfa400c24d8557092a46c40f5812b088e083c155820d019e392c15d806880af001407881f92362043c2fe812b00ba111c2a5856100ca015c00f8181041e04cc155813b2092392a087d1b10ce903ee01680f10bfa03ec1c8816700ea03c406481d91f42034c086d0df000903ee2fe91b10495026604c85fd0106185407d810d0b621c62086c0830006124c089410ba202060207dc0f1033503e62b081af1db22e92079d199023103c679480f0813b46c40fc820d0bfa189472c803501e202740668179031a01542299109045e012a04ec5fd0c4a396401a8005013a30fc00f409d83f233fc28c85611fca13148fe873b0306043404e825481e30bac68740eb9e4e) (ReplayFast.packedGroup 5 0x36a400ec01900373a2c135401983e2000200bc1010001005622d8453126d0016002826e80270004005c3f30ba6002638383b8800f3a5c0004005847a0006000850100020024224800b000e3e84002804504d630b43128e58800b00047f08fa1003a00240028123000e007c0b080150aaa004a00ac00701fa030c06291db0129004e0008fe1093a00240028123003a005c00f85b71e610016003801d002e0004224801f1fc201c400a8013008a05847d08c3d0b1a053400c91050bba408c5e4800503a648548e44013803e16dc00e8017000e05ac00480050a9a193c34f84ad00024c942248fe11f4200ec24e801301ca3cc47d180bf003500260048001264a00a2004c00700120114011402980160c7429b8dd2801300740038161002e0004992801f06aa0a940048004803b00740678000803b000400f8fe10052052400284ad003a00548598fd9054a0ae445b911d029a134c39d802b1c5a018c5d480c4803b00047f0812310aa00140a4800700ca051c00f85b71f42035424e826b1ade007410e80d080473e84135401d80023f8403191e50189002e011801d00ca007c00380010016051c7d08079012a00047f080070186006c0958fc4805304b40004023803a019400f800700023f840148181004601ec08b82af00c100a6000801d032222dc0148b71041e00ac29b8e248057053400f800100f2019422580071fc23f6474882a5232a036c0028c010e7638b479f8049007a064a014d3250001008e00093250195007600b801f000e0004992800b02c2007400280311ebd00760a4801f0b6e00047f080630b8e008c7a1401381ca03d2005c00b00024c9418e400b8016000499285368017002c0c08007008a00042248fa104d630dc72c8e2524521892005c007008a156c00093251fc2138c0658fa100fe06e413588250231002618e8e64800f1d54000c00724d60004004801d003e002c04a804b028a0012005c00104820024009812f0016007404b818701d9007600e8181027a001a00ec5630039004e003801100263e8416781d10302049c00ec001001600242e2801d0a22330c04a80d304b216e43c0401d8002002c004818700ba00b412c811c803700a40624013800e004422682391f420b3c74681310aae16bc8c9815c8003001c00d80010c6e010a000c0050036002c0098009014e01cc793801f00e6001c00882391f42028c0e88000802711bc004801b014e002c00280731e4e007c2b0801d0b72001c0088117032605bc01f8373099a02140568239002604c4315829a80531154031401d813e006e8d880068017001c31b80fe8013002476f80968013010400583250012)) (q (ReplayFast.packedGroup 3 0x7f40018da908d602dc1f98da70016003c1898ea1077e0a8c05e8fdd0225003e000801708d60fcc6d3800b016e0e8c670821101ee31a40128da3002636941858da10156003c927401380020d8c1a880810066011c91a864105221b8c074400b802e00141b78c6901c23692001c0011d2a16bc2d285b10012020c1088071089e0234001809b1b423384017844f01ee004c6b88cfd011602947708da30cde379a004c001002e03040048021003a36a4011800b0029008e02780218002006400b913d000e00141b7826b18d2007e6d280211b45005600a816501e10026000801f0ba6005c06083f30011007e00b80c10352) (q (ReplayFast.packedGroup 2 0x6a002c011000e09aa001c01700060014634836f003d000e0008019002e000c09c8d2f080e44f46d3800b00120362005c01708d636a423b800b074e368a005c027142e330c49b4009800201342038da701ae005c05b8e5b06262c146d0800d07263382001c001001201c400b82111d2a020c2d885a50b5e) (ReplayFast.packedGroup 0 0x823d1f42000400180050312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30980 : (runProg 6 (evenMask 217) (s30980,get4 s30980 0) p30980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h74 h76 h84 h87 h90 h94 h99 h102 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30980 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4495,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1276 121),Z5449,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,Z6484,Z2285,Z2285⟩,⟨(R u62 Z3191 62),Z7833,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4982,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1642,(R Z5577 u117 117),Z1642,Z1642⟩,⟨(R Z2477 u64 64),(R Z6866 u99 99),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3456⟩,⟨⟨Z657,(R Z5110 u84 84),Z657,Z657⟩,⟨Z1836,(R Z5703 u117 117),Z1836,Z1836⟩,⟨(R Z2664 u99 99),(R Z7256 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3692⟩,⟨⟨(R Z996 u28 28),Z5237,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2119 121),(R Z6032 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7696 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3868⟩⟩,⟨⟨⟨Z35,(R Z4659 u117 117),Z35,Z35⟩,⟨Z1375,Z5481,Z1375,Z1375⟩,⟨Z2339,(R Z6552 u28 28),Z2339,Z2339⟩,(R u126 Z3303 126)⟩,⟨⟨Z447,Z5014,Z447,Z447⟩,⟨(R u65 Z1704 65),(R Z5613 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2503,(R (R Z6892 u31 31) u74 74),Z2503,Z2503⟩,Z3521⟩,⟨⟨(R u7 Z716 7),(R Z5133 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1867 u99 99),Z5774,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u56 Z2683 56),Z7400,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3738⟩,⟨⟨Z1088,Z5270,Z1088,Z1088⟩,⟨(R (R Z2188 u74 74) u122 122),Z6184,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z2955 121),(R (R Z7733 u28 28) u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1447,Z5512,Z1447,Z1447⟩,⟨(R u126 Z2384 126),(R Z6644 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3351⟩,⟨⟨(R u76 Z579 76),Z5036,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u102 Z1750 102),(R Z5639 u117 117),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3593⟩,⟨⟨(R u1 Z823 1),(R Z5165 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1965 102),Z5805,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2740 u61 61),(R Z7459 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3780⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5292,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2240 u99 99),Z6284,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u57 Z3021 57),(R Z7762 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4957,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u62 Z1520 62),(R Z5547 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2423,Z6831,Z2423,Z2423⟩,Z3390⟩,⟨⟨Z615,(R Z5068 u84 84),Z615,Z615⟩,⟨Z1819,(R Z5676 u117 117),Z1819,Z1819⟩,⟨(R Z2612 u122 122),(R (R (R Z7128 u28 28) u31 31) u74 74),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3641⟩,⟨⟨(R Z913 u84 84),Z5209,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5843 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7596 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3828⟩,⟨⟨(R u56 Z1200 56),(R Z5427 u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2269,(R Z6409 u28 28),Z2269,Z2269⟩,⟨(R Z3092 u64 64),(R Z7792 u31 31),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4583,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z1316 90),Z5465,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2289,(R Z6500 u31 31),Z2289,Z2289⟩,⟨(R u126 Z3195 126),Z7848,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z387,(R Z4987 u117 117),Z387,Z387⟩,⟨(R Z1654 u94 94),Z5589,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2485,Z6876,Z2485,Z2485⟩,Z3471⟩,⟨⟨Z666,(R Z5117 u84 84),Z666,Z666⟩,⟨Z1855,Z5756,Z1855,Z1855⟩,⟨Z2668,(R Z7297 u28 28),Z2668,Z2668⟩,Z3710⟩,⟨⟨(R Z1046 u23 23),Z5241,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2126 121),Z6056,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2933 57),(R Z7705 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4687,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1391,Z5486,Z1391,Z1391⟩,⟨Z2346,(R Z6568 u28 28),Z2346,Z2346⟩,Z3318⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5019,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1726,Z5619,Z1726,Z1726⟩,⟨Z2507,(R Z6896 u74 74),Z2507,Z2507⟩,Z3530⟩,⟨⟨Z774,(R Z5149 u84 84),Z774,Z774⟩,⟨(R Z1894 u38 38),Z5781,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2695,Z7439,Z2695,Z2695⟩,Z3752⟩,⟨⟨Z1100,Z5275,Z1100,Z1100⟩,⟨Z2196,Z6212,Z2196,Z2196⟩,⟨(R u121 Z2959 121),(R (R Z7738 u28 28) u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4083⟩⟩,⟨⟨⟨Z164,Z4922,Z164,Z164⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5517 u117 117),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6664,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3357⟩,⟨⟨(R u76 Z589 76),(R Z5043 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u102 Z1756 102),(R Z5648 u117 117),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2566,(R Z6999 u28 28),Z2566,Z2566⟩,Z3599⟩,⟨⟨(R u65 Z845 65),(R Z5170 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1974 102),Z5817,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2772,(R Z7513 u31 31),Z2772,Z2772⟩,Z3786⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5298,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2244,Z6308,Z2244,Z2244⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7766 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4203⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4961,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u87 Z1590 87),Z5557,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z6839 u28 28) u31 31),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3417⟩,⟨⟨Z635,(R Z5092 u84 84),Z635,Z635⟩,⟨Z1823,Z5682,Z1823,Z1823⟩,⟨Z2623,(R (R Z7140 u31 31) u74 74),Z2623,Z2623⟩,Z3647⟩,⟨⟨(R Z942 u23 23),Z5215,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u56 Z2050 56),Z5855,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u63 Z2839 63),(R (R Z7643 u28 28) u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3833⟩,⟨⟨(R u87 Z1210 87),Z5434,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2273,(R Z6424 u99 99),Z2273,Z2273⟩,⟨Z3104,(R Z7801 u99 99),Z3104,Z3104⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5469 u117 117),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2310,Z6516,Z2310,Z2310⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z396 1),Z4994,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1659,Z5593,Z1659,Z1659⟩,⟨Z2489,(R Z6884 u74 74),Z2489,Z2489⟩,Z3500⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5122 u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1859,Z5762,Z1859,Z1859⟩,⟨(R u56 Z2673 56),(R Z7343 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3719⟩,⟨⟨Z1076,Z5249,Z1076,Z1076⟩,⟨Z2147,Z6092,Z2147,Z2147⟩,⟨(R u57 Z2939 57),(R Z7715 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4715 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1424 90),Z5492,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2358 62),(R Z6584 u31 31),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3322⟩,⟨⟨(R Z515 u12 12),Z5024,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1736,Z5625,Z1736,Z1736⟩,⟨(R u57 Z2516 57),(R Z6900 u74 74),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3545⟩,⟨⟨(R u76 Z796 76),(R (R Z5153 u84 84) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1951 102),(R Z5792 u117 117),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7448 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3759⟩,⟨⟨Z1108,Z5280,Z1108,Z1108⟩,⟨Z2208,Z6248,Z2208,Z2208⟩,⟨(R u121 Z2963 121),(R Z7743 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4930,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1495 u94 94),Z5524,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2402,Z6701,Z2402,Z2402⟩,Z3375⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R Z5052 u117 117),(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1773,Z5666,Z1773,Z1773⟩,⟨Z2582,Z7023,Z2582,Z2582⟩,Z3616⟩,⟨⟨(R Z885 u26 26),(R Z5176 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1984 7),Z5823,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z7588 u28 28) u31 31),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3803⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5305,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2250,Z6328,Z2250,Z2250⟩,⟨(R u121 Z3046 121),(R (R Z7777 u31 31) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4235⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4970,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5562 u117 117),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2455,(R Z6846 u28 28),Z2455,Z2455⟩,Z3425⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5097 u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1827,Z5688,Z1827,Z1827⟩,⟨Z2635,(R Z7172 u74 74),Z2635,Z2635⟩,Z3658⟩,⟨⟨Z974,Z5220,Z974,Z974⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨(R u56 Z2881 56),Z7674,(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3858⟩,⟨⟨(R u57 Z1250 57),Z5438,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2277 76),Z6440,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3118 u122 122),(R Z7823 u99 99),(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4635 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5475,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2320 u61 61),Z6532,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4998 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1674 1),Z5609,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2498,(R Z6888 u74 74),Z2498,Z2498⟩,Z3512⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z5129 u84 84),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1863,Z5768,Z1863,Z1863⟩,⟨(R u56 Z2679 56),(R Z7361 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3729⟩,⟨⟨Z1080,(R Z5254 u117 117),Z1080,Z1080⟩,⟨(R Z2183 u122 122),(R Z6124 u74 74),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2946 57),Z7727,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4909 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5501,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2370 u38 38),(R Z6600 u31 31),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3333⟩,⟨⟨Z535,Z5030,Z535,Z535⟩,⟨(R u102 Z1743 102),Z5630,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5159 u84 84),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u102 Z1957 102),(R Z5798 u117 117),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2723,(R Z7452 u28 28),Z2723,Z2723⟩,Z3764⟩,⟨⟨(R Z1124 u94 94),Z5286,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2236 u99 99),Z6264,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7753 u28 28) u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z247,Z4952,Z247,Z247⟩,⟨(R u62 Z1509 62),(R Z5528 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2411 63),(R Z6746 u74 74),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3384⟩,⟨⟨(R u76 (R Z598 u74 74) 76),(R Z5064 u84 84),(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨Z1789,Z5672,Z1789,Z1789⟩,⟨Z2602,(R Z7084 u74 74),Z2602,Z2602⟩,Z3620⟩,⟨⟨(R u90 Z907 90),(R (R Z5183 u84 84) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1992 7),Z5830,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),(R Z7592 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3809⟩,⟨⟨(R u56 Z1195 56),Z5421,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2259,(R Z6364 u28 28),Z2259,Z2259⟩,⟨(R u121 Z3059 121),(R Z7788 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4321⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4975 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5568 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2463,Z6858,Z2463,Z2463⟩,Z3446⟩,⟨⟨Z653,(R Z5105 u84 84),Z653,Z653⟩,⟨Z1831,(R Z5694 u117 117),Z1831,Z1831⟩,⟨(R Z2660 u99 99),(R Z7239 u31 31),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3670⟩,⟨⟨Z982,Z5229,Z982,Z982⟩,⟨(R u57 Z2099 57),(R Z5992 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u56 Z2888 56),(R (R Z7688 u28 28) u31 31),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3862⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),Z5445,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u76 Z2281 76),Z6464,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3123 u122 122),(R Z7829 u99 99),(R Z3123 u122 122),(R Z3123 u122 122)⟩,Z4451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4499 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1277 121),(R Z5450 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2286 76),(R Z6493 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 Z3192 62),Z7843,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4983,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1651,Z5579,Z1651,Z1651⟩,⟨(R Z2478 u64 64),(R Z6867 u99 99),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3458⟩,⟨⟨Z659,(R (R Z5111 u84 84) u117 117),Z659,Z659⟩,⟨Z1837,Z5753,Z1837,Z1837⟩,⟨(R Z2665 u99 99),(R Z7260 u31 31),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3696⟩,⟨⟨Z1023,Z5238,Z1023,Z1023⟩,⟨(R u121 Z2121 121),Z6040,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7697 u31 31),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4667,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1379,Z5482,Z1379,Z1379⟩,⟨Z2342,(R Z6560 u28 28),Z2342,Z2342⟩,(R u126 Z3306 126)⟩,⟨⟨Z458,Z5015,Z458,Z458⟩,⟨(R Z1706 u99 99),Z5615,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2504,(R Z6893 u74 74),Z2504,Z2504⟩,Z3525⟩,⟨⟨(R u7 Z720 7),(R (R Z5134 u84 84) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1869 u99 99),(R Z5775 u117 117),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u56 Z2684 56),(R Z7413 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3739⟩,⟨⟨Z1092,Z5271,Z1092,Z1092⟩,⟨Z2189,Z6188,Z2189,Z2189⟩,⟨(R u121 Z2956 121),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4063⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4916 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1464,Z5513,Z1464,Z1464⟩,⟨(R u126 Z2386 126),(R Z6652 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3352⟩,⟨⟨(R u76 Z580 76),Z5037,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1752,Z5641,Z1752,Z1752⟩,⟨Z2560,(R (R Z6992 u28 28) u31 31),Z2560,Z2560⟩,Z3594⟩,⟨⟨(R u1 Z828 1),(R Z5166 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1969 102),(R Z5807 u117 117),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2741 u61 61),Z7482,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3782⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5293,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R Z2241 u99 99),Z6292,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u57 Z3022 57),(R Z7763 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨Z290,Z4958,Z290,Z290⟩,⟨(R Z1521 u26 26),Z5549,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2428,(R Z6832 u99 99),Z2428,Z2428⟩,Z3412⟩,⟨⟨Z621,(R (R Z5069 u84 84) u117 117),Z621,Z621⟩,⟨Z1820,Z5678,Z1820,Z1820⟩,⟨Z2613,(R (R Z7132 u28 28) u74 74),Z2613,Z2613⟩,Z3642⟩,⟨⟨Z917,Z5210,Z917,Z917⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7603 u31 31),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3829⟩,⟨⟨(R u56 Z1201 56),Z5429,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2270,(R Z6412 u28 28),Z2270,Z2270⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7794 u31 31),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4595,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5466,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2295,Z6504,Z2295,Z2295⟩,⟨(R u126 Z3197 126),Z7850,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4989,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1655 u94 94),Z5590,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2486,Z6879,Z2486,Z2486⟩,Z3472⟩,⟨⟨Z669,(R Z5118 u84 84),Z669,Z669⟩,⟨Z1856,(R Z5757 u117 117),Z1856,Z1856⟩,⟨Z2670,Z7306,Z2670,Z2670⟩,Z3712⟩,⟨⟨(R u87 Z1051 87),(R Z5243 u117 117),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u121 Z2128 121),Z6060,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2935 57),Z7707,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4695 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1393,Z5488,Z1393,Z1393⟩,⟨Z2348,(R Z6572 u31 31),Z2348,Z2348⟩,Z3319⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5021,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1732,Z5620,Z1732,Z1732⟩,⟨(R u57 Z2509 57),(R Z6897 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨(R Z779 u12 12),(R Z5150 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1897,(R Z5784 u117 117),Z1897,Z1897⟩,⟨Z2700,Z7442,Z2700,Z2700⟩,Z3754⟩,⟨⟨Z1101,Z5277,Z1101,Z1101⟩,⟨Z2198,Z6224,Z2198,Z2198⟩,⟨(R u121 Z2960 121),(R (R Z7739 u28 28) u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4087⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4925,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5519,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2393 126),Z6672,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3359⟩,⟨⟨(R u76 Z590 76),Z5045,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u102 Z1757 102),Z5663,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2572,(R Z7003 u31 31),Z2572,Z2572⟩,Z3613⟩,⟨⟨(R u65 Z847 65),(R Z5172 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1975 102),Z5818,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7518,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3787⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5299 u117 117),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2245,(R Z6309 u28 28),Z2245,Z2245⟩,⟨(R u57 Z3032 57),(R Z7767 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4219⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4962 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5559,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6840 u28 28),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3420⟩,⟨⟨Z644,(R Z5094 u84 84),Z644,Z644⟩,⟨Z1824,(R Z5683 u117 117),Z1824,Z1824⟩,⟨Z2625,(R (R Z7141 u31 31) u74 74),Z2625,Z2625⟩,Z3649⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5216,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2052 u38 38),(R Z5858 u117 117),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z2842 63),(R Z7647 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3835⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5435,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2274,Z6428,Z2274,Z2274⟩,⟨Z3114,Z7804,Z3114,Z3114⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4623,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,Z5471,Z1341,Z1341⟩,⟨(R Z2316 u61 61),Z6524,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z398 1),Z4995,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),(R Z5594 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2490,(R Z6885 u74 74),Z2490,Z2490⟩,Z3501⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5123 u84 84) u117 117),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1860,Z5763,Z1860,Z1860⟩,⟨Z2675,(R (R Z7353 u28 28) u31 31),Z2675,Z2675⟩,Z3722⟩,⟨⟨Z1077,Z5251,Z1077,Z1077⟩,⟨Z2151,(R Z6108 u74 74),Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R Z7717 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4904 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z1426 76),(R Z5495 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2360 62),(R Z6588 u31 31),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3323⟩,⟨⟨Z519,(R Z5025 u117 117),Z519,Z519⟩,⟨(R Z1738 u38 38),Z5626,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u57 Z2518 57),Z6920,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3550⟩,⟨⟨(R u76 Z797 76),(R Z5155 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1952 102),Z5794,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7449 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3760⟩,⟨⟨Z1114,(R Z5281 u117 117),Z1114,Z1114⟩,⟨Z2210,Z6252,Z2210,Z2210⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7744 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4931,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1496 u94 94),Z5525,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2404 63),Z6705,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3376⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R Z5059 u84 84),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨Z1779,Z5667,Z1779,Z1779⟩,⟨Z2585,Z7027,Z2585,Z2585⟩,Z3617⟩,⟨⟨(R u90 Z895 90),(R Z5178 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u7 Z1986 7),(R Z5824 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7589 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3805⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5308 u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2253,Z6340,Z2253,Z2253⟩,⟨(R u121 Z3047 121),(R (R Z7780 u31 31) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z4971,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5564,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2458,(R Z6847 u28 28),Z2458,Z2458⟩,Z3427⟩,⟨⟨(R Z650 u69 69),(R (R Z5098 u84 84) u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1828,(R Z5689 u117 117),Z1828,Z1828⟩,⟨Z2643,Z7204,Z2643,Z2643⟩,Z3661⟩,⟨⟨Z976,Z5223,Z976,Z976⟩,⟨(R u57 Z2086 57),Z5972,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u56 Z2882 56),Z7677,(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3859⟩,⟨⟨(R u57 Z1251 57),(R Z5439 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2278 76),Z6445,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3119 u122 122),(R Z7824 u99 99),(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5476,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2321 u61 61),(R (R Z6536 u28 28) u31 31),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z430 65),Z5000,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),Z5610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2499,(R Z6889 u74 74),Z2499,Z2499⟩,Z3515⟩,⟨⟨(R u7 Z707 7),(R Z5130 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1864,Z5769,Z1864,Z1864⟩,⟨Z2680,(R Z7365 u31 31),Z2680,Z2680⟩,Z3733⟩,⟨⟨Z1081,Z5256,Z1081,Z1081⟩,⟨(R (R Z2185 u74 74) u122 122),(R (R Z6136 u31 31) u74 74),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z2947 57),Z7728,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4911 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1433 90),(R Z5504 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2377 126),Z6616,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3335⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5031,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u102 Z1744 102),Z5632,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2541 121),Z6948,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3579⟩,⟨⟨Z811,(R Z5160 u84 84),Z811,Z811⟩,⟨(R u102 Z1959 102),Z5800,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2729,(R Z7456 u31 31),Z2729,Z2729⟩,Z3775⟩,⟨⟨(R Z1126 u94 94),Z5287,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2237 u99 99),(R Z6268 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3018,(R Z7754 u28 28),Z3018,Z3018⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨Z268,Z4953,Z268,Z268⟩,⟨(R u62 Z1510 62),Z5530,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2413 63),(R Z6796 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3385⟩,⟨⟨Z599,(R Z5065 u84 84),Z599,Z599⟩,⟨Z1790,Z5673,Z1790,Z1790⟩,⟨(R Z2607 u122 122),(R (R Z7097 u28 28) u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3632⟩,⟨⟨(R u90 Z908 90),(R Z5185 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1993 7),(R Z5833 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7593 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3823⟩,⟨⟨Z1196,Z5423,Z1196,Z1196⟩,⟨(R Z2264 u12 12),Z6404,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3060 121),(R Z7789 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4323⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4977,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1637,Z5570,Z1637,Z1637⟩,⟨Z2467,Z6861,Z2467,Z2467⟩,Z3451⟩,⟨⟨Z654,(R Z5107 u84 84),Z654,Z654⟩,⟨Z1833,Z5696,Z1833,Z1833⟩,⟨Z2661,Z7247,Z2661,Z2661⟩,Z3689⟩,⟨⟨Z983,(R Z5231 u117 117),Z983,Z983⟩,⟨(R u121 Z2112 121),(R Z5996 u31 31),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u56 Z2890 56),(R Z7692 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z3863⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5446,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2282,(R Z6468 u99 99),Z2282,Z2282⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7830 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4453 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4571,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1279 121),Z5452,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2287 76),(R Z6496 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 Z3193 62),Z7844,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4984,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1652,(R Z5582 u117 117),Z1652,Z1652⟩,⟨(R Z2480 u64 64),Z6874,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3469⟩,⟨⟨Z663,(R Z5113 u84 84),Z663,Z663⟩,⟨Z1838,Z5754,Z1838,Z1838⟩,⟨Z2666,(R Z7263 u31 31),Z2666,Z2666⟩,Z3707⟩,⟨⟨Z1032,Z5239,Z1032,Z1032⟩,⟨(R u121 Z2123 121),Z6044,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7700 u31 31),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1386,Z5483,Z1386,Z1386⟩,⟨Z2344,(R Z6564 u28 28),Z2344,Z2344⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5016,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1712,Z5617,Z1712,Z1712⟩,⟨Z2505,(R (R Z6894 u74 74) u99 99),Z2505,Z2505⟩,Z3527⟩,⟨⟨(R u7 Z723 7),(R Z5136 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨(R u56 Z2685 56),Z7418,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3741⟩,⟨⟨Z1098,Z5272,Z1098,Z1098⟩,⟨Z2190,(R Z6196 u28 28),Z2190,Z2190⟩,⟨(R u121 Z2957 121),(R (R Z7736 u28 28) u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4067⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4917 u84 84) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5514,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6656,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3353⟩,⟨⟨(R u76 Z581 76),(R Z5038 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1754,(R Z5643 u117 117),Z1754,Z1754⟩,⟨Z2561,(R Z6996 u28 28),Z2561,Z2561⟩,Z3595⟩,⟨⟨(R u65 Z840 65),(R Z5167 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1971 102),Z5809,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2743 u61 61),(R Z7491 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3783⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5294 u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2242,Z6300,Z2242,Z2242⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7764 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4195⟩⟩,⟨⟨⟨(R u102 Z291 102),Z4959,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u87 Z1581 87),Z5552,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6834,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3413⟩,⟨⟨Z631,(R Z5071 u84 84),Z631,Z631⟩,⟨Z1821,Z5680,Z1821,Z1821⟩,⟨Z2619,(R (R Z7133 u28 28) u74 74),Z2619,Z2619⟩,Z3644⟩,⟨⟨Z926,Z5212,Z926,Z926⟩,⟨(R u56 Z2038 56),(R Z5848 u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7632,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z3830⟩,⟨⟨(R u56 Z1202 56),Z5431,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2271,(R Z6416 u31 31),Z2271,Z2271⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7796 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4603,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5467,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2299,(R Z6508 u99 99),Z2299,Z2299⟩,⟨(R u126 Z3198 126),Z7851,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4992,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1656 u94 94),Z5591,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2487,Z6881,Z2487,Z2487⟩,Z3491⟩,⟨⟨Z676,(R Z5119 u84 84),Z676,Z676⟩,⟨Z1857,Z5759,Z1857,Z1857⟩,⟨(R u56 Z2671 56),(R Z7322 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3713⟩,⟨⟨Z1054,Z5245,Z1054,Z1054⟩,⟨Z2136,(R Z6068 u31 31),Z2136,Z2136⟩,⟨(R u57 Z2936 57),(R Z7713 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4703,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1421 90),Z5489,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2351 62),(R (R Z6576 u31 31) u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3320⟩,⟨⟨Z493,Z5022,Z493,Z493⟩,⟨(R Z1734 u38 38),(R Z5621 u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2512 57),(R Z6898 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3533⟩,⟨⟨(R Z780 u12 12),(R Z5151 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u102 Z1902 102),Z5790,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2706,Z7443,Z2706,Z2706⟩,Z3756⟩,⟨⟨Z1102,Z5278,Z1102,Z1102⟩,⟨Z2200,Z6236,Z2200,Z2200⟩,⟨(R u121 Z2961 121),(R (R Z7740 u28 28) u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4927,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1485,Z5522,Z1485,Z1485⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6676,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3372⟩,⟨⟨(R u76 Z591 76),(R Z5047 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1758,Z5664,Z1758,Z1758⟩,⟨Z2576,(R Z7007 u31 31),Z2576,Z2576⟩,Z3614⟩,⟨⟨Z864,(R Z5173 u84 84),Z864,Z864⟩,⟨(R u102 Z1976 102),(R Z5819 u117 117),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u62 Z2777 62),(R Z7568 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3789⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5301,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2247,(R Z6316 u31 31),Z2247,Z2247⟩,⟨(R u57 Z3033 57),(R Z7768 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4223⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4964,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1606,Z5560,Z1606,Z1606⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z6841 u28 28) u99 99),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3422⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5095 u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1825,Z5685,Z1825,Z1825⟩,⟨Z2632,(R (R Z7143 u31 31) u74 74),Z2632,Z2632⟩,Z3651⟩,⟨⟨Z971,Z5217,Z971,Z971⟩,⟨(R u102 Z2067 102),(R Z5864 u117 117),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z7655 u31 31),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z3840⟩,⟨⟨Z1235,Z5436,Z1235,Z1235⟩,⟨(R u76 Z2275 76),Z6432,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3115,Z7808,Z3115,Z3115⟩,Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4627,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5473,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2318 u61 61),Z6525,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u65 Z424 65),Z4996,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1666 1),Z5596,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2491,(R Z6886 u74 74),Z2491,Z2491⟩,Z3505⟩,⟨⟨(R Z702 u94 94),(R Z5125 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1861,(R Z5764 u117 117),Z1861,Z1861⟩,⟨(R u56 Z2677 56),(R Z7357 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3725⟩,⟨⟨Z1078,Z5252,Z1078,Z1078⟩,⟨Z2157,(R Z6112 u74 74),Z2157,Z2157⟩,⟨(R u57 Z2941 57),Z7719,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4906 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1427,Z5497,Z1427,Z1427⟩,⟨(R u62 Z2364 62),(R Z6592 u31 31),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3326⟩,⟨⟨(R u76 Z523 76),Z5027,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u102 Z1739 102),Z5627,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u57 Z2521 57),(R Z6922 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3572⟩,⟨⟨Z800,(R Z5157 u84 84),Z800,Z800⟩,⟨(R u102 Z1953 102),Z5796,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7450 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3762⟩,⟨⟨Z1121,Z5283,Z1121,Z1121⟩,⟨Z2212,(R Z6256 u28 28),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7746 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1498 u94 94),Z5526,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2407 63),Z6708,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3380⟩,⟨⟨(R u76 (R Z595 u74 74) 76),(R Z5061 u84 84),(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨Z1787,(R Z5668 u117 117),Z1787,Z1787⟩,⟨Z2586,(R (R Z7058 u28 28) u74 74),Z2586,Z2586⟩,Z3618⟩,⟨⟨Z897,(R (R Z5179 u84 84) u117 117),Z897,Z897⟩,⟨(R u7 Z1987 7),Z5826,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2790 62),(R (R Z7590 u28 28) u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3806⟩,⟨⟨Z1182,Z5418,Z1182,Z1182⟩,⟨Z2254,Z6356,Z2254,Z2254⟩,⟨(R u121 Z3048 121),(R (R Z7781 u31 31) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4972,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5566,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2459,(R Z6854 u31 31),Z2459,Z2459⟩,Z3443⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5100 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1829,Z5691,Z1829,Z1829⟩,⟨Z2646,(R Z7217 u28 28),Z2646,Z2646⟩,Z3663⟩,⟨⟨Z977,Z5227,Z977,Z977⟩,⟨(R u57 Z2089 57),Z5980,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u56 Z2884 56),Z7678,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3860⟩,⟨⟨(R u57 Z1254 57),Z5441,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2279,Z6452,Z2279,Z2279⟩,⟨(R Z3120 u122 122),(R Z7825 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4643,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1367 u31 31),(R Z5477 u117 117),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2334,(R (R Z6544 u28 28) u99 99),Z2334,Z2334⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z431 65),Z5012,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),Z5611,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2501,(R Z6890 u74 74),Z2501,Z2501⟩,Z3517⟩,⟨⟨(R u7 Z710 7),(R Z5131 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1865 u99 99),(R Z5770 u117 117),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2681,(R Z7366 u31 31),Z2681,Z2681⟩,Z3735⟩,⟨⟨Z1082,Z5268,Z1082,Z1082⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6156 u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7729,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5509,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 Z2380 126),(R Z6632 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3339⟩,⟨⟨(R u76 Z577 76),(R Z5032 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1746,(R Z5634 u117 117),Z1746,Z1746⟩,⟨(R u121 Z2542 121),(R Z6961 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3589⟩,⟨⟨(R u1 Z814 1),(R (R Z5161 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1960 102),Z5802,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2735,(R Z7457 u31 31),Z2735,Z2735⟩,Z3776⟩,⟨⟨(R Z1127 u94 94),(R Z5288 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7759 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4954,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u62 Z1515 62),Z5543,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2415 63),(R Z6808 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3386⟩,⟨⟨Z605,(R Z5066 u84 84),Z605,Z605⟩,⟨Z1791,Z5674,Z1791,Z1791⟩,⟨(R Z2608 u122 122),(R (R Z7118 u28 28) u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3633⟩,⟨⟨Z909,(R (R Z5188 u84 84) u117 117),Z909,Z909⟩,⟨(R u7 Z1995 7),(R Z5839 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,(R Z7594 u28 28),Z2825,Z2825⟩,Z3826⟩,⟨⟨(R u56 Z1197 56),Z5424,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2266 u12 12),Z6405,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3069 u127 127),(R Z7790 u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4343⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4979,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1638,(R Z5573 u117 117),Z1638,Z1638⟩,⟨Z2472,(R Z6864 u99 99),Z2472,Z2472⟩,Z3452⟩,⟨⟨Z655,(R Z5108 u84 84),Z655,Z655⟩,⟨Z1834,(R Z5698 u117 117),Z1834,Z1834⟩,⟨(R Z2662 u99 99),(R (R Z7248 u28 28) u31 31),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3690⟩,⟨⟨Z989,Z5233,Z989,Z989⟩,⟨(R u121 Z2115 121),(R Z6004 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u56 Z2894 56),(R Z7693 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z3864⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z5447,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2283 76),Z6472,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7831 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4455 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4575 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1280 121),Z5464,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2288 76),(R Z6497 u31 31),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7846,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4985,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1653 u94 94),Z5588,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2482,Z6875,Z2482,Z2482⟩,Z3470⟩,⟨⟨Z664,(R Z5115 u84 84),Z664,Z664⟩,⟨Z1839,Z5755,Z1839,Z1839⟩,⟨(R u56 Z2667 56),(R Z7264 u31 31),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3708⟩,⟨⟨(R Z1044 u23 23),Z5240,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2125 121),Z6048,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7704 u31 31),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4679 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1390,(R Z5484 u117 117),Z1390,Z1390⟩,⟨Z2345,(R Z6565 u28 28),Z2345,Z2345⟩,Z3317⟩,⟨⟨(R Z462 u12 12),(R Z5017 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1720,Z5618,Z1720,Z1720⟩,⟨Z2506,(R Z6895 u74 74),Z2506,Z2506⟩,Z3528⟩,⟨⟨Z758,(R Z5148 u84 84),Z758,Z758⟩,⟨(R Z1893 u38 38),(R Z5779 u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2694,(R Z7434 u28 28),Z2694,Z2694⟩,Z3742⟩,⟨⟨Z1099,(R Z5273 u117 117),Z1099,Z1099⟩,⟨Z2194,(R Z6200 u31 31),Z2194,Z2194⟩,⟨(R u121 Z2958 121),(R (R Z7737 u28 28) u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4071⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4919 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5515,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u126 Z2390 126),Z6660,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3355⟩,⟨⟨(R u76 Z582 76),Z5040,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u102 Z1755 102),Z5645,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2563,(R Z6997 u28 28),Z2563,Z2563⟩,Z3596⟩,⟨⟨(R u65 Z843 65),(R (R Z5168 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1972 102),(R Z5812 u117 117),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2744 u61 61),(R Z7512 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3784⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5296,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2243,Z6304,Z2243,Z2243⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7765 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4199⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4960,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u87 Z1584 87),(R Z5555 u117 117),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6837,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3415⟩,⟨⟨Z632,(R Z5090 u84 84),Z632,Z632⟩,⟨Z1822,Z5681,Z1822,Z1822⟩,⟨Z2620,(R (R Z7136 u28 28) u74 74),Z2620,Z2620⟩,Z3645⟩,⟨⟨(R Z940 u23 23),Z5214,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u56 Z2047 56),(R Z5853 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 Z2836 63),(R Z7634 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3832⟩,⟨⟨(R Z1203 u23 23),Z5433,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u76 Z2272 76),Z6420,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7798 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4607 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5468,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2308,Z6512,Z2308,Z2308⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z395 1),Z4993,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1658 u94 94),Z5592,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2488,Z6883,Z2488,Z2488⟩,Z3498⟩,⟨⟨Z680,(R Z5121 u84 84),Z680,Z680⟩,⟨Z1858,Z5761,Z1858,Z1858⟩,⟨(R u56 Z2672 56),Z7342,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3716⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5248,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2141,Z6080,Z2141,Z2141⟩,⟨(R u57 Z2937 57),(R Z7714 u99 99),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4713 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5490 u117 117),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2354 62),(R Z6580 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3321⟩,⟨⟨(R Z514 u12 12),Z5023,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1735 u38 38),Z5623,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2515 57),(R Z6899 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3534⟩,⟨⟨(R Z783 u12 12),(R Z5152 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5791,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R Z2713 u120 120),(R (R Z7444 u28 28) u31 31),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3758⟩,⟨⟨Z1105,Z5279,Z1105,Z1105⟩,⟨Z2207,Z6244,Z2207,Z2207⟩,⟨(R u121 Z2962 121),(R (R Z7741 u28 28) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4095⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4929,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1487,Z5523,Z1487,Z1487⟩,⟨Z2401,Z6680,Z2401,Z2401⟩,Z3373⟩,⟨⟨(R u76 Z592 76),Z5049,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1762,Z5665,Z1762,Z1762⟩,⟨Z2581,Z7012,Z2581,Z2581⟩,Z3615⟩,⟨⟨Z877,(R (R Z5174 u84 84) u117 117),Z877,Z877⟩,⟨(R u7 Z1981 7),Z5821,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2781 62),(R Z7578 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3801⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5303 u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2248,(R Z6324 u99 99),Z2248,Z2248⟩,⟨(R u57 Z3034 57),(R Z7771 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4967,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1620,Z5561,Z1620,Z1620⟩,⟨Z2454,(R Z6843 u28 28),Z2454,Z2454⟩,Z3424⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5096 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1826,Z5687,Z1826,Z1826⟩,⟨Z2634,(R Z7165 u74 74),Z2634,Z2634⟩,Z3653⟩,⟨⟨Z973,(R Z5218 u117 117),Z973,Z973⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5918 u31 31),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2879 56),(R Z7657 u31 31),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3854⟩,⟨⟨(R u57 Z1248 57),Z5437,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2276,Z6436,Z2276,Z2276⟩,⟨Z3117,Z7810,Z3117,Z3117⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4631,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5474,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2319 u61 61),Z6529,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4997,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),Z5608,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2497,(R Z6887 u74 74),Z2497,Z2497⟩,Z3506⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5128 u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1862,Z5766,Z1862,Z1862⟩,⟨(R u56 Z2678 56),(R Z7358 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3727⟩,⟨⟨Z1079,Z5253,Z1079,Z1079⟩,⟨Z2159,(R Z6120 u74 74),Z2159,Z2159⟩,⟨(R u57 Z2945 57),Z7725,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4907 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z1430 76),(R Z5499 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2367 62),(R Z6596 u31 31),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3328⟩,⟨⟨(R u76 Z529 76),Z5029,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1741,(R Z5628 u117 117),Z1741,Z1741⟩,⟨(R u57 Z2522 57),(R Z6923 u31 31),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3574⟩,⟨⟨(R u76 Z803 76),(R Z5158 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1954 102),Z5797,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7451 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3763⟩,⟨⟨(R Z1123 u94 94),Z5285,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2222,(R Z6260 u31 31),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7749 u28 28) u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4935,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 Z1504 62),Z5527,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2409 63),(R Z6713 u74 74),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3382⟩,⟨⟨(R u76 (R Z596 u74 74) 76),(R Z5063 u84 84),(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1788,Z5670,Z1788,Z1788⟩,⟨Z2599,(R (R Z7072 u28 28) u74 74),Z2599,Z2599⟩,Z3619⟩,⟨⟨(R u90 Z899 90),(R Z5181 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1990 7),(R Z5828 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7591 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3808⟩,⟨⟨Z1193,Z5419,Z1193,Z1193⟩,⟨Z2256,Z6357,Z2256,Z2256⟩,⟨(R u121 Z3058 121),(R Z7787 u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4973,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5567,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2461,(R Z6856 u99 99),Z2461,Z2461⟩,Z3445⟩,⟨⟨Z652,(R Z5103 u84 84),Z652,Z652⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨Z2648,(R Z7238 u28 28),Z2648,Z2648⟩,Z3665⟩,⟨⟨Z980,Z5228,Z980,Z980⟩,⟨(R u57 Z2095 57),Z5984,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u56 Z2885 56),Z7680,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3861⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5444,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2280,(R Z6460 u31 31),Z2280,Z2280⟩,⟨(R Z3121 u122 122),(R Z7828 u99 99),(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4655,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1373,Z5479,Z1373,Z1373⟩,⟨Z2336,(R Z6549 u28 28),Z2336,Z2336⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z436 u74 74),Z5013,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u65 Z1695 65),Z5612,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2502,(R (R Z6891 u28 28) u74 74),Z2502,Z2502⟩,Z3519⟩,⟨⟨(R u7 Z714 7),(R Z5132 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1866 u99 99),Z5772,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2682,(R Z7368 u31 31),Z2682,Z2682⟩,Z3737⟩,⟨⟨Z1087,Z5269,Z1087,Z1087⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6160 u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z2954 121),Z7732,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u76 Z1439 76),Z5511,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6636 u99 99),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3341⟩,⟨⟨(R u76 Z578 76),Z5034,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u102 Z1749 102),Z5636,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 Z2547 121),(R Z6973 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3591⟩,⟨⟨(R u1 Z817 1),(R Z5163 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1963 102),(R Z5803 u117 117),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2738,(R Z7458 u31 31),Z2738,Z2738⟩,Z3778⟩,⟨⟨(R Z1128 u94 94),Z5290,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2239 u99 99),Z6276,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u57 Z3020 57),(R Z7761 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4173 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4956,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u62 Z1516 62),Z5544,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2417 63),(R Z6829 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3388⟩,⟨⟨Z609,(R Z5067 u84 84),Z609,Z609⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨(R Z2611 u122 122),(R (R Z7119 u31 31) u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3635⟩,⟨⟨(R u90 Z910 90),Z5208,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1996 7),Z5841,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2826 56),(R Z7595 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3827⟩,⟨⟨(R u56 Z1198 56),Z5425,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2268 u12 12),Z6408,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3071,(R Z7791 u31 31),Z3071,Z3071⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4981,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1640,Z5575,Z1640,Z1640⟩,⟨(R Z2475 u64 64),(R Z6865 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3455⟩,⟨⟨Z656,(R Z5109 u84 84),Z656,Z656⟩,⟨Z1835,Z5700,Z1835,Z1835⟩,⟨(R Z2663 u99 99),(R Z7252 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3691⟩,⟨⟨(R Z992 u28 28),Z5235,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2117 121),Z6024,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u56 Z2897 56),(R Z7695 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3866⟩,⟨⟨(R u121 Z1274 121),Z5448,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2284 76),Z6476,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3189 62),(R Z7832 u99 99),(R u62 Z3189 62),(R u62 Z3189 62)⟩,Z4463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30980 ok30980)
