import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s30964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 35736342700049) (lf 1008908577555300380) (lf 35736342700049) (lf 35736342700049)) (node (lf 1459212463588810756) (lf 8265096213702441074752) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 135805726957799) (lf 14898937944) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1269899) (lf 98964502642699) (lf 1269899) (lf 1269899)) (node (lf 11879637129) (lf 954865387127341114) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082829) (lf 1008922873220038740) (lf 114912724082829) (lf 114912724082829)) (lf 7986798679)) (node (node (lf 12013756563) (lf 119856096591962) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 8043645206227906461748) (lf 12953460911) (lf 12953460911)) (node (lf 1531272257522516036) (lf 1044912086343942156) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211543)) (node (node (lf 84122774184073) (lf 9150449835259330035736) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559227) (lf 112162400878646) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 909811793030365210) (lf 15101305045) (lf 15101305045)) (lf 3195205))) (node (node (node (lf 1597587) (lf 98959536390155) (lf 1597587) (lf 1597587)) (node (lf 1008911880453079192) (lf 109959619084316) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7822338331541218279556) (lf 981896882375311432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908967)) (node (node (lf 385041) (lf 981886979388424203) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 1117002670294368328) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 1117015861346893920) (lf 7449731147) (lf 7449731147)) (lf 17181909238)) (node (node (lf 117108257235091) (lf 981868287690506264) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550856883) (lf 112162266660916) (lf 12550856883) (lf 12550856883)) (node (lf 14430134423) (lf 96766955749396) (lf 14430134423) (lf 14430134423)) (lf 3490077)) (node (node (lf 85232590957989897410068490) (lf 8265096191712208519192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 918839889582620730) (lf 69823216705583) (lf 69823216705583)) (node (lf 105784551419033653416149022) (lf 855771896036704288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 102266124582923) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 117656200593436) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 9150566955237920948296) (lf 57730333745221) (lf 57730333745221)) (lf 69826438291535)) (node (node (lf 1140957193) (lf 1008911878976176192) (lf 1140957193) (lf 1140957193)) (node (lf 103915728511117) (lf 1008923975818674262) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858317001) (lf 8781442887394336833544) (lf 114912858317001) (lf 114912858317001)) (lf 3162371)) (node (node (lf 84023517438318590189256710) (lf 6862999526919656341528) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 9150620987438333214772) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 693636811892932630) (lf 66526963769429) (lf 66526963769429)) (lf 3244331)) (node (node (lf 1279038238836817932) (lf 109962706092060) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 112162669314106) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 11140792358) (lf 1843297) (lf 1843297)) (lf 3490139))) (node (node (node (lf 9740205143286557491204) (lf 837768490630152203) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148121765) (lf 954862088592457780) (lf 12148121765) (lf 12148121765)) (node (lf 1044949476249731208) (lf 1117012568046501978) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 974899)) (node (node (lf 14026940553) (lf 126457528541286) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 8043600170231632674868) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 7010456379322219577356) (lf 6107619411) (lf 6107619411)) (lf 3195149)) (node (node (lf 963870386419851410) (lf 8264961083723387158552) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1531963) (lf 8265006136212335362102) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 720660608680460314) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522871)) (node (node (lf 14966595743) (lf 1116991671687872540) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 918844288031850560) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 855780692129726512) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 87046200935750735069642768) (lf 112163071459356) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 8043744292016778559552) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257831) (lf 909831584239665214) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887580933094851559428) (lf 864791188308672523) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637815461) (lf 102266125140026) (lf 15637815461) (lf 15637815461)) (node (lf 114912724033677) (lf 981902374967394390) (lf 114912724033677) (lf 114912724033677)) (lf 16712130775)) (node (node (lf 46731190509587) (lf 1117019159478976523) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953460881) (lf 864790092957876276) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 82473304375316) (lf 117112149942421) (lf 117112149942421)) (lf 3326231)) (node (node (lf 720660063086346376) (lf 7896107267041817853976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559213) (lf 954863185017077814) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 90170691190816) (lf 53332690034775) (lf 53332690034775)) (lf 3408201))) (node (node (node (lf 872488965) (lf 102258473926667) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 126457528238108) (lf 1335331) (lf 1335331)) (node (lf 14430101699) (lf 112163608838216) (lf 14430101699) (lf 14430101699)) (lf 16712016073)) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550774955) (lf 119860459044954) (lf 12550774955) (lf 12550774955)) (node (lf 14966989007) (lf 666607517547266056) (lf 14966989007) (lf 14966989007)) (lf 2105533)) (node (node (lf 117110136283269) (lf 83571339657240) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 8486457135990288580660) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 111060607123476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244321)) (node (node (lf 837756402512576650) (lf 8265105198911463276568) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405487) (lf 9150449853951027707962) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 91270471270436) (lf 123710025195727) (lf 123710025195727)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 13691617291) (lf 13221601413) (lf 13221601413)) (node (lf 160531180961796) (lf 119855223881756) (lf 160531180961796) (lf 160531180961796)) (node (lf 57729796874249) (lf 1035937873914544200) (lf 57729796874249) (lf 57729796874249)) (lf 909417)) (node (node (lf 2214731785) (lf 1116998270033264704) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580123788) (lf 1035947772606201946) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724066449) (lf 855758701897170952) (lf 114912724066449) (lf 114912724066449)) (lf 3293443)) (node (node (lf 100615582834835) (lf 7822230218754297856024) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 7379535399074901999670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865689) (lf 738672808166719510) (lf 66526426865689) (lf 66526426865689)) (lf 3178801)) (node (node (lf 2214846487) (lf 123156845821980) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 8486457139288823463994) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287299617) (lf 792726998811541546) (lf 53332287299617) (lf 53332287299617)) (lf 3244383))) (node (node (node (lf 13490004101) (lf 900818890849321012) (lf 13490004101) (lf 13490004101)) (node (lf 56628540203047) (lf 1035926881885274164) (lf 56628540203047) (lf 56628540203047)) (node (lf 1486237360290619402) (lf 1117019165116268646) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 1035944469373550603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 7084387492795500675124) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 91268860657676) (lf 14698586323) (lf 14698586323)) (lf 3326221)) (node (node (lf 48929945346069) (lf 918836588765986840) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414164371814563866) (lf 918844287360761910) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 121510733373595) (lf 93468823470106) (lf 121510733373595) (lf 121510733373595)) (lf 3506491)) (node (node (lf 12819095703) (lf 900819985864507420) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 8265042170506912530496) (lf 1614019) (lf 1614019)) (node (lf 1153045214564843680) (lf 999895880608448560) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837753102903230488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 1008911876090232860) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758963909) (lf 981890280339488832) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365787996326) (lf 936859779073704010) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112711552868493) (lf 1035927976698888203) (lf 112711552868493) (lf 112711552868493)) (node (lf 127555161342116) (lf 981890283426496576) (lf 127555161342116) (lf 127555161342116)) (node (lf 990906280989769868) (lf 1035945570495938646) (lf 990906280989769868) (lf 990906280989769868)) (lf 16577650871)) (node (node (lf 29138736029701) (lf 94568200765464) (lf 29138736029701) (lf 29138736029701)) (node (lf 3959857203) (lf 8265042163909842763828) (lf 3959857203) (lf 3959857203)) (node (lf 117112082825364) (lf 87970862596116) (lf 117112082825364) (lf 117112082825364)) (lf 3522841)) (node (node (lf 87971199090824) (lf 954875281389813784) (lf 87971199090824) (lf 87971199090824)) (node (lf 35738356244535) (lf 9150566945342316298294) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 747685504979615776) (lf 69825498701911) (lf 69825498701911)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 119852807454727) (lf 1409392645) (lf 1409392645)) (node (lf 3422871587) (lf 981901273039798300) (lf 3422871587) (lf 3422871587)) (node (lf 126457663258818) (lf 8486457146985404858440) (lf 126457663258818) (lf 126457663258818)) (lf 16040681643)) (node (node (lf 1695889) (lf 900825483422728199) (lf 1695889) (lf 1695889)) (node (lf 12550758563) (lf 13691617406) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 84671522357256) (lf 16040714443) (lf 16040714443)) (lf 69826438225983)) (node (node (lf 7822230218758660702340) (lf 864785696656195608) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 169328347856932) (lf 9150548929844295155764) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106603545) (lf 127553281785876) (lf 48934106603545) (lf 48934106603545)) (lf 3227941)) (node (node (lf 8043618172539877081226) (lf 9150566928849641881624) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309487) (lf 8265042167208377647162) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099727) (lf 909817290588504100) (lf 122610245099727) (lf 122610245099727)) (lf 3178841))) (node (node (node (lf 73735) (lf 119858310889483) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 1117019159478976540) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 1035944476218802260) (lf 14027399365) (lf 14027399365)) (lf 7449944113)) (node (node (lf 5436088337) (lf 1035937872303685643) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 1117019162968784998) (lf 3288719403) (lf 3288719403)) (node (lf 8265082710607389065360) (lf 5534689831825006821388) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3547567)) (node (node (lf 118209782161559) (lf 8486313005409049673752) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 8264979114614571089974) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426767385) (lf 114359276273686) (lf 66526426767385) (lf 66526426767385)) (lf 3375413)) (node (node (lf 4228112411) (lf 837768490630152220) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 9150548933142830039098) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401054597152) (lf 882798991359115306) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375457))) (node (node (node (lf 13490135177) (lf 981883680853491723) (lf 13490135177) (lf 13490135177)) (node (lf 12282290339) (lf 112162401255478) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 8265105231896812109908) (lf 120410282221763) (lf 120410282221763)) (lf 2023543)) (node (node (lf 1812127763) (lf 1035945568885194763) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 8043618184630142189620) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 114358605185036) (lf 14430134467) (lf 14430134467)) (lf 3260687)) (node (node (lf 18143619751945) (lf 8486340027006813945880) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276699) (lf 8486403093894271664182) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 111061009776666) (lf 999920078253867210) (lf 999920078253867210)) (lf 3350935)) (node (node (lf 18144022470681) (lf 1008906378532012060) (lf 18144022470681) (lf 18144022470681)) (node (lf 1728707) (lf 954875284074168384) (lf 1728707) (lf 1728707)) (node (lf 15637979301) (lf 127556100358206) (lf 15637979301) (lf 15637979301)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 954846693215076376) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 954873077803057180) (lf 123708011454617) (lf 123708011454617)) (node (lf 14295867589) (lf 9150620994035402981440) (lf 14295867589) (lf 14295867589)) (node (lf 66527500755017) (lf 1071984262045827160) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828891648401546) (lf 900822189384204346) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1400875) (lf 954873083708735560) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 9150621008329054142554) (lf 5436465227) (lf 5436465227)) (lf 206716307161176)) (node (node (lf 46732801122309) (lf 900803493189877784) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282405043) (lf 981896881033134132) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 91269397528596) (lf 52232775720983) (lf 52232775720983)) (lf 3277083)) (node (node (lf 50031738724379) (lf 1117004867975446552) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 9150620988537844842550) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 104464342564896) (lf 69825364451415) (lf 69825364451415)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 136348770959388) (lf 4630683653) (lf 4630683653)) (node (lf 11476967587) (lf 116556688949276) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (lf 1654954)) (node (node (lf 1695903) (lf 954868683447631936) (lf 1695903) (lf 1695903)) (node (lf 103915460059301) (lf 1035944474071318612) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 91268592222216) (lf 1712209) (lf 1712209)) (lf 1720444884026638398)) (node (node (lf 47830433718291) (lf 981879286968041496) (lf 47830433718291) (lf 47830433718291)) (node (lf 99517816152213) (lf 981883683269722164) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882121) (lf 936830092259754004) (lf 66526426882121) (lf 66526426882121)) (lf 3260711)) (node (node (lf 18143888187405) (lf 1116976278928293912) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299262110) (lf 963882482926272570) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1008928926708973726) (lf 104464745218086) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3342681))) (node (node (node (lf 40133852209157) (lf 136350985551883) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417381) (lf 837768498280611892) (lf 1417381) (lf 1417381)) (node (lf 14027399305) (lf 1117010369023246422) (lf 14027399305) (lf 14027399305)) (lf 663601)) (node (node (lf 11879456909) (lf 117661435084811) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 7084369478396991160372) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229187940496) (lf 675616915825278988) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227913)) (node (node (lf 819742003801809042) (lf 7084369463003828371480) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1107989974220161174) (lf 7379562420672666271798) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1794139) (lf 909809594007109654) (lf 1794139) (lf 1794139)) (lf 3522869)) (node (node (lf 6375858207) (lf 954862082686615580) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231151776) (lf 9150593969139103825978) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123710025113761) (lf 1071950177185234986) (lf 123710025113761) (lf 123710025113761)) (lf 3514795))) (node (node (node (lf 221195) (lf 1035926877187244043) (lf 221195) (lf 221195)) (node (lf 1035927981531652258) (lf 1116992774689718326) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698504387) (lf 8486484175180238897236) (lf 14698504387) (lf 14698504387)) (lf 8121147447)) (node (node (lf 14161191059) (lf 1008926172627337306) (lf 14161191059) (lf 14161191059)) (node (lf 4362477615) (lf 837768495193604148) (lf 4362477615) (lf 4362477615)) (node (lf 8043744303020015894674) (lf 882782498684698636) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227925)) (node (node (lf 10330573015638421454868) (lf 7822284261949826400280) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 855787295844221082) (lf 981896881167351862) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999919527894007962) (lf 130852219371546) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506497)) (node (node (lf 53328528777241) (lf 900822184887795740) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953868501719538221060) (lf 1117004870659801152) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1605796) (lf 13556711498) (lf 1605796) (lf 1605796)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 1116994970222805020) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713432342723) (lf 8486457142587358347328) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040927463) (lf 15570108504) (lf 16040927463) (lf 16040927463))) (node (node (lf 1400971) (lf 98965375664180) (lf 1400971) (lf 1400971)) (node (lf 15637815463) (lf 981886984891613242) (lf 15637815463) (lf 15637815463)) (node (lf 112713566560397) (lf 9150621005030519259220) (lf 112713566560397) (lf 112713566560397)) (lf 7986798647)) (node (node (lf 14161240211) (lf 1035951066443415563) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 8265006135112823734324) (lf 12953460909) (lf 12953460909)) (node (lf 1531272257522515988) (lf 1071933684510818316) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227927)) (node (node (lf 88520954929289) (lf 864774699795087384) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685107381) (lf 8043735279319965663286) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 936833390794637338) (lf 15101305037) (lf 15101305037)) (lf 3227973))) (node (node (node (lf 1597603) (lf 98965375057948) (lf 1597603) (lf 1597603)) (node (lf 1008911880453079184) (lf 116561923440668) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14430052547) (lf 1008918480139583560) (lf 14430052547) (lf 14430052547)) (lf 136904835915977)) (node (node (lf 385031) (lf 1035930175722176523) (lf 385031) (lf 385031)) (node (lf 11745468587) (lf 109962706534472) (lf 11745468587) (lf 11745468587)) (node (lf 7449862223) (lf 1117019159881777254) (lf 7449862223) (lf 7449862223)) (lf 16712122600)) (node (node (lf 99516071190661) (lf 1008889885857382424) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388643) (lf 7896161325630509187124) (lf 12282388643) (lf 12282388643)) (node (lf 16577716439) (lf 792714904183635988) (lf 16577716439) (lf 16577716439)) (lf 3522845)) (node (node (lf 120407194820755) (lf 8486457120597125791768) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672815) (lf 7822284280641524072506) (lf 69823216672815) (lf 69823216672815)) (node (lf 105785658228184424664186910) (lf 882793493800976416) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 105564659515403) (lf 13221568645) (lf 13221568645)) (node (lf 801734203301724323) (lf 1008926169741606940) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 48933166948361) (lf 981894678385999944) (lf 48933166948361) (lf 48933166948361)) (lf 16040911055)) (node (node (lf 2214731789) (lf 1035933474257109003) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 1117010366875762774) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 114358336749576) (lf 123709085573325) (lf 123709085573325)) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 7084360455804573614104) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 1035926878798266420) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 8559982887014198624278) (lf 53332287332377) (lf 53332287332377)) (lf 3260715)) (node (node (lf 1279039888305586188) (lf 13691617308) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028272) (lf 7896161328929044070458) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 122056931524646) (lf 53332690018385) (lf 53332690018385)) (lf 3539291))) (node (node (node (lf 9740205143287027277830) (lf 837768496066019380) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185285) (lf 963869287847215156) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 119860458668122) (lf 1663051) (lf 1663051)) (lf 811059)) (node (node (lf 11879587985) (lf 136353133035531) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 8264961099116549947444) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 693631314334793740) (lf 6107586627) (lf 6107586627)) (lf 3244301)) (node (node (lf 1253401) (lf 819738703521300504) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 8486367065097252634678) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 90170288537626) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359035)) (node (node (lf 10671579287) (lf 98964502642716) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 7822320312737077985344) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 882802289893998640) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 9328361479) (lf 286739) (lf 286739)) (node (lf 87046201075363972919820304) (lf 954868679756480540) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758931139) (lf 9150548936441364922432) (lf 13758931139) (lf 13758931139)) (node (lf 16577847527) (lf 936853182003937342) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887580933094851559428) (lf 900819990360948790) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637717129) (lf 900825490133680192) (lf 15637717129) (lf 15637717129)) (node (lf 121510062301325) (lf 9150593984532266614870) (lf 121510062301325) (lf 121510062301325)) (lf 16712130743)) (node (node (lf 46732801122323) (lf 1117019160754192486) (lf 46732801122323) (lf 46732801122323)) (node (lf 864788446912544912) (lf 918844287226544180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 675621313871790100) (lf 121510330671253) (lf 121510330671253)) (lf 3408153)) (node (node (lf 87971199107220) (lf 8043681219631762702360) (lf 87971199107220) (lf 87971199107220)) (node (lf 12685058221) (lf 9150548930943806783542) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034767) (lf 738678305724858400) (lf 53332690034767) (lf 53332690034767)) (lf 3424585))) (node (node (node (lf 1409359877) (lf 102263909990428) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 136353133035548) (lf 2617548835) (lf 2617548835)) (node (lf 15503909059) (lf 7896161336625625464904) (lf 15503909059) (lf 15503909059)) (lf 2040041)) (node (node (lf 1187979) (lf 102263037575175) (lf 1187979) (lf 1187979)) (node (lf 102816082649251) (lf 123158993928288) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 5682272789415183171592) (lf 16040730831) (lf 16040730831)) (lf 1810621)) (node (node (lf 810731505810817156) (lf 810742501127651352) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6863008549520194945170) (lf 9150539922645040398388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348821) (lf 114359142055956) (lf 53332287348821) (lf 53332287348821)) (lf 3277089)) (node (node (lf 981871590588432522) (lf 9150548914451132366872) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691405471) (lf 864793391492759610) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195679) (lf 792723700276658212) (lf 123710025195679) (lf 123710025195679)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 13691617419) (lf 11074183301) (lf 11074183301)) (node (lf 160532187619332) (lf 1035951066443415580) (lf 160532187619332) (lf 160532187619332)) (node (lf 57730333745161) (lf 1117002667207360584) (lf 57730333745161) (lf 57730333745161)) (lf 909393)) (node (node (lf 3288473609) (lf 105561572507659) (lf 3288473609) (lf 3288473609)) (node (lf 846771849111306380) (lf 1117012565899018330) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085556881) (lf 8781505937789120135176) (lf 123709085556881) (lf 123709085556881)) (lf 3318163)) (node (node (lf 118207768879251) (lf 7896017195049270280216) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642841255) (lf 918836590779252790) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769417) (lf 91269531746326) (lf 66526963769417) (lf 66526963769417)) (lf 3211569)) (node (node (lf 4228128799) (lf 126455380754460) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421873) (lf 9150539925943575281722) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457315920) (lf 11409227818) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277151))) (node (node (node (lf 10268844169) (lf 112162266054667) (lf 10268844169) (lf 10268844169)) (node (lf 10846928735012479320070) (lf 1116991675178090548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175256455500754599946) (lf 126457528434790) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023603)) (node (node (lf 1204243) (lf 1117009263874179083) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 7379535397975390371892) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 747674509863337996) (lf 14295916739) (lf 14295916739)) (lf 3162383)) (node (node (lf 18143619768329) (lf 7822257240352062128152) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414162721943142426) (lf 7822320307239519846454) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 765696604954247194) (lf 122610245066907) (lf 122610245066907)) (lf 3522875)) (node (node (lf 14966579351) (lf 112162400288796) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8486403099391829803072) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214430625952) (lf 114361960628286) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 864774695634010119) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 1116998268757737500) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295834821) (lf 8486511185782886891584) (lf 14295834821) (lf 14295834821)) (node (lf 1908841) (lf 999910174259609674) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 1116992771199516683) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 127554490237064) (lf 1008911881190768704) (lf 127554490237064) (lf 127554490237064)) (node (lf 990904631520952460) (lf 1117010363788755030) (lf 990904631520952460) (lf 990904631520952460)) (lf 2039929)) (node (node (lf 46732801155093) (lf 810731499300290584) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 8486403092794760036404) (lf 3557187619) (lf 3557187619)) (node (lf 990909030104334484) (lf 720657310145576980) (lf 990909030104334484) (lf 990909030104334484)) (lf 3162395)) (node (node (lf 1269787) (lf 981896879154085912) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 981884782781349942) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701903) (lf 93469226123296) (lf 69825498701903) (lf 69825498701903)) (lf 3244363))) (node (node (node (lf 2483134469) (lf 119856096296988) (lf 2483134469) (lf 2483134469)) (node (lf 6644097059) (lf 1008922871206674460) (lf 6644097059) (lf 6644097059)) (node (lf 126458200129730) (lf 9150539933640156676168) (lf 126458200129730) (lf 126458200129730)) (lf 1949898)) (node (node (lf 1302667) (lf 900825487919087680) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 963886880033259604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1827023) (lf 693629115311538184) (lf 1827023) (lf 1827023)) (lf 1720444884563640414)) (node (node (lf 954862087049461892) (lf 900814493675225112) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 169328347856916) (lf 8265123228703135580212) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287348809) (lf 130851816718356) (lf 53332287348809) (lf 53332287348809)) (lf 3309861)) (node (node (lf 18143888236565) (lf 981868290106933272) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 9150485882748046737466) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099679) (lf 999889283538681892) (lf 122610245099679) (lf 122610245099679)) (lf 3211609))) (node (node (node (lf 188423) (lf 119858311290970) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 126452293746716) (lf 11611185315) (lf 11611185315)) (node (lf 15638012101) (lf 1117009269511618644) (lf 15638012101) (lf 15638012101)) (lf 7449747505)) (node (node (lf 5436219409) (lf 109959619084299) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 126455380951142) (lf 3288719399) (lf 3288719399)) (node (lf 941365585509941392) (lf 81373255860236) (lf 941365585509941392) (lf 941365585509941392)) (lf 3383707)) (node (node (lf 118208171532435) (lf 9150395792063801491480) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505322647) (lf 8486340043499488362550) (lf 135802505322647) (lf 135802505322647)) (node (lf 103971162662587912732344344) (lf 10067050518) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3391797)) (node (node (lf 6375596059) (lf 864790088797028380) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 963872583295090746) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212113) (lf 909820589123387434) (lf 123710025212113) (lf 123710025212113)) (lf 3408225))) (node (node (node (lf 900803498022609028) (lf 981883684142137396) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12282355879) (lf 954863188104085558) (lf 12282355879) (lf 12282355879)) (node (lf 13758980291) (lf 9150548947436481200212) (lf 13758980291) (lf 13758980291)) (lf 8523817079)) (node (node (lf 10134659219) (lf 1117010363385823243) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 8264979113515059462196) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 9395961868) (lf 14430134419) (lf 14430134419)) (lf 3293455)) (node (node (lf 48930482233365) (lf 9150422813661565763608) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911211163) (lf 9150485880549023481910) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 114359544709146) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375425)) (node (node (lf 53330676293663) (lf 1116992771199516700) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 981896881838440512) (lf 14161633475) (lf 14161633475)) (node (lf 1900740) (lf 114362363281476) (lf 1900740) (lf 1900740)) (lf 3473785)))) (node (node (node (node (lf 1204363) (lf 1116976278524854283) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 1008916274136809500) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289221) (lf 1035933475868033088) (lf 117111747289221) (lf 117111747289221)) (lf 8121032777)) (node (node (lf 918828891447050372) (lf 112162668757003) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 10994520702000933650442) (lf 963880282963492936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6376005711) (lf 1035947769519194202) (lf 6376005711) (lf 6376005711)) (lf 206716307046488)) (node (node (lf 83417800140907063963435012) (lf 112160386809880) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 1008918478797406260) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856315822162) (lf 747678907909849108) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3375389)) (node (node (lf 50031738740763) (lf 112160387612696) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956079) (lf 1035927978309894198) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451407) (lf 114359947362336) (lf 69825364451407) (lf 69825364451407)) (lf 3244369))) (node (node (node (lf 4630814725) (lf 9329164316) (lf 4630814725) (lf 4630814725)) (node (lf 12013838499) (lf 981902372551442460) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 9150548940839411433544) (lf 48933703852101) (lf 48933703852101)) (lf 1957999)) (node (node (lf 1695919) (lf 981890281211904064) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 1117009267364134996) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 96766150443016) (lf 6510223439) (lf 6510223439)) (lf 17249018081)) (node (node (lf 47830836387863) (lf 1008900884732313624) (lf 47830836387863) (lf 47830836387863)) (node (lf 103366241173668) (lf 8486511179185817124916) (lf 103366241173668) (lf 103366241173668)) (node (lf 48934106505241) (lf 999880487445659668) (lf 48934106505241) (lf 48934106505241)) (lf 3309863)) (node (node (lf 10477894764999764770828) (lf 98967589650460) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864796144030826654) (lf 981896881435787322) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 107763280150566) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359067))) (node (node (node (lf 9739988966106397196292) (lf 136350985707640) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 864790096044884020) (lf 12148056197) (lf 12148056197)) (node (lf 15638012041) (lf 117661435412566) (lf 15638012041) (lf 15638012041)) (lf 7047094321)) (node (node (lf 14026940557) (lf 119860458373131) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 7379517383576880857140) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 6125012663782550487052) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 963857191877664914) (lf 7379517368183718068248) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1107986125593821334) (lf 918839889314185270) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909905947) (lf 936831191771381782) (lf 52232909905947) (lf 52232909905947)) (lf 3359031)) (node (node (lf 10805829787) (lf 981883680853491740) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 9150620990736868098106) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345490593) (lf 114361021104176) (lf 141302345490593) (lf 141302345490593)) (lf 3539297))) (node (node (node (lf 352267) (lf 1116991671687872519) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 100067101884470) (lf 11879637157) (lf 11879637157)) (node (lf 8043708269824413548682) (lf 9150566961834990714964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523800679)) (node (node (lf 10403111059) (lf 1035947767908483083) (lf 10403111059) (lf 10403111059)) (node (lf 4362477585) (lf 7379562419573154644020) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 909804096448970764) (lf 1744981) (lf 1744981)) (lf 3277077)) (node (node (lf 10330573015638421454856) (lf 7896071238244798824472) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 855787295844155546) (lf 1008918478931623990) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305051) (lf 7231979445490303877146) (lf 15101305051) (lf 15101305051)) (lf 3522881)) (node (node (lf 35736342732817) (lf 112162668757020) (lf 35736342732817) (lf 35736342732817)) (node (lf 1459205866317692932) (lf 112163071967296) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15570862244) (lf 13959364688) (lf 15570862244) (lf 15570862244)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 53330676293649) (lf 102263037575196) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853827) (lf 9150539929242110165056) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777063) (lf 15972810840) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 837769590141796359) (lf 1663115) (lf 1663115)) (node (lf 15637733513) (lf 1008908582655885370) (lf 15637733513) (lf 15637733513)) (node (lf 121509793849485) (lf 1117009264277127252) (lf 121509793849485) (lf 121509793849485)) (lf 7986667575)) (node (node (lf 7748434236364146507923) (lf 1117015860944044043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 8486367063997741006900) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 5682272796012252938260) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277079)) (node (node (lf 88520954912905) (lf 918844285347495960) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685107373) (lf 8265096208204882935862) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 999883785980543002) (lf 14832804045) (lf 14832804045)) (lf 3260741))) (node (node (node (lf 873787397950750852) (lf 100059182235655) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8265006124671624741008) (lf 117661435084828) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503794371) (lf 1035940077903855688) (lf 15503794371) (lf 15503794371)) (lf 16712016103)) (node (node (lf 647199) (lf 1116994970222804999) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 116561924161620) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 5682263782215928414216) (lf 14027448523) (lf 14027448523)) (lf 17181909224)) (node (node (lf 117108257235077) (lf 1035911484024258584) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388627) (lf 8043735278220454035508) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 104463537258516) (lf 14967038103) (lf 14967038103)) (lf 3178785)) (node (node (lf 120409073901723) (lf 9150539907251877609496) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251522628260181950494) (lf 8043645209526441345082) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424395685918) (lf 909815091565248544) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 109962706092039) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 1035947767908483100) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 9150593976835685220424) (lf 57730333810761) (lf 57730333810761)) (lf 16040911023)) (node (node (lf 3288473613) (lf 1116998268757737479) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580123812) (lf 117659287928918) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085573321) (lf 9127526408) (lf 123709085573321) (lf 123709085573321)) (lf 3227907)) (node (node (lf 84023517546408279848181766) (lf 7379508360984463310872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 1116991672091082804) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 87970996813846) (lf 66526426865737) (lf 66526426865737)) (lf 3309867)) (node (node (lf 1302559) (lf 116559775957020) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 8043735281518988918842) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018337) (lf 127554489745446) (lf 53332690018337) (lf 53332690018337)) (lf 3162463))) (node (node (node (lf 10268778629) (lf 864790088797028363) (lf 10268778629) (lf 10268778629)) (node (lf 1368103) (lf 981883686356729908) (lf 1368103) (lf 1368103)) (node (lf 50033081278531) (lf 1117015866581385312) (lf 50033081278531) (lf 50033081278531)) (lf 679987)) (node (node (lf 14027071633) (lf 136353133191288) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 9150404814656219037748) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 87970325725196) (lf 6107586579) (lf 6107586579)) (lf 3260685)) (node (node (lf 18143619768341) (lf 7084387477402337886232) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629418) (lf 9150449851752004452406) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 91269800181786) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391803)) (node (node (lf 12819095707) (lf 837769590141796380) (lf 12819095707) (lf 12819095707)) (node (lf 6644342851) (lf 7896107289032050409536) (lf 6644342851) (lf 6644342851)) (node (lf 1153045214564941984) (lf 909823887658270768) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 94568200732683) (lf 548883) (lf 548883)) (node (lf 87046201075363972919787536) (lf 963875879145439260) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14295802051) (lf 8265123235300205346880) (lf 14295802051) (lf 14295802051)) (node (lf 16040911015) (lf 999903577189843006) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206973497100812292) (lf 112162400288779) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15637815433) (lf 112163072344128) (lf 15637815433) (lf 15637815433)) (node (lf 121509793800333) (lf 1008923972731666518) (lf 121509793800333) (lf 121509793800333)) (lf 16577781975)) (node (node (lf 29139004497941) (lf 126452293746699) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 7822320306140008218676) (lf 1466419) (lf 1466419)) (node (lf 120960574963908) (lf 84672327663636) (lf 120960574963908) (lf 120960574963908)) (lf 3424537)) (node (node (lf 84122707067016) (lf 8265042148516679974936) (lf 84122707067016) (lf 84122707067016)) (node (lf 864795044787683500) (lf 963870384271835190) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 69825498701915) (lf 91270202834976) (lf 69825498701915) (lf 69825498701915)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 109960491499548) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 13691240476) (lf 2885984291) (lf 2885984291)) (node (lf 15503909071) (lf 8043735289215570313288) (lf 15503909071) (lf 15503909071)) (lf 1908937)) (node (node (lf 1302673) (lf 102263037575179) (lf 1302673) (lf 1302673)) (node (lf 11745452195) (lf 126457528811622) (lf 11745452195) (lf 11745452195)) (node (lf 1695947) (lf 6493929528659879837704) (lf 1695947) (lf 1695947)) (lf 17181671612)) (node (node (lf 954846693886673028) (lf 819749700382408728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1482805) (lf 954862085505450036) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 9932832788) (lf 48934106603593) (lf 48934106603593)) (lf 3326241)) (node (node (lf 981886983952621706) (lf 963853891597418520) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691372719) (lf 7822320309438543102010) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162959) (lf 114360215797796) (lf 123710025162959) (lf 123710025162959)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 116559775957003) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 1117015860944044060) (lf 11611185315) (lf 11611185315)) (node (lf 12101532535098593321028) (lf 981901280690258004) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 909361)) (node (node (lf 5435957257) (lf 954873077803057159) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580074636) (lf 119858311184474) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085524113) (lf 936823495189987336) (lf 123709085524113) (lf 123709085524113)) (lf 3449251)) (node (node (lf 100615985504407) (lf 8043591147639215128600) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 7822257256844736544822) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287234073) (lf 765694405930991638) (lf 53332287234073) (lf 53332287234073)) (lf 3260721)) (node (node (lf 6375612447) (lf 136350985551900) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 954865384040333370) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457315872) (lf 127554758180906) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 954862082686615563) (lf 110511187435657) (lf 110511187435657)) (node (lf 10847144907794593103878) (lf 98967590256692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 136353133084792) (lf 120410416455883) (lf 120410416455883)) (lf 1728691)) (node (node (lf 1543675923) (lf 116556688949259) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 918836590645035060) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 765688908372852748) (lf 14295916691) (lf 14295916691)) (lf 3211535)) (node (node (lf 48930482233367) (lf 7896044216647034552344) (lf 48930482233367) (lf 48930482233367)) (node (lf 11584834533905444192282) (lf 8043681236124437119030) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245001371) (lf 792718202718519322) (lf 122610245001371) (lf 122610245001371)) (lf 3277119)) (node (node (lf 14966841503) (lf 954863182198259740) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 9150485886046581620800) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 12751405118) (lf 6913024067) (lf 6913024067)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 900803497686532120) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 105561572507676) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111478853765) (lf 9150593972437638709312) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032807) (lf 1071967769371279434) (lf 8121032807) (lf 8121032807))) (node (node (lf 918813498284261508) (lf 100064014286859) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 127555161342088) (lf 1116998272247857216) (lf 127555161342088) (lf 127555161342088)) (node (lf 990906280989720716) (lf 8486511200076538052698) (lf 990906280989720716) (lf 990906280989720716)) (lf 1693419988264484952)) (node (node (lf 46731190509573) (lf 837753097467166744) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187603) (lf 9150485879449511854132) (lf 3557187603) (lf 3557187603)) (node (lf 120960574849172) (lf 90169885884436) (lf 120960574849172) (lf 120960574849172)) (lf 3195163)) (node (node (lf 50029859676187) (lf 1008918476918358040) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823350956091) (lf 9150593966940080570422) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 765699903489130528) (lf 69825498701855) (lf 69825498701855)) (lf 3342667))) (node (node (node (lf 4630618117) (lf 126450682527755) (lf 4630618117) (lf 4630618117)) (node (lf 6644129827) (lf 1035944469373550620) (lf 6644129827) (lf 6644129827)) (node (lf 126458200178888) (lf 954873080621727816) (lf 126458200178888) (lf 126458200178888)) (lf 1949866)) (node (node (lf 1433739) (lf 112163071459339) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 981901278542774356) (lf 97318390292645) (lf 97318390292645)) (node (lf 1958095) (lf 87970057289736) (lf 1958095) (lf 1958095)) (lf 1720444884563640382)) (node (node (lf 954862087250813060) (lf 954857689203769368) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1387137825643986964) (lf 8486484157588052852788) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 855765298966937620) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 18143888236557) (lf 9150593950447406153752) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299327662) (lf 900822188511789114) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1008928926708973774) (lf 93469628776486) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3227993))) (node (node (node (lf 319495) (lf 123156845821963) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 136347898544156) (lf 12148121765) (lf 12148121765)) (node (lf 13490495625) (lf 116561923784788) (lf 13490495625) (lf 13490495625)) (lf 860241)) (node (node (lf 9731940489) (lf 109960491941960) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 136350985601144) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 666609716570521612) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178761)) (node (node (lf 118209782145171) (lf 810731504266543128) (lf 118209782145171) (lf 118209782145171)) (node (lf 855784546461073558) (lf 9150422830154240180278) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103972048137830297584074776) (lf 127553416003606) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3424565)) (node (node (lf 4228112407) (lf 900818886352863260) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305052832) (lf 9150566947541339553850) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025212065) (lf 936842186887659562) (lf 123710025212065) (lf 123710025212065)) (lf 3440993))) (node (node (node (lf 1138699) (lf 1008905279020367879) (lf 1138699) (lf 1138699)) (node (lf 15503646887) (lf 981884785868357686) (lf 15503646887) (lf 15503646887)) (node (lf 14698520779) (lf 963886876946251860) (lf 14698520779) (lf 14698520779)) (lf 8121147495)) (node (node (lf 10403094675) (lf 117656200593419) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 8486340042399976734772) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 127552744914956) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 48929945329673) (lf 837753102030815256) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 900819989488533558) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 10335485978) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408193)) (node (node (lf 18143888220177) (lf 100064014286876) (lf 18143888220177) (lf 18143888220177)) (node (lf 1613893) (lf 1008918479602712640) (lf 1613893) (lf 1613893)) (node (lf 1900708) (lf 13154058308) (lf 1900708) (lf 1900708)) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 1116976279800709144) (lf 1597579) (lf 1597579)) (node (lf 864779649745617040) (lf 1035937872303685660) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13758931077) (lf 1116998269160849472) (lf 13758931077) (lf 13758931077)) (lf 16712016103)) (node (node (lf 139275) (lf 112162669420602) (lf 139275) (lf 139275)) (node (lf 1342097980609806346) (lf 1008916279237279816) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449747535) (lf 1117012562812010586) (lf 7449747535) (lf 7449747535)) (lf 140754200477928)) (node (node (lf 83418980732527781374738436) (lf 954846689523630104) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 1035940076561678388) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 93468420816916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391773)) (node (node (lf 85231410240267290920763402) (lf 7896161310237346398232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 1116992771602710582) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451359) (lf 10738139168) (lf 69825364451359) (lf 69825364451359)) (lf 3260753))) (node (node (node (lf 9463472261) (lf 98967589650443) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 1008923970718318620) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 963880279876485192) (lf 57729796874309) (lf 57729796874309)) (lf 8523735143)) (node (node (lf 927837191354318986) (lf 1008911876090232839) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 103915460059277) (lf 116559776301140) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223433) (lf 7010555456314998652936) (lf 6510223433) (lf 6510223433)) (lf 17249018049)) (node (node (lf 47832447000599) (lf 1116987275789402136) (lf 47832447000599) (lf 47832447000599)) (node (lf 103366241173652) (lf 9150593965840568942644) (lf 103366241173652) (lf 103366241173652)) (node (lf 66526426882073) (lf 1071938082557329428) (lf 66526426882073) (lf 66526426882073)) (lf 3162411)) (node (node (lf 1279039888305635348) (lf 100067101294620) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 860289795624386718) (lf 1008918479200059450) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926440472734) (lf 111061815083046) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391835))) (node (node (node (lf 79791760533807327459983364) (lf 11543756811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1482917) (lf 900818893063913524) (lf 1482917) (lf 1482917)) (node (lf 114912455598217) (lf 1008926176989413466) (lf 114912455598217) (lf 114912455598217)) (lf 974947)) (node (node (lf 10805715081) (lf 119860458774618) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 918834391621746740) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 6272586616372495335436) (lf 5839167571) (lf 5839167571)) (lf 3326217)) (node (node (lf 963870386017198226) (lf 918834389742698520) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1107989974220062870) (lf 7822284278442500816950) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232909840411) (lf 1071939182068957206) (lf 52232909840411) (lf 52232909840411)) (lf 3408183)) (node (node (lf 10805829783) (lf 1008905279020367900) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231053472) (lf 1035930177333149754) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123709890896033) (lf 11811881008) (lf 123709890896033) (lf 123709890896033)) (lf 3457383))) (node (node (node (lf 614411) (lf 1116991671687872523) (lf 614411) (lf 614411)) (node (lf 11208532105) (lf 900822191598796858) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 981901275455766612) (lf 114912724082885) (lf 114912724082885)) (lf 8523800663)) (node (node (lf 12013723795) (lf 1117012562409111563) (lf 12013723795) (lf 12013723795)) (node (lf 1369129474381430800) (lf 918839889179967540) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 46734814781461) (lf 936825694213242892) (lf 46734814781461) (lf 46734814781461)) (lf 3326229)) (node (node (lf 10330573015638421438472) (lf 8043645190834743672856) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 846779546229620890) (lf 1035940076695896118) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853205) (lf 855768597501820954) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 53328528777233) (lf 954865381221548060) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953868501719538221060) (lf 7896161332227578953792) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 122059750096976) (lf 1892455) (lf 1892455)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 87045020344130017658339344) (lf 900825483422728220) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13490495683) (lf 954868682575216704) (lf 13490495683) (lf 13490495683)) (node (lf 16577798375) (lf 882809986475393086) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 837769590141796363) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 1116994973712973882) (lf 11879620745) (lf 11879620745)) (node (lf 121510062301381) (lf 9150566962934502342742) (lf 121510062301381) (lf 121510062301381)) (lf 16712130791)) (node (node (lf 1220629) (lf 1117015862219309152) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 9150449850652492824628) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522401300) (lf 5903633724897170210836) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293463)) (node (node (lf 720660063086346376) (lf 7822320290746845429784) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559221) (lf 9150539923744552026166) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 1071941381092212762) (lf 1826911) (lf 1826911)) (lf 3342661))) (node (node (node (lf 1089541) (lf 100059182235659) (lf 1089541) (lf 1089541)) (node (lf 1008911880453030032) (lf 123158993305628) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503909065) (lf 1117004871196672072) (lf 15503909065) (lf 15503909065)) (lf 15638257865)) (node (node (lf 647215) (lf 1116994970222805003) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 117661435789398) (lf 11611234467) (lf 11611234467)) (node (lf 1712335) (lf 81372987424776) (lf 1712335) (lf 1712335)) (lf 2105565)) (node (node (lf 117110136316053) (lf 1116976278524887064) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824099) (lf 8265096207105371308084) (lf 12550824099) (lf 12550824099)) (node (lf 16577650839) (lf 107762072190996) (lf 16577650839) (lf 16577650839)) (lf 3211553)) (node (node (lf 120409073868947) (lf 954846692342661144) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 8486367067296275890234) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195735) (lf 1071944679627096096) (lf 123710025195735) (lf 123710025195735)) (lf 3490133))) (node (node (node (lf 11074117765) (lf 109962706092043) (lf 11074117765) (lf 11074117765)) (node (lf 1315079680977813508) (lf 1117012562409111580) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 48933703852041) (lf 1008916276150272072) (lf 48933703852041) (lf 48933703852041)) (lf 131407076245678)) (node (node (lf 5435957261) (lf 1116998268757737483) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 1008926174841929818) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556937) (lf 127552476479496) (lf 123709085556937) (lf 123709085556937)) (lf 3260675)) (node (node (lf 84023517546408279781031942) (lf 918833290231054360) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 7084387493895012302902) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972287513) (lf 720658409657204758) (lf 48933972287513) (lf 48933972287513)) (lf 3326251)) (node (node (lf 2214846491) (lf 119858310889500) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 8265096210403906191418) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 130853024677926) (lf 53332689952801) (lf 53332689952801)) (lf 3211615))) (node (node (node (lf 110511187370117) (lf 864790093830291508) (lf 110511187370117) (lf 110511187370117)) (node (lf 56628540137507) (lf 1008905284121002036) (lf 56628540137507) (lf 56628540137507)) (node (lf 1486230763019452426) (lf 123158993551456) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1666396739890462770)) (node (node (lf 14027202705) (lf 981901276328181844) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 819754096684089396) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 720652912099065868) (lf 14430150867) (lf 14430150867)) (lf 3293453)) (node (node (lf 13745439023113) (lf 7379535382582227583000) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 864791192469504054) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12765570287405265141786) (lf 747682206444732442) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440955)) (node (node (lf 14966579355) (lf 864791188308672540) (lf 14966579355) (lf 14966579355)) (node (lf 6644392003) (lf 8043681241621995257920) (lf 6644392003) (lf 6644392003)) (node (lf 9445746397716005126304) (lf 936845485422542896) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 810731505138958360) (lf 548899) (lf 548899)) (node (lf 87046201075363972785569808) (lf 981890277923356700) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111747322053) (lf 9150566950839874437184) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 909834882774548548) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206980094371930122) (lf 954863182198259723) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 96768164659336) (lf 954868685662224448) (lf 96768164659336) (lf 96768164659336)) (node (lf 990906280989769924) (lf 9150621006130030886998) (lf 990906280989769924) (lf 990906280989769924)) (lf 16577781943)) (node (node (lf 46731190542357) (lf 136347898544139) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 8043681235024925491252) (lf 3691421747) (lf 3691421747)) (node (lf 120960574963860) (lf 693635712381304852) (lf 120960574963860) (lf 120960574963860)) (lf 3490073)) (node (node (lf 87971199107208) (lf 9150485864056349065240) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564735) (lf 8265123229802647207990) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 7674593220167616217120) (lf 53332690034719) (lf 53332690034719)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 13690437643) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 963886874261880860) (lf 2886000675) (lf 2886000675)) (node (lf 117661570236610) (lf 8265096218100487585864) (lf 117661570236610) (lf 117661570236610)) (lf 16712016073)) (node (node (lf 1433745) (lf 102263910547514) (lf 1433745) (lf 1433745)) (node (lf 12550791339) (lf 136353133461624) (lf 12550791339) (lf 12550791339)) (node (lf 14966972619) (lf 82472499068936) (lf 14966972619) (lf 14966972619)) (lf 69826975096895)) (node (node (lf 954862087250813074) (lf 837764098891923480) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 29140480991253) (lf 8043744285419708792884) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 122055723565076) (lf 66526426882133) (lf 66526426882133)) (lf 3195173)) (node (node (lf 981886983751221386) (lf 8265123213309972791320) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691372703) (lf 7896107285733515526202) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025162911) (lf 855774095059959844) (lf 123710025162911) (lf 123710025162911)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 117659287601163) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 123153758814236) (lf 1351843) (lf 1351843)) (node (lf 12101532535098593320968) (lf 1008922878454530132) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 7449944145)) (node (node (lf 3288604689) (lf 1008916274136809479) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 1117015864433901664) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 1044909887320686600) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3514795)) (node (node (lf 118208171548823) (lf 8264952076524132401176) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 8043618185729653817398) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 792716003695263766) (lf 66526963769369) (lf 66526963769369)) (lf 3309873)) (node (node (lf 2080595991) (lf 819754091852234780) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 8043744288718243676218) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457250336) (lf 855777393594843178) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342687))) (node (node (node (lf 13490069641) (lf 963869282075574283) (lf 13490069641) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 900819992575541302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 8043744303011894837332) (lf 13893214411) (lf 13893214411)) (lf 16510501042)) (node (node (lf 1812111379) (lf 116557561708628) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 7822257255745224917044) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 792710506137124876) (lf 14698602707) (lf 14698602707)) (lf 3244303)) (node (node (lf 48929945346057) (lf 8043618169236979400728) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911276715) (lf 8265042165009354391606) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 104463939911706) (lf 120410684874907) (lf 120410684874907)) (lf 3309887)) (node (node (lf 1318945) (lf 981884780365135900) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 900825487046672448) (lf 1663171) (lf 1663171)) (node (lf 6913024035) (lf 122058542137406) (lf 6913024035) (lf 6913024035)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 954846689523597323) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 112163608395804) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490495621) (lf 1008911878103760960) (lf 13490495621) (lf 13490495621)) (node (lf 7047274569) (lf 1071971067906162768) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046280383705464964) (lf 864793387331960843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127555161325704) (lf 112163609215048) (lf 127555161325704) (lf 127555161325704)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (lf 206716307161192)) (node (node (lf 46732801187861) (lf 864774695634042904) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 900818889976905780) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 738671708655091732) (lf 1761367) (lf 1761367)) (lf 3244315)) (node (node (lf 50029725442067) (lf 1035940074682630168) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356211759) (lf 1008906380545622070) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909938767) (lf 96767761055776) (lf 52232909938767) (lf 52232909938767)) (lf 3178833))) (node (node (node (lf 2483200005) (lf 136347495137291) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 1117009263874179100) (lf 11208532131) (lf 11208532131)) (node (lf 126458200178882) (lf 8043744296414825070664) (lf 126458200178882) (lf 126458200178882)) (lf 15973564586)) (node (node (lf 1433759) (lf 112163072073792) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 1008922876307046484) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 720650713075810312) (lf 16040845519) (lf 16040845519)) (lf 1720444884563509310)) (node (node (lf 1237015) (lf 963864888458526744) (lf 1237015) (lf 1237015)) (node (lf 169328347742228) (lf 9150566944242804670516) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348761) (lf 909808494495481876) (lf 53332287348761) (lf 53332287348761)) (lf 3227943)) (node (node (lf 15944730714125) (lf 1008889887871205400) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327646) (lf 954875283671515194) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8265145767599913156766) (lf 96768163708966) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277145))) (node (node (node (lf 1122313) (lf 126455380754443) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 819754099771097140) (lf 11611185285) (lf 11611185285)) (node (lf 15638077641) (lf 1008923977966157910) (lf 15638077641) (lf 15638077641)) (lf 860209)) (node (node (lf 10805715085) (lf 116561923440651) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 6863008549512073887796) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322158224) (lf 82472767504396) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211529)) (node (node (lf 118209782210711) (lf 6863008534118911098904) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107989974220161190) (lf 837769594705231926) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103972048137830297449857048) (lf 855766398478565398) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3506485)) (node (node (lf 6375596055) (lf 112162266054684) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231151792) (lf 981886981804605498) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490641) (lf 999892582073565226) (lf 141302345490641) (lf 141302345490641)) (lf 3490145))) (node (node (node (lf 106507) (lf 1008905281906409524) (lf 106507) (lf 106507)) (node (lf 127005875364007) (lf 1008906383632629814) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 8265123246295321624660) (lf 14698537163) (lf 14698537163)) (lf 8121147479)) (node (node (lf 12013707411) (lf 117657073336406) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 9150422829054728552500) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 855760900920426508) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 48930482233353) (lf 918839887300919320) (lf 48930482233353) (lf 48930482233353)) (node (lf 855787295844221098) (lf 954875283403079734) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 990912328639266970) (lf 127553684439066) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440961)) (node (node (lf 35736342732825) (lf 864793387331960860) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734143692867) (lf 1035940077366984768) (lf 46734143692867) (lf 46734143692867)) (node (lf 15570862244) (lf 127556503011396) (lf 15570862244) (lf 15570862244)) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 11542953995) (lf 1335443) (lf 1335443)) (node (lf 1008894837821472912) (lf 1117002666804314140) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14295801989) (lf 954875284611039304) (lf 14295801989) (lf 14295801989)) (lf 15638257865)) (node (node (lf 139271) (lf 954865381221548043) (lf 139271) (lf 139271)) (node (lf 1342104577880973322) (lf 1035937877001551944) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 6375989323) (lf 9150621011627589025888) (lf 6375989323) (lf 6375989323)) (lf 140754200477928)) (node (node (lf 99516071190675) (lf 963853888912588824) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 1117004869854494772) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 765693306419363860) (lf 14967038163) (lf 14967038163)) (lf 3440925)) (node (node (lf 85232590831888008332066826) (lf 8043735262827291246616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 7379562422871689527354) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 127554087092256) (lf 69825364418639) (lf 69825364418639)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 100067101294603) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 1117010363385823260) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 8265123239698251857992) (lf 44535120437257) (lf 44535120437257)) (lf 8523735087)) (node (node (lf 1187857) (lf 1008911876090232843) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 981902378054402134) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 792708307113869320) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17248821441)) (node (node (lf 84022336846697872777953286) (lf 94568201568280) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366241058964) (lf 1008905281033994292) (lf 103366241058964) (lf 103366241058964)) (node (lf 53332287332425) (lf 84672461881366) (lf 53332287332425) (lf 53332287332425)) (lf 3195179)) (node (node (lf 1279039888305635340) (lf 105564659515420) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581121) (lf 1117004870257147962) (lf 1581121) (lf 1581121)) (node (lf 1004422578034032798) (lf 114360350015526) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440987))) (node (node (node (lf 9740205138888510980100) (lf 819754091852234763) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351813) (lf 112162267037748) (lf 1351813) (lf 1351813)) (node (lf 128106595131529) (lf 1035947774753685594) (lf 128106595131529) (lf 128106595131529)) (lf 974931)) (node (node (lf 11879456905) (lf 126457528238091) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 7822239241346715402292) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 84671790792716) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 963870386419859607) (lf 7822239225953552613400) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9076653868811560468630) (lf 8043645207327418089526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 87971265249306) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424567)) (node (node (lf 12819112095) (lf 1035926877187244060) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620096835744) (lf 1116994970625966138) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 141302345375905) (lf 127555160834096) (lf 141302345375905) (lf 141302345375905)) (lf 3285391))) (node (node (node (lf 1155211) (lf 1116991672963498036) (lf 1155211) (lf 1155211)) (node (lf 15637733541) (lf 112162669690938) (lf 15637733541) (lf 15637733541)) (node (lf 121510062301387) (lf 9150593983432754987092) (lf 121510062301387) (lf 121510062301387)) (lf 8523800631)) (node (node (lf 14161207443) (lf 1117012563684425818) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 7822284277342989189172) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 999876089399148556) (lf 48933972254741) (lf 48933972254741)) (lf 3162391)) (node (node (lf 88520954929301) (lf 8265006119719660945432) (lf 88520954929301) (lf 88520954929301)) (node (lf 855786745484361882) (lf 1117004869988712502) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853197) (lf 882790195266093082) (lf 14832853197) (lf 14832853197)) (lf 3178821)) (node (node (lf 53330676293661) (lf 981886979388424220) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459212463387459588) (lf 8043735284817523802176) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13208400242012188368994) (lf 127557308317776) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p30964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc0d9819c80c7172422380628edf1224269476d8d7e160c739474b8d7e38da34ec6890d391cfe16a80cf1f09165e3a5873e853f01ec14f43a58b2e3c9c0a3859b0e0e1dbc1d245978b32165c3b683a49f0b0f0417e4f838b7616f43a1c4ef0aed1c663a187189f030394269476f8f9a1dba1eec6a70d560f5a1eac3dd0d520f523cac7710f291c4e3fc87128e771fa439882488d930044364873a9eff03b40b2813e9efb077405e4e4180863902378c0c50e9102a637880a89ebf039c7af4f7b81ce3daa78ccf1901193de618080bc8df71f7c37d4f778782081a7bac2f51e593dce25a80bc9ee308742f24eef85b23bba3c8c7fb0f213dbe04182e301793db6071821e9ed712a405e4f0f81523c3c0a04f698f2e12fa7b3c43f097d018e0318f659e5208327b1c3c1140d3d8625485be9ebf129c05e4f5d8052023214dc07905351bae05486eb0ff21b5402f4f5b80a205ac0a04f598db21e6a778c6eb015109b6778826c8edb1db405447e58ffa1f943334f5787d210ba7aac0c91ea701440314f5180a23c2a3b6c6f10fbe1db277ec0a91dfa08327a7c7030e2d3c0e00880a91e061b0a3a2c7cd0e891e0e3f487829e333c6405446ed8dda02a27a6cf3f0791022602880c1011201747a5c6d90dc50a6e1b1829a9e9313842c485609e8f01ec14d4f45872a0f0a7a1c8030ecb1ff43b247438fbe1d0a7a0c79f0ee21ba2373c7450f9a1b9a77dc07f01b20afc77d4f3f8fde1dda364c7cd0d913cf626f85491dbd1b3e36787a69e7719cc34b4f3990061ef63fe87bc8fdf1fc43f746f38de602a23d7c7af0fb2201a3d1c7fd0f453af618883328ec70f0c75e87629e6f3b241984f358cfa164435b4f3386220cc2798c317073e0d9a797c0d71e191ffe40087ff1d991bde37b87fb0dad3cb625580bc9e2f035478b4eeb815a02cc7754f2586223c92795c29d01523c0c39f473d8ff21cf239bc7e90e6d3ca639486d98fd21b62793c05301523c3c0a34f2586623aac1b34f2390021d8a790cec90d2d39b601f8e6c9d973b2c34b46e18ff61b8278fc7fb0e7d3c5602a8f149e3b01fc06d80929e37071c0da80a901163c6637587f90dbd3c5e03f803d01251bbe37780a89e2b08bc136474f81e21d3a3a5c7fb0e953c4e0428f11894a02f23a7c74f01511c0e3f487029e1f1c0c3f486ee8e9f1bc4735813e8d971b2c3a74f0d80fe3baa37fc7f90dfd3c2e02d8eed81523bb436a4f098fbe1c62783c1cf027d3c16178835a8e2b1fec38a4f038ff61bb2780c3cd07713bfe39282089dfb3bb43924efb808e024a39cc0f302b11c1638287df0e713be63938ef78ff61bda77ac45900e53bce365873a9de31cec05486cb0de506b604081ac9ddf08bc135474985fa02a43a48eed8ff21baa775c04501253ba605680af07793b9e33986b51dcb38bc34a41b1810206c2719c4b30b7d0ede3398e32876b0edc05b83b49d17152c25e861b1d153b8e20787618b0a1432368c6d10ec13aae7558762847f08fc3374ee18c461a7276fc5031dbb1e9c34c86cf8d9e1fd2369c6d30ffd3b6e035818e9db307e42e64ed786ce19942b04ed582a20d6a769c6750c321a52768c19903793b3e3d383110d9e1d5c1994ecd8ce61ada74bce970ec53b2e1998ec98fda1d4e3fe87528d9b1fbc366877707851b4e36987eb0d313b1e340851a9d8b0c6419e4ea38d163a8a761c66506653b0633986989d7f399c0124ebd8da61dca75dc7a50a053ae626f85609d6f19fc35b4eb584060f12759c3c5068e1dcc3adc8010eb53ac62e587a30ffa1f4a757c1ff07891d563aa83c50d9a1dda756c7ff1d5720043a84ea9861e0cca753c12706793a9609e83469d471af435047e78fce199a750c71f0f4b1fc43d247bb8f76200438d4e9f81ca0f7a387c6cf0e1d3a763e087d90ed13a6e3d08e9990021eea74bc8010fd53a56366875f068d3a4e28d87a10f5720043d54e918e3e3a3e3f8875485f70bb4159420185f608041e444e589be13941fc80110efe1fe43604e8d8afe11d42474e8b8d2a3a262e584d98fde1fc43ea44cf899e02c426c4e878cfe0e641a24e858a5a3a0e26e85009d03005401084209cff08e415c82b29c9b0fbc7264e7d870e0cea73dc17f01e604aa73cc6bb0d4939de1c2837c9ceb12cc0f585250b6d39ce1c486ac9ce302c405c821e9cdf10c4346842e9cdb03740c280729cd71f7c38246078862181c3374e6987060c6c19d4e67847619ba732c68d095a10c2731c4ad085d398606e81dd0306087272fc4b7017939762c184909cb707842db4e598d7a1a9272bc6870d45395606e81dd0306087a3e2c7f90f89394e0bf80f30259089e2c184948443089c05682209ca32a541c28ba884a3176425484d6823f047c12880249c9f0ba43234e4d810a12b423d4e4b8bbe177435645d78bae174c3564e498a521a347234e3f810a0fac71f4e47894e11442dcc3e9086116d62dc80b90b6938ee2538e3a9c8b07842ec84a90b75390e253845908613906070845d00e538fe23e84a508f538f62538459085d38ee22c84d69c7308f41594e378b061ab22b3c59b0ace12843594e35898a133405e4e338d2e38c635a8e2f8fd638b640087fe9c5719dc29e86989c53040c0d54e278cf21a62712c4eb09da0092711c6610661388618b839106c9387e2c48e1d89c2157a70dc4bd18c9) (ReplayFast.packedGroup 6 0x1f4c2e54cd9820e01e403b883503821c7c3f78cd9208533ae34881510a5133662a58cd911a108f682288e9047a14d42a588f111a2139c66ccee311bd224620985f2847b2434339823d0d2a1fb438e8e0f106908f682288e9121a01d403b807b20a635fc47d8eeb0b0e16442e388f119f215f427485730ae201341f580f5004a36546768ce7048208f47f7866f19d60dcc3488cf711223e1c1a18cd89b2b03d40268483012a02b406b81a90562365267cc07500f201f403b807b20aa33e2775c90d0ce6414434c4e0f820e01e403b81c09ba301e403b90469aff2434339807900fa1634805856299f337447078cf91afe143402280f50ade389471481af054a3baa82ac07900ee15f42c28cf91afe011404a80f5015a06aa829c613208a23a425c807d00ee0fd421e88d108c200fc829850d1dc615f47268cfb01aa0252829c5c1121a01f427483f109ce23ec2da84370b1a12b470950518fd638b4827c64f0d6541362c68562a05f01e403e84db09d240ba825c07108c1412603c807d200e137c75dcebb0f7d4116083807900ee41143f6871d208f070441a50458a82410e760890ca083104424a503f85da0ee281ec7d30faa1e8c3f785030cbe1a6281bd037066540ee1998878a07311cc01250378cc21a6281ac6550ba140ce2748570a02b01e403d838507164052818c1ef0bc940be2b288faa05b3cfc1e25025a04a1a5a815c76910f220d43909029822e0702813c47511bd409630d88d12047104c286502180f201f42bd858111f6401c474501f8b0a237a80ecf230e35406e1548634a0330c44791836aa02f0aa41bb5015914621e4809c31106d5404618183d6a01f01e403b900d83fe06fa805c7bf20131fbc34c436d862e0e7c1b6500789be1592802c07d09421e3a801c07f01ae02f2665c57f0aed33060248094997b332c65e82e11981400637f86de9fff06e40454ffd806a1f82665c2d705aa332a7fdc57b0b0606ac00a80949ff300f404a4ff78b6213bc2b845e983c603ec0d4456b8ad638a22f1c5e90d4e178a7fac101063606a27f9ce591cf2088a09fc1d5068604fa7f8c4ef0af6169c2b84fef81ea076c0d44faf87d214947d74fed818e00d40464feb835206b408185709f9f3f3c7304fe181e63f827f4c02101ee03e421b8fe78c1619ba7f2c3cd04393f8e05b821c9fc314940ad4fdf85ce0c2a399c3f10cdd1c1e2c1848e848f091c399870687a7399421043d187a60f443564fdd894e10c23eec3430fb93f6e273850c9fb3137c2af4fd7896610da7eac45308613f4e0f480bc8fe31fc402e4eff83d60562779c2e906153bbe37f8efe8fbb01543ee87071de63bba7e8c17f04393f3e1818f169f5b03040148fac9f9b0304014805a9f9712743c74fc98b0a1ab21d5c3ab01793f1e17381ed1ef53f160f68e5e9f87082439580109f83139c7714fbf81e605827bac1e91ee93ef60ad8021085d3eee104808b0dc21c9a7dcc353069a19ba72fc2f51cbd3ede259852508693ed637c86e29f673d4c7d8cf59097d3ebe259842e9e0f1b6437c87031e0e0172373c0cf037200c43734fad8fe2016a7d5c31106c93ea6045873b8e761b8a7d3c5850a1d3e96253842e9f470cc43a9877507853e862e482089f3f129c2684f9d8ed21f042af4f9b815e02b41dc4f9985861ab27cbc3e908413e5637f86f49f271e3c77f4f9189fe04727c7c31b065204aa7c6c1411e9e067a7bfc3e9086d3d9e36c805e8b7312d42dc4f5d85ea191a7adce4b04453c6e36c805a9e33036c24480968dcf022c373829c9e0f047429681409de31dec1e24e6587da19ba400c1d30f1d1ff617a83ba8ff71d6c3a847f98f9a172a1aec35d02b51fc636b87e98dc2022a3f3c16b1e0d0d76348835686ab0d54335835c8fc73c7c14e43a583b20e92031c05100c51f8603b8f1884db015413644e581863c6a271c4e309c9048e7328528823f048c08f47df819a3d9a044c07701111f760e48f7e8fb307247ad47d780ee3d7202fc05100bd016e028805a80c30144030405d80a201720cec079033909ae02a826a811b01dc046429d80f60a720cfc079033d068603c81a088cf01f4233426f80aa09ba0a3c053028d050602981408287014c0a1414580a6051209fc053027d11a603e8468811701dc045408f80ee023a235c07d08d51f3e3f887e68f5b1fc43d6478b8fe21e2a3afc7f10ebd1c363f8870c8e3b1ff438e46c58fd21b123dac7e90f691cc63f487308df31fa437c478f8ff23bc2360c7f90d811df63fc878e8ef71df43bd476b8efa1daa3acc77d0eb11c8e3be87228e231df438847cd8fb21f5a3e0c7d90f811e9e3ec87a68e431f6439047cb8fc21f723c6c7e10f19199e40086668ee31dc43e747b98ee21ee23cfc7710f3d1e1e3b887868e671f3439947b78fbe1f2a3c0c7df0f6d1cae3ef872a8d871fec361472f8ff61e02363c7fb0e5d199e3f1866680231b1c00846c58d8a0042361c6c300211b0636080109ddf01547774f0781e2014c7834f85838e3e127c5c6890d410bee04182fa9cff020c73f4e3b81c238ea128c0e504a111ee042847a813701fc04d409780fe025a159c083056538e60418e38812b01fc04a409380fe024a04cc07f013138a60408e28835702040d541a9810206a20d7c081035d398e1f78e629f1305dc1044f8783ba05fc39c4f8580f2)) (q (ReplayFast.packedGroup 6 0x6820a3c1cf01e2051a87ec4f10cdd43ee05583eb009a009287cc17f02b543de2b68e4c9fef15fc2368ff69f1b073c07881b302ca3e3287ac41f009617e2879d02d0d3543c63d28776a1df03942f24f9d8cc2197c319863508c60a647ce8364a1db43b43b4504987024122876c7c10ac143ae2b087bb8f7606fa874c3810d59439e33a8694a1cb139c871c6910cdd438635f8e72a1bf1a4429450af8cbe198485750dd83be41ca86dc6730d29230e31c88c30c65436623a8492a03f17d42f9804f203d435e1518634a1ab0094712850f02420872869c58d0abd434620384170049433e1cc83c4a19b1a1c865c6bd0d3d432608790b0a18f187c2f950c58432062a861c21907bd430626385eaa17f01c40c750bd8c761ad285dcd111a1a06d466950b9881e135a85bc333216b1d643fb8698a167160477550a9873e0eda752c7ed0ea63cca683c4df0a05341604280810afa42a2668cd0519a206d468346858d0a3a92858c4dd0a62140a857c503215b0ccc855c7590f5142a62748576a14f161c2b050a58cf2429267bcd35036e33da74ace95100942961a386990da21fda851c58d0ac14286014805d1e961f5a3fdc679062e0ccc3fd8346a13f19e418b83911d65427604280830c71240e1c48902a1371aac1ef5099836e339a84bcd2d1aea06dc6794241848219ba84ac7bd0fa61732849c07b05a21bca848c0e709a93f561f48fd4a11f03c4787508d8afe237a845c16f0289025e06c82b7012d422633d86b4a10f038c0ef80bca10b038c841c1e1017937d66fa843f1bf5420625a843485c7129c26942b585c60ad483fc239056541f602080728fff1ffc3f5507ba05a389a79ccf390ac141e62aa87b90db941de2ae846aa0eb1aec356419d839e03c40ce4f9180723e42839c08305da02f2838c4ff0aa51bde22184ff0dee0172837c37107691bde37b811ca0db04040d8506b8d861b5a787c0531e1d41a60e7819d1e9e0502833c04f004941961168f46860f1a3c33742c9860e0e2404882c88b2f0b4417e85971e8d418e168822d053941860f180fb02c1417e259843490f312b443c46a18d161a8282ec0d9012d416e7478776a0930e9c1908376a02b12dc72748578432160442b4e7f89ba14ac281490989ba2422709c5911bab3cd467dc5cd121b1f3440349098a563cd428187a51009240e18183de84ab095419d48fb8d7a1ab2478c5810a19237e2778572826b03d40d4412f826a00540974835882217ca11ec835047a242431485f30822237a474c2ed07752346274850c91870bbc73f4835847a242441a862b0be521e61f7843090af17ac2f283df1f8e0f6241ac8df106a1064474483591be215c41a810711a221e4481853f209233ec23a88fa90f3243411e89090d76384c3564835906a234447888e9202a240c29f807710f240ac25e8cfd08fa133a43cc83511a223c44749015120614fc67d88de906b234447888e9202a240c42b853f121a08f4484807d00f6237c41a8dd309260aec31585fa906b234447888e9121a4054481853f10ae384c25e88df047a242403b8879092a1ab425286bd1186135c0728ce703fe20d243cc481106a01ec6ea8d390576045c19f887899f701f403b8cfb091212f4708502b8092120c80fc3eb0841405646888f111d2243411e89090d761ab442b8e1380f201dc80a838b2055243648689030b06237a486c07900fa24348038e12921b2434709c8fb0afe237a486c7bd0fa614fc486858d097a172a478d01f208a23ec486807d00ee145428784e711e2166482d905d0b6a384c67f848311bd4176334823d20b2242282dc669047a2424299890320b31aec35050518b1a1732822c57d09d2143a817c4751fe1408618d837c9dbf13743d18500847b08f44868edf0fda1fac3d187bd1c5a4144481902111be416447d902f11d2409423a84db09de18e431988f105de191c29784ab0a020fd4746502fa05e411282cc07900fa401c2b288e909b6411282bc4e90a2541561ca8368a0a3215c76f87ed0f7a08f482888e90eca1c7480a883500f201dc0e0811710f2414e130833ea04b15fc33984750ae240943195051921a01e403e902f209a23ec2be85130832237a822c4190a253b7e82288d1121a19cc76f89030a961a62823c69106b1411676f8903047a243433986990a8214d447488f10826410e2738510a077104c28a50278d7e178276fcedf11bd409631d85870d6540661878399068d402e2fa85f3009e0fb42104eeb89ce143a76fc23d0b06410c76f88d10a8a23a420c85149dbf243420885f30c263cea707c3870d59374620c85f8847b041c03c8077047a411a451c69102a20d6211ec71b00f2228c47d807d1d32159480388e909b608f448190210e3e1fbc4868673204936561548e769aff14bc76f48a3820e01e403b88a309b613a427788e911e214bc28187a90e46411a451c23d120615ec08388a3204e15c2451c57b121a19cc03c807b0b0e35fc40186b71b2a228c1ca88c30d7e1ab41c38dd110f2406438d4d95921a161c3398d7f10061adc1c7807900ee20d40e0871f0e363a3c7918d951c1e0ddc15488569c1f405442b4d95861a0c6c81d423d820e08f43f68d7f8e3a374267cc57f08ea15c211ec90d047a23a42a08ec099b31e8c2c88cec847b08f44868cd909d2139c81788fb11e21ef42c6853519db) (ReplayFast.packedGroup 6 0x1aca921c4e124854a8e0f783c6a19b189486652a18c4a395a94fc025253b0c9c33748d18afa234276cc5911db14a6e7648336a53307fc2e6529783f206f294ac10d03ee480a949c5990b1a322a948c32121c94a3e12785f498d719cc33a8c6aa51b1a34337528b86420ec41bb528983fe433a943ce8921b54a161cc8fa2a507044c2815281822644da92fc27524bd49fe089920ea4fb0a64165527b83fe480a93cc10f12a949de8568506a4eb164435952738d160d5a938c6190a721a643f987cb0bfd49be347835aa4db15bc337526b8226246279bcf371c4d49a685690b08e231ea43888178a4cf07fc0fb894e8137011c04d526584321792931c30f06610fce1f9866ea4c30e0419083a706f1497e3479198a4bb150492dc117241d496617b82c4a4af15049075255894a1782907d0af241d480e1cc9202a4a713dc0d38572a4a30c841834ef19de22022927c52f1479493673b837703ca06aa79bc30f1e6d492e25284d6a3cf0e248f35137a26e1a62924c64d0785491e38e81c29d933b2434d52458d66192c2e552438b32157a920c0b9077548fe32f86b6a47b1d9c804c673201123ee1c488faa47703d40955239897a174291bc39920f548d63de8ceca467044c18783348993132405e522d8ce648b2918c1ef078948be27880249e9b3d3434c522d82263cf2915c67f07321ad2914c7c1100e1aca913ceab1f5548961ca8f3b1d2e3eaa911cebd24433b2479d521f87d617ca90ec615227247668ec8804a1cf1854873521b9d5a1ad290cc61b0d29485e20890c6a42b0fd42f94ee78c7a1854773521386b248460f180fb0355483e34c91b58fda1d4c3d191b4a41b0914905c3f50bf1482607284d6a40f3cdc34d52058cae0f0a901c7551d51480631085f2a3ff18742f951cb8606472a89cc67b227147f608b8113125146fe2a191bea3f714d42a58c2aa26f44dc3f651f9804a0ca48fbc4f30cdd47d62c6913ca3e7416c1e44d7f89ba35fa8f8cdf5198947be74c87d0a3db3a3c3df518fa31e063a26cc5d109b21a6a8f5d0131d563cca8f4c7ff0d3137562c8852b072a07fc6ea51e786060b328b0c52b022e07fc8b08e7ea3cb131c2f04d7f822e35fa8f1c4110bf1478631085f49aff19dc6bf50f1a1e239fa8efc41d23bb098c2fc51db8c921ad2697cd251a661ac469751d98fde3cea844c63d2111475e0ed80bca3ab044c08b8922a3a709642fc51d184b217ea8e7c53f0a82287a8e6c2590be9472e12c82cca3933a4419b51c783fe06f28e2c2031225470e07a8132a38314fc2a0852b187546fe29f852b131146f629a899ca377076c11151b9873e3cc48dbcf430d690f6e0f7838f07b546d67618502a36714fc2a08b14a36315042a18952a35f14ac7064f67819a3d9a8d6c0c31f75018e06680628fcf03243f3514b8186452a884c3e322113e260648f889fd312d47f446e785a21b9a72fc07f1cbd453e077914ea35700cc04650ff83a643fa86cc57f21b146a6063808aa10f0b9c843506981e241a214dc2db053545ee24c917aa2eb079c8ba51a783ce45728b5c0d922d545460189150a1f3077487c4ea7870e3a9a8cac3991d6d1f5e06087d686370c6c8ca51a58d763e2a2b5c1e70ad538e61758e38a34701e403d9012a34312dc8cfc2ef017946763678e2aa337187434f519986420d5a858c1132161465e3178e58a32b0e0c1bb519386621994280519186360e0c1bc518f82be3efc0c8518d81b602628adc04b026533de67b8d7ca133456c84c8d60a317160428751898d0219dc33e8ca29c67147c7194e5f81aa397a8c3c22b05be09aa7fcc0d51ff1461601f80f3030204b28c1c4e90ae546060f38134a2ff031c24e87e09dcb19cc77286b2a2fb0fa47d2517b87c611aa8bcc603220d1f9e0e7816b1dde1f9a7e8c1dd01ae3f428bbc03b087a0fea8bac4af0ada16ea8b9c4730c6545c600c90fd063204aa8b7c23704f145b615482c4a2d70adc8b4c0490125459e29885370a7a31fa22fc04308be01ca8b2c21f21c208728b1c4df0a0145863d187d30ba145668ac87f48da71b4c359514b8062452a8afc73504d51b36366869aa2bb15b40d550938392033c78747459e8e1d14849515b837206cc67151598f9a17428abc47d1c7e45568228420a2a715fc2484f1b9e361ca28a8c1b90186022a8a7c031036e04728a6c6f90e2d452e0dc8fba9f6b00c40618fb4a29316848a3c7710e114516115826aa28718f41cc9088a28319dc34c513f9e96023278ac2d91e2944f63ff8f3aa27700cc3f050b582da072410646678cf23c847544233a16a3af2118c2330462199a272c07909c944e631e86b2a26f1d4c19b4f0b80523c2a7dac1b91f6944d62738fa6a26719cc359513188ea18ca136c22b04d944be1ca8ecca11f073c8474fb581163ed408e512d8eaa3af2895c3fb22531cbc36b50cb8d16432a7d1c30f1f45449e39783f8a24b18bc3515123998a05b4657512182ca32ba88fd11f02d605c4684511f9a22059c6a2511d8d6e1fe63fc8806a2370e6475b91198786445e3bd8808a22b1d4c199426d85a609b2759c1cf03a23aca889c66d04854446190838506f13d9e25f8f670f35443e01e80d500e5443600c801d0046442e7128510a213126423583f90f271e0c3c95107896a10c2882c48322070fac23d510181de06dc0cf50ff8aba))) (q (q (ReplayFast.packedGroup 6 0x17cc94790d0a7a7045c75e53d187161ab29e7ced11d233a4475e502da05a1a5a9e6c3112797043485b4ea189be043c2818ea11da14f261749084899313249c153c780e205440c652c3864a0c8c21290d125864da29e2cd2d198a059c6a947ff8ffe436a9e1c58d1d6d4f0603f808509254efe04080850aed4ef643c8fdd091d05560aa93bba70a14a29dcc68f04ea4ede0aa835aa6e74da49b953b582920d6a9d9c15119d619b482353b1872a1d529d7c4190be54eb638b8703028d4eae347827525554ea620685f2a74f0e5457553a5849e09c41918242a7470d6c1ac827307714d0e38a86d6a65f19cc99752df8b0e1792949c39512ad2dbe5b792dea44b094c2fa518983b606c2643d293190e325a890d225176143f634890fc989f46249a14bfd8a9e313a5f2cbfd0a5e15145f2511f8b4e237a65ad11f196a44846534495883212529d0c5a70bc94e7e20684eb0a254e7633086b6a3ef1a348fb539b8102020c1be5379810a4de29ccc1ed06f14e5e1ca8366a72b4da4871539387222b9a977c66925dd438e27790e2a7234cdc217538f820e4a6a9c6c1e302b54e2e02785f2a35300d48d4538983c603ec0ac537987d600925d8d379176215145e353798a824de2004c14100121e3a9c3c0ed02814b561ad835703d2056a5b7d2d50a962dba3aac75506614c76056931c8ab71d943f2855b06cd4cbe8c4932ea3f747ec2bb5385896610c280cc67f20314e0e1ca83c4a70311c4247435d86ba0d52702cded1c021ac4702509381e2424a5b7cb6b16de15045b9537f8d1e4d4e9b4866ea5c74d4c971537d872a2d229bdc0ed03923c3a963c3e926dd4b1696392c4a6f3152c5d6537786b64dd607f866ea6e71a448fb5371953a150454c536f863a0c7c012536986464da278cc0491e314db65508acf0a7e2aea9b5c1eb031d4da6192802489a312a42685367a6ce261c2a78c2ea6cf15242a0898c9c6319cc71846d38ce61b4a981c65f0a014b8e5d4839f16c9321e2c88c86a5a74b8c969930318fd0da61ca86b71e860da29afd0d126bb1a4427983250cdd3b1e27085991d8d4b869af935d25c14d960a88354a6c733147d68cf2a6c319b41ab51b7872a46dc1b452dfa5be2e1a96cd2d917da301429f8c14a5b34b642a2854117d14d7e6258c850a7e32829aec5450a82311a9a8d22b26a21ad25d7c545175d4d6e4a6859912954d666f68ddd078236728dfc39112e93a168df8e84a6af16244d6535597460e7c5ae535387324d461ca8b54a69f303c2c68c14a69b03dc07c866ea6970c941ab534983c216f29a3cea51e754d161ca9088a68719d46484b438d2e3cec5a15335897a30828ecd1d922650eae1d483aaa6674cd499985470a6230ea9a0c9490aa22c3299fd33f0a8a1524499533f9532154449a499d8a8a15444ce4937a67e14bc2a48936a67f2acc29e8934a67b4cf42a2852f15354cf6559853915312ff65f1853917f931be63785450a5e30da637cc6f0a7230b299dc52d0a8e252a99cc9b90a8e312a99bc68d0c214cd663989a50a7630ca999c98f0a5a26aa998c6bb0d414cbe33d8c8ea65b02bc05683baa65709c41ad532987d210ca993c6bf1c1d4c962c39194a6470e641e15321a22e1ad298fc7910f313b8634386bb1dc13ce633e859909c23ce4359531d816216fa265c4cb098602f298dc52f19194c6620485128a3b1ebc28e531795fa3f0457d51e98ce647a2804cf352012201298ac5350a822aca76ac6911da94c4e7a084bea6233a6475c474585a21d12987c5490a5e26a2986d0ab0a094be697c8750a61702a43db85a0a61319f427085991e721ada62bc59918ad4c1e18781130665188e311869c99f733ec35b505b9d6a132682d8332898313042644e1f9d32387a856c11321593a167428c2b0a6e261a97bd2f7187214c44c65305816216f2718ce310d314c0e2a68c32a603151c58852ffa122039c05d830aa5fb18a434e52fb81fe057297cce990ac14bde296854713513a16299854d1339336629f8cd91d094bd62c89138a5e70fd48b152f1a1a217ca474c37d11d20de2934c11324d14bbe27792aaa4ff152493f46c18d821dfc1fd52ed861e0d1a975c58722654ba633c8edd22c53a267448698802f005c0118420a147137c85152e3a5c64b4a973c5410a8a15244c652e58cfe1ad2971c5430a8e3112970cc810a9630d296fcb950a7e2dca96ec30f0cf20d1296dcf871c914b6696c8c00968719d45a151b3a3662c5459e853f165546ce96d91b30a962c3296dcb110a8a2c9a96cc54b17c54b565c2854516dd4b4e4da898f0a7e26928fdc4af0b79470696a91c123f64b4a96bc32706ed4b5696c92d725a94b666388c7f0a7230ba96bc52f0a8a30e296acc450a5a322a969cc730a6630ca5cdc6730cf219d45cd52d1849e17e2967cf490b1248d2966c61b16214b2e1bc837b01060c9a964c08101060dea963c54f0a6a152c4c452c5a58a14f42a88c38a58b263429c89a88b6f02c42db4327864e0ca401252c384be17da960c11d1df2082295fc62d0be54af632f8564a577162491a8e1e8e9f014c3a752b99d86158295bc2890bf14ad630e86a2a567164429a87f922654ac634782750c421842957c30d066146661d39198a55b166489952ab8c224aa625a842ea23348ac1cc91189dcb164429a8ee4a54f104c86352a58b32) (ReplayFast.packedGroup 6 0x51262c284190a194dce9b98024a79312dc9e45399896e12bc319478983ce4e62226c44d0f12458a105c5c70415511e02880cb01530b4405454438b1a44ca28ec4dd0cfa3cd42c8852b0a394b0607681c9258151062bd81aa8f270f8c233879307f550962738ceaa5d315049745361a1661604026850c9d273a0c26e8e92a4db0e7c18b836499bf49b41be4cada6c232b466f53e981ea03e42b953618372337a66dc1b90366336a60dc66926c12d8e60d8ba7073e2d8a895c02f07c644ac8bec0c100bd450625384348ec738841c88762a24709d414851178b0a1452877d117219d35be87785e099ab335468781b51a25337e67281b319bd32b60db8d5e8e7700cc39d91aa90af00b402e474d8e561d32107c0c310ae35bc107912302ee05ac6a9495b92b605dc0b58d4e92b732b40b68cbe841f030c4ad83bf0b82083c39386e1011d42d607881409e374d340954d6f83de1afc2c085eb281e1792120c2410565350e2c085e4996342cc2c081eb0a1e13b40ad495ba882256c21c8d6f0d7e160487485810d7e51044ad80c310ae07bc2f28509077e17048a08387281e4604254804d036a021c0f7818f025603dc6589425004232ac21c844b1e36181c6a14f1b8052030c78d90b4a283160435f86ac995732ac659816b1a813efe25284d29adf42cc8be4cd188a245f24add4410b021afc0f78cd10bca01340618857077e170487491811c1e35bc228895a9adf06d40b1812b01e632ac9f4495ba8861afc2c080c310ae06d40f78cd10bca43a48c08e0f288206e41df85c109f6511ca2286db0e561e0410681c5039607248a085530a2e35bc284895b031e3ee47df495b902a26144b3894509961fec1d6895aa88f1afc2c080c310ae06d40f78cd10bca43a48c08cb0a8871afc2c080c310ae07bc66885e521d2460470790e1077e170427d9443230206d404381ef284a058c06185570f021b6c658944580520172a21c04d036a04ac07993e9126632ae0bb816d19554fa60618cb31a8200a40e4816b27d20832668d18b03de030c42b8191216606e40da80870d7e0efc2c085c109da17942b58ca51a1e00a40bb805d0db61cac85a820d19a207140ad544183de50fe35f90b09ed70c5c1b34d7183ce06a266ec40d0049215e0f786bf0b02215c07085ea99af01ec03c8cdc8b2f08b42cb485783de1afc2c0943f0bca335c0408857070217a48c0818a99af160435f81ef287e058c6b885eb1ed63bac0c0900519ae160435f81ef287e058c1df85c12882071c10687270dc206d4047544183de1afc2c0943f1ed63bac0c081631ae234fa802c4891ff13dae2c086bf03de17ac2f284a908ba3daa6b8c1ef03920efc2e0820d0e521c943818d709ed7134c2048fa49ae3160435f943f026e17ac0c585090bca12a422e944107be0f541c081ed213a46047b58fc5059e35c46bcc47d09a535c602985770b7e145c0a080f11ae240146bc54418952117418084d30812427405e85af1f4950fe72085eaa87b1e1c374543b8d164492a1cc94f129616444aa422581ba07741124fa181a23e82a1bc61d0be94e3607d938c826300fc098543581ba0892a19c4ad07de10da4bdc591123f25ec10181ff123d25ee4bd81f91419305ea198c17130607e450a5433a866293c0fb89b6a867080c0ff89288693014c02a8348a863443c147542f88ea332a0aec0f302b949562d492550ae150b61c083ab06363dbc1eb542599e636748a0c1b9036a34b48c08d74a04705440c746cfa0462abc30d8615152e2ab48639023155e186c54b8413154a0fd4a169425154e3a0c3679140a85b50945539023155e14bc5528539152e50ae3098890a84b408c55794250c362a5aa12d023155e18542138aaca09f1aec34e50238c261a943099023152e185ca1250238d762aac3538613156250a4553904f154a1a8c3349022a09f164433e86130a56413c3d192151d0550a634486a2a84f195c88d54259cae2ab2804c5352011508e336866b0a5150862d0819f0e2a1f1a854c63d0c2a42a2a0fc3af07a9507623c8570a837013c9bc504f8fa6200c82785caa8331aec34f54178aba359274ac67f1d2a3ada788c1db01020394788401187c600ec0084f0183be3c02375c0510dd550563048fd4a82700ac07781b30192067c9a1805ca823075c28c93869ed703840f68f6a85d7020c17580bca81f11447d7540d81de071c0cf540b8b8a07347c4540981f6469a37bc02b0ded501e27f83f8a80b036c2528481012a006423d54038c5a17d2a00c62d23994fc69f88774a30715f48c147898f461e22855d0ab1cfd4ffe3c183faa7fb3ab475e53fba32a4fe688b9382a7ef0e449f653f58fea1f3432c85d0a7e7118c31953f18eca4fb27a4c1991e914fbe08b8ea8a7db0c441b353eb8192081c9f4cf2900b94f9e0c98f30a7cb045c283506ba0d6017a9f1c31707220d1280bc385202d461e20988d08d930e2c762422b84561b248c351cb8712472a8f2c58323c94f860b293e09cbf07b472f516d870a45b28d5c0c52355447e2bd911ea1f303cc87c4f0782d23c1a7adc0db1eb50e9602983a49d67071c75948578d7e215a8cdc68723354f860e49386a7bf10fc017805ca11f01e484753dd80823afa8f9d1f31d7942c62c085eaa15b42c418890aca7b707dc75053d9821a3af29ebc03f00e509561c58254a7ab)) (q (ReplayFast.packedGroup 6 0x31c66038117142926b663a85491359267631c863305de191a4c4c9890a7226724c4c9890a7a15246154989930e14bc4c44c2f9d0a4bdc61789a10a7631c2795c07b1e554b6e2f092db0bc954be1588242866b0c4419a552d9b1a352c0b58cb8aa5736d41b18db8aa5306640fb83911da240747b547e5862e1f9238cc4ef19f10cbe197939701de3eac9cb871920c5384e2958e12a87b00d41fc943d0115197632e90bda17a18d20bdc05300a205eaa93c54f1d813e3674a880310121d4c3b2877b1d7a4e0c7c69396aa4b3a947605523872a3cd21efc30907bd54860e48208aa3f05cc7d0551d82e63e42a09c17128254366086811314153a36a6f85f921b2011c15d8e8caa373b34a8cc8031daf1d943de8ed6aa2f06a40d781e70ae152d625094b49fc71ccc2174b29815e3f8a492c9251347268c087811712a1268e4d1810d1651545606b8098a6074c0c34c55138d7e43a2a88c0dd21b9543e1c8839f17dd165e06783c106c6165a894d12907f95436252847aaa17127c2e285a09df305cc7d08ef91f21542607786f6a0ef127c83b42238a4a37a2059c0ab0166088aa83c2711da948be07c922ea6eb4dd41aa4edb842a3b6aa82c273075a4d92926c38505520ca49265503a6d2139c3078ed4aa0303d49e254ff81ae53f60228094a9f74dbc33751ef8b9a47bc2af50958b1a42542b051058c720b2c2589104a9f3321c65054f780460acc1779172a9eb0aa41c282ca9d5b498c756922aa9e70e1c19f54598d521aaca2c4c9b809601040c64c89a9e619cc33a8c9b0cf22e4c13a89010cee3224310842b29ea4da412f8293008617daa7ac6730cee322433a8c9b084e310c33c8b931daa26cc2a88e02a9e719cc33a8c9b0cee322430d8427188553c60108019025553be087811313b9459e8b38a31021a2c928b3c10f0226276a639d16718e615242a78c70a1070214257908298e7459c6398c8aa9db131c1134c73a2ce150c63953c583b606aa987cd511a56059c66151bd83b65132684c1171d7526564ca89b5134a14ac4d541b19a1253b434890470a520c8419281e70361342668483590d1e50ca684c321064a06ba657d3c5237a34240ba8caea37b05bc0b48ca6932b265498789a0932b15048de4991932226542a08998a9db19a43368358a4e70e040d442838d7a432c939828307ad4f2e18793caa9d7139ca244507822e3b3c283440f881e445aa74c63b0c69539e7568eb6a9cb0d1c28c8eb68e331c640cf54e383da16f2a70c2a90c71537e23a86389d1b024c06d8e8c9e3b1a9c2478f1d0925537612c91e0a9b7126c0ec878ea9b303d40d5495992b246fc1cc839f12c908ae1a1822a9d8b0e1c76254d78c8e12c431c54d5a5a634b2a69c46f0c6516962e385a4a6cf00bc21f93669ee70ba47b952e787d24b9a796c0e71e595346306864684f30bcc3068279086e0d0428b81468c1f183c33754cf8f2211aaa66c6dd0f3e1f7aa65c4571f49532624c84be9e5b0ba479654c7819205dc02e54c585ba0a72a61c137031553063c78f68a97f1c24a5ec79f097d52ee06686eaa97307a40b054b7893252d61f18466a6eb0a041ea426f845e0d0c1378705028d1e5e07e937480131e6c3cb8703001152ce03d82db0ddd52c63998e3ca0cf0fbc71e4e659cca419aa57c1eb02b552b6016936684d7002c1355367819a017a7a7c52520c106760a38f4f03391806300866ea5cf114c8bc52d3a5a64d9c97385510a962682a55c91d1246150449350bb980e2eac6088ea114292d8e65690ba96a72d8c1cc839516a508fe28f8523047d46fe4ac91bf130545be8b7829692b325644b14e77870a39daa54c5411606150408b8a10a94f30145098117160d52968fe89a6a9474da4823414f829e06324e2c15721bd24d649a94a3138a044c4dd54a3821a043c5304935926a244408b892aa94332b4688549f82d60512a4ece6b0021526e3808f1f0535428606090a0a93301140995191809a04ca0d2c1a5232139de73b81e506ed4a4e10885e2a4f308442f24925924a28d408989de92b34a4c4ac51fda3fa49e44f1448b81b6122c2684ebb89be3aec2af5497820206a2a4ac0e127ad4df61cc937ca9272e245e68391180d52460ff8ed0a91f139c946548d88a217caa45c25d23c10dfe26e852f0a050dee042808301020dec1bf86ab0cda15da84cc4df021e140a66ad09919a94f062c28419278152262098fdaa077160481d50efa1de4652a43c68722494e6e1c0939a9d3b3a742b244c986221322a42c68b0d45520e0418081064239daa40c1b5041140461c49010a8ff020c040838506f54086041808107064082a3ec8791fba1242665c02109ea332c6b88570854b0e142d482a525ad16a601281a7259511b623685a90ae10ca601082a90652406c31c8e770962069c23d51dd883e4772a3dc2a9070a45b4a3cc2cb01b20252a3bc2531ba151d612c8dd0a8e70dd43375321872a4c849c15471872a4fc49c14f5d89623d727a5cf4b0fad51be06e907ca8db077c823546b81da050aa34c6791e42498aa33c48101b63efaa32c2a92091518e29284b30b7951863709150a29707348a5545f985e045c50d545d89123302a2dc1d5270d4f7e06693dea8b30844a2bc5af0bc9515633c902ca8a718ec8995451946e044c4f0544f999646042b8544d81ba087aa25c1071dd5) (ReplayFast.packedGroup 6 0x275c4c88bf10a822fd24c8c6130d2e1fac7168991225e319a4ebcbb70a822ef24c8caed225e2c823ffd3b10c261ffc4eb899117e22edc51181ff2a69275e5fa8a091779264630987ff24ba275a4bbcb7b065e237c2d38587070a0da439b84ef0d564efc1c58389244a43444bb842313212ff619292f0932305449ca8c9b0be925de4bb8991276215245fe497793ae48f463586990fda1fd43a987cd22422e844bb93d915f943468638307064a4342890ca0925322ef2504d53f2ad6319a197c36909de1aac1c483850e6e237c504874310f2553c30186130716169c3548f8b285e18d414c832f25b246cc970912118ca314c29f8c26aa9f0da427783850e6e237c504942f2ad128262d9949721c5275e4fd8a0913ae28b451583112a9d554606287e0aa9f19ccab590b7176e045c4fd553f95da55ac590553783fe4c82197c5a7065e4ec6515923d98a62c7c08b9570865f48f4197953715d90cbe2d3858709de15649ae90e32ac20c3480f86130ffe1a6c9d887ed0fd61fdc12287530eca1e8c716877b0bf20ccc19783f5145a4f9462a5537976e496c4fd5535a7ce319e6338a2d24ba31523ffcafd15da2c8458f83950ffd4ec6186953518da31945df8a2b17f207fc9d85535861a481a91ecbf115fa496c50450dfa47a3c52307c60f06bd237e1b484ef070a1aac46f85e921bd539e6388ec1294d4fde2519554a7cf54dc76053a19d2254ca7c6c11712f12e1631591cc96b728145e6925d17bd2d2e10181f7140127ae4f589fd022624524f5c117021a25aa1b4c73707160e141c486ab0d5227ac1b48b4b170a4fdc5768bb713f6045c93d920327422ef25a5c4ef17423fdc23a8cf9285e26742d9949725190da64f5838507121aac39b838b06d22d6c5bd839f17e22bf45048b4b022e161ca738ebc96f755141c286ab29ba3fdc23884308247048c2b84b5b89de2dec5fd4369870a0e2c39b86ab13d60da428b855907222d2c2c38f8d16b64fda7c6c391062e3e348ca4b4b89de237c2b881930bd23c94294824507de12b4a018e6e86d327ac1c886ab070a0e2c1b48b4b1642275c9f381ff0b0e433c46f8775032655425a5c385071627ac1b486ab09de11c45a585870ae255140914b4b872213bca9a8b4b1ed554d63b4876b0eca1f344048775232a278c92ac1ff2a7e173a1b4c6ab09de1aa492a9567167e19fc67c942f29be161c0c98368a4ab13bc35586a91636447c2d385e124aa17a4724953496a31a3433781012ac127ae1c4838507161cdc5a889eb170b13bc5bdccf916b73fdc27785b308ea50bc31988c3133a525c30085f49697064ca1749eb97022d6c5bb8add13d6553c5a54b518d561aa45a88b8116b62ddc56e89eb16962dec08b85a70bca07bc2644b518d561aa4ab38b5115c61aa47c58b84aacf11c47f885a70bc2131c0914b859d1a40bc1fa8411170a27c45b78506aa9f045cab353f798aa28b45908bc11702045c187839106661d443a98f230eea4fdc1e2819303fe447c63353e7a32a553c4018b1b0eca4f9c88f53a183de4e821b4c29906d155c658f8a2b177e2fe4632956718d91cde35588d1081a1cdcab89225054e4b9c31a53e985be0b6c6da47378d560e2c822873727d2148c1c591dd1e3555c627793bf2adf54f4775539589de4efc9ca412389de237c2f48122a4ab13bc35586a924a954d622b85f2a7fb4ff489752558b4e4954a9a432f86224e5c197956d83664e0a197c311072a4e5c7a2912f03a60cbaab5c39523d155a62fa901f1185559e0ff84c8aacb471c80e8f15872a4fb2382cf6b06ca09ac3828f14a97303f4a5c5563aa7a462aab0d5170aed557e08081ae9d6f0e7c75b4b8d8cf219cc5c6555d990e327262ec4bd18b954f60908125004952060e39480aa4f1604a9e549f8406549aa09c1c7282549d60e4949e999719f493a447188e2332aa23c07b288d54e60658f52a4ab15ec92a54ad889252b297bc0e725ed174e35f95388917174c24553198b0a4c62236c57b08d951160609444a2fb00a48be422583060892780c2e71e0150460b49410a81b06cca064c4f8d26313aaadc6bb23c940ce2be903299af01dc66b536189ce4d82aacc0db28b94e062c08514a2e31a448b84f0781da3c1a9bbc32526ed49c633b9270a5df13d4977406382ee018a999c57f2701313e3398c4e9313262499950c18b064302aabc323060d30de61b8c430b2230faaaad149270d467e3198639096a467a8b7d16f05293e7e2288f9ea20344048a6914e9d7f012c75f54818186520285ac2e521091cde095812f009a2342135c1cf216904fe381873704d604fa1b7c04b02550bee041823901e6012c01282fb03d20dbc39c90fd02b535e62528d78879f02040f18e3487970f2c1e786acaaa7160c2638411091d3fce7f9918eaa4f4e0c79f9526a23b164488e52878b22553a892c68922491b0632592868bdf17bc36055518eca3daa7bfcf7f08c1553e0ff90ee882b049420a8510aa9b1a2431586a2aa9718bc73c53d58c5a4f52aa4c4050a19551e31e83b6aa8b10448e8c62d23a1550e13a8354aa830fd4863553f8cb20f1aa9ed4252166139ca9dd2db11e14676087919d06fd54e62c09264aa6f3cfc9c155359ade134c2f05533822e06f2a98cc9d03322952785c07700a2030478552f78956135a39ac7350dc246aa742c35d02b1)))) (q (q (q (ReplayFast.packedGroup 6 0x508c097895906821a441af94d1074234ec0db8cff280a18ca1d0c32f0a2e1ac469e8d5d036e03b4a358d030e02501415e87151c2a37641b190fe84df508c6c28d7d0d6225646c3869129a20d7a0f8c6ab0d5217940ce81df03de04bc0f88d851afa343c35786b1021a043c172932115fd07c635586a90bca06740ee81df038a1784097851704de06648b38d35072a2c047c581f084df0b9469a8d0b04de03c45d281a107324eb2172c10d021e2bba137cd3b1a161ac42ae8d3d1a6e18c47268473280a347c263947d05b617f4306826f1a35089e0b385c1065e145c1c5838507121aac35482e5044e4e4c2f085e5033a07bc0e281dd03be508c1d0810d25be04bc85d8d0f1a6a342c69d85a317ae2f342ae8d07241e34dc3d48bdf1c9a11cca0287590d12413caad947d1d5218241af8b568b470e440cc8147228e168a1d0c9b312ea06646be91bf21ca44ec4d3422785ca059c197851707160e141c486ab0d5216bc0d682270bd60e84388878b13660664457895b025e4344687495b89ce23c2457ce412ab232cc66a8ce3009a04ac07580f31a8222ae3ec87e78e021b843eb478b83ee043460881991a1e04bc27388f126c2390409580f319551c461138d9c87431aac35482270bd60cbc1c285af035a0b940b3838b07122eac4ba8bd703ee04346b08d13032a04bc27388f126c238fc72095590256369465b8ce701ee030401483a1115e22ac5e087e1059e132a1d0c4a11b4e3f9c7234227865e0e142d781ad0b0e0b940b3838b07121aac35481ef165217648b283b9017e037406b80e3044e22ac4ba8bd7021a0e4c0ca83a1216634e46548cf719a6348c5e6802905aa3aec34ec4990fc10e860b3832f070a1aa4355838907160b942d7916501ae089c4ba810d165204bc27388f126c204ac73d80f707421d643fb87111c4e1a745ef4711a1ca2d5a1d0c389070a16bc1dc85ad1d520cdc5ab82450d220d7ca0a85f4872706f438f871b1d1e3a6495c42278b5e2ca41dc85d903de06b42d682271822260c0cc810d1d2206f2113c1ef072643449e78c7d0a0e0fd41138c62872707bc2739361216604ac0838e7b01ee0e4c6be81990742327434ec6890cdd0e4e859810709ce23c41888391279e2e4c348835f282a1a7464e8c89216d0b960b3832f0a2e0e2c1c283890d560b942c385af0b5a06b45848b391106255457c888103ee3a840cc8b2d1ac24d848598b290bb2459409581071cf642141dc8d83017e03aca948ed11a8235b46be871b05aa0e4c74c8f270932158a172c167065e0e2c1c283890d561aa49c985e5033a07bc0ee81df28462c2459c895515f23a840cc8b2d1afa439491e416787160e141c4816713c627444e982e5234a2782172c6ab0d5240da0cecd6f1ee1059e197838b070a1aa49ca81670b0e06741c782e523d23e2c50142e58d52059c1c2838b065e4e542c382e52ad61c448598f8b1d9d1c460b385af07120e141c5819d077202d41da8691025e53c4273936126a50b9635586a902ce16bc1c48385065e06747cd821d0bd60ee417a903f21321e2c27388f11c7e18da0cec385065e059c2d781ad0b0e1aa4355838907164e5484c85c10e2217ac6f084e711e24d848598e41020e04ac00d80f301ee067475e87510eb21d4c7168f230fee1dd476082e514261a249a642e5872a465478a938319921f9c6ab419d8a2e27dc1728da11ac206746a342e585ca33240b58d5685cb0f041cc895b13ca3dec34882e506bd37862d781ad0a2e04bc6f08525273937863c583951bd91c461c2832f02ce16bc0d685870d521aac1c4838b272a426428b81ef0bb2459407193b1025e1c443c59383072a1dcc7058de11c5a194c35c471193fe27f44f5939d09be140c09b8710a7634d84859812b01ee139c291866e82cf1aa43558389070a0e2c197939521324e4c2f08d6f0bca07bc8b281dd03be4b7c28b812f273a059c3c5ca0f141643640fa416789724f9c9c1839509923b3c3bb8d570226413c3c581670c26115c2278a18a73b27dc4f58d0b1a6a343c0cec39903394e565248a05062244ec51c84e726c242cc083812b066603dc3ac87f70cde19c4344869914a94b7e2738e4911e144ee8fe81f4a133245449491a5122e249c81bd3e72ad63f0e0f792de8337033c0cd4ecf948e4bc451b81f51405159e3d18d0687430f143ba87770ea61fbc81b423396724f6c4aa41f59d9e341a0cdc36706ca066c1168fc283e348b41198c0f180a4bc472888c51302066426f90991d421e843d481f103ea3a6479187230eb215942b093ed20520cd424f83a1227508ce9168673046625f4409897912ca066426f81170a061e843d48e2d1d323c8c39187590ac2159c9f68ed120520cd42ce83a10066030c3f04233821a08cc9078ba2a45b283c5058a1313a648b448b53938d561aa46b785e503b64592978d2f128a2043c0868b2aa5e32694493811712a548f69c98af8a243041c9e350d1821a5292800ce8f14113d0e8978f431e2931ae17b82c697eb28245bdc39516434e749cb4a09a94e3af458349d7a07e0b1a4c8d001011925de1c88f6a91bf0e541c889f48fff281c29f8a108e6f1cdc51c8a0b146624741ca8eb48e6f0434a52897913420da60ff9382824713bc091432f86d20cbca1d832f11be169c2c383850e6e0e2c1c48b7b12ee1ffc9d8842718d6) (ReplayFast.packedGroup 6 0xe244fb8b4715d22e8c1878545022e3b2c5cf84270c2a2e9a31fc63f16021abe0cc951a8c7f3b34401876527da09340cc8bfe8c1328545d58b09182231c414dc1990725093608b8ebd24461d4471686492265029e35483890b5e1aac2f582170b5a029c80180bd2106124445b40a78b5e1aac35485eb0b5a085c17581510c120632013c0a728b21aa435580270bc217ac2d68217049a168c1758151031a0a6c304c0b500cf019c1f7919e80cf05441c28389047e326c033803d270a09dc1aa8f0113ad0a6e10b829a8b47054410b936112b60fa414d823f816a4da411f42eb87120e141c582eb1e020ee481f82f11daa0c94a4c915b058d0bae1c5936526ba0bac099949922b6004c85a82c68b2f045c5e5424d814e009c1c2832f07160e248d2824c87432b5c4f2811716990bfe57c8a05022e2f3217ecae713ea045c5c4424d8d5251641da86ab0bd607bc2f08587035a093417f89f7168e2ba47288bab061e19e417e91e885ff0bfc5ab8b550ce61b4c3268f4c85ff43bc57c8bdf140a0c3c83d8679216e041c1d0424d83de093417f839120f635f49fd953085ff093417f8b9313ea06646ba43a1822e42cca4942ffaad60e544f98b91033235f2126c24d16ce2d944f38ad90ce647a418882fda16e041c08b90b326a90b966088b09180e31c40fa424d9aea37b40b3839f03323042111c38507121854a6e8b52804f0e1419780a728b206b46ba82231bba1aa405386ab004e1794126818302a23e1c0c981630582425c9b1424d8446029c35486ab004e49e46b781630b820cbc28b81f1049a0bfc253829ba13a02f2126cde91bca09346a74223814e1aa4355802724f217946b7832f0446129c0f890dd0c7109360e983a08447029c35586a9004e17940b185c1065e145c1c48223280a0af4161824d03a20b9417e85970536375c1d08d4c8b2f36cc6a483a18aba127c8a4826a8537058c28b822d05361d04381826b1aa50bf66e98db11ab208b4a4d826a85cb145c0c18df905aa074466280510196380412bc0790aba127c985424d9c1a38246e781d30aba127c2d087c90f6e1c0ca23826b199239846ab42239bda029c35486ab004e17940c98163065e145c1c2838919e603149d98223049a354c7c38e01212e15740b389fe849b0b54847849f1c01089e12682570049088e35480a70d56009c93c8d6f065e37e40f8c6a91e260fbc72691e5054618d43228fdc804f009c67980a7044e17646ce81c70b5a16bc2c381630b820cbc1c58385071201fca0282bd05860b04aac80db05ca00f405e82cf03e252640c58151076a4d64179822283e30b3c0e381630a2e0084075814b031603dc11f83b526b20bcc6a7805303e10bce06782fd0e9a0832172c18f0322052ca4c41f180f237246d58de51bc6353c116949d04d5059e46f81671429009e2ec8227014e17040b18517004e07c211fc6911e0a528a013c38b02c6052c6ce81b5038e46b40138031026634b2113c0a702c60e1435490b32a4e256c8c085d92ab2089c0c08d751b3a33cc0da9362844f1aa4a9390b3230235d44ad955919e61aa4a9385d902c6170428b81f19aa609ac3818729290236720b3c39f13cd029e197851707160e141c486ab0d52059c9b090b312b604aca78801f003603ac07980f701ea029c6a081f11c82556411f8cb319c622ac6b041f180a6256c9b084e70bc217ac6c185af0b5a2ca486a90030772421405f80dd19c635f46b68cb305aa0754014869d1b02440c7e0917f1b0e3f9c21840a782ce42cc1c59361025603dc079895b065e1aac35481f1047e17842d680a7291e3f52053c38907160cbc0b390b303e22ca435486ab044e4d8409580f3047e17842d685af20060e141dc801f29e2006c86a80dd210a03dc4ad84e70b82029c1d082f322063f04a478430814f02fc28b80a7291e191a053c0a719fa340432d8cee814f0b940538cbd0b2e1f5c374879f097e112431f8e188b2f382c16a8de685e7379470a86531c210b962cb82f309320b922cbc1d1039e355a172cd5b199a385c0e784a105c90e867f3864685e70b946668cbf0cb6333a172c07900a200a4377869d0e06356c7058de7028e0e643a4423f9c8a4b7a0f8d0b326c204ac35586a90bca148c9a6416783e214940b3422ba2ce267c08b894c82cf0e1419781f10b5e06b41c5812f02ce0e2435586a904563e6c1dc903f043a0bd42f58cd5280a18da115c385065e07c42d781ad0b5a0e2c097822702ce145c1c486ab0d5208ac2f581ef22ca02fc06e80d701c633dc1728d0f1a1632a4669823f1a360d0c3f3814685cb09e41ca82e5021a3e32172cb0112863a8457f427985ca09be4f58940847f343c6858d231a7232a466981d100a60b54014869d1a6e45fc3eb8d3d0dc61c0c11f83ef04f108ae1c2832f035a0e2c0978e4519aa01fca0282bd05860b04aac80db017a08ac1798636845709bc1158d611a8235f46b587dd1acd08ae03c81b301de351c6d08da51b16368c6c8805307c600dc115426f9a26343c69a8d171a3e165c69141f1871604bc1138167065e145c1c283890d561aa49c985e10bca067459480b903ba077c0f8826f00f20e846ab8cf700a603c41359405057a0b0caac8e6b1c12373c6d78e07045a00421d0c389070a089c9c986a90d5617842f28b29033a02e40ee81df07160cbc0b381f104de)) (q (ReplayFast.packedGroup 6 0x7443548f8b28b2065c053832f07160e141c4806703e2161c35c938303de22da35cc3950eea1dcc3a987651c5a1ae489786b717ea18ec13b8f9d148d09de0cc888283e3065c0538067072a0744a2c86a91f160ae4083832f07161aac2f08d6f0bca33ac0f784f1094e07c441d827711060664a38887f233d220e63d8117166d20ee35586a91ade3e2ca2c883b1072467a41dc6a90d5617842538ceb09e217940f78d6f072a516413bc673278e3f7499082f10c76427405e861304ee4cda178c3c51e7e3cea033c389070a0744a2c82b9020e0e2c1978151032e062c455818d03de20ec17894230b5a019c05e42eb98fa045c59c42b987120e140e8945907160bac45b82b907160cbc0cb891703de20ec44148c994721514510488383a20544a2c85ad042e232241dc83b11de24043ee888285d70ae42d681d128b2259410b82ea92cb0744a2c838b07120e1445b491787120e140e894590716245c45b4929853231aa45bc8b7064a0bc248bc197014e0ae43548f8b0b0e0cbc1c581ef0c11237e1f485f28c130e5426483c50eea1dcc38e8e2d1d9a0a6a15cc38503a251640a8838928460bc214dcb371da227820e8c197014e009c197838b07121aac354829f11be0ae448b81d10b0e0a6c4948a390a92295214dc29b1366269c3048954853707dc14d8549193a1f745a2429b965a0a6c63e491787160e4e8fe94a51472043459642b98716029c0cb829f11be0ae497883930b0e0e5476688090ef63d1432b913c8d3b0664115439387121aac35481d08573065c053838b07120cbc013829f11be1aac35482b90b0e07462f2819d02ae074215cc395122e0ae434e85490726276215ccb3713c2254c0fb82b8922f0e5475e87510ea638b43ba86b90c9a3d1246fd36121664d74095469d92261abc4a64393872a07dc15c8b3727f23b3215cc39503323b4438d8e2d1e462c8214fc6a91f15065e3548f8b032d09e609793610255065e84e819683f7008400c8132832f1aac35481970b5e055c2f281d1a84651b20cbc3930d220e2c1c28389032e4d8485994f102564da407993a2832f1aa435583890726009c0ce8385065e06b4053838b025e245c13c8d0d11be329c02881970bd634ac8b280cd088e3e6c06b80e31a4a334c69081d105aa00a434e8d2903f60ae468e829f0e821b6402e8525195d07ee69082c70c62194c699419780a201e41c2838b122e09e409785d91a2207ec0fb81b512d625cc4b78cd30a8a065ca0282bd058655646948d1d1a2a349c1f1822d007641aa46fc38b025e0e1419781ad04f2343446f8965007a334c0da8d1092cb1aac35485eb01c23bd248bc91513fa152450148df8d5603748b2439387160e141c4945902a222ac1c982f1064a508c45b85ad05d6232605e8067031922de0a8818b204600fc09948ab8d561aa410b85eb01c2408a178c8a31daa0bc41dc4393a6c21f9c4ad40a787120e140538393115e1aa4355832f234a42cc083895b26c218fc19987510eb23c8c3fb88b711be284c60788c91155237e19987590fee1d5c39087511d323cec50a8c111da206640f785e50b0e158432f8eca916f2eac79d8e50915f0c34187831121ca2d1a455cc1d03324fb497187e7a1ca0fa49b446b199123b2a1c9c38b0712029ca758afc814f46941c48393014e1aa435580270bc235bc19786b117c6301445c855112f25164388c1f1233d1ac62638bf0872746941c4838507160cbc01380a707261aac35485e503de1ac438887e71ca22c1ca538ed10e3e3a3c9e947e78a8a2e7c57d87dd8332045c9d046b1814e1ac23a6c6450c651ac635486ab0c47178422b948c87271aa48d28c0f0a8a2f9c8f28bf2814f009c197838b070a0e243548587014e0e4c4be8bff0a92151c60792fd17cd0e4e354862317462bfc5058979033204348d28c050aa20e4c5f181ef21822fc2311c6a90c46245c50a8547245a4bf450346238d521ac431189650a92151c72886d3a5fa2e7a311c4df033215843df87c11d1e201c3118a090a924f4c4a14623a7a6250c2a38afb0c4644e458246b189be47f45d58b09049b066412640a7804e0e2435480a71f161ac46038c1d0a8a2fbc2638bfa8d630e2401386a91f16029c19786b1181e2ffc2a28be7098e2fca358c6b10b0e0e24369866509be282c0cc874d0ac6118c1c486a91f16301435885870fae0dac3b58809226618ec31947d788c61e2e14c86388e9b0e2c1c48aff0d523e2c60286b10b0e1d32369c6b107161aa47c5858707121b4c6028aff141606642b0874d8f861f043b58807202644cc3a4c29929d11b4e35886a91f161b4c05347119426151450346d38b5e161c01383890da61c442a28a13119206642b087c117f2201c26590d72272191460c4711871222cc5038bed033215843e08be1100e132ca2990d68da70cbc2d784c71c9a427471a82a30c711ac63548f8b07120e1401380a71ca22e8c2a28b9f098e2e82304c19909be093697c8ebc82cf066426f86b0814f161c197838b070a0e2435586a90bd607bc30486a90712029c01386ab0bd607bc197838b02ce469412646b1a1da3daa126ce5114262c1c6078c0516ca0664a99901d1e61059e1c486730b0e0cbc358824d02ce44f431fc613239909361c483850716161c31f913d26aa0e7c1268ad88c7f0e241c58587044618fa358c38b070a) (ReplayFast.packedGroup 6 0x1aac1118eeb068230045ff8a0b03a20b92111c6ab07120e2c34980270cf23bac96c8aff04461fb434b861504ef537460142238ea60cc412291e317e107469aa858d0d5d0626355944a82cf38fc31940a7862e19e428b839102ce389c83d90a50fda1fac9f087650eb61c040538e2082cf0e4418b8679020e009c28b838b0d563bac11187651c423dac0b383170cf20e4411187651ed638843498173036652ac0c483470da21d7c3fb877703a106260f78753020e04dc9f081890e021b1c03891b324c6099601b822d0491088e1c886790eea1fb40e8c3c30337195c34b4167878a427c3bb816904d61d7c38080a7868a3c7c16c822f0539019e593858d1649009e197838b070a0e2401380a700ce46940cd82230b2e09dc0b383910d561aa40e881ef0bca161c1f341d18cf20e440e8932082cf145c35486ab020e42cc13b816707220c5c13288c9052217ac0f7945507721d5215cc2450be90a462638a2c84cb145c08390b302ce19e41c882b905d61d743ba87ed03324b741e186971e4a099417b8613048a0a420b3c3910d561aa431b83c713c62ce4596819902ce3dac2c387650bca1dd491843c78c260e442e087050eca38847b58299078e27642a289d50be618e431a84070822156e258847a878f0c5c33c8eb3033206cc8b3932121de4fdc84f4277820e42cc1c886a90d560ed428b92f128b206b413b8b45166e278443d8b2b0cfe04540cc816709fe3cc42c3859d0b3635ec3b587650bc21794aac88090eea07bc6709351078e031416b87e084ef09dc642811714a909de978816307220c5c33f85a3270651c487787750ee609dc3b28e2d148e38842ad82990cb9168e1c883170b8207bc2f28587232a446c74a8803019e07249f087650e063dac39482770411165e0cd80a704460e4418b86a90d560e140138067234a0cbc28b838b0b2e168c19987510ea638b43ad8f230eea38847b591a32a6219fc2649351232a40647a284a305ba05b484945a3968a2cdc4f081991e621da43b5872110120a6c7e191948b2f066c0538223065e1aa43558027234a145c1c5855f0c6e168c35c859703de18242c386228b2f19e41c883170a2e17942c3912f0c123a540b686150b2d1c1635586a90eea200c1e28fc3225d1ae61c889e3167206647b587650eea481231bc6790722515434b81ef0fda1fac2f287651c5a161c7b5912f13c6066459c45a38a2e009c053819b0446157c1c5861b0c2a53745894597862e200c40287650ebe0d1438283468abf19e41c883170ff60ccc76587510ea61d6c791877525ba0f140b686150e09088e0cd83850d521aac03391a5014e0e2c11186370cf2157c2cb8af9061e3b2ca44861b1769165e85984e712b64b6c2c383991d9a44f440187530c3652247548aea8abf029c0cd86a90d560e141c591a50712019c1118637065e165c2d1812f28b2157c2c385e11ade4274388455f870a0e2c19780a70d521aac0cd91a5044618dc35c867917ae2be42af8bcc8d730e2c35486ab070a029c8d2838900ce066c1118637065e165c1f3d13d0c920f9a31bcbdf15ee480c75481ef0ea2179471693248b470e240338385076a088c69245978cf20e6491e949317ae157e18784df1d523b2c3ab86130f4e485428243e7a84e4762111c385014e46940cd838b020e42cc17f83990cfe0f9c11186b5076e20243bd86572645088e1cc82230b0e446c328913c87cf2bdc2cb8a0284471aac35485e503de074632494548337469403380a7004e0cbc1c583850336074408390b307410746053838b00ce0e141978027234a066c56b8b550d521aac5ab867303a217940f785a30446476c1784223865e0e14033838b004e029c8d2819b169e1aa43558b5715ae2d540e882230b3a166c2f281ef0abe0f243ba83e70eed157e1c28b5516ae157c3fb86571e75157e1c28b5707162b5c4f287230eb2070c19b8385110a00cc1cd95508447168c89985e503de088c3ba87ed0792194479d42238c761d4c3de83330cca157a0e8c0a70716019c1c2832f004e46940cd8ad716aa2d3c5ab858703a2168c89982230fda1d4c761863684470e145ab82231e7518de31d85870f7a157e9f9855e8b47200c40283e78ea61fbc19b8f3b0773091417ec6130be9074689e8ecd10121dec902419b8d521aac17e83950772161c1f3819b27fa27cc5c8819903a23c520cdc39507ce170408390b303350f9e57089cf0d5e2b920cdc19b022e18dc5c381b31e85066e188839513de209c41289f313da19cc897854909be042c08c8803100a20243e787530eca1ef43bd83310abe4e0c7a283e703350ee61ca86a90d5617940f783b9020e42cc2d1863713e60bc43398649264118de08b8b83033251c22d1c10721661aa45728adf0a8a2b6c8f28adc87730e542648ae1139e2b940cc8ed10ce61c6c7168e991e461ad41b390550c76199414c856508c618da17ecb9313ea2b9c17e81991d7a1d443ab8e991e461c8480981bd053207bc2f285870ac6118c31c42fd820e42cc17e42b9862e1d4c3b283331ed6041c0cc90b305d507c63f1870083a31da43b587c1101248fc2b041978b5e271205acc3514422c5c3ee8c4280cf1aac35481d128b2019c4ad95270b5a02d472385a30bd502d60e8806712b60fa4859812126c2139c1c294590712555c01280b5077209d49b240678572))) (q (q (ReplayFast.packedGroup 6 0xe2c05481090d260e141c482332366040c01b822107ce029c34e8d6103f207fc4a140a787160e244e98913293e278a01bc233014e07bc01b40a7846a0e141978103004e1a4c1c58189015246cc1c48109020e029c6ba909703320af458081151b960d8c8794103835e040c0108222822b2c3c30c94dd1669029e054838b004e1a4c0c491b3065e04241c489d313ba13644ed4037870a0cbc11a83c702a2058c054838b0466009c34981892366029c28b8115006e27644ea89db0c361a6c12c82fe806f32b40d982bd058634fc6b48d6301da050c01b822d048d045611a8151020e061c1c2832f078e058c1c581890152042405385171a8a357c07681430e023bdc363811b071e0f940cc8cad164a0b0c08a824b1b110f96054838b004e1a4c0c491b30712274c4ea861b21e5046e6a280ed1abe041c6cc835506c609f46c98d89057a00dca50811a878f557c0d681e5114508ce0c480a9065e0e2c1f283c7046608ac4ed43c78716009c054818907ca0f9c084838915fe2524a4f8b2c84670e2c01380a903120f941f3832f02121a4c1c491b10ac6250c48983c70465158e054838b0d26009c0c483e507ce46c40848389021e274c26cc3c713c50f9e59394ef129d0f96890823486cb2ccc2a08b2480cf2cb41ca80670d5d08d605480a70716273c0c48adf065e2b841c4802715b22b8c0ff81090332150426f909515cd088e348955f035a484405c81e50c1e10c2054c1070d563bac01383890152029c083869321b208d45ae897904464f1c96c434986d61f5c1a4856284470e2405480a7046a2d743488109065e2ffc505819911720e141b284db0cbe0f94111866f07d64da48ef8e4c87cb18e446185f50532184c8098e970d290d961c480a9046a04241978bff141606640138c0106ca1fb4349838b0712539a1b2c7bd0ac20d262c68c06844717e42f982450c26088a11ac389065e02a408b8a0f004e0e2ca548235048a17d4309869b05ff0bfc3f64235871202a408b8027071652a408495251429088e752869a8153500405441f3a3c6288a05ac61f244a4d7c86340a982120c441978223046a02d408b810b06920e549f3956b1d82164c86f83c703e608143f687f700f2067c41887650ef63c241b280a91e890d265108a4906921864a6e8a52816b08d411186ab020e3bac084832f016a28c451c83c78b1a55aa05ac23504460cbc35581071dd604240ff93e718fa088c084823503fe4f9c19786ab020e3bac1c58199078e186c05a43c783fe0c4434d92070fda1fdc122871d0eca1dec806836b0792021c49442358d56041c7758109004e0cbc11a83c718ee066451943c7804e1aac0838eeb28be088c19781090622045c52182eb06930d2434d42eb8c3253745254235804e088c08490df046a045c52742358212009c35581071dd6088c86f8c8084471aac08382231dd604240538693004e0cbc5b7815105d6517c2a28c77146606641f283c704690f9635581071dd6009c0848693072a4b821e3c1ef03150bae34980270d56041c775832f021215042a58a19185a07fc0cc947125c108d69f883c48447041c34980270d56088c77592d284470bac0898223040608d41e386751e9a080c33a93f50d310f1e08383c7226a537451443c7a9ba28d2175c23502120c44083832f0716248448c82eb123a0f1ca6e8924878f18647698349a40e1fb412282ff8f464bcc2fc42eba26a246a11ac1070212088c08b810d046a07fc1c4802707160baca6e8107134644d44cb42eba7ce041c76987f70ef6266c89a8736846b261c89a898484470424013832f044626bc491819921be26da111c02723aa041c355810d1466139c2898419144d042608386ab1dd604220e8c3850716009c57989d115d607fc25e861b09b104260e886ab07120e141c58109065e009c1118af313a22bc457781ff09be08d41fa85010f461f4c172d05115f108d61c583850446029c1d0838b070a218c576935d0bf2477c12990391185088e1118385065e045c4ff84df13d60e2c05383a103a2041c9e389f90c361a6c12c87ed0f46482c2804223870a27ac35583890716042405383a103a2041c1c289fd004e2f1c0ff93c729ba2eb45e484bd22b2439a0e8c6ab070a0e2c01380a7020e3bac1d08bb104462bbc9e389ea814f009c1c58385014e08d40e882238a82280408b8af283a308d427d86ab07120e141c580a70212009c111811703a22bca111c32f070a009c1c58a0113fe274411192e8852309142fc42358d560e140538107046a3bac4fe42358d560e241c2838b014e042433c8107004e0cbc7758bc7178a07fc11a8697014e0e2c1c282910b1a0bfa148c6ab07120e141c580a7021219542e787db0ef6195c1e44235814e009c1c2838907161aac0848bc703fe1fdc3bd90cf05fd07460ff923705fd042608389f715d2045c7758ba2814f19e4013832f07160e2418b80a703a252a411a84390d321fb43f587a30eb60a441a48109022e0454580886515fa137c8b192170fca0f942f78b04846b0e241c58027014e0744a54832f062e19e434c87ed0fd61fd43b287a30eb61f341a482910212045c08a8b031602219457d819909be458c74584bd1ed60dac3f283e50b16163c2e8839d046a07f4781429187160e2450789d322c6088e9068f3683a3009c1978389014e0c5c083838b070a) (ReplayFast.packedGroup 6 0xb0c2fc902b0c71029e273850d024a5092033c5670fd900de033811b062200dc1978ebd0ea23a6479180a9014e3b2c32f8c890332404c3eb8564814f186c05340a980ce00dc08d80a7004e02a41759223149d02a6033803702363af43ac87f7014e152c30d869a814f019c08d8037065e145c35580b5028606bc08480a72912139c75e87530eea20b44f481d11d6a02a448c41d1872a2882053cebd0ea61dd43ab872106d252440538c428213019c01b811b02863af43ab8721016a0cbc0e894910211074601b8067016a495c50c825903e506be75e87590fee157c7134109a4ae3af43a9877514620da463e40b39fb6042405984552045050e1978389016a019c08d80370d56050c273948928922f820a1d2571d7a1d447918e9906222ffc5058199069102d6033811b062200dc013832f07121aac0a18be9181a284445e94890332300426f80b516c23af43ee87510eae3a6479187210f4e401c2b083670382141424f81d9073a030c7fe40b58712009c08d88c100ce00dc05a8c130cea0c4430a8eca8287009c033811b062200dc1978517028606bc0cc8c3f11f2322476590b70abe2e3c05a8615192906be033803702363af43ab87a7004e0cbc3558a1b1486522451984df0a0a0fd48e8414380ce00dc08d8ebd0ea23c8c0138f15035e050c52741af80ce00dc08d8ebd0ea23c8c1888367071e25dc013832f0d5630fc47c8c89171e522476590b718ee184c2a49225135e2ff4451414380ce00dc08d8ebd0ea23c8c78a87570e42009c0e08087188e019c01b811b1d7a1d4479183111e2a3a6401386ab2912319c35584110be6124c3098463257a3b2a08dc143070a009c08d94751779050e0338385004e046c01b8bc7241e2ec431688351779046e0d78385023600dc0338027028615045d89545176d050e1c2920f13fa07fc0a141af82360e1403380370712495c5d1412587d24e1208dc385006e019c1c4811b024a53745d38675115e42da016c1f902fa05e40de81c30ba203340168991028d066ea9e818987d21432092c54b173e3f045d0411b865e0e140138067006e1aac08d81250a9627e47e089fa824b27fc41584e703122d2c48a8eeb024a14340cd87ed0ea60ccc18787e713c9066e7608a048313062485b86731409062633086990fea1f348288a048237019c01b81ff0236050e0a183c91e9a1dd40c3c6612229050e32b81ff27ea1a6a08dc54b02861aac77583850a9e152c0c384e70a1a0134033803702363abc3ba87531d5252243f38b48830f259c7e0896882870e1444c8fc11139046e27386ab0a1a3bac1c28187014e04569be8bb4814f1aaca444067806e009c197838b070a0e2435580a70236019c5798ae915e2045457784e71dd614340a1854b15d63f04576414383fe06241e2907b0ef22b5c3e6814328490626431818715ae0e6457c41438b0e4a6208ac1ff0a8240f41724067804e0cbc1c58693006e019c5998115164e050c3d08d072366551458d41438d560e141c5832f004e00dc1c480a70236019c581811502862ccc59384df03323a6479190070ac225dc231858715c606243f6871d0382021c2498b1a8313062467584f30335062634991b30311066e43b93d482872ccc59384df0332058c34983f50a0a1e843d48e990e46401c2b081c108c6161c0438b1b0922050c0cd81af1a1e46cc2a290a108ba32920cdc4f3029639220c4d2cd0d35050e8c884f301e6392208ac0a7004e0cbc1c580671666066443b83891606046c35584e71dd61434092811502861dd43f683c30fce2b8c33c819a82871d943de8f6b06ce2b8c33290a719d5045643b8391030e2b8a033c11b014e0cbc1c583890d2600dc0338b0103fe04540a185870c122ce20a1d42515c20e44a2a907b0c26152c4488b0e822b029c197838b0712019c58081ff004e0d949f38b3880cf046c0538027065e0e2c1c480370332019c0ff811502862bfc2a08d071d363ae20a1c389071600dc01380a702360cbc033811503fe219c35584e71dd614340a1818715b20e7c5844187824a1f9a0a1c3890716029c3578b08822b07fc0c340679da21c7c39187210f4a1f6c3bc811500ce2bfc0a181878b1a2c220a1c5cd0a964c5a033c369078a0f241c880670b0e050a033c067284a2b9a0a1c6590b9d046e0538027065e0e2c1c48037070a046c4a0894d129e250c0cc91c70e421de41b4895482370e2c1c48027065e0e1408d8af315d22bc45a5854f02861f541724143870a009c1c5811b15e6153c1c48ae90fde1a640e88675084e2bd208dc0a7004e0cbc1c58389006e046c5818b3303ee3b44390877927062cfa08dc0a7065e0e2c1c4803702362c04a4f8b38823707e42a78ed10e3e1c8c3f787db206a1a6a08ac5411a0d042627381039fb610543f340a7804e0e2c35589dd014e152c2a089d529122762053c32f0716276c01389dd070a27441c489d30a2e029c4e78391062e389c83d90a50fda1fd43fb8203040a1d943e6877b1c423dac1e182d1211e162c25d85ca814f029c1c5838513a20e244e993e713c5029e1c5802713ba0e244e981ef0406244c0a880a7217e2752053c38b004e27741c489d30406244c41186ab0872029c4ec84e701533bac0929425096614341f495030861029e1c5832f13b600dc68387a70fea3b4ca6e89de806f08d40c48027065e)) (q (ReplayFast.packedGroup 6 0x1afc86146b98b064f42357c6430c8a02f208ac11516b20454a878b9e8d3f190c1c8c4ad0c65045608a839126fa2dd234ec7bb0ac91a0e712850e8cbf07740af465d816202e410e4637810e12e48a94623821e49aa30fc3091ef1186610d85ea821f045c08789448c1f3fac2ba4609883e43d428945efa9be0dcca1745cd8c42407a081c2db283a0092054c1030151168e03f9499004a3894204c4090ec116761b981ac8b3703cc0ad45978f2e056a2c7c6bf04320f622c5c583264d159e2be90568ac703c42b0c559033d157e12e94028a9f0e64709454388224afa26cc413257d12c62978e82863f13a4714431da13a049ca798ea70cda1444027831f063a3372120c6330c720bbc120431d863a3a9a248ce630c6511963148890889b4a748fc4415a69a142475f4237846e17d21fed315158214bc55b43e7948628f42cc8a4e87cb1c1c7fc43c78102475a1d2cd9f0cb6365a1cecbe5181614b4602436780f21d3a1b2c19926110d8e33b8b8c8693126425f8f4101190d1e7128512865f43f49b942ff98e62652175c4ff00720ff2172c66f05b713dc27a8024858718a441a42bd8e9a267214fd15b232217e210bd4e10962406a074c21701d10a6ea069343023509a6153863484cf0e2c829424b81064682123c079100108d628c826a844707941b89496840b02b405c84d683e316342c48c3c83a3389c717922a838715142a08a9c835f13bc2944195876a0c9c47441438dc60232092c3b51bd5046e01580c902e2016a084c1691bf5040e28b92c5188a14dc4c740b59de24222054d2c5135630ec2a68c8a814f12448b4848e806f009c51f80370d0253745284037804e28fc01b8a37014e287c0548a4d097a474c1fa8cd914a902a61c48a13070a280c054839514a902a6a6e8037146e02a452380a7143e0e245098027147e294405a80c587ea474a05ac6170a5a1aac35491631d2611343d48587097219643bd92a30bcd02a60538a2b006e20e48ef86ab070a11c4054847529be397415382a3004a132c27b81a3285d029e1c589e1145610441c28a03004e28fc35586a90bf209147cc88c31d1a3ccca768463148e1d4470f8a4c807709147994037a8ea28aa016c4ed0255009e1c286ab0a2e009c01b94dd0446081414f802d149a280c41c8a51062200ec51b8eeb020e3af43a8875b1e4602d41018927014e27cc341839112ee38841a393e304d6099c13481f0816b041c2648a5480770cbc14f8037005a291c26f8027149a00ec3d38a2b04b217e41fa8411239e140201dc037053e00b410294dd14a20e145018807268a2952016c027006e0cbc14f8205044653741c2802d17b21aac01d8c7f018a041c05a40c5992e066448381251d7a2e543ab87211da207dc05389b48077325c0cc811727a61d443ab8f230e42046a016c32f053e00dc01d802d01675004620402d84b200b429f820503fe088c25e85d10fa617e43d183f527c900ee01d802d040a07fc01b829f070a066405987a30fa603145d9853f2471031614f8037070a55145df40b3853e00dc1c2803b033200b426f8223022e341c282853f07ea47445d9403b844600b408b84fb040a07fc01b832f053e0e14a99871f0e363a3c3d28e990166428c5ad803b066902ce9e98bd4805b08140ff8037065e0a7c1c2802d18f62f2c0cc8385006e0a7c1028bcb0212088a016c205006e0cbc14f82230d5600b405981ff018a06645c88eeb0722041c89640c59dd6041cab28125173902ce0168205004e00dc197829f044653741c486ab016603144d8944b028503160ff810d046a06ba016c32f070a0a7c01b8bd5040a088c28b86ab020625cc0e88665061e0c4c18a802d0a9a52245d9402d821a07fc1258337018a00b43bc40c5821a07fc1258337114a229c75a83c905aa091c3e987d50e3a1c340de81c302f206540628033028e3c9c1d2870123de1194361424783fe091a016c70f0e421f34016424b8eae1f34123d05117bd074608688a503fe0ccc82d87570ea61c3c39087cd0eea06f40e183c9032a031416a94891766153494c817d0b1601643f041038d563bac0838385053e00dc4548205044653740e880a789ce040c05340b38166029a11ac10d0285081601b802707121aa41028f8b18290816102832f07121aa401b8f8b181d08161c48037040a0a7c602947517f10816013838904460e1435482350a7e0814344869f0da6091c31787fe848f06643ee93d30b8a4c443a8420589f600dc013832f07160e247288a130332081475c90010f7d08d6111803707160e2411a829f1ca2066450942358d523e2c26f84fb1ca2284c46294a703e6341c9f690130f421ea416d8e990e461d642b09533066a162c2c781fd045a3caa111c29f044508ce11a823326022c9a11ac945129e14fc4a442338a9a150c5864223804e0cbc1c58037070a0e24355822315ee278459b8199160e2cf40ff82330fa6173c25c84bd162a2c7c7e08b2b09be43ac043904084672bdc4f08b3703322c1c59e81ff0e3a1ef414d8eb9020e3bac59542238716009c01b832f166e2cf42c68b44840b4d3c60e41f38ece1da43d287210f82341ca9985c51d7107465aa927b17bd06be2648c9c82873a44a4841259d523aac4bb403b89be341c75c90070a0a14fc2c5803b0f25046e78a91c719410426a388c84816b3bac63f40a9857a) (q (ReplayFast.packedGroup 6 0xaae155875e910b1afc44245738af615ca29bc5371db12e2e0eb9554856718d431982b30176440a2dbcc93147e2f443a78b8a8a5302b42db44039c52484429441a5854a100c0d242bf808e0afa5dac4cf1bf52ec62c0939e9187293451b852b147d130623a88c28637131ca8642a1899639720d2d02106360a940d282a109824cca5d6c41d0bf12eae2598f7e974f02ac0394ba189e602ec56c4b9d84e209cc2794b23854e2c8a5cdc025245e03cc2944a93a8f60114a7a43bba9160eea4e4ca9306f1080e10189c893b313a423a89d920892e4e3578634971b12dc4ce4793897a1e4a5c4c1f7037927260fb89c896df4ce46424a118a962aaa2afcff708ea26721ddca110abe2d921bec37707760ddc0f2837c96cb21e42dc8632824715ec0914b61808601ca5add36b231d2d4e7318aac9697492c2494b4785b615ca59cc6bb23352cce05d9240965b53dc1c34b27815e02c43234605855e0e1a14bc605052d2c8ea3c82c48247169c0914b21897a336258dc639146618ca584ce1b184d2c162fc937904812bf62c19074885310a4215899c95f300842be84792ac12bb62da8aec95eb09fc7014af38c5e432a577d1fb0ae52bb656f8e00955b1d34556416b998e367c0b58d5495d32e6c34c4adf990e53e4aae8589192513ce1598a3888e70084279438788e618e212ed09d0f2d096e12e909d070e39f42fc825b258d1e5e8fb879700492b7643c91070c652b66881899c95af4cfc55d854712792b060c5910e955b41fc31c4a9da4c20e9c549d38d06a91816302828e942309742fc40a981524b145084a5398ba12f462b4a358b6a28d2527cdc102de352a525ce63147b42043194a39a9ae18d251ac70d1c0128ce17782b2945f030c77e49a7934e0f62516c021003204b2386c70d186e07c46234a238192083250ac4a90bc90f7e35f83de942328442a68533135528464da853b19151f5631684130fa9189e313943294173c54ab68ebc941350cc2474a05873e4222500cdd1083251dc131834693fb2eb429c8bc2904f4f0420c944925a2209a4fdc90123c127563269322915f094c2fc41f983f22a4a452c41911a1188e4578b3e821f043c31189d48e6f499c45245a589361692105c0d10415065e0cb873691071afc441459d83ca16724fcc5af252511c62bf847093ef0d34a5c49f589d64c624f9c67d29c927be882863493db00848b8400980a600224f5d021285927960e9942093c700ac78349df8cf24f2a4eec1cd2a1516a60ba95088b4b07342d2437b86f616a24ecc57f289d082e0e6820a802301f400849d78c4e4b0a37bc1750ded274e0e1936c854b51fc15249d1a5924b5a4e7c621275d22968e289dc83874dc40e1854b156d14f645285410a6a28ba133c2670a5e15244b6426792d614f45e1425585fe380a094c26704aa04a4336840926dd26ce1cc8df0867f0cfc61e852f186926be34992c52316262219fc5390a8a31d212dc25b009a0cfa4d6c25906060a5a15fc2bf20b9269e8c781e9031d268e35f821921810c5e18b836a933f08640c8437f822e0dfa369c38906061b4a4cbc1f90ba1265620991d08ffb07943fe4991809614524c1c50f2a9254f2454c8a90a824c6a4bec55d05351d7e1c0875e92cb045c93b49378c2a30c243dc87b208924a634684e726c2256c206844c92431604a8947378b5e1cda48dc6730d6923be32e85e290770fa495544f389e605521f6c40d107503fe07f861311220fb430d861501fe184c47789178c2617ca477c419081a4eac61247d591e217ec275835f89da240207fc6130bea09748e680ff0c2a0d7c53440ff87da184c30a80ff0bea4734122835f189e245455c435f8c2617cc347827507d24ddc47740ff81fe184c2f991cd0c2a0d7c2088aac86bf186c30a8a9e81ff184c2fa825f251e47342f983ed213a1a3c13a92b10c760fa4477936926fe1f5407f835f071e24dc718893e922b044c2a49136920f237c48043ed8d22427430985f50be64d748e6928f1202506c73283ed06420902480c25f049e0092477d09d0c264784947825f004923a61d68354919302bc05d84d4918b102c9b9483b883e20ea460d0911d3e135245bc3d10bcd065e2738196915f2bcc1ca8b02876705341d9835491573b7428048a9990214d463a48a5a49e28ca0aac69102a922766628d2d02e2367244cc40b0be522162bd86ac91070864858487b89d215f4ab080f50aed21de056930490cf13a43374863807e144a41dce2526fd20e676f880290630fd474143b187620ecc05e435b86ae0d6c1d88fd2905b009c165482b87d24aa2413c58509d63894a9e841b0a2920962a485451289208e339858d1d11200640089490a7a2c8a400c52f0a92252a3ffc9ad0a5e14f44d347fb894e3f8a30cce350c3202f23f2c4b705d202f23f1c321074e484c930424d89c209323ead09d0faa1ccc01247e19c4a558a3eec21b06120f523eac32527691f3e1ca8ec10fee1dec71887bb8ca20f0a3d2c3a724bd1926079835a87174ddc96a433b8caa1924959411f87160c64364811f06751e5e278928c87bf086c1ef477781ea04b23b9c24524f91d7e1d592d68ebb195c324911882cb0594960474f873e4f0c2c681992a311cde27385812a7642ca38fc21907a91c462c185ea8e1b30dc2c6859918711c1e2c090e08e0b0c0ca1891e68da7) (ReplayFast.packedGroup 6 0x1364751862d04aa03fca0084168153017c54e8ea3026a03fc05486bf10760d9c4c4812f0ffe24941c98ee7071e404449a43679076304c1b3907d016210d21b3c05f026a03fc65680a90b02438441d8c1306ce0a549d784cd19ea166c65993808b37160410783d11b3d0d9e2f888f081533a8c09a80ff015109f612c870484eb03fc09789350ffd02a60548e0304e31884525413580be32b41388ea3026a262409792f11a5909c675180a91d462ed443b8aec826b1604870883b1241017e02f828504fa17d202fc271026a04bc31689ad087209d427d87d508262b7c07f8c13198e37dc13d802f1bbe032c02f816b8dae1cbc200413584e204bc7518275182203fc57a858121c2544c71c827119ae304c13d8ceb198e01446e683bf068231f46ef859b026a032c1688d551aee073c1b386f11e5e05aa66bc27519ed2bd60548af4982330442c090e104ea2482608cea3015233545dacb09176909c6138862d135a335c67980ff182133ce1c58adf9d462b7a66bc4d904e33a8c13889891a5a33cc13a8cd699ef09fc6094cf39d464bc2138c27504e233cc2c08c1304be1a0a679c2751d4602a48228aed19af03fc57acaf518251cd639a91448fff34b413387ff24462002378cddf19ae1bc467a4cad8cd232b2677c6a7213533ae24b8434876f03fc1db4ce780aa08ba431c07308be218a671c62b29090b664578cc911e108be11782d91e553386205841d26e52e6e2c68b9a99b3489401282630be933268ee8e2491f716347588d068d833b9429a86c0918b15fc47d406587be09648f18303118a1c1465b828f19020192462c27123a6477c4624cb78d2232da1efc38923960f7c66091d2986b12bc2f341898b021f847128188802f005c2fc4bfb8d1650625d6ccd91869019603280251132102c5d0c28b0bf11ebe82f943308660fc42b8435d8f5e44e2121c5832a261afc9ae8197173a2cb45d6899d1992240419192d10486187c147835d08fa54442f549d7a42e275a1c5c38b15e62abc4ebd4332aa5248635f86a1155e1064968892109e623a405b859b2701101e95f940326ba101c480438b8d1e275c13a838a91d32e7447484f295bf136420bd2bf2806105c2038411049e4f5456f8ba10d1e09d49bb4adf85fe2fec2da8ade97432e745d084f305b602dc1d6830107ba130c1aa4cd984be336266ec57f08ea558266cc42b26d24ee44804adfa5e204bc56f44938c424eaa1a3c9cf29d610642c28dd125a2097c1a384932a793006310889927552eb6596802512022eb241dc68f0c424ac413a84b5120e187c664883b0be5241e13a868f0c424ddc4838c0099ab10246e8835f2891334e2c88866921b4ca42f948678b96243489c46098d1618748ff85f504ea4ddc1f48900868713a42be8867068618249b44017802e13ca667c40b083a4da2641cc83022e2942666cabb022e273219ec3190d42049c354833c96972d2c2674cc9875e055c1aa4cbf83322cda65ec19927d932de19293b695bf2b7c69d4cb3a9e210ca655d37700490a0e19083a707020a0a577d32f0d6d130e9c68aee82ab0eec0aa90b326c232ac0954197816211bc26180a682ab065c0aa4cad8cda0e2a655c32501e6321a1cdc39b1e0532a625e82de907320e46654ca78642405a652cb271de532760a68211031d326e889850c90ef33e489894df285e21dc0f3824a991b33e423a8b8c990f09d49374c818646541a63fc2db19f131f6109941e892742048b9446d8576124a207c583277e11b405e402d9dc600b42074c779eb23d4a5c6cb8d0c6531d689b8113126131ce5e68cf298e345cc31a82b1004931ae0cc90a286fb0aa41be4c67a4c62972631c77d1ed1317631d901a98af510c60e90d2988711d4a7042c98552405c10b82c9075530f6154901b0c8a0df25cdc591147527ce45b8b5a904b1b5c03046199c5a1d6c4f945ad8fda1fdc3a987650ef6282a202c0270719019e03390da847f20949a041978b021afc348895b032e4d8477584050256007c00d80f3173608fc2d6861895f318f493849a784321afc03889a6916f01c407084d2868713a457c413f868604fa204c4eb0811168e35f88b684af01142d141d383a6095a081c57502050d9e0e78366873b10e41ce40bb81760af20f9c11703e50b7e33e911c827f0b7c09f4bf38a8a2fca549d47b17862a4c00c85671877538410b847a98731e242de44cda31a5454a1f40e9899a01b40744575810202142ba4bc78d7e49925d7d1dd081a30dc5e383ec93fb27f42978bae986f3414274937e986b1884600827525620a4c06f8ef28693031c1a44a15942a17aa60ec63b27e53056138952e82cf2b6432e85ad0bc612ac0b34379a4220de2609d40316ca17e24e4c6911391304649a8d3097fb2ff429a854b18792ff65fe8c4698174d3414f4c018c42448a0aad0b326c2139ca78815502552ffe9a594af06a92ff629c8c8c837b06f4552811714bd2fee1c083a720920ac41bd47498e9249b25fac3bb14bd208e25e882297e7045c85791b50d292f9608b930d27dd269e4d38b5b0d5617925eccec927dd2f5e5088a968c1f11d4898857f29c2267425b80b90c1d27be1c282a913dd2f367a58fcc85e70b541e082f2979317e48f0940316c92f1e15382690c72190c23d4bc3a8f60124a7a4bc18d1a47e25dec4752262267459384ab014d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e40728d8d1b8205dc28b80e71b6e0b5c02880db19d201dc05f80ad1b86171425181cd1f264c2c0da855908063592172cd8d197254b40b887391a310ad64d081ff12390a5e14b85f4846f187411b429788ea23ba081d2531d1a537c158841d02050a0e44c89010be909f674694df054e409420e82da846f1a2c8ff9217083a333c33782e5046e4bba087c10f130e28640868b0c820b197459483c71efa041213dd1cd04f618ccaa282590bf2102c8bc427baa8a537443c4243a7a61d4474c8f23200e1f5c809424195a209045ed890b059231a2120cca304860902139c58d03323b5a121c32d04863ccc3a9877504f6327c634858304e5090e1218c19072a09f47d587650eea09ec64f87671d1e3af419682730b02320a13ec24505322b4419682730d5649641218c19072a0f0c3ba87531d7a31a419682730b0a320a13dc24318320da45284273848630641ca8b4114a2249440482731d7a13243a8875303fe3c8c3ba8c9f27da3d140c981991932447c997864d0d6909ce0838c831dd6323c5778599208a3262121cc6904e6090c5ed8ad11216477c80b82a9070e0c9a139c24317b62b441d482a91471090e6518a5115a20e240a48b9918d2183c64c874f0e96327a120c3bb168107460648f92837b27540e841578b220cec36041558b221fe466541518a6214ac4a7414d8ab216d20a4c97f213a0eec0d8814d080e500c9ea805f049e0c940a48c8711d1053684e83bb0362054402f869126ba20ec609890109e20534120415182a2427441d8a4a82a342740d89505190220ec279414da13a4f5441d8c131202487c13f83bb213a017c41d814d06aa0eec84e805f10763ee4751935d0d22005c1dd81b10046006427890fd02a20d3c0aa827d160a0a242f8836f07ba144c49a94d482ab487c8e6824082a3006446f909d08e61a440a8814d06aa0fa43244151804a4da4995414d875a06c401190fd09e60d2c13e406b81de01962ae89e4802f05341d7909d077601ac02f80170c3e10b41d681b114720ad45e44017877601ac84e805f029a0eb40d88155080e241c0328a39048641fc00b406ba13a0864369814d075e0eb435f81b102a2055c6778633037a179c25b8fc500d618e4323907f052d06f631984ab017a01ac5938aad052d055e0a8814d075e055c796863282af05341d7861f02a2086431984b70bc5054610c86bf02a233bc2f58157029a0d4c1d78151069a0fcc0a48351075a129426588b712020a3a0abc14d075e054410c8cef0d7e0eb42f58edb1e25054610c814d075e0eb4184861f1e2612bc2f1414d8d7e1f74808815102ae163c10c871f0d560c0484e827b029a187c0de86331e2630d20decf2d096e179a0abc3bb213a017a0a8c7dd213a06f40ab821302a20d5413984ad017905460ab82130d7e42740de815107ae12b430f4151836217a488f815704261afc8088151037a0eec0aa812f234a1f743558283063e38fc72283ef1c9a0c6c9de864507264cfc9788d2f16dd0e4e0978e05072634b218fc6bf0d5614942f04283a1063c4c2f041578d7e404484e81bd0fba0f641ea86ab060209ec0ab8f13017a12bc2d1427b83620d54aa18b9c82a3054410c9375031d06f634886bf202206c40de866d048106f635f90110d2206c41ab8e390c7106c61908381074e4e6c1dd81b1037a163c02f86911fe21f8a0dec321273606c43d29049055e0ac4a329261074e09ec1ee89c9050618cc5e480ff07aa54540ed81ef07ba0eec31d80a9164e191c125821f092e058c4518c4f0d2e1fac7168aed037a37ac6ed8cf11bfe076416a828b1e16330a0dec6970fda1c740c98ab1063e06f4513859114490c7e18f90331306294c3864aed8d662ac2141c3a704f651941ee89c905062aba4e4c1b10f4a412415794650c6602a459380a68adf31a489c8c6c87670a245e4427b861206c4190939b179209ec4e483b3233d09566668a6a83632f2419087a5074e2bb41ea81b1208e50ca0d8c1b10d7e1a9c8248321055e498490890e30ade11dc12a8215078d2bb6190939b24c20e9c13d89c906aa0ecc90884770c3d06c61d3838107b249841eb83212736076c30f8477242206c24e4c3a707020c844e491988837106c7d34adf820e2a760f794c293a3489c75e42c9a3be0e1462182a9203653841c389d1064e3d746ca82c91cee30f4714937e95370aa42fc89ef29be2f0a1f6c7530f460fb2505d3f92a4526b654d897f84b22f221f6c3330cca4a0a1e9c68f07da0c841e9441b89da445c20d8c7092c3004c5d349258ef61d643b58a0a92431a5c79d86751891230e9d38afa8a7b14f4461491f873e0b7a3d6c51f0c0d1e2e2bf860f177907ce18881990f5a07cc231878b06d523be31c80bb20fd1eb608b8199066a47b4803451b89ba19ec2c8852b199620143d6851a889b139c206841f08991ffe73191412652123a1bec38520360aa48ef838713a20c9c17a837c8fab537430745238a46147c73347358b364c7c8bd47058fda1fac3de8e2d18ad1bc630190808c9309fc2fc459b89321f7a1b8c37120d913363be917a898700bc02e93df0192363a20bc9b712c20e644bf43df923e26a21c5d05f086a4504477436787e611ea13ac2d30e6909560ee84c2826b53c409593690c9102a6255864680bf017c54e80a9026a1f5412a827507150956aa283de826b) (ReplayFast.packedGroup 6 0x1df40378dbf015a04040d591a701c900ce0008dbb07ae02341a780050b3a32e426186d50efa36340378dbf015a06d42988d651b7a04040d5855922f50016000834f1b1a01bc05680d519d200140da81b91aca34640808ff5035600fc4688132800b00046dd808d1b7e0354674806f00060d3c6c685e723521b7c389800513ee088c98e8d4b0ac63592002c08d1b7e035467480011b7646a4372872b01be36dc0378003069e36342f3866b07ae02fc0568db907aa00141e0806d141a081c2cb8bff1a9604f44f3400180023702002cdb71b1a36e41ea8f6280030e5c65c80d519d2037c6db806f00060d3c6c685e707ae02346df80bf015a172401981b50a6235946de949709320d241b08375000200143a28db480670e5c65c83dd07d200ca1eec08d1b7e0f741a78d8d00de000c2f385c9072e32e406a91ad19d1179e0e581c91b72100e4fb8d4a80670354674806f0cd619b40558033006236a468c80f727b90f761a78d8d000601bc33580ad02c605b42cb8d4a872f0d3c6c68003011a36fc05880ad00ae16741cb8d4b039237042e483e9085e114c07486db0dba1cac3cf8f89080636f429883dd19d114c60dc8530880702346df849908051786a098d64872f015c1a7800300de03f4a57819100de000c05680fd02c20c64191832121f6464443d931c869f02c405780ad200633a406e8cb907ae428405680dd1972000c037866b02c6165c52740e58ab2179a031cdc1072e293a001c06f011a36fc28b80631b760d3c0728cb927be1b5436e86ff0efa1e7c2928dc11a96000c1358db91aca516c0808d190bc23634307d5010ab215b42f3d17b1b7917862e4859b234e36f2072c34f00c636ec28b806f07ae02346df80bf015a035406e8ce91b1a14946e08d4b0b9207240728d19007e178437187030f6a09ac2a98d6509f63fd48e145e1811a3fb46df434f869e03746c685250b1f37040b68d4a869f32e42928a4e80c7145c0468dbf00c6127424c8dc71b7a4b9c2928dc51a96163c65c8a4f069d163e0468dbf01be0d421a7cdc5011a36fc05880af01560d3c6c6908506a3196c6db434f997203a436a86ff0fb209ac075835081d332e41eb8f5480c73704031806f069e32e40748177149e05d46c6834d1f0e34621a7c06f0156010c1f4832726d23ba2074c063197203a42c74215877604ca074c0e91b1a0f5c0018e6b014b1b6c7aa400381d236340e4851700de0f5c0468dbf017e49d43ec826b0682000c6b2906f077e0292074c51700de0f5c05880ad015e400c67494450daa1bfc0748d4b04d6088c6b240e980de0d3407e8eff042a4cb2031c0b1015e02ac6dc806319d203a46c680dd210a36dc16a834f03aa163a1cbc16302ea4e2468c83211fdd0d3e65c802900ee0f5c05f86ea81d336e40f7834f1972037c1ea8dc1069e32e406f8db707820b540e5806319d20f5c0468dbf0b9203a40b6858e81d301dc51788bd116203a4409434f8396018c67480770a2e01bc1eb808d1b7e02fc02880291b8217240bb80a5298e1b5436d86ff0f1e1cac9f483972902422c6b28d4b06ea17a2031c08d1b7e035406c80d7197236dc6c683c10396018c6e040a58b9205dc7b294c680df0d3c0528cb907ae428403780a50b3b32e46e080ad02c6293c0ba8fe11a3114c61a98d18814b370403783d7011a36fc05f80ad01aa03746748d8d0b9214c46dd80a5037206d468c8d6506a653646de85590932318c8bd40a581aa33a40468dbf0a6236ec6e080dd1b1a172406f8db700de0f5c05f91a90dca1ba4395879f097e194c052865b1b8e3e846e2816d08b61bc42c7c5251a9514c606f8db700de02346df80b107d2115421787ad08e513c6a6c8d6488e7196c6e243dd81b20a52037c08d1b7e370c03783d98b86370217dc0dd07b90aee01483d70db20bea037c34f1b8601bc15d8dbd07b232e406f8db705ae0b446e386311b6910b60da8d64857702346df849b07ae100c3cd87990db21e4437082bb1b6e036407180df19d2363465c802905f7531c6e042bb87ae02346df82d505ae0b446dc8db5057633a48d58da9047210b46dd804f22fa32e406e82fb063e3632216d17b0ab215742ce8d6485f702c405583e908aa0094737934c857736d41eb808d1b7e035406b8cb91b1a10b46e29539295a046c0b1952d1b52346415d82fa885b371c0468dbf25ce4d9c6dd440387ae02346df80bf097d01be037834f99d203646db808d1b7e194c32d8dc7069e37121f9c5191b8101be0468dbf1b86126c1eb806f1b1a037465c80291ecd0f7665c83d9805202346df849b07ae3d9a037cdc3039a01dc0468dbf09360f5c05f94c103de0f5c0468051197201bc2f188ce87af02346df8dc1088e10ec2228cb91b76371406f83afa5ce0ea66db83a78ca6371a072c1b91dde4f82046c08d1b8e038465c80e51b820e4e221844b1b760dbe9738dc481cb03940708cb901b642846744353836a359407a915c86a3469c6b2434f8c062c9a072c0e1197203946c680e782ee3702046cdc101c2036c67480e51b1a039c6dd8cb90052110ca6386d70dc2038465c80db19d200a405f808c86970dcc6da431fa2a23462073ccd108a202c41f48e6f01ce36dc16b80e11972036c674802900ee03946c68dc102ee0c7c7d78d4b069612846de847d1c7e169c267434b839202fc7a8431f81c2)) (q (ReplayFast.packedGroup 6 0x129c85c84a708121d84334866d09ce1fec90b843680c70f8c1fc402d84d63592007c06f1b1a003c6df8063005a129c904402d80de36340168cb9149e37040ba8d1921f200040b181dd01e6087412d827880c701bc6c6802d1972293c6e081751a323e1c07981dd001e36fc00080d7098a018c0368081076206a2036c0e51b6e01bc6c6802d1972293c0ee800f1b7e035c262800100c641cc6da82d10bb2370c2e08dc102ea346487c85171f0e01b467480c100a2058c6b2911f03a636f44f6831a80c7003c6df806f1b1a035c2ec8dc3098e17040728db7005a32e45278dc102ea346487c85171f0e03cc0ee806d19d2030402881631b723a1460d82d500c5039e0ee821e81cb01bc6c6802d1972293c0ee800f1b7e058c00080d7098e13147b78fe5001e36fc0378d8d0bb2370c2e0802d1972293c6e081751a3243e428b8f8701e607740368ce9018201440b18db91d0a306c9f4806380c615cc7268d6503a636f206bc06f1b1a00b465c8a4f03ba058c000821e80bf0eec02f815e805b003c6df81631c8201bc6c6802d0bba035c28a803f0776036206bc00f1b7e116406b40e385d6346206bc02d1b82003c6df806f1b1a058c000949500e6346400a83bb02d2043c6a5855103ba056c8d292f0805b003c6df81631c8201bc6c680d71a32525401f83bb005a036206fc2ef1b690366097812b01f21432016c3bb0d4e1aac1108e71025e00b446040d79b8201bc6c681691caa352a05fc2bf052501b60378d8d00da003c6df806f1b1a058c887803d1ff20eec2638dc1005a04bc72a8d1902d2352a007c00f02c6000405f803d221e3fe4aa28092817f003c0378d8d00db01b468c8f2f29fe058c00080bf03ba3f443b6821e81ab421c14a40bf949e32e2007c0bf1a96003c6dd806f1b1a370452781691972346422a8e6c817f02fc0b1806f1b1a07740ad801b02be00041dd805f043902fe0378d8d03ba003c6dd8163000202fc0ac8739002a34646e081751972115403940bf817e035406b406d80da32e206bcd1900de36340ee816300023db410e91a521663b1497880ff0766371206accb700de36340ee80bf001e36ec0b18001009a087409583cd06323a1205fcdb7001e36ec0b18001017e117c23940bf801e36ec1dd806f1b1a32e4147804f1b82293c0ba8e7b1a3102ae65c8033888e3702007c1630002003c21c843f087a32e46e28073051a0064009cdb722f20e9a007c00f197200cc674400f99d200d40558013008200fc6d48d19017e36dc8d5873b0dc6003c9ff40bf806a01bc6c6808f017e1e0c20084ff1b8102fe063806f1b1a058c371879b235212fc0db85c1237a3592055c163000201cc22d80aa815b193c6e340ab9b8a023467482871b5200d405587310f0645dc0078248815700d40638142811f127424d8dc72792370a046c3511b8901be2c7806f1a3205cc6e0406f81ce32e40b1803f01e600161dd812a80070eec0974001815602b4037866b000a36340478ce901aa32e4000816302e20b9468c8319008a04d2000c08f19d2035465c805101b236dc0008dc3000a36340e6808d1b7e171c001849b00de0f5c05f80ad1eaa0bcc36a86db1b721cac1b8820d1aca0be4123408f8002370c0028d8d011a36fc2e3849b07ae02fc25f87990dc2023c06b8d19000a363400180ad036a13c206bc08d1b7e00046e180051b1a171c24d83d7017e00c40dc9313011501b60ba8dc080673d2c8be4005815a02bc058900319d2037465c802907ae02fc89f917c8007156400180051aca00cc67481b5036e363468c80dd01c601b4025828e80db01bc2ac8003000a35940198ce9036e346407b800123060852019c00100de19b42ac8005230615e46b280030156035c6c681b31a3203dc022949908f24dba002c08d1b7e00046e1849b00de02b40808223035236e41ba832103b236d40028ce901aa036406b8cb91b6e3634a2385c707821cac511816305c9001603782231b72040405681a906ea36d40008dc303b202346df849b017e00146db80e301be363465c8051057652ca002c06f0006040405681a906ea36d403d82231b724fa40008dc303b202346df80bf000a32e406e8d8d0b8e00cc1e081b9041a34640b1803f1f1d00160468dbf0002370c24d83d7005252ea001c08d1b7e00046e183d9000a36340018ce900020bec6e14005811a36fc0008dc3093601bc05f80ad0b8e07340368db9000a352c07285a10ee21cb4104816d1b81039600083f31b8501b60008dc3011a36fc019820b078236dc06f8cb928163702019c0011b8602346df85c709360f5c05f94bd0e59000e0468dbf0002370c24d806f017e02b406a80d901ae32e46db8d8d00a2171c00180051b720f541e082d504161c94a6d85e3117d001607e81cd13ee0d3428b81590b42058c3b8872d0411000e0468dbf0002370c06b8d8d0b8e035405f8d4b2a5a548439486d901d1000603783d7011a36fc05f8003069e36342f380011b76001465c859d098600bc36a86d70db61c4c370872b00da359401991a927d6082467485c101b214a46db85590782067c6dc80f1080500ce001931d006633a41a78d8d00da35940d98d19008a01bc07b80011b7600142ce83d7011a32e426186d50efa36fc055855922f636f41f7936f11a25262036c0011b760f5c046834f000a167465c84c30daa) (ReplayFast.packedGroup 6 0x114465c8dc51b7e0304a2280290daa06d437f8d8d046a09ac6e1851703c212cc7f480bd1b8e0b3c7e5415b81e6352c07a8d65039e03e407b80eb1b8200242e0800f02be05043818e6b0e521b6ca408d8d1cda32e4a228447089605166df8dc5094e181a09ec0090b82003c0a240ab88863702037c48303c900d60558dbe805300a400784490111002609e8009000200d424094fc806b01bc01a815b197201c4001415b99d2074c037413d827a056c674413d806a04f48c2806f1972074e21c800f2141069616780bc82b7011401a813d01e6085209ec00900de115c6de813d1b7601bc21c8dc102b6011401f8ce9225632e20adcd4b001201bc01a815b0a2e14646e184a908b206949a4818e834b28b417f8e57086d056e0d2815b00dd069684e8d4b027a36ec004806f087200d40078001197200bc25381a90daa1bfc1358d650eee470c0c781db2a023fbc8dd89eb075613540d28f1c835332e40078060827b0024228806e81cf55646744009806a36fc6e080091b76013409e85c91b1a394c6a58dbf027a37042e48d8d0976039c6e184b30352145c9a4413d801236ec6df806f006a04f41028d4b03a612646de845308aa02140478294840b013472941d381ce370c09e81d30a2e12cc9a441d3827a06a60738dc303c200246dd804d1b7e01bc007800107d211542598cb9213a033405e82cf211e359407a8fef23760aac012413d80de056c6df8d8d01a2039c6e180091b7601340378439001e32e40e98ce9027a51140d4818f0dba07ac3cf835303cb53246de41d381a2003c00094fd0377120c6de84991f6506a6068800f00521fc2073cdbf093637042e180091b760134037803501ce36347298d4b037606a422a8cb8835310e400781a8837714640eb800f0dfe1f1411a85a11aca1564a8041a9819a1b547a940e780de00d4073800303de42fa09ec035001e1ddc216892281cf00246dd803501e60292004cdc11b7e01bc21c8035001e04f46e185c30936039c6c680091a96461465c8145a99a4f7a004c1cd01a2126c2e1800f0a3206a42d285a10ab200246b294bf0469002600780f5035612fc0f2879b001236e438183a3028906a606887b70f3a12fa073cdbf027a370c24d8dc10b86003c00080e71a9614640d481d71aca54040ed8559043e16840c287c919721b649ef41a9827a370c6e08dbf01ce352c1fa806f001e08d473586db27be32e40b4c45b0be5039e000817f01cd04f609e8d8d03c205a40c2944c82d3000409e8d8d02d2352c0f08dbf001e32e49ef821f0daa1bfc3be860f1aca09ac28b80d682d3149487c413d827a352c0f59462827b01bc09e8cb902b701c401a8002827b04dc0f7803500ae063c00140ad8672456a037c03500de02b46e091d313a502b6056954d2542417a06bc5b50ab2003c65c93df0daa1df48bd8dbd095e4d249b585bc815b1a4c0378dc3015a3e2ca1486890d4e1aa435e80d7174232e206bc5171b8637040378dbb001e00040178443027a363406b85c31b7e2d2c1028f5a81af003c6e08dc30a2e01bc6dd802f088604f46c6898d0aaa05fc3d88d4b035e1bfc06b413d8b8a41e4a6340ad9b8201bc6dd813d015a363209ece6d21f232e46a584430a3226b2056c06f1b76003c7318dbd07c6127c0568cb9005e110c064805d0e1a1b542ac877d08d502b601a8c2f00de36ec0c08e3b1a9636fc28c843b135901be01a806f1aca029407b80f31a9602b48fb934d0d0e47046e040ad87d2003c43c843308624e146de8517092e370c135855d0e021e4423440a587764642037c03501ea0eec14f4035820e003c27d80351b7e370403780a51a96050c0568cb9019a04f41f4815b131a049c0c78b11143607bc0af85530f621e0437f86db04d6511442b91c90375057e28b8519085e12cc6e1415b827a0fa42858509006a36fc0568cb9019a370403780a51a96050c00780010b92170c6c68dc3096607842178e6f0a2e056c6b2826b1cd61b6ca22885719d236a403f85232ade087a0adc04d010203d494f9180827b02b465c80351b7e370403780a51a96050c27d800f1b7623449ef86d50dfe01b42e4813d1b1a145c06b406d801e4f7c36e879f0db61e042a9859b0a2e01b2056c0351b7e370403781431cda36342e480ad02b6004c2048c2282b736fc6e285f702b30a1c1a840ad806a36fc03783e9002637140ac8287015a47842dc41599b8a0d446df4013851a004a0a1c43b088a111c6dd8dc5197204d614683ae814b01bc6e080351b7e0004052843b088a111c6dd8dc519721424285818110c502966e080351b7e01bc0a18dc30b86003c4c68181026a32e40528e6282873ebc4688e74826b36f46e19033187e4844a0b40a59b8200d46df844700de13ec00785170a4a370c2e1898d0aa605fc3c080a51b19035e13595011ac901be6e080351b7e01bc06b81351b762344007845b19724f7c36e879f027a166c6de94330c06371c24e87de827b17242e18d8d1b8612cc72d413588a601ba06bc03501ae01ba074c26b1a95035e7e084391b7e13ec007845b08a632e46dd88d1005e4f7c72686d71b7a1cbc031406f9b8a00d432a8dbe80db398c6de403580da133c0378dbb01ae36f41f1806d09f6003c000843929fa33a401a83f90f0e1b74a2280e588b232e206bc06d0002129426a406f80da00047cf406d8002))) (q (q (ReplayFast.packedGroup 6 0x156400780cf041237042e080a50b8a39d46e140df87d6010c22e9156815b000c68c81c72a3e36fc05280c9281616a46e1940f1b7502960e380031a3203bc6a580a5197203244f185a90e2e36ec0cf85591c7d02960f780030316352c68c80ef001e39046dd8f910dea1bfc135851720cd01b60678f7680bf447c2b98437299619a4308403f9b6e0e9c6df40299b8a36fc32d8db7050e17d2002c001000a0fa4014804308aa10849948e6329ba160c0534029800a0fa46df8029085e02e401f802f1b8900fe00280290c424ca2014cdbf197203340018d190056003c21c845300ba371436a86db0dfe1cac014802fa13a000432d864f1b6e3dcc6e340299b8217040018d190036370c2f1941103ba352a00dc0031a32003c0f581e103ce352c6c68d6503665482004d3df1eb2166a002c0031a3236ec01c8dbf1b8213fc21d80051a9603b400d8d8d0bc607242598ef9036635940f380088037000c68c8dbb1b7e370421d84ff0b82003c014801b000a352c6dd8dbf1b8210ec0018d1909fe398c61585191b86307c2ea848e8037006c6dd8dbf1b8210ec0018d1909fe003c0b48986800b000c68c8dbb1b8213fc007800503ba00b473081831032017a016cdbb1b7e370421d80031a3213fc2e0800f005332e49ef806d0dba11843cf859b0c4e36f2004c5bf0ab215b48848dbc800b178c6c68dbb1b7e370421d80031a3213fc00281910012286400dc45b209500260f580031a3200040dc81b319d2359401e80951ff65024247400580063464007938d123a06cc6b24003800200240148dbb0006352c07980051b7e006c8c28cb9037604f4674849b093201fc0228f0d2932370c6de8e53025a14941f7811f16b5006e2c0895b0a1a234487c85e303d638ca002c0291b7600242538005003616044ad850d0cd219b4a588fe3197210e401781a88037000c6a580f3005236ec6e091851972110c02680df1b19001625380031a9603cc0148009000a00b42178e6f12b614848c2803f213a006a01fc0290006352c004842f12b614840798607015a17e2016c02900120fc4478802c800b1b5c39780291b7610e422c8cb9005e00141f083fa800b115c84e84590006352c07980050cda19ac00dcebf052500160008009098e53f4674909d0db61cac36c84a70006352c2e0800f000a3634a408d650bd2006c2928f4f1fae1a3c1ad401b8006352c00483cf059e03cc0f194410bd2000484e80051b1a116465c84c729fa33a4060807700a2370c2f281cd0d521afc37782af09464a2c1bb87fd1b8d001625381dd21f23df47c3817f0bb217742ef819d0a4e0eb41ab4003805236ec6e080090b82003c0008005004203d46b2803f000632e4017801b1b7e06a436a86db0dfe1cac135823502be370c26385d929fa3634a408ce88037000c65c800501ea35940148dbb001e04f49ef849d0daa371c37f8fe90a2e09aa001c005001200a407c88f1000602940388009005203e44788003030a178c25980f70042005400d801f270a1e5c21740a5800a03dc01080150036007c71e87971c8500fe07c80f7004200a46dd8dc1087210ec2208144800b00a46dd8dc10012001421d8443088236fc65c8dc5007e0eec099858112b6143427594ca800b04dc0148009014a359400280eb197200fc1dd812b026616044ad850d0cd219b4a5885e3096601c47f140eb9b1a00a46dd8dc100121704007800100ae01340c786db0e565204674807f008a3c34a7e812d025204aa002c0291b76002400080eb1b86176c0f085d90baa36fc0028cb9037604f4674849d1e1a53f46e386b91f32092ca4c8c9b04ad001601f8185000903ae0528d651b8200242e0800f0a3208d43848e6b0f721b6c2a984fb01be32e40c2800281bf00a46dd8009001e00049ef94451b7e33a42ef8f0d29fa1ae4a4c40a580a600a46dd8dc101d6370c28c81d7024e54047f788d1014a061465c80df1b7e126c09e40df9fde00a4a8088d1014a061465c800906c2156400084a7078e037c09983831c95037e16780090b82003c022804b19d236a403b944501821b54985873d0946419406f8dc6824f03ac6e18dc10a3204dc0148dbb001217040078d8d0bc6049c65c818f009a1b6c3c0855309f604b40258bc8824f00fc22c89ad12b60852075c137005200240f391a70ad64604a6c8dbd11e2156405280eb031e00fc10a40eb805236ec00485c10bb206146df873519710296097812d009639a2026c02f298d00b61dd81fa805301346e080090b82003c00083e90052079465c845500e639b4052818109f6352c0af80eb1b7e178c0a18553135a1ec44fc85a70dfe536401640eb83ca32e422a8dc107d2013400080730302352c0af8029014a00240758ce91cda36341078127001e38f40e992df205e175c2d7840529b20d846b281b520d107960758ce9001e2f320e9c451094e000426941bb801e370422390a081d7370400795591b7e03ac65c80cd088e31dc0dd40eb809a00a400094fd08aa01cc41380a480530fa46e080090b82003c00080eb01e603d46a58d65039e00a46748f0d29fa55646df815b02be0504384879f037632e473685e329ba4e120ddd5591b7e0004a7e8dc100121704066844700dd056e007843908aa32e406681ba805303cc6a580f51aca073c03c805300360fa46e0800f0002056c21c845508a6) (ReplayFast.packedGroup 6 0x13e0058ce91b8636fc000807f1f8a0ea2023cdc1000610e421d910f1b7600f67d7818a8017000c68c81b9001500d63c8814d22f500b684e80010cb6193c6db87e51b8d004e05b8dbf19720334028800101aa36e40ea8295011e3dbca598db4800b00d4674802d007a004c6e1809d1aca37040018d19001e000404a84810906445c6df8dbb0876170c27f80470aa6155c28b85190d2600146a5853d1caa06cc6c640478b86126c21d80031a3203bc00787b30f621ed477b86ff0f363e44a0884bf0366352c0698d8d1f9e36da016c0131b8600d4674846300be02b405f40138006346404e8d6501de00d46748dc10002011c2408483090a36fc6dd804f002632e406686f7036636340f09165031a149401680d68027011c01a8ce9090612041f7808d1b7e17ec22d8012811b011c01a8ce9090236fc77d828b0119013e01a8ce9008e120c6dd84811b7e000404980031a32370427f80390876003c01e8cb902d64f7a023c03519d2000404c80031a32013c6dd8039095e02746b2803519d237040078001014a006401e804708f632e46d485590886504c6c69083059e0a8c6da822d053a1d0436c93df00ba02fe05f8dbe814b00d467480010129013e01a804f19d1027601a8ce9010a00040528dbf013a370c257856d03ce02f48d381ad002a040404990171f8a0b9c1d4409f9e8e36d204ec09d006a33a423180a51b7e02b46e080031a32003c7fc84831b76445c27f843b143201c448e409d806a33a423180a51b7e02b46e085c30936000c68c8ff9090636ec01c84ff0876027425f879b0f06100204ec0a51b7e370401a8ce908c602b47fc84831b7610ec0018d1900723c5c2e1849b0326003c04f809d01a2034c6c68db702860adc77d8d4b1b6a36a428c822d1716138c34e40ad9972033402f40a5806a33a42318001090202946e180ad0ad23fe48c68cb900be032c0648db71b1a0f441608e4b237502b601a940519d102962b69404806b37040018d19006200d46c680c3037204dc0058dc3014a35942b68e3f1b7613fca048d4b02ca17048ba40a5806a363409b8dc3000634640dc800b1b8203bc0e380a503d6031c37c951d015a36ec3938e3f0e2a1582063c72901d500d623180c7026a370c0f08001210612bc65c8dc1010a000c1f780351aca15b471481ab035a502400a8101055e06343af8104806b03040018d19036e16a407480351b75031e6e080031a32003c00083ef01be36ec27f80c708b238f4721812d027a145c6a581591aca453c7ca826a82b302140ed8f1102b22e4c1579188818f037c25680871b82000c68c8dbf001606dc6b281db0286352c0b480c71b8643dc2b694ed0b75031e063849b0a3204a20b4c3ef095a398c7378159234e06bc0d5415990f2398c042801f002a056206fc3ef010a000c68c80df08aa010c0058e6310f206dc6b289fb003e05660808796828b09446e1414383b650247308e5501f65104813413d83060004039907d008617e209bc0031a3200c46e0800f018607340dc85c51f7504b60018d191b8200047df847d1b7613fc23f83ef095a39bc7318463001e04b46e181af211a135c2e08135026e452c6c6413781f6078c72585df030649cc0ce41359972030402f412d8ab2000c68c800f0a4a15b46a58d65039e440205fc48128ce115c22c8cb9019602fc6db405f9b8236f40018d19197200ac007805f1b7e111c2e1849b01173ec402e4089800634640ee81e30bc2363202fcdc119720004252805f09aa003c044405f9b8232e4007805f0113120423e8ce91b76110c850405f8b8212942c38dc1010a000c68c8cb90056003c000805b0daa1b6c37f87812822352c0448dbb088613fc2a985570a2e39341f794cb286615646e280ff20c2359402f857305361abc97d82111b19022600084511af100362258dc0801702240058dbf051604b2005cda900063464006800b1b7e031c0188fa8811332e40078fac801b00340018d190062003c0458035026a022465c41359b7e0034045845510f218848f0812d82b23712093c3eb22aa3932045cdc1001a36fc06380031a3200c4007808b0dc61be408e8127197204b4099c445026a3712096c00d001e000c68c80311b7e37046de81271972031c04586e90f3e126425f85c31b860fa422a93852542473a093c447011100366df8dbb001a047e21d8dc0801b36fc6dd800f000634646e091a90dc61be406384ff1f220034a1e40e980063464018800f0111013e0008cc0806b10e40018879006a047c6e08cb901be36fc31084451b8900d621c8e630a2e21e41f580850006346400780011b8600d46b2804f024e11f424180431b7e33a40398031036e031c04586e313f61c0c0a580e8806b10e41f58e63000204b47268569006a35e46df4035897210e400180351dd6010c210412d8872398c28b8879095a0fac042847d090636fc67480c7093604a46a580fb13f504a603b80031a32003c00080ed03ae3c3c9c382cf0e020f1c37091511b19049e65c811f0872013c23e8034809f0fac72691830842013c5e4411f8872398c0008dc1088e36fc71f847d0ada447c268411b800634649f094610e0103e6001811b1a3102b60018d19036603bc0078dc1015a3e4465c80df1b7503ae0008f13094a000c68c87171f0a03ac6db8f6f05ce54aa075c0031a3203bc0e38717033e)) (q (ReplayFast.packedGroup 6 0x36e46e380111eea4bdc395808100fe170466d8208809f00f46a580471b6e0b3c041804f1b8e0b846dc81e91ebd013e0028dbd000e127c0018d191e5a4bdc0f185c11aca06cc032404780020b5416882d71b7236d46e380831ee900f60028dbd003236ec1f180031a32001c24f93e10e021e4400284671b7900c673586db01f100660278d4b0006346402393e10e061ca400c800f007a0284a9085c1006210e408d8ce90912133a01ec007009e352c02380031a3203b40028dbd093e073403e800f007a3c3a027c019009e32e40298d650102078c02f8dc080c7020400082cf017a12ac6e382e105ba0d2c6dc405f80a200146de8007093e073403e800f0002171425381a503a1014e65c80031a3200146de897d000d013e00c80051b7a001c24f80031a3237042e28047009e01ac6b2404f806210e404080fb094e0fa46688e471cde14849ee91e0808f145c66840319b82006400381cd001e17140188209007b030c07340318e4e1b8401e80031a32001c0e680190b8a00c48028cb8807b000c68c915119d100c601594c71e523e2200cc0031a3206e4073400783de00146de80031a32370c6e08007093212846df8dc7003200c465c802b298e1b5437f803d1b7611447d783e91a96057c9f0403d83de370c0028dbd000e12646df84a11b8e00646e080031a3200c465c802b298e1b5c39784ff00c500c60f78dc3000a36f400384991b7e12846e380191b82000c68c8459007a36ec27f801b03d614947db8fa50de2395c010910d1b8a30cc07f81608037000c68c8dc109fe07bc0078d4b031603b48878fb519d100666e08003000210e41c98cb9007a36ec2208dc50de245e42928019031601ca003cdc11b8607bc0188dc7000e0e4c65c801b1b7e002c0238ce8803700c46e38dc1000e0e4c65c84391b8607bc001801b1b7600f601e8e40803700c46e38dc1000e0e4c65c8439009e370c2208dc5011a1bc467485170a4a046c6a540078062371c0278db9039637046e180051b7a01f40018d190002001c65c802b0192531c05686d70db60b549f486e10e5636dc125805f0036079c67485c91aca0adc6df81b30b523c646dd40078062371c0278db91b82370c0f780051b7a000c68c800100de001c03693e90496079c0f58d65031603bc0d980531c8236ec1f1951d05d61e1c37e4053800634646e180311b8e00040278db900de001c03693e90496079c6b281b301de072c6e081ef1b7e002c77c8ce9013236ea003cdc11b8607bc0018d1900a6001c6a5809d001633a404c8dbb09fe025204ec0531a9614946e080031a32503c22c8fa51b76443427f88cc80df034406180cf1b7e33a46db828d050e55642fd406d9b8600c46e384b7009e36e40e58dc1000a36f403e80031a32000437686f30dc21b2c02f8ce900fe01b40d98d6503ce02f4174873f1b6d01b60e580051b7a01f43c787250dde1e0c0078f9300da3e842e08db71b7e4bdc22e806f1b75017e001831e8063013c6dc81cb1b82370c0f780051b7a01f40018d1905c2017c6dd809d19d200c4061800b016e02b465c80a51c8102b602880ac816f000c68c809d19d206e4061805f1b76013c6dc82e1039637046e180051b7a01f421c80b71972014437789e31f5e352a05bc439013a33a4005800300be36ec6e181ef0002010c03980a5a81e062a04ec05f1b7637046e181ef014a02dc65c8047013902de000844728ba36fa052c04f1b720b840e58dc1000a36f403e80031a32029465c805100560324056ceed298d029602f8dbb1b8607bc0018098813b55646df409988aa3ebc560405f809e36e417081cb1b8200146de807d0006346400784ff009a32e402f8053000e352c7da8ce9011a02560028dbd07c6000c68c8039001e0fe43bf87850efa1bec235811d0ab206cc047d2111ac902361fa8dc1087611046df808d1b89017e0028dbd00fa37040278db903960b840268cb907ea000c68c805f087611046df8dc5011a33a406194610dd9023621c8db91b82370c0f780030916443c1468515031636dc1ea85251f6e0f04312839c80bf00146de807d1b82013c6dc81cb05c2013465c83f500be033c6db828d050e17ea037c0051b7a0f8c00180e280bf00146de807d03960b841f180031a3213fc01c86ef0f060fe2026c05108860324776804c809f37040028dbd0006346402f8dbb007213fc1f1804f1972110c894804c809f000c68c8dc100be36ec27f8dc3001e00040278dc71cbe3f1467480811f6a03bc6b2404f8006346402f8dbb0072370c0f68001009e12a48398db503de0b740378fc7010201fc6b28b6319d2202c272406f800a36f46da8dbb1b6e01bc1458da920c61d1c3ca94b480df36dc3288dc480bf370c000804f00be32e40378dc5213a3f147e38dc70ca236da037c45d03da000425490731b6a0a2c1468da91b6e08b40018d1900021b9c3b78ce880bf370c0f68001009e12a48398db51b8200146de807d0006346400780c900be0e4c6e38cd1281e0b7428b937b1a95017e06480031a3200ac0278dc1298e1b5c37095591ffe33a2027cdc11b8600146de80031a32003c0008dbf001603442e48ce900fe3f146e3804f197200ac0048447298e36ec36a86dd0ca6012439e879f1b6e01bc04b82bf1b6a36a411694c4809f370c6df800b19d2000403f8fc51b8e013c146864f1b89) (q (ReplayFast.packedGroup 6 0x48ea009c95509de50bc0c98cf90b0e004c3b4880716f62504621892a802740bc2778cf90b0e50bc0c984750f9a1c844a787371226173c31b81be80231d74178400781fe001a007c5ed0bfd00364bf8ab6801706647984009872a0eda003c3b71e761fdc3bd9248800b0e3c62e83b6800709bc19b4001801e002c65c80010872000c68c802b001236ec2288dbf019a017436e879f000a36f424c84531b8a37040038d8d097e170c6e181e1005900260008439000634640058cb90056003c41280031a32370427f800b197200146de83e3000200ac21c91268003002c65c80011b7602ac004800f000600048218d191b76370427f8987001606340a5814f000a36f40068dc3093e0f8c65c802b07f21dfc3be846b20ee15640d58d64801b00240008dbb001632e40018d19001e149428f818d1b82144427f8443130d00260038d8d001236fc008800d028900460008dbb001602ac65c400d800634640058cb90056003c03080051b7a127c006842f004200046dd83e3000e363436a877d08d641dc2ac93c51ac900260028dbd000236ec0058cb9001e10fc9ef80090daa1b5c2e0877d006a45ec0f88dc2801b00046dd800b197200146de800f094e12cc6df8dc3087e4f7c00489ad0daa16242664001801632e41f480010a2e33442178dbf092e12cc6e18dc1088e004a000c0111b7e00146de800d25ce371c250800b1972370422380011b86004e2e180188003002c00d8013000e3634001800103c214940c6821e803700446df800b197200cc4d64013802236fc0028dbd001a4b9c6e384a10b82002c65c80330031004600084a709a600040148ce919a2129c0028dbd001a4b9c6e384a10006346424380111a963ebc2908dc30ae2135c2e0808f01de06dc0324011800200a467484a7000a36f400692e71b8e128400980111b85004e0058cb90182000c68c802b001e075c09493871aca1c040db87e8801b002c65c80011b8a004c6df801b1a9600a4674800d00063464076909d001632e400794450daa1bfc0a0945b03ae36e46e18fc7052900a624482e28037391c253909d07d2000c68c800b197200ac0038d8d000a36f403e800f000207747d78f7d1b860b3c24f801b1b7207649c88f2d1b6e032c7a8401b894e4274005800701aa3632009cdc5000e36340098d4b03ba00ba009c00f001632e46e284490006346401580cd00ba1b5437f86d9097242740038d8d00024e1c13581d71aca370c2598013078d002e005801b00524b9c146803e8017370400d8dbf000a36f40018d191b7600e41f1843b09fe0fe4005877e803711640038d8d0036334472380431c82060c310928f213a1e5c12894228037370422c84a7000e363400280031a32003c6dd84ff0036352c0ee81831caa3ef488793811fe233a448e9211036e359200dcdc11b7611640028dbd07c6000c68c84ff00720ffc0018d19000e36343bf86ff2822051200cc0031a32003c01580cd0115004600382511b19002e3be94b6800f004400d8dbb0032001c6df85c70b0e07bc0058051197237042f18133119d002e00380111b7e171c06880051b7a127c0e6807d0006346400780310dde1bb47c987031e3e06cc6b28011003636ec6df83e90016352c01e864b1b8d002e0008011001633a400d8dbb0092024c03f80fb242217a401282a506c20dcc114809e806300440058ce9003636ec024801900fe001c2c38001059e00c46a5804d1b8e0b5c0238db6809b0fa42dc92e7096a4aa434680bd0a4253ec33789c502a617d4193823b065500c6008800b19d2006c6dd80031a3200c46db80471b8e00f438086c722d63bec6da82651b5100f60018d19003636ec00c803c808f0b3c008800b19d2006c6dd804900020b8416e8db91b6a025c15b848d07960c2a018c0111b7e194c0188dc6807b4f8428b882a8063006c6dd80111b7e196c1b7401b803200440058ce9000e36fc2e380051b7a127c0e680031a32003c1f180091972047c1dd803907ea034425f879b0f3a1e0c39583f90412045c1f28b108033001c0088dbf0b8e03440028dbd093e000c68c8439003236ec01c83e3097e1e6c3c194071b810066008800b19d2001c6df85c70002056c6604011802200146de80191b76001c24f81cd00fa000c68c8dc1009a32e40188d65007a156402392110035011e0028dbd00fa00646dd8007093e0734008804d01c900f60028dbd00fa00646dd8007093e07340088dc1009a32e422c8dc1000634640028dbd000e00646dd80311aca01f424f81cd0022013465c83e3003600f44ee94cf0f8d00f628b9061094e3e9421a83f124a217a2018c0ef03661574a8e914d2819004600c8dbb000e161c0028dbd0006346400082cf0022145c0188cb908b2129c7d28435003a0fc405e8dc10036443495084ff03c635942bc855d18de31ea018c2cf000e00c402384390006346400084a71b82504484e8d4b007a02f2023c01900ae011a01ec0051b7a078ca0b80888023028400c8011197200f4023ccb91b76001c0f780031a32003c6e081910b8a13fc221898d2702261a01ec0031a3200646dd8039000e003c21c805d0db61e046e085c520e1004622c803d1a96000c68c801101de35940f180630bd1004601e8d4b008e36dc1438da90146028400c8dbb000e07340028dbd000634640078001009e36d49f482dd045a) (ReplayFast.packedGroup 6 0x2f9c4528be280cb019406385170186028c5f080c9897a14cc01e81548147433405140c3818e030c23280c918a2465c6ea8bf68193031c065846501923cd4404877b232e0da45f840c988ca0e7c1ca8b7715e62fc2063c1570192030c12080cb018e314a065c5910cfa14ac06587d310064912065c7a32a823a0a064c15711ca0d842c885c10146309c584853305be172c1cf83950fa62dfc5fc87530f7a1a3c12d8f49163e31849e9834318a5031e0618361230e031c7a487bf0fde03449538240818f16440638c6101fe1b02061c63d25ea200c40287bd0fde3d24068851b018631848c38c52818718f497a88070f9a146c404877b0b22465c2328bf1072a4952051c5910cfa032c0518c250c7a4874a9b8c2701822f82051c0cb01860d842c8867d1d1612f4051853305be238412085cb073e0e543e98b7d17ee1d4c345825b163a0d0c9e98c508187032c06480c2819728a40518a16819316440cc8f491e721ef431e87d3184a12f406540c78b222de45dd839f1d6e201440387ef0f9a03340688c61018e0322068c67d0a6a0cec34a40cd98424cd4065c5330b9503262e085170b6a119472c8c4d076a46ba063c61d0c52030e62f8c21014714cc05140c18c563962056c2970c3a1e2a04ac003170a24ba001c9730006025407f861b12ae00e417e83bb09b2091400982671e6d02564b9892f0776030c06087eb1c5a1fb43d1800312da25d44088bc9018e09144b892f5008a025405640c7800625b44b992a7218e25ac1338830818725a401c897301821fac71689751022030c4b7827d125d030e4b9800312da14e406087eb0f5638b43f687bd12ea16649568ec70c7625c431984631fb2273c4b54003800625a2060c9751e7625ca001c9730006184c41a861b0071000e1dd94eb00a225d44b980131e761fb43a98002815b3cec3f68753015902fe33080bd81fe1a5a05bc6791d1e1fbc93183b90d2d02b60099347000500e601c80ad131e20544c289330592259c48c80b7130e49746bf802d131a26b4817898a816f477c19680470b0a106406c40ad970a24ca055c39f25c9029617b8f44814712f4669409f8732153c4848adf0a39027633c92ec809742740254099a13a101a04bd2171801025620982d88127160c0cb4047a782011a047d3c119a9023632194d2811750a47f9408988322eba039c10d252d01ae031800f99c601ac84e8073001e02241648aa081130224550909d04b2012c4f74089a3a62a82007d09d064202345e4825904be093c19789ad1546003c2f986210111003e0d88bc9048a03fc84e8321065e26b433b86970fda1d4c198831506260cdc3fb877b0fd638b43f987cb07a6022c0c48845108e2a2c54f8933227218f48448111040207642cf800f0735023684e8321011a26b4348935d21fa240460a85f9083a47e2046c51718020222045d33d1532496c4e040898a2e292a039d09d00d6338c190808921ca26b403980ff0cee1a5c5e487ed048a097c12787531c4a0cdc0838fa71792096455881571555022684e81b10642022431094dd175a300480583068113022484e8321149643f44808bc88113427400f801526ba470451a82db10ee3a042f985f9099e0a246fd86591bb901ae671806a810318ac947868b213a2e142fa85f3005e18245ce88ef07d632aa01dc03b23c101fe0288f3280e72a84a3a8c2680d7052403780ff12fe29f4035824523c224843f58e2d15462a2c9a28a9e80df2a8413d8c2680db5374120406ba68e2a8a033cc4518962ecc50f8bed00cb07fc505406380c64734537406396ea222c309862b16e63cec3f687eb0ea638b45b489e900c609145378a9b04fa37445a48b6d005a2daa031c9e911160cdc083811716d6011c537406181fe3cea02fcbf3001901764bf8a6680af066474e905480a7014c59d94dd14cd014e029861500ae2cf2029c5fd160621d459f867b00ae2cf45a187ed0fd61fdc3b28e2d0eb61dec0298ae32456465431d864100ba01149c18f451c424f8c0e680cf045d017680d8a6680a717f402b8b3d16861fac716805280af2e145334053967e4224533838f194e188a028c2451791013e2b59472809b0c0c8b6404b80422a6a024c89919b1011e2c28a00808b2f2412c8a848087186ca34403d8c76124201cc3bb002500d651982b28027004c4a3841923a624aa009c94712922554009894b0cfa00e44a9803510021a543f687a3096203144954039802625244aa80450072251499d8583008625443d7894b12aa25349ad835d1d8d00e62c18ee1098e1044504401380720b0c01c8013234a08ca009c03900260b0c4a24013901e004c164892a802700e44a48955128224ac013891315fa253c25e803d129a23140098942807b31ac2c692348073254c0238039007a2554339894524321fb43d18035129240bc4a6806722c60fd42fc82591269011e01c894512aa19cc4a78e8b0b0e163438c894c808b25244a581510cfa50e44a78039128a12f4745886712a62544021c9470c3a25144a593af0be625241fa8b39129e2c844aa403f8826160481d804b01b100f64a28539047e53ac4a54039928e551449540358c3618544a2921712a100ce1d08336806326c463d8547188100be9c585f4805b0664121402b88ba45ba014c25915350086a70825304c60ca423c80248037137c3824019808a))))) (q (q (q (ReplayFast.packedGroup 6 0x6403080bd1c462202039c0210032014e02987650ea6001403c807280a7014c05e407797921c7404d807900ee036204dc4fb01ce01f65e48245077600843a98019107a498c19880bf107d01ce0398977234603ba039c86124c6221a029c7650ea601e403d866106d60cc443040218776008403e883c8043008403e80730fd638b438e8005077e0eec04d80d500a5026e1548005077e0064068886f110219dc85e838f0732329c42f4021877601f43b2800500f201ec010407d8eca468c03e8841013601f403980e5048a3742072c765234613ec3a98337020e03e204dc07d0eca468c44d407d80e61ef43a980e501362f2412283370662041c332856700f201f4075409b81d203940398bc900321d4c1229263082620fc9488847109e14e404d801901fe17c403b8d0081d301cc20c80730ea603a41228337020e27d403a858506be144a075c56510a103a66e8807281cb1d4c0398a9b048a0cdc1988107061a011c06fc04b249901ce3b2807501d201cc46b80df0592227a06fd1a301c901ce3f58e2d00e503664359029105d01ce03e80790f7a401c0748765003201d41dd80df01ce2a6c03980d904fa220206fc3bb10d6236c8d180de81cf094c13183bb00ea0b2403980e705b63a346678307191903a6426805700f21c7403b80e88043218482a8880800b006401080eb0d2e186c30a823d29ba211c010801901d61a5c30a823d084e006407580210d2e50ac30a823d242e2364075802100321a6405e80051c5614d42978817134e0032075c0190ce603ac07140ef8776217a075c0190ce619e444a80eb000a006433981b1115903ae03c807b23d6091400c867501dd03663b2871d00f201dc8d180ea80e71ef43b2807900fa01cc07d91a301b103ee3de8765113e468c03940efa3c208f206cd007114101ce03c807d01b1008600280730041039e3b2807900f603ec42f831710c1008607387eb1c5a01d41dd80ef0c76008442f888101562184164886a8043039c3f680fb0ea601d41648a9b00420914957924c81f71d948d18753110e03de028926281df039c3f6876501ee1fb43b291a30e3a01e403b80ef20520704083901b01f3226c023889e81ef0eec03c807b10be220480d836d10c103be80d882881d740a441440e7907e039c5e440e9a052207a073c7ed0f7a1d4c03c807d048a039c4289007109a212407486bf10ba413442a40e98b0a383c931883c81cf1fac7168849003244c42bf94df0c760bbc83f810325d6217206cc86d200e21c2039c149000b210c06c8019119601cc0028ca680e7039c3f6876500e5039e00c80d900c2232a06cc0d910860cb4444801900ea02dc3b380e706fa22d2039c3bb01cd0066039801901d2210a00cc0e90032015e1dd883c803303ac0748073065a03bc42a81ff00ae2034110810d00f201dc6728d5f0032344202bc0eb01d203bc42a900f0e421de40ff8057107e433c42e405780ae03a407580ef10aa403c38d8f232346210439087790e461f6c0ff943b06420f14423838f097a228c2e88533109d03be02b80ed8c5639e2075c81f01d32e1402b40e790ca468c44b40e5877621b2071c3bb1101037e025889a81af0984a1b405790b2015c3ea88e280af216441b8073118e01e403b88fd01be403c48281c1020e01d403e807b01ae23ac859918b11e6136c275890f00ae3ce4453863b083630ea06bc83700e601e403b80df0382041c03a807d200e40a43e1887d0ed61b2406b88e306fa229a06fc07300f201f438d8e99200e159442c88eb09c2037c47980d11209037e03c807d209a243a06cc3bb10c901ce060885900e61db447140738182037c06c80c111fa01cc475807700f201f480387c30e4640a441b40d7a346037a039c0c1121e036406b80c100e6206c18e887d11fa01e403e904d0b1a1f0c3e0876b100e468c45381b1112619fc359863b20362162039c3bb01ae036406088fd10fa243c03c807d209a1f0c3918073106d0366060883701b2037e1dd887c81b3216406f80d911d5037e03c807720521c6c79191a3114e310c47140d991c6310c4ec40d78182241206ad00f10410346013899512b642cc9b094eb081a032c19480f7024247dc0918166819742741138b230049021665f8af681074394191832501a2020c04283ef0049020e06590e50c72020c0688323064a0094a12842b1719032e06890e5064a0eec09580ca81a7021481c40d1a1ea032e8ee80ca819b18d42ad86388197427487283230fce442a033c51707ce164403340c989d23d82063c54d097a265a061c0fd23ed02b62998ca8814713b427582271791019e2c48a4880cb0194488893103fe24ea032c20303f226fa01ec2b512f100e603285430a2e03242c8867d0a2e00e4401803d0d6500e603280a3072a055c3a987bd1e9200e49e98f33048a37440638be280731ef47a4806501460e540ab85910cfa019c01c85370fa238b4359863b015a096c8988b0e815b44c45f34067872a0d842e080ad00ce2f9c4598115118608dc19e8beb17c618f428d40a382ae164433e8f351006201c3a9876504e61f34051929905be33ec25e80c3015a0eec57d40ad86c2096c58a8b0f118a02b2061d3ed03663af2051cf3510121dec40182730ea6055c295853306d2028c12d80c3018f30b461988c51531030e6e88419048a23447998b0e8147) (ReplayFast.packedGroup 6 0x1de4bf80768203186c0804079979209141dd8b1928d22de203bc3bb022a01dc5328a75138e2ad4187927f00f224e4554861b1346001203bc077000a186c08e80e714ea271c5ec8ab480ef01dc48b8411155104561dd8123000a50ac08a8a748247186c03bc0770239045603a8a64820350ac00240c38b06544a04ec39f068901be3a887531c5a1dd43dd86b480d71854aa34063884e0012007cc53163e28ac2838bbe800b0eec00280c100c601bc007800500d64cc45b8406b80de2fac0618c31013a01ac0078005143a045c06b91a51359035e1cc830f09ba0ccc3a887570c321e9c28140c3813a01ac002800f0d7601bc06186690ce21a2c8c58b71020e0e6475487510ea638b43ba86b7078a161c0f78d428187001482c800e813b001400786bb233601bc624406b80de2c4c031c0051672003e037806b00c60eec0078b1280d7018c1dd8341000a1824035886880c7001406190cd00c62fa45038b5917de030c0028687286e02745cf80390e9e26b45f384ef251a399c1dd832b020250bc5f0409d80c622cc545837d17c1018e1dd8063162e311c0618a2116ea0c3c46a83bf000a07fc5518c29286e0b2412281150ea9018e061809d000a018c06b8a6e813b030c002809d286e091408783bb14b9043e756864d2509030e0378005170a2a7a03ec58100f901be037809d970a0012037c06f154618f45518005077618ac52e806b05723ab2037c00501822a2a004d345124a2022002c005068201ac00283bb14ba048c58b800902922bea004caeb00de02243f58e2d00124d1431d92b11625001603783bb0186018c33c813305fa1a5c3f687eb0fee1d947168129013a2a8c8a18004813b01bc1dd80c300c604b409982fd0cf21a5c3f687650fd638b40948667020e1d6c1df8a9b022a043c8168a9d013904ce122825914ba2a8ca348ead0ca24a12096c06f179209141dd806304b22974a348613275e2a5a061c06f0776018c33c812d0d2e1a643098615239a2a2c54f8a97239a42744e78283267e070c99e868d0186302c862412d8776018c3f687531792091412c8c668253297458b812315d61d240554123a13a0b24585412184be2f2208fc2450776012e0258a5e81fb172c07e8fd881cf1514073411d8776299208dc0890fda1d4c075cbc9048a03aa088c2c901bd0416a348a708207184c41a861b126d03f625d879281f72e842f940f9a56e17ca075c0eb14bd03be89b8a5e80cf019c1f38b9b1481033e2ba8b4680c7018c56d4005a45646542518399061e1dec3ac86d107860f149318e87019e073400240bd951e09dc05e863d180d02f605e80e901de020460240bd951e03a419080ef180a1a2c45c80bc81df301c07483b7071e03bc1909017151d03be5d18c0701d203fc1dd8aff00a24d1a074ca8f016e2e1460240b7951e02dc6018b5d1172301c8548ba305922fc205bd4dd151d00ee05b803b06421a3c3998492817b0e14154821729c20b2466f8366807702dc05e80890fda1d4c07480ef007627f2077c09701d202f404487ed0f461d4c5e482451e662edc5dc8e8307ea2f241228f3323a629fa074c0bd17925374077858501d103be04487ed0ea60914075cf3314fd03a605b80bd01121fb43a98bc9048a0cdc083939f0925038e41d8621003a4eaa05ec3bb012e537452f40a38b324ab460e8e1c811303fc34d8f3b01c6022419f80bd0cea19dc648921718b5022605e80ff1e7619dc0718ac5017a19d407f8f3b0cee038c64888f70d36022405192a711e22ff2071c0e329d6038c04180ff1e762ac2073c54b0019038e4bf80e281cb4d7411340e3817a19d407f8f3b15a603fc34d8f3b157a15142138aa281b303548af4005800a09b206ac0050d8502fe00286c4816f4ac434784250c1a4ddc84e89fa813708642e98883095227ca03eccc90336143a03dcab5138e01e608b86b080ef29d403ac05128d101ce95f8411163101b608b833719123c82030c97f1599015e08983ec80a702bc322843109a61814596404b9e6e29c2010d0ab066d006633f91b88007014c1dd801300320254025824500064bc419a87570f4e249c4d281f31cfe26c44d5893d09de26641318253285e33742af810104b9000e4cc89270032025400189810776004c20c8e8d1362066401087511d323c8c8098299127a18e43838463136a41344dc40218776012c122801300320082025c04b00a726d4001898113321db449e404b8bf20fd449383bb0026006404a83110b8226648f18dd125a625944d240219e660252001c9b9004200640014021927a0eec0098927124a20249a2806c8033207449e82c91331001600c80210fda0014030885d003200843f68005017a19d411e867701fe1a6c03088f5010623b42a2842711a50016002801900a600843f686790d2e186c42e940111a5001600c800500a600843f686790d2e0bf4122804b10060e64915863b0ca2406c7d1805680a7012c014883e8097012c45680e300f6006400288951c4202dc3b3404b80421fb400c804b1e7601e403d8005003219cc8db80210eea19447a2404b80421fb400c8005110e3cec401922b0eea1944991402187760144010801900a601cc04d888d0ea601dc04d807500e601f401080190cf21a5c309804b275230ea03ac86d24c6223a039c073013601f400283bf00ea0df204dc0210ea6)) (q (ReplayFast.packedGroup 6 0x4401786ac80fb1afc1ea90e91dd101de1dd807700fa021c5e485810102107c4c84087a9e22ec2040cbc9011e01f40408087208a0332043d09d0b0208e43414081811e2f244bf80770776020412281071e3619c40774081811e01dc5e483bb000a15440098081048a096408240818c36001203ecbc904b2023c5eb808f00f7047c5e4407780ee4f041a34077a13a2f2403b840d02422d9403c84150d3e049c7ab8639057a11344bf907e80f339bc305839080ef04845e480770b02143446884eb213a033411c818880ef2f2400284cf04b228448f84075866e4a6c3ac85510fee3cec4b140738f16537c89882b105b61802036c57f000d01ae33086730cf20cc4573405f81ce1a6c3f6875314ce498c02f89f080cf19cc34a87eb1c5a427481284f709ea27ec3c540618146001a02cc6730cf22d9a02bc5d303d64312023c5ab0346033a017c6a900b2015c9d486a70bea4274480802f0d1a4d34775402f8bea00bc354805900ae4ea461b928f213a24045a986a90d4e42741938bc124a6069c9cc804680b300bc2fa909d113211d4556928f06f60b6c2f74057805e3e5c2f9404786f630e43c48885032900d630b8004806315340024011819a00d4156907e800f004401880ed000e2b2a018c075000e09ec6304007808e001c02c808900c2271c01f838f072a329c4ff400780b20224003803100c216b402b88e7178a0c840888ab480af03fc02b800680b303fc003803100ee283c05e805780a201b2023c007006201dc0238a0f016e2d7c08b86670c2647345484047808e29d4003803100c20c3c3ae807a808f0184644804707320e540148b4e808f00fc31f8696807f1fac3fb8e2d0ef6492448d400780c20eec03b8b01000e2b841cc806b008d001e1dd8077160221cc030800714ca0e5458c82c915e100c601f9475007e2f2412980310022264c46e807c807f2aa40188827127100c600883bb02c600c40028057007e2f2202bc05700e6016493f8c4c80b301cc08e80571912019c518854900b1019e039811d00ce004402b803100c200140fb927f252a2e0c208808929da1fb4043924680e700c400283bb00e5019e03b8a0f07762c04086803100ae0044644800502c62f24122803f226e152405e40578062001403b805700f2019c31488351519019e033803100f2015c00280110c5250643458a7480cf02040fb8031000a004402b8ee100c20eec94a839900cd02064e380798062001402b86292399015e56580b3006301e402b803104b22b2a018c07900ae00c46e88c6080af020402b810d0aa2322402cc051226d015e1dd897f14c900c604080790776058c03b822b00622c0459b8b2503ee32242a8919d0d3201843f687f527ce48dc38e870f171205e40e780f1275a0682018c16301020eec1158077013e0fd40188c890aa2018476093cd0fda1e8c9f280bd178a07dc0308ec10fee1dec1e2838f13be2e0c3f6871d1712064c8888ab48063027c1fa816301020eec115812f00f210e403b8c0f006231ec0fb927700ae141c9f2830f062a1c2c3d481790e462e240e781a10e2e1c0c0a385171a26197402c409f80f2027c8e98aca813f15440b18081077608ac6448291226d02065e48259138d01e600891a500f201dc21c81630716004203ccb39002101662a380570e1604340be805902f205ec21c90c9215a49a409c813b0f520c4c391953303421c5c05f83e1085d01d63158e790021019e05a8b348023018404f801100ee01d45d283bb1602283c01c8c0900ce303c92e80bd077653ac080897f023601e2033c07700222e14548401180c200441dd89db00ea2bc404f81ff072a02d4023cb3529ba2992008c09f00ea01dc00889ff00c2011c5238081076a55341ca80670b6a37ba040c075013e00440238081148d011e03a809f002227fc030839500d640245228a3b008e152c0314047872a38c43e7864d0d99004603081ff015a011c5ea8a83002249740ab8b4f178a020c5e7404786220e542648755048a0bf41788acb008e3182056c1ff015a0c441ca800909921d5408b8245286e31e46e88c5e815b2e14541409f8776017403b8075008a30345218061013e2e3c00485ad192a022434792b5192d027e0308925101248ac31d8635053219343b14075826604a4074807500ee0eec0918b0100c20e640638013013e0014056954d165d027e03b83bb160218bc8928b2f013e224459240c780ee0eec580839903fe4a1c94480b5165e1de459a87cd018e018a091c06101d204a403a80770c56048c0148a9082470c3c0ff839905721d52074c123025901d6094812300ee0eec09a8b01181e2d7c606925d01d2040403a413580c204b409a8029159504d6008813380522b1a008c39903fe0042096c02914e904a601489c68247048c4e388330251048e03b8321024622ec0888a908247048c56388f902530c84088412382460184190812903fe2b2c429812d071e02d43048ac8825b1a2c19086a10d520de41ac41238642048c094d4830221048e1dd8a6500c22b1c4e3925d02ae2ad49488abe823b04340898a3080ef052403b411584d2034a03bc07701822b2c060807718c2030403b8b91148e0eec59b804700c219fc08a4047820e045c0238c7a822b03041dd8077166e2e4418788ff05922f541cf8115053218d431d921b066504561cf89d1166d) (ReplayFast.packedGroup 6 0x2c7a067c00b18b103360058bf8818f002c63240bf801628aa05bc00b149902d600589cc8167002c58340af80162bda056c00b15c9028e0058b2a8143002c5c3409f80162aea04cc00b159d02560058a948113002c56a40878016216a03fc00b172901d60058c6c80e7002c5ef406f8016324a035c00b1941019e0058c8480c7002c5df405f80162a1a02dc00b16a901660058bca80ab002c5a24051801629e2020c00b142500fe0058a028077002c52a402380162b0a00ec00b13c1006e0058a368023102c2fc400b80160074008800b011e006c190801d12fe002c5e4884b049e097c7129291060e292a00dc00b0036002c04780890fda1d4c4bf8022806713a4003402f864219ba011c3bb01d5007626c800a80371364008400b92fe1a4c00d801d001600fc4e9401d8016151400285430a82006c555400b803a2f241228f370015007600e80ff14e6007448b83f5003603fc01187570eb21e9c3fb93030a8229da011c01d05fa091448b83f501fe002c1dd806b06620cdc33281171156007407f801b0a8227c200ecbc9003a00bc04487ed0f461d4c00d800b048a008c04c92bf07ea0cc433283fd0a01008e122801d005e02243f687a30ea6002c002854500460fd48c940238016007401780330ce609140028545226e046408580890fda008c3d187530fd617cc07d80f904fe00048c9805509fa0fdc11880d501b21b5c05082d300b632ea019c02f01121fb43d187530036002c84e81211792091412783310cca0c3419788a9007614041fa92bf149500be55e801b001a2a9484e814900b2150c0908a8f072a0014073802f048a17e42fa8ccf10462a040398006803b29cc5e482450036002c4de811724ba0cdc9108b968037007400580331e761fb43a980f7003a00cc79d87ed0ea6006c005805117920104090909d048a093c198830d065e00ec55385830a861ffa020ca710a8600142a2804080a3002c00e80331e761fb43d1801b06fe26f4005801d00663cec3f687a300360dfc28b803b00a2001c3c589c280a3166490e89ca8067186c00285430d9d0076019800b00a2007400d8bc9048a3cdc93f8ab10b06048484e8a7b127e0c8402f803b0ffd007600d800b003a2f24122806316ae3cdca3485450a5e18540028bd3084e2f72031c01d179209140058f330eb21fdc028869900ea1a6c1b1861b00c5014600d8545000a00ce2a18ab0803b2a2404487ed0ea601fc005401b957a006c05e801d01862a9200ec01b017a005c5e48245077619cc00580330eb21fdc34b801d02062a9200ec67300160eec00d80bd002e2f2412280330eb21fdc34b891711de1afc01f801d0b9a086423e87108037006c028802f805e3b043f68753001654941988663061a00fc0028121213a2a04030832f00762acc57c8ab8805f002c5e482451e6e29ca00dc01b005e001401fc543154900be2a8853914e6014404487ed0ea6048484e800b1e660cc41868ab3065e017c03080948037002c1cc8bc9048a01ba005c97f00160524044802f07762fd452d803f072a2964190801b00c30ac49d2401b877629842a180050242427404487eb1c5a1fb43de802f00360cbc2c1803b14c62ef4030400b97ea048484e802f0776150c0028bc90c36093c79d87ed0fee1d943bd8a6114ae26ec2a2801b037a160c0338a5b000e544c0058a588067498c799803281030454319407d8e32001a037c67324c601bca344047854e537a00ac01508ea0b6c02382a10122103a02cc0ff076e47d431d805880f715c40034077a306001a03ac08915d1017e640832e80b344c400340538a5a0012025cb31021a28fa021c32101bd0106701804105162f22020cbc9048a00147018cc50be237d4020938f094e00741dd899f032208447258f81213a09c420284cb004e0abc0298634808300145e48e030be233146fa84a7003a058c26b80db18e500760088bc9048a0eec002801d0aa2151411f804312bd0076002861b003a00445e4824507760014020804b0d361fb43a98f3304b2016403a83810e96017c79b895e80eb3cdc5a6405f8d364a6c3fa87cd0fe61e3400684bd0ba205c422740598d361fb43a9806b250251a4496404b848a1a6c3f68753009619cc02c92811e6e2dda02cc2451e6e2572025cb8118aa48cc4cd4041979209645fa83bb1792004412c8a611792093c12f80050776004400e82590d36004c122909d005e19cc020801b0e96544c2608007126a3cf200dc67300ba006c74580070b0e31fa020c5830afe017c00d8006805f2f2412c83bb14d900765e482590039008e0898187226d0076002861b002200745e482450776008c05e805918ea296a011c011003a1a6c3f687530776008c55e893f14da4c1c53d40238022007434d8bc9048a1fac71683bb000a008c0178a7314ae01d4089892c805f51a48a1862114d1008e3398011003a2f2412283bb005e26cc1cc9455265a3f7c011402f94e6295c48a892c8047377c34d83c1007d0076349801115ae0012008cbc900ee004412c828b275e2f5c03d40119792093c5e480770082004400e909d0fc10076011801d0311004603b8bc90b0241f4a3780e10bd62f2403b82870b0241f4a37807d12c201041278e2501c2443c1dd808704b20a2c057849501f6004499680b112020914354837b25962b6407a8929135e012a008c38d09e6))) (q (q (ReplayFast.packedGroup 6 0x2a484e8043001e006c0038011816e0114027802d00d9003e021807500c602fc00780cc800f427402180070036160c012803f008200dc01d82590022478c2fa805522f218ca02ac39523c617e48158113059a1dd4052402589be477c021909d009e01cc06f8055070e18d431c94e908c611bc02c8025044e22bc8f183f520562f9441682c700b603ecaab8e4e80b3045c033920d00b1015684e804f022e137c8ef82a700aa118c0698067048a17e41fa850517ca01843d04067866e043c3a8806180b63a649ae924301d10156153909d009e477c319863b00aa00940628059822e137c2828be50f421ea402d8e2d0eb24d7419980e90cc24a9202ac40b08da0042003c58323be03ac05d86330c720a9c00380552a2e022c01240558b060214068807b05420244125404fa3be4f4c016875101d63c8c31c8299054e404c0c9800780aa001c04280248037010c03380bd00360164007c009001d011e02394e101aa0c9a021c0a9065a0064021804f003201d2027c015070a0aa400c8635011a033431d82451d5a0362017c027015203dc043804f064203bc87e802f09b601e419b82450bf201846704079a6ba009c04f80870eae1e9c28283f5120217e2027c0a9004e013c05a809f00a2022404a93ef07321d443a98e2d0eea4924915404f8106009c04480c300f203bc03e80eb00da02bc0598f830c722e34346804e8187027c07780c30a8602644e9804911f502b606d8117017d020e054802701ed01e603c80ad178e000a01ac6d3006901260938098804f01242fa8027226a0964064408182ea37ea024c0271dd6009c02485f120850126aa68027226a03bc01390b3226a5534063808101062a4c0854027a9d6553407782590092009c07c80ed1fb6508c20691e12709012601380f91fb6103427380ed291e01249dd40cb9aa237ec0b7816d198639b46cd40279ba2032c01380c88197041c20c841f01e61034065954d020e106407741079fb603e607c8585019103e628591d281db265404780c9aa9a03ba041cce329d6020c07740a1a8020472046c5f905960b141828cc080df179450a811080af047c967405581160354003404d955a4782001c3bb0182005402680170b061afc3568381006a03040468003009603b408a87510eb6014402a80570202008c9348685139e028202bce2d00de015a02ac04b0b061afc356838100aa40c407c405581d60152037c75b022a49a4342808f0141015e0378a0501d1013602b803581821afc1c480351c6e02fa01ac3bb0182005401a804b01923af419b8245009a1db403140c9877600541c4804b0d7e1d443ab8f230e4239cc3b68079019200a60148062819332f41ed8ed0814f012c06180b500be0934011408d806a030435f808d0b06032480883d503de086c2ec80c3014e02a4075804b01f302d49e7805e81db045419940c983da023400b80c3077a0bd4176863481530eec00a408d818203bc35f89030baa39ca01ac0c1060603bc35f8583011a084ca2b80c1011a084c01a83090776000c4e7920113ae04bc4c48b611139023684e8035011a187a02bc0c101dd00d618180c100ae03bc080803523c6104477d94ec80af0c0402b85810152160418486bf09b203e431983d11af217aa054d0150152168a02bc3bb009603e40978d310c5a2d92025c0c100960eec07686d30205015602e807a8097015c2e9810d0182000c08390b30776012c09085810a1e00cc02a8e0080af041c08680c12166160402b80030192086c109851523162d843348597195d032608380c100ae000c35f813280af42cc441918b00ae032202ac04b0b320152099c5810a2a17ac2f28e41196232d2086c1072075015602a810d007504b608f8154825300cc040850e803f03ac0368b1b000e01ec00f8d70805f1a4401740058a8e0012093c4bd0009048e2208004824314ec002411f8a66001208ec53f000904462ac85be81f7156427c40078aee001a075c475000d038623b800681ab11e400340d18346001a059c5b1000d02be2d98006815b169c00340a3834e001a045c4f5000d021627b8006810315f400340798af6001a02ec4ef000d012603c8adc808f427408840398a5620e200ed4850115006684e82c8802b03ac07d80d50592477c02a80390032005402e4019800e02bc2ac80eb01f6035401c805d003a1db404280b3072a0d9407080d10146011c80384630c6618e431d8299003246dc056867b26ba04043108048808f0e543e187c10ed6201c82a93970532198485e40158b0611d43c584710e9a005201cc0fb01d60b24057801d23be020401c800701c215fc23a80470f160b6c5a8874281030474056801d005202bc01c80e101060204051411d803a00a43a780ae810302bc2c680eb003a1d3c6358039015a1f0407080d5100e477c9ae9139009202043018100802b011c00a8024823702d40ff80948143019c050839f00b10456188830f00b5044e3b287531e661dcc7d5410b817e01d406c874f00c5003ea6e81008017002c0074105801616da025c00b0095000e0058002810b002c042410380160952080c00b048103fe005856e81f7002c53540f78016333207ac00b161103be0058aae81db002c9784037801600da075c00b10fd03a60058bd081cf002c64540e180162cc206fc00b1751036e0058c5281b3002c5bf40d58016) (ReplayFast.packedGroup 5 0x26005800700060e5406640078032001ca3a80748007001c00886bf00120e040d88fc90005002600d8007003e00cc0088009004e005a001c0270136000a00bc003002e23c4441809b08fa013200fc011006a0084054801f0022001c01380890b32029a010c0070022160435f80270006220c2e98219013612a403788b71939007e00380270046006e00387070023001c01380110036007c010810501cd00860168021003e0094035812700ae066401d4025805a008400f8011004a01fc1cf8365016d00b60108007004e007c00d804501d201cc012c127023e04b460e92ba804300249538006803f001c00f92a70011007e00d8011003e001c0199448803f03d40638063000e009c067807501b2047c48f401b800e023c00c8009203618ec0038027018e4a9c067807501ea04b200cc009000e273c07740118012001c01392a701c5003e0a68dfc8017023c0034009800e13640048007004e28f2004c007004e50ca003c00904f6002c00480070142036a005c009000e003c06d80750016163400883f522c61e8471694dd01fd004603a858d0bf2091413080150022018ca7080bf08c63422008c1f51e6604643a887571d321e9c3e680fd22c5002e007807501b6002400385c1213a0064067800b0bf209141318261008e005403183111e661d443ab875b0f9a006c2e585d10b26165400f822726ba02fc00880ad01b207f467390af0139007e06a8428803742742fc8263008e018c1228261002a3ccc3a88e2d00ea03d432580ab01b24d74211822680170fd40078009213a006c1318261008e002a00dc0090bea006c07094dd1fa9006e97386328033003c03a80db000e13742c8801907ea140401c87a30c9633b200cc0070012036c2fc824504c200540568020802302b4196800b13a20fd41cf85f901ca0362007c27b001302a400385c101de150c02489d3001204040448cd310ce008c2c3858d00f90026004814900a20c3c00385c101de150c4e9832d013e48041fa810324ed002604f8007001219641dd8015012a03bc05a800f22c2008a004c0a9012a027c003800900be00bc08d80f7004643c41e44009812a001c08d80f723e5001e84e800700120e241dd8015003600643a580110019006e0038009006a031a004c00701de026404f858b0b06012ca898015001e017c00a80ef013e02d401184dd27a600b43ab80eb0f4e554c0298502800f001c044800701de02a407b809f001e008c004809501ae025c028400f816a00bc02f802d00ba007a004c007013202a405a80950202003c017805f00120222007c10101de024c01180890d0218f44ce846301d6490c2cc9228800f)) (q (ReplayFast.packedGroup 4 0x744ac836103421c5c09f80010502195c6ed401d800650ec007401b8006003ca1d80110006003caa59125002e00145998deb082e305c4bd84b31bf90066001800f2a96449400b80090031004e00180110776001400b8013001e552c8928221025e366c69583df007a305c2c891d48033000c317912525421a8c3528bab0cd250cc353807a802f000c00780158c5e449403894871efe02c405c801c801f000c95080031bf6003c9948df3024618ac6ff400faa9a000a006d2a1000500260028009001d001600b8019000a032c98740058006006400a8027234a37ec00280310019005600a8d9b002e330c87c80811a55005600b80151985006600180171986058c8928019003635440b78dfa8037000c671865e8033005c66180151b35005e00183bb002e366c0b18dfb02da05cc6a88d2b01e604c40138ce302b9005e0018011002e058c00c9435044a077c1aa82852909006600180170682058caa58bfb28de443c142828d1b5a33c400082751bb5005e00180dd02c600648d2954b0cbe4f5c00b8d50803300440b18220802f0424695401582ee37ea008c0c1000500260049357136d00262cc80088017000c0608064801316344d440078c56000e1dd801929ba000c003800b002a04040088009211220240668925017d004600c800b0051) (q (ReplayFast.packedGroup 3 0x1c001800f12fe17cc00b8835002200140048003000e005c006800f12fe17cc41a8011000a000400a801300160e9200ac007001a0054a198632802f001c006801512190046464802b00224bfa001cce300050056a14800280270044652400f9cf2000a004c0110441001600a80028003000c008800f2a96005c1108003001e0004a1d80048003000c00d80011bfa003c00c80692a96449400b80090776004c09480a3025500160088017000a2564092401b800600046fe800f2a96449400b800900ee004a000c0030022366c00d8019001e552c892862f002e00240028dff29c616f46f581c503ce07ac6b98d5101e2) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30964 : (runProg 6 (evenMask 217) (s30964,get4 s30964 0) p30964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z775,(R Z4972 u78 78),Z775,Z775⟩,⟨(R (R Z1738 u38 38) u50 50),Z5610,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨Z2644,(R (R (R Z7763 u28 28) u92 92) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4311 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5225 u22 22),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1954,(R Z5773 u127 127),Z1954,Z1954⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z430 65),(R Z4648 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),Z5344,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7032 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3424⟩,⟨⟨Z574,Z4836,Z574,Z574⟩,⟨(R u126 Z1530 126),(R (R Z5463 u38 38) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2386 126),(R Z7384 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4059 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z807 u78 78),(R (R Z5001 u78 78) u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1760,(R Z5655 u38 38),Z1760,Z1760⟩,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨(R u7 Z305 7),Z4391,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,(R Z5256 u22 22),Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R Z5852 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3120 u92 92) u108 108) u122 122)⟩,⟨⟨Z470,(R Z4743 u78 78),Z470,Z470⟩,⟨(R u121 Z1274 121),(R (R Z5372 u38 38) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u99 Z2230 99),(R (R Z7118 u28 28) u92 92),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3456⟩,⟨⟨Z625,Z4861,Z625,Z625⟩,⟨Z1568,(R Z5510 u38 38),Z1568,Z1568⟩,⟨Z2423,(R Z7457 u108 108),Z2423,Z2423⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4199 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R (R Z5028 u78 78) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,Z5685,Z1832,Z1832⟩,Z2842⟩,⟨⟨(R u7 Z335 7),Z4444,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1116,(R Z5278 u22 22),Z1116,Z1116⟩,⟨Z2057,Z6838,Z2057,Z2057⟩,Z3317⟩,⟨⟨Z515,Z4785,Z515,Z515⟩,⟨Z1341,Z5410,Z1341,Z1341⟩,⟨Z2254,(R Z7184 u108 108),Z2254,Z2254⟩,Z3521⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4925 u22 22) u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,(R (R Z5541 u38 38) u127 127),Z1614,Z1614⟩,⟨Z2454,(R (R (R Z7593 u28 28) u92 92) u108 108),Z2454,Z2454⟩,Z3739⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4259,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u114 Z908 114),(R Z5198 u22 22),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1870 u108 108),(R Z5730 u38 38),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z367 71),(R Z4536 u38 38),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5319,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6923,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373⟩,⟨⟨(R Z545 u67 67),Z4806,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1447,Z5436,Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7303 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3579⟩,⟨⟨(R u71 Z740 71),(R Z4950 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5587 u38 38),Z1659,Z1659⟩,⟨(R Z2501 u108 108),(R Z7701 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z780,(R (R Z4980 u38 38) u78 78),Z780,Z780⟩,⟨Z1743,Z5617,Z1743,Z1743⟩,⟨(R u99 Z2649 99),(R Z7783 u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R Z268 u22 22),Z4319,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z1009 84),(R (R Z5234 u22 22) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1963,(R Z5795 u127 127),Z1963,Z1963⟩,(R u121 Z3047 121)⟩,⟨⟨Z447,Z4703,Z447,Z447⟩,⟨(R u84 Z1225 84),(R Z5351 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2171,(R (R Z7043 u28 28) u92 92),Z2171,Z2171⟩,Z3430⟩,⟨⟨(R Z594 u108 108),Z4840,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1541 126),(R Z5472 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,(R (R Z7401 u28 28) u92 92),Z2402,Z2402⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4067 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,(R (R Z5007 u38 38) u78 78),Z811,Z811⟩,⟨(R u99 Z1802 99),(R (R Z5662 u38 38) u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R u114 Z2706 114)⟩,⟨⟨(R u7 Z317 7),Z4416,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1058 117),(R (R Z5260 u22 22) u38 38),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2012 71),(R Z6744 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z486,(R (R Z4750 u78 78) u127 127),Z486,Z486⟩,⟨(R u121 Z1280 121),Z5377,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u108 108),(R (R Z7131 u28 28) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3471⟩,⟨⟨(R Z646 u78 78),Z4869,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1581,Z5519,Z1581,Z1581⟩,⟨Z2429,(R (R Z7491 u28 28) u92 92),Z2429,Z2429⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4211 u22 22) u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z5035 u78 78) u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1837,(R Z5701 u127 127),Z1837,Z1837⟩,(R u56 (R u54 Z2879 54) 56)⟩,⟨⟨(R u7 Z339 7),Z4464,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u118 118),(R Z5287 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2069,(R Z6852 u108 108),Z2069,Z2069⟩,Z3325⟩,⟨⟨Z522,Z4789,Z522,Z522⟩,⟨(R Z1365 u28 28),Z5419,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2258,(R Z7211 u108 108),Z2258,Z2258⟩,Z3545⟩,⟨⟨(R u7 Z710 7),(R (R Z4930 u22 22) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5546,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2472,(R Z7639 u108 108),Z2472,Z2472⟩,Z3753⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4268,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z935,(R Z5203 u22 22),Z935,Z935⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5745 u38 38),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u121 Z2956 121)⟩,⟨⟨Z386,Z4571,Z386,Z386⟩,⟨(R u71 Z1165 71),Z5327,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R (R Z6961 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3380⟩,⟨⟨Z550,(R Z4815 u38 38),Z550,Z550⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5443 u38 38),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2330,(R (R Z7333 u28 28) u92 92),Z2330,Z2330⟩,Z3595⟩,⟨⟨(R u71 Z748 71),(R Z4954 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5591,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2505 u108 108),(R Z7727 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3996,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z791,(R Z4984 u78 78),Z791,Z791⟩,⟨(R u114 Z1750 114),(R Z5631 u127 127),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2661 u113 113),(R Z7833 u108 108),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z289,Z4351,Z289,Z289⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5239 u22 22),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1974 u118 118),(R Z5810 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z3060 121)⟩,⟨⟨Z454,(R (R Z4734 u22 22) u78 78),Z454,Z454⟩,⟨(R u57 Z1242 57),Z5356,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7072 u28 28) u92 92),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3439⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4849 u38 38),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1554,Z5486,Z1554,Z1554⟩,⟨Z2407,(R Z7419 u108 108),Z2407,Z2407⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4089 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z825 1),(R Z5013 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5667,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z322 71),Z4421,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1067 117),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),(R (R Z6769 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3231⟩,⟨⟨Z490,(R Z4771 u22 22),Z490,Z490⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5388,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2246,(R (R Z7135 u28 28) u92 92),Z2246,Z2246⟩,Z3491⟩,⟨⟨Z651,Z4881,Z651,Z651⟩,⟨Z1590,Z5525,Z1590,Z1590⟩,⟨Z2438,(R Z7553 u108 108),Z2438,Z2438⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4223 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,(R Z5049 u78 78),Z895,Z895⟩,⟨(R u99 Z1845 99),(R Z5712 u38 38),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u56 Z2885 56)⟩,⟨⟨(R u7 Z343 7),Z4495,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5305 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2078,Z6884,Z2078,Z2078⟩,Z3339⟩,⟨⟨Z529,Z4794,Z529,Z529⟩,⟨Z1384,Z5424,Z1384,Z1384⟩,⟨Z2262,(R (R Z7252 u28 28) u92 92),Z2262,Z2262⟩,Z3563⟩,⟨⟨(R u7 Z719 7),(R Z4938 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,Z5557,Z1646,Z1646⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7663 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4283,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),(R (R Z5211 u22 22) u38 38),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,Z5754,Z1902,Z1902⟩,Z3018⟩,⟨⟨(R u1 Z398 1),Z4603,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5332,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R (R Z6996 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386⟩,⟨⟨Z557,Z4821,Z557,Z557⟩,⟨Z1485,Z5449,Z1485,Z1485⟩,⟨(R Z2342 u125 125),(R (R Z7356 u28 28) u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3613⟩,⟨⟨Z759,(R Z4959 u78 78),Z759,Z759⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5598 u38 38),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u114 Z2602 114),(R (R Z7739 u28 28) u92 92),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z803,(R Z4992 u78 78),Z803,Z803⟩,⟨(R u114 Z1755 114),Z5645,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2674,(R Z7851 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R Z297 u78 78),Z4376,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1023,(R Z5248 u22 22),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z5830,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z460,(R Z4739 u78 78),Z460,Z460⟩,⟨(R u121 Z1265 121),(R Z5365 u38 38),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,(R (R Z7097 u28 28) u92 92),Z2196,Z2196⟩,Z3446⟩,⟨⟨Z609,(R Z4857 u38 38),Z609,Z609⟩,⟨Z1560,Z5501,Z1560,Z1560⟩,⟨Z2413,(R (R Z7444 u28 28) u92 92),Z2413,Z2413⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4116 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),(R (R Z5020 u78 78) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5673,Z1818,Z1818⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z331 71),Z4432,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1107,(R Z5272 u22 22),Z1107,Z1107⟩,⟨Z2030,(R (R Z6808 u28 28) u92 92),Z2030,Z2030⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z497,(R Z4776 u22 22),Z497,Z497⟩,⟨Z1322,(R Z5396 u127 127),Z1322,Z1322⟩,⟨Z2250,(R Z7163 u108 108),Z2250,Z2250⟩,Z3503⟩,⟨⟨Z663,(R Z4903 u127 127),Z663,Z663⟩,⟨(R Z1603 u127 127),(R Z5533 u38 38),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2450 u127 127),(R (R Z7588 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3732⟩⟩,⟨⟨⟨Z156,(R Z4247 u22 22),Z156,Z156⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z5194 u22 22),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u99 Z1851 99),(R Z5723 u38 38),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨(R u71 Z363 71),(R Z4519 u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5314,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u120 120),(R Z6913 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3353⟩,⟨⟨(R Z540 u67 67),Z4800,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1390 u92 92),Z5431,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2295,(R Z7279 u108 108),Z2295,Z2295⟩,Z3570⟩,⟨⟨(R u7 Z725 7),(R Z4942 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1655 u92 92),Z5570,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2489,(R Z7684 u108 108),Z2489,Z2489⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4295,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u67 67),(R Z5220 u22 22),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u117 Z1914 117),Z5763,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z422 65),Z4624,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1191 56),(R Z5339 u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2131,(R Z7012 u108 108),Z2131,Z2131⟩,Z3415⟩,⟨⟨(R Z569 u28 28),Z4828,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1496 u125 125),(R Z5456 u38 38),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2347 u125 125),(R (R Z7361 u28 28) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3618⟩,⟨⟨Z771,(R Z4967 u78 78),Z771,Z771⟩,⟨(R Z1734 u38 38),(R Z5606 u38 38),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R Z7755 u28 28) u92 92) u108 108),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,(R Z4977 u78 78),Z777,Z777⟩,⟨Z1739,Z5612,Z1739,Z1739⟩,⟨(R u99 Z2645 99),(R (R (R Z7764 u28 28) u92 92) u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4312 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1003 84),(R Z5227 u22 22),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z431 65),Z4655,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),Z5345,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7033 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3425⟩,⟨⟨Z577,(R Z4837 u127 127),Z577,Z577⟩,⟨(R u126 Z1533 126),Z5465,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2388 126),(R Z7388 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4060 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z808 u78 78),(R (R Z5002 u38 38) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u99 Z1793 99),(R Z5656 u38 38),(R u99 Z1793 99),(R u99 Z1793 99)⟩,Z2700⟩,⟨⟨(R u7 Z312 7),Z4403,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u117 Z1053 117),(R (R Z5257 u22 22) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1997 7),(R Z5868 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3121 u92 92) u108 108) u122 122)⟩,⟨⟨Z480,(R Z4744 u78 78),Z480,Z480⟩,⟨(R u121 Z1276 121),Z5373,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 Z2232 99),(R Z7124 u108 108),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3458⟩,⟨⟨Z638,Z4863,Z638,Z638⟩,⟨Z1571,Z5511,Z1571,Z1571⟩,⟨Z2424,(R Z7464 u108 108),Z2424,Z2424⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4203 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z859 u113 113),(R Z5029 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1833,(R Z5686 u127 127),Z1833,Z1833⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z336 7),Z4451,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1119,(R Z5283 u22 22),Z1119,Z1119⟩,⟨Z2058,(R (R Z6843 u28 28) u92 92),Z2058,Z2058⟩,Z3319⟩,⟨⟨Z517,Z4786,Z517,Z517⟩,⟨Z1358,(R Z5411 u127 127),Z1358,Z1358⟩,⟨Z2255,Z7186,Z2255,Z2255⟩,Z3522⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4926 u22 22) u38 38) u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5542,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R (R Z7594 u28 28) u92 92),Z2459,Z2459⟩,Z3741⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4260,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u114 Z909 114),(R Z5199 u22 22),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1871,(R (R Z5731 u38 38) u127 127),Z1871,Z1871⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z368 71),(R Z4547 u38 38),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5320,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R Z6928 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3375⟩,⟨⟨Z546,(R Z4812 u127 127),Z546,Z546⟩,⟨Z1461,Z5438,Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7310 u28 28) u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R u71 Z742 71),(R (R Z4951 u78 78) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5588,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u108 108),(R Z7708 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3898 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z782,(R Z4981 u78 78),Z782,Z782⟩,⟨(R u114 Z1744 114),Z5623,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u99 Z2656 99),(R Z7787 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R Z269 u38 38),Z4324,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1012 84),(R Z5235 u22 22),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1965,Z5800,Z1965,Z1965⟩,(R u121 Z3048 121)⟩,⟨⟨Z450,Z4704,Z450,Z450⟩,⟨(R Z1232 u120 120),(R Z5352 u38 38),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2180,(R Z7049 u108 108),Z2180,Z2180⟩,Z3433⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4841,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u126 Z1544 126),Z5479,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2403,(R Z7407 u108 108),Z2403,Z2403⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4068 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R (R Z5010 u38 38) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1805 99),Z5663,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨(R u71 Z318 71),(R Z4417 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1060,(R (R Z5261 u22 22) u38 38),Z1060,Z1060⟩,⟨(R u71 Z2013 71),Z6748,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z487 u78 78),(R Z4768 u22 22),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1282,Z5380,Z1282,Z1282⟩,⟨Z2243,(R (R Z7132 u28 28) u92 92),Z2243,Z2243⟩,Z3472⟩,⟨⟨(R Z647 u78 78),Z4874,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1582,(R Z5520 u127 127),Z1582,Z1582⟩,⟨Z2431,(R Z7518 u108 108),Z2431,Z2431⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4212 u22 22) u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R Z5037 u78 78),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1838,(R Z5707 u127 127),Z1838,Z1838⟩,(R u56 (R u54 Z2881 54) 56)⟩,⟨⟨(R u7 Z340 7),(R Z4467 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u118 118),(R Z5290 u22 22),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2071,Z6855,Z2071,Z2071⟩,Z3326⟩,⟨⟨Z523,Z4790,Z523,Z523⟩,⟨Z1378,(R Z5420 u38 38),Z1378,Z1378⟩,⟨Z2259,(R (R Z7217 u28 28) u92 92),Z2259,Z2259⟩,Z3546⟩,⟨⟨(R u7 Z713 7),(R (R Z4932 u22 22) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1634,Z5549,Z1634,Z1634⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z7648 u28 28) u92 92) u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3754⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4271 u38 38),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z938 u20 20),(R Z5206 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u53 53),(R (R Z5746 u38 38) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2957 121)⟩,⟨⟨Z387,Z4583,Z387,Z387⟩,⟨(R u71 Z1167 71),Z5328,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z6967 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382⟩,⟨⟨Z551,Z4816,Z551,Z551⟩,⟨(R (R Z1472 u30 30) u61 61),Z5444,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,(R Z7339 u108 108),Z2334,Z2334⟩,Z3596⟩,⟨⟨(R u71 Z749 71),(R (R Z4955 u38 38) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5593,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u108 108),(R (R Z7736 u28 28) u92 92),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3997,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z794,(R Z4989 u78 78),Z794,Z794⟩,⟨(R u114 Z1752 114),Z5633,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2666,(R Z7837 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R Z294 u78 78),Z4363,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5240 u22 22),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1975 u118 118),(R Z5816 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3071⟩,⟨⟨Z456,(R Z4735 u78 78),Z456,Z456⟩,⟨(R u57 Z1244 57),Z5358,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2187 u122 122),(R Z7078 u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3441⟩,⟨⟨Z599,(R Z4851 u38 38),Z599,Z599⟩,⟨Z1556,(R Z5487 u127 127),Z1556,Z1556⟩,⟨Z2409,(R (R Z7424 u28 28) u92 92),Z2409,Z2409⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4092 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z827 1),(R Z5014 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5670,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z324 71),Z4424,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R Z5268 u22 22),Z1070,Z1070⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6775 u108 108),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z491 u78 78),(R Z4772 u22 22),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5390,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2247,(R (R Z7136 u28 28) u92 92),Z2247,Z2247⟩,Z3495⟩,⟨⟨Z653,(R Z4882 u127 127),Z653,Z653⟩,⟨Z1591,Z5530,Z1591,Z1591⟩,⟨Z2440,(R Z7561 u108 108),Z2440,Z2440⟩,Z3726⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4224 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z897 114),(R (R Z5050 u78 78) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u99 Z1847 99),(R Z5715 u38 38),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z344 7),(R Z4511 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R (R Z5306 u22 22) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u120 120),(R (R Z6891 u28 28) u92 92),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3341⟩,⟨⟨Z532,Z4797,Z532,Z532⟩,⟨Z1386,Z5426,Z1386,Z1386⟩,⟨Z2264,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2264,Z2264⟩,Z3564⟩,⟨⟨(R u7 Z720 7),(R Z4939 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,(R Z5558 u127 127),Z1652,Z1652⟩,⟨Z2482,(R Z7674 u108 108),Z2482,Z2482⟩,Z3759⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4284,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z948 84),(R Z5212 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1903 117),Z5759,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z415 65),Z4615,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z5333,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388⟩,⟨⟨Z559,Z4824,Z559,Z559⟩,⟨Z1487,Z5452,Z1487,Z1487⟩,⟨(R Z2344 u125 125),(R (R Z7357 u28 28) u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3614⟩,⟨⟨Z768,(R Z4964 u78 78),Z768,Z768⟩,⟨(R u65 Z1703 65),(R Z5600 u38 38),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R Z7743 u28 28) u92 92),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z804,(R Z4995 u78 78),Z804,Z804⟩,⟨Z1756,(R Z5646 u127 127),Z1756,Z1756⟩,(R u56 Z2683 56)⟩,⟨⟨(R Z298 u78 78),(R Z4379 u38 38),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1044 u22 22),(R Z5249 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1986 7),(R Z5831 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z461,(R (R Z4740 u38 38) u78 78),Z461,Z461⟩,⟨(R u121 Z1268 121),(R Z5366 u38 38),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u35 35),(R Z7103 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3451⟩,⟨⟨Z615,(R (R Z4858 u38 38) u127 127),Z615,Z615⟩,⟨Z1562,(R Z5502 u127 127),Z1562,Z1562⟩,⟨Z2415,(R (R Z7448 u28 28) u92 92),Z2415,Z2415⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4120 u78 78) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z845 65),(R Z5021 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z5678,Z1829,Z1829⟩,Z2825⟩,⟨⟨(R u71 Z332 71),Z4440,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,(R Z5275 u22 22),Z1108,Z1108⟩,⟨(R u56 Z2038 56),(R (R Z6829 u28 28) u92 92),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u126 Z3302 126)⟩,⟨⟨Z500,(R Z4777 u22 22),Z500,Z500⟩,⟨(R (R Z1336 u92 92) u122 122),Z5398,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2251,(R Z7167 u108 108),Z2251,Z2251⟩,Z3505⟩,⟨⟨(R Z673 u30 30),(R (R Z4921 u22 22) u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1604 u127 127),(R Z5534 u38 38),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2451 u127 127),(R (R Z7589 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3733⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4248 u22 22),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),(R Z5195 u22 22),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1854 99),(R (R Z5724 u38 38) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u56 Z2897 56)⟩,⟨⟨(R u71 Z364 71),(R Z4523 u38 38),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5315,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6919,Z2083,Z2083⟩,Z3355⟩,⟨⟨(R Z541 u67 67),Z4801,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1391 u92 92),(R Z5432 u38 38),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2308,(R Z7283 u108 108),Z2308,Z2308⟩,Z3572⟩,⟨⟨(R u71 Z733 71),(R Z4944 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,Z5579,Z1656,Z1656⟩,⟨Z2490,(R (R Z7692 u28 28) u92 92),Z2490,Z2490⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4305,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5221 u22 22) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1919,Z5766,Z1919,Z1919⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z424 65),Z4631,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1202 56),Z5340,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2136,(R Z7023 u108 108),Z2136,Z2136⟩,Z3417⟩,⟨⟨(R Z571 u28 28),Z4829,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1497 u125 125),(R Z5457 u38 38),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2377 126),Z7362,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3619⟩,⟨⟨Z772,(R (R Z4968 u38 38) u78 78),Z772,Z772⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5607 u38 38) u127 127),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R Z7759 u28 28) u92 92) u108 108),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,(R (R Z4978 u78 78) u127 127),Z778,Z778⟩,⟨Z1740,Z5615,Z1740,Z1740⟩,⟨Z2646,(R (R (R Z7765 u28 28) u92 92) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4313,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1006 84),(R Z5228 u22 22),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1959,(R Z5788 u127 127),Z1959,Z1959⟩,(R u57 Z3034 57)⟩,⟨⟨Z436,Z4667,Z436,Z436⟩,⟨(R u84 Z1220 84),Z5347,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7037,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3427⟩,⟨⟨Z583,(R Z4838 u38 38),Z583,Z583⟩,⟨(R u126 Z1535 126),Z5466,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),(R Z7392 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3637⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4061 u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z809,(R (R Z5003 u38 38) u78 78),Z809,Z809⟩,⟨(R u99 Z1794 99),(R Z5658 u38 38),(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u84 Z2701 84)⟩,⟨⟨(R u7 Z315 7),Z4413,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,(R (R Z5258 u22 22) u38 38),Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z6732,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3123 u92 92) u108 108) u122 122)⟩,⟨⟨Z481,(R Z4746 u78 78),Z481,Z481⟩,⟨(R u121 Z1277 121),Z5374,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2233 99),(R (R Z7128 u28 28) u92 92),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3469⟩,⟨⟨Z641,Z4866,Z641,Z641⟩,⟨Z1579,Z5513,Z1579,Z1579⟩,⟨Z2426,(R Z7475 u108 108),Z2426,Z2426⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4205 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,(R Z5031 u78 78),Z864,Z864⟩,⟨Z1835,Z5691,Z1835,Z1835⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z337 7),Z4461,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u118 118),(R (R Z5284 u22 22) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2061,(R (R (R Z6844 u28 28) u92 92) u108 108),Z2061,Z2061⟩,Z3321⟩,⟨⟨Z518,Z4787,Z518,Z518⟩,⟨(R Z1363 u28 28),(R Z5417 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,(R (R Z7192 u28 28) u92 92),Z2256,Z2256⟩,Z3524⟩,⟨⟨Z705,(R (R Z4927 u22 22) u78 78),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5543,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R (R Z7595 u28 28) u92 92),Z2461,Z2461⟩,Z3750⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4263,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z917,(R Z5200 u22 22),Z917,Z917⟩,⟨Z1882,(R Z5736 u38 38),Z1882,Z1882⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z369 71),(R Z4548 u38 38),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5325,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),(R (R Z6936 u28 28) u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3376⟩,⟨⟨Z547,Z4813,Z547,Z547⟩,⟨(R (R Z1469 u30 30) u61 61),Z5441,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7322 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u71 Z745 71),(R Z4952 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1669 1),Z5589,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2503 u108 108),(R Z7719 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3983 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z783,(R Z4982 u78 78),Z783,Z783⟩,⟨(R u114 Z1746 114),Z5625,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u99 Z2658 99),(R Z7791 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4327 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1015 84),(R (R Z5236 u22 22) u38 38),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1968,(R Z5801 u127 127),Z1968,Z1968⟩,(R u121 Z3058 121)⟩,⟨⟨Z452,(R Z4707 u127 127),Z452,Z452⟩,⟨Z1235,Z5353,Z1235,Z1235⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7058 u28 28) u92 92),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3434⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4842,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1547 u78 78),(R Z5480 u127 127),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2404,(R (R Z7413 u28 28) u92 92),Z2404,Z2404⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4076 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5011 u38 38) u78 78) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1808 99),Z5664,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u114 (R u84 Z2708 84) 114)⟩,⟨⟨(R u71 Z320 71),(R Z4419 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1062 117),(R (R Z5263 u22 22) u38 38),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6753,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R Z488 u78 78),(R Z4769 u22 22),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1288,(R Z5381 u127 127),Z1288,Z1288⟩,⟨Z2244,(R (R (R Z7133 u28 28) u92 92) u108 108),Z2244,Z2244⟩,Z3475⟩,⟨⟨(R Z649 u78 78),(R Z4875 u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1584,Z5522,Z1584,Z1584⟩,⟨Z2432,(R (R Z7526 u28 28) u92 92),Z2432,Z2432⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4215 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R Z5040 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1839 u35 35),(R Z5709 u38 38),(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u56 (R u54 Z2882 54) 56)⟩,⟨⟨(R u7 Z341 7),Z4473,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u118 118),(R (R Z5291 u22 22) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2074,(R Z6874 u108 108),Z2074,Z2074⟩,Z3333⟩,⟨⟨Z525,Z4791,Z525,Z525⟩,⟨Z1379,Z5421,Z1379,Z1379⟩,⟨Z2260,(R Z7234 u108 108),Z2260,Z2260⟩,Z3548⟩,⟨⟨(R u7 Z714 7),(R (R Z4935 u22 22) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5550 u127 127),Z1640,Z1640⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7650 u28 28) u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756⟩⟩,⟨⟨⟨Z185,Z4275,Z185,Z185⟩,⟨(R Z940 u20 20),(R (R Z5207 u22 22) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,(R (R Z5752 u38 38) u127 127),Z1899,Z1899⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z389 1),(R Z4587 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z5329 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z6978 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384⟩,⟨⟨Z553,Z4817,Z553,Z553⟩,⟨(R Z1473 u61 61),Z5446,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2336,(R Z7349 u108 108),Z2336,Z2336⟩,Z3610⟩,⟨⟨(R u71 Z751 71),(R Z4956 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5596,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z801,(R (R Z4990 u78 78) u127 127),Z801,Z801⟩,⟨Z1753,Z5636,Z1753,Z1753⟩,⟨(R u56 Z2671 56),(R Z7839 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4367 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5245 u22 22),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1976 u118 118),Z5818,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z458,(R Z4737 u78 78),Z458,Z458⟩,⟨(R u57 Z1245 57),Z5361,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z7085 u28 28) u92 92),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3443⟩,⟨⟨Z603,(R Z4852 u38 38),Z603,Z603⟩,⟨Z1557,Z5492,Z1557,Z1557⟩,⟨Z2411,(R Z7430 u108 108),Z2411,Z2411⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4103 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z830 1),(R Z5016 u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5671 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z325 71),(R Z4427 u38 38),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R Z5269 u22 22),Z1103,Z1103⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z6783 u28 28) u92 92),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z492 u78 78),(R Z4774 u22 22),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5392,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2248,(R Z7141 u108 108),Z2248,Z2248⟩,Z3500⟩,⟨⟨Z654,Z4887,Z654,Z654⟩,⟨(R Z1601 u127 127),(R Z5531 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2448 u127 127),(R (R Z7568 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4227 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5056 u78 78) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1848 99),(R (R Z5716 u38 38) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨(R u71 Z361 71),(R Z4512 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R (R Z5312 u22 22) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u120 120),(R Z6897 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3351⟩,⟨⟨Z535,(R Z4798 u127 127),Z535,Z535⟩,⟨(R Z1388 u92 92),Z5429,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2267,(R (R Z7255 u28 28) u92 92),Z2267,Z2267⟩,Z3566⟩,⟨⟨(R u7 Z722 7),(R Z4940 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1653 u92 92),Z5564,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2484,(R Z7678 u108 108),Z2484,Z2484⟩,Z3760⟩⟩,⟨⟨⟨Z194,Z4285,Z194,Z194⟩,⟨(R u84 Z952 84),(R Z5214 u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1905 117),(R Z5760 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),(R Z4619 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5335,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R (R Z6999 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨Z561,(R Z4825 u127 127),Z561,Z561⟩,⟨Z1490,(R Z5453 u127 127),Z1490,Z1490⟩,⟨(R Z2345 u125 125),(R (R (R Z7358 u28 28) u92 92) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3615⟩,⟨⟨Z769,(R (R Z4965 u78 78) u127 127),Z769,Z769⟩,⟨Z1712,(R Z5601 u38 38),Z1712,Z1712⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R Z7744 u28 28) u92 92) u108 108),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4044,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z805 u78 78),(R Z4997 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u114 Z1757 114),(R Z5652 u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u7 Z302 7),(R Z4380 u38 38),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5251 u22 22),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1987 7),(R Z5837 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨Z462,(R Z4741 u78 78),Z462,Z462⟩,⟨(R u121 Z1270 121),(R Z5368 u38 38),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,(R (R Z7108 u28 28) u92 92),Z2212,Z2212⟩,Z3452⟩,⟨⟨Z620,Z4859,Z620,Z620⟩,⟨Z1564,(R Z5508 u127 127),Z1564,Z1564⟩,⟨Z2417,(R (R (R Z7449 u28 28) u92 92) u108 108),Z2417,Z2417⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4191 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R Z5022 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R Z5679 u127 127),Z1830,Z1830⟩,(R u56 Z2830 56)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4441,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1110,(R (R Z5276 u22 22) u127 127),Z1110,Z1110⟩,⟨(R u56 Z2047 56),Z6830,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3303 126)⟩,⟨⟨Z503,(R Z4782 u22 22),Z503,Z503⟩,⟨(R (R Z1337 u92 92) u122 122),Z5401,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2252,(R Z7169 u108 108),Z2252,Z2252⟩,Z3517⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4922 u22 22) u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),(R Z5535 u38 38),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2452 u127 127),(R (R Z7591 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3735⟩⟩,⟨⟨⟨Z163,(R (R Z4251 u22 22) u127 127),Z163,Z163⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z5196 u22 22),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1857,(R Z5725 u38 38),Z1857,Z1857⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z365 71),(R Z4524 u38 38),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5316 u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z6920,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3359⟩,⟨⟨(R Z543 u67 67),(R Z4802 u38 38),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1392 u92 92),Z5433,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2310,(R Z7289 u108 108),Z2310,Z2310⟩,Z3574⟩,⟨⟨(R u71 Z736 71),(R Z4945 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1657 u92 92),(R Z5580 u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2495,(R (R (R Z7693 u28 28) u92 92) u108 108),Z2495,Z2495⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4307,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R Z5223 u22 22),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,(R Z5767 u127 127),Z1951,Z1951⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z427 65),Z4643,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5341 u38 38),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2145,(R Z7027 u108 108),Z2145,Z2145⟩,Z3420⟩,⟨⟨(R Z572 u28 28),Z4830,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1498 u125 125),(R Z5459 u38 38),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2380 126),(R Z7366 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3620⟩,⟨⟨Z773,(R Z4969 u78 78),Z773,Z773⟩,⟨(R Z1736 u50 50),Z5608,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2613,(R (R Z7760 u28 28) u92 92),Z2613,Z2613⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z779,(R Z4979 u78 78),Z779,Z779⟩,⟨(R u114 Z1741 114),(R Z5616 u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u99 Z2647 99),(R Z7772 u108 108),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z247,Z4315,Z247,Z247⟩,⟨(R u84 Z1008 84),(R Z5233 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1961,Z5794,Z1961,Z1961⟩,(R u121 Z3046 121)⟩,⟨⟨Z440,Z4668,Z440,Z440⟩,⟨Z1222,Z5350,Z1222,Z1222⟩,⟨(R (R Z2162 u46 46) u58 58),Z7038,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3428⟩,⟨⟨(R Z593 u92 92),Z4839,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u126 Z1539 126),Z5471,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,(R Z7394 u108 108),Z2401,Z2401⟩,Z3641⟩⟩,⟨⟨⟨Z35,(R Z4063 u78 78),Z35,Z35⟩,⟨(R Z810 u78 78),(R (R Z5005 u38 38) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u99 Z1799 99),(R Z5661 u38 38),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u84 Z2702 84)⟩,⟨⟨(R u7 Z316 7),Z4415,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1056 117),(R (R Z5259 u22 22) u38 38),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z6738 u28 28) u92 92),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u126 Z3202 126)⟩,⟨⟨Z482,(R Z4749 u78 78),Z482,Z482⟩,⟨(R u121 Z1279 121),Z5375,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u99 Z2235 99),(R (R Z7129 u28 28) u92 92),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3470⟩,⟨⟨Z644,(R Z4867 u127 127),Z644,Z644⟩,⟨Z1580,Z5516,Z1580,Z1580⟩,⟨Z2428,(R Z7485 u108 108),Z2428,Z2428⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4207 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5034 u78 78),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1836,(R Z5692 u127 127),Z1836,Z1836⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z338 7),Z4463,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1125 u118 118),(R Z5285 u22 22),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2067,(R (R Z6846 u28 28) u92 92),Z2067,Z2067⟩,Z3323⟩,⟨⟨Z519,(R Z4788 u38 38),Z519,Z519⟩,⟨(R Z1364 u28 28),Z5418,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2257,(R Z7198 u108 108),Z2257,Z2257⟩,Z3525⟩,⟨⟨(R u7 Z707 7),(R (R Z4929 u22 22) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5544,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2463,(R (R Z7596 u28 28) u92 92),Z2463,Z2463⟩,Z3752⟩⟩,⟨⟨⟨Z182,Z4264,Z182,Z182⟩,⟨Z932,(R Z5201 u22 22),Z932,Z932⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5737 u38 38) u127 127),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z370 71),Z4560,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R Z5326 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),(R Z6942 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3378⟩,⟨⟨Z548,Z4814,Z548,Z548⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5442 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R Z7328 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3593⟩,⟨⟨(R u71 Z746 71),(R Z4953 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1678 1),Z5590,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2504,(R Z7723 u108 108),Z2504,Z2504⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3988,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z784,(R Z4983 u78 78),Z784,Z784⟩,⟨Z1749,Z5630,Z1749,Z1749⟩,⟨(R u99 Z2659 99),(R Z7804 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4331,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5237 u22 22),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1971 u118 118),Z5809,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨Z453,(R Z4731 u127 127),Z453,Z453⟩,⟨(R u57 Z1239 57),Z5355,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7064 u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3437⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4847,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1553,Z5481,Z1553,Z1553⟩,⟨Z2405,Z7418,Z2405,Z2405⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4079 u38 38) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z5012 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5665,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u84 Z2712 84)⟩,⟨⟨(R u71 Z321 71),(R Z4420 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1064 117),(R (R Z5266 u22 22) u38 38),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2018 71),(R (R Z6754 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3230⟩,⟨⟨(R Z489 u78 78),(R Z4770 u22 22),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1296,Z5382,Z1296,Z1296⟩,⟨Z2245,(R (R Z7134 u28 28) u92 92),Z2245,Z2245⟩,Z3489⟩,⟨⟨(R Z650 u78 78),Z4876,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1585,Z5523,Z1585,Z1585⟩,⟨Z2434,(R Z7535 u108 108),Z2434,Z2434⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4219 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R Z5041 u78 78) u127 127),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1843 u35 35),(R Z5710 u38 38),(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u56 Z2884 56)⟩,⟨⟨(R u7 Z342 7),Z4485,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R Z5296 u22 22),Z1129,Z1129⟩,⟨(R Z2077 u120 120),(R Z6879 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3337⟩,⟨⟨Z526,Z4792,Z526,Z526⟩,⟨Z1381,Z5423,Z1381,Z1381⟩,⟨Z2261,(R Z7244 u108 108),Z2261,Z2261⟩,Z3550⟩,⟨⟨(R u7 Z716 7),(R Z4937 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,Z5551,Z1641,Z1641⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7656 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3757⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4279,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z943,(R Z5210 u22 22),Z943,Z943⟩,⟨(R u117 Z1900 117),Z5753,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z392 1),(R Z4588 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5330,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),(R Z6988 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3385⟩,⟨⟨Z555,Z4818,Z555,Z555⟩,⟨Z1484,Z5447,Z1484,Z1484⟩,⟨Z2339,(R (R Z7353 u28 28) u92 92),Z2339,Z2339⟩,Z3611⟩,⟨⟨Z758,(R Z4958 u78 78),Z758,Z758⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5597 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2522 57),(R (R Z7738 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z802,(R (R Z4991 u38 38) u78 78),Z802,Z802⟩,⟨(R u114 Z1754 114),(R Z5637 u127 127),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u56 Z2672 56),(R Z7845 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z296,Z4371,Z296,Z296⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5247 u22 22) u38 38),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z459,(R Z4738 u78 78),Z459,Z459⟩,⟨(R u57 Z1248 57),(R Z5362 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z7091 u108 108),Z2189,Z2189⟩,Z3445⟩,⟨⟨Z606,(R Z4854 u38 38),Z606,Z606⟩,⟨Z1558,(R Z5493 u127 127),Z1558,Z1558⟩,⟨Z2412,(R (R Z7434 u28 28) u92 92),Z2412,Z2412⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4115 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R Z5019 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5672,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z330 71),(R Z4428 u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R Z5270 u22 22),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z6789 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z493,(R Z4775 u22 22),Z493,Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5395,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2249,(R Z7159 u108 108),Z2249,Z2249⟩,Z3501⟩,⟨⟨Z657,(R Z4888 u127 127),Z657,Z657⟩,⟨(R Z1602 u127 127),(R Z5532 u38 38),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2449,(R (R Z7578 u28 28) u92 92),Z2449,Z2449⟩,Z3729⟩⟩,⟨⟨⟨Z141,(R Z4235 u22 22),Z141,Z141⟩,⟨(R u84 Z902 84),(R Z5193 u22 22),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1850 99),(R Z5718 u38 38),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨(R u71 Z362 71),(R Z4515 u38 38),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5313,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2081 u120 120),(R (R Z6907 u28 28) u92 92),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3352⟩,⟨⟨Z538,Z4799,Z538,Z538⟩,⟨(R Z1389 u92 92),(R Z5430 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2268,(R Z7261 u108 108),Z2268,Z2268⟩,Z3569⟩,⟨⟨(R u7 Z723 7),(R (R Z4941 u38 38) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1654 u92 92),(R Z5565 u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2488,(R Z7682 u108 108),Z2488,Z2488⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4288,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,(R Z5215 u22 22),Z961,Z961⟩,⟨(R u117 Z1911 117),Z5761,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z421 65),(R Z4620 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z5338,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z7005 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨Z564,(R Z4827 u38 38),Z564,Z564⟩,⟨(R Z1495 u125 125),(R Z5454 u38 38),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2346 u125 125),(R (R Z7360 u28 28) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3616⟩,⟨⟨Z770,(R Z4966 u78 78),Z770,Z770⟩,⟨Z1714,(R Z5603 u38 38),Z1714,Z1714⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z7746 u28 28) u92 92),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4055 u22 22) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z806 u78 78),(R Z5000 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u114 Z1758 114),(R Z5653 u38 38),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u114 Z2695 114)⟩,⟨⟨(R u7 Z303 7),Z4383,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5253 u22 22),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u7 Z1992 7),Z5845,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3119 u92 92) u122 122)⟩,⟨⟨Z469,(R Z4742 u78 78),Z469,Z469⟩,⟨(R u121 Z1271 121),(R Z5371 u38 38),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u99 Z2226 99),(R Z7114 u108 108),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3454⟩,⟨⟨Z621,Z4860,Z621,Z621⟩,⟨Z1566,Z5509,Z1566,Z1566⟩,⟨Z2418,(R (R Z7451 u28 28) u92 92),Z2418,Z2418⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4195 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z5027 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z5680,Z1831,Z1831⟩,(R u56 Z2834 56)⟩,⟨⟨Z334,Z4443,Z334,Z334⟩,⟨Z1114,(R Z5277 u22 22),Z1114,Z1114⟩,⟨(R Z2052 u38 38),(R Z6835 u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3306 126)⟩,⟨⟨Z514,(R (R Z4783 u22 22) u127 127),Z514,Z514⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z5402 u127 127),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2253,(R (R Z7178 u28 28) u92 92),Z2253,Z2253⟩,Z3519⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4924 u22 22) u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1606,(R Z5540 u38 38),Z1606,Z1606⟩,⟨(R Z2453 u127 127),(R (R Z7592 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3737⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4255,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z5197 u22 22) u38 38),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1860,(R Z5727 u38 38),Z1860,Z1860⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z366 71),(R Z4535 u38 38),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z5317,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R (R Z6922 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨(R Z544 u67 67),Z4803,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7297 u28 28) u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3575⟩,⟨⟨(R u71 Z739 71),(R Z4947 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1658 u92 92),(R Z5586 u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2500,(R (R Z7695 u28 28) u92 92),Z2500,Z2500⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4308,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1000 84),(R (R Z5224 u22 22) u38 38),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1952,Z5772,Z1952,Z1952⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z428 65),Z4644,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),Z5342,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2151,(R Z7031 u108 108),Z2151,Z2151⟩,Z3422⟩,⟨⟨Z573,Z4831,Z573,Z573⟩,⟨(R Z1499 u125 125),(R Z5462 u38 38),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2382 126),(R Z7373 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3632⟩,⟨⟨Z774,(R Z4971 u78 78),Z774,Z774⟩,⟨(R (R Z1737 u38 38) u50 50),Z5609,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R Z2634 u35 35),(R (R Z7761 u28 28) u92 92),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30964 ok30964)
