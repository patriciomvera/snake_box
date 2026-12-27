import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s15451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 693629116385280008) (lf 57349) (lf 57349)) (lf 12416491657) (lf 15504007363) (lf 9329115242)) (node (node (lf 1269899) (lf 8191246166121964421146) (lf 1269899) (lf 1269899)) (lf 12819218590) (lf 206716307161192) (lf 8412679166894570913844)) (node (lf 10182836931262867980292) (lf 44535120437257) (lf 3424565) (lf 1035945568885194810)) (node (lf 2214846491) (lf 1744981) (lf 3187075) (lf 1026932873280389196))) (node (node (node (lf 1204359) (lf 999903580008464392) (lf 1204359) (lf 1204359)) (lf 3288719403) (lf 1892455) (lf 1026906483658850332)) (node (node (lf 647199) (lf 999900283486847014) (lf 647199) (lf 647199)) (lf 15235375299) (lf 3178761) (lf 98964503085108)) (node (lf 1237015) (lf 981897982089117834) (lf 3162439) (lf 1026932871938015296)) (node (lf 10625756950164884652048) (lf 14430134471) (lf 981883680853491723) (lf 1026937271326900308))) (node (node (node (lf 9463472261) (lf 6051198665889813790732) (lf 9463472261) (lf 9463472261)) (lf 12148170915) (lf 876645) (lf 8486529180390187106332)) (node (node (lf 1187857) (lf 999907981678854214) (lf 1187857) (lf 1187857)) (lf 125908377247941) (lf 3178773) (lf 954863183003811894)) (node (lf 1319049) (lf 6376005711) (lf 3391829) (lf 126451891093568)) (node (lf 1351717) (lf 122610245066955) (lf 126450682822667) (lf 1026940568519573594))) (node (node (node (lf 1368199) (lf 76972793921548) (lf 1368199) (lf 1368199)) (lf 1396180759362289686) (lf 1859795) (lf 98963160563764)) (node (lf 1543675923) (lf 127007083520195) (lf 3211553) (lf 112155286831162)) (node (lf 1286173) (lf 12396644407632502259728) (lf 3457383) (lf 1026930673317609544)) (node (lf 15369412773) (lf 1004422578034032798) (lf 117656804655190) (lf 125352782151780)))) (node (node (node (node (lf 548869) (lf 720650714149552136) (lf 548869) (lf 548869)) (lf 101166211170440) (lf 7047258211) (lf 7527082315773431414812)) (node (node (lf 9887580933094851559428) (lf 891800692518862880) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 21475368992) (lf 210015244697694) (lf 1026919677798645812)) (node (lf 14295408787) (lf 13490512069) (lf 3359035) (lf 7114326074)) (node (lf 6375596055) (lf 1531270608053633044) (lf 3383707) (lf 1035940072937799756))) (node (node (node (lf 1597587) (lf 7453376393276635529224) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 15504007367) (lf 900805695837372444)) (node (node (lf 1187975) (lf 8191246172719034187814) (lf 1187975) (lf 1187975)) (lf 55531042054213) (lf 3326217) (lf 900819985864589366)) (node (lf 12282159251) (lf 5436448837) (lf 3293511) (lf 116555346772032)) (node (lf 88521290514576) (lf 14430036119) (lf 98963160465419) (lf 116556286476372))) (node (node (node (lf 13221601413) (lf 828743704692031500) (lf 13221601413) (lf 13221601413)) (lf 819754100241744018) (lf 1892527) (lf 1035913684256079900)) (node (lf 5435957261) (lf 8412670172896167502018) (lf 3162391) (lf 954863185017077814)) (node (lf 1269787) (lf 13893198023) (lf 3359063) (lf 918844282260521032)) (node (lf 12148056227) (lf 122060489179290) (lf 1026930675263766600) (lf 119854821359706))) (node (node (node (lf 9740205138888510980100) (lf 891794095449096212) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7010591510958326464662) (lf 8523817079) (lf 900818888634728500)) (node (lf 10403094675) (lf 8486430125394151096454) (lf 3195173) (lf 963880277192015930)) (node (lf 18143888187405) (lf 6107619411) (lf 3359091) (lf 109959216709704)) (node (lf 56628540137507) (lf 53332689952801) (lf 126450683084811) (lf 8456700010)))) (node (node (node (node (lf 286739) (lf 747672310303211528) (lf 286739) (lf 286739)) (lf 10994736874783047434250) (lf 7047258149) (lf 7379517370382741323804)) (node (node (lf 10537279629) (lf 828753601907441700) (lf 10537279629) (lf 10537279629)) (lf 13356277955) (lf 3187075) (lf 98964503003188)) (node (lf 14295474325) (lf 110514207752328) (lf 3350935) (lf 125352782102586)) (node (lf 10671579287) (lf 14295802005) (lf 3539327) (lf 963886874932985940))) (node (node (node (lf 1409359877) (lf 909801896888844296) (lf 1409359877) (lf 1409359877)) (lf 1564847) (lf 15503777959) (lf 8412670146501176623132)) (node (node (lf 1302667) (lf 999907975236206640) (lf 1302667) (lf 1302667)) (lf 125907571876035) (lf 3260685) (lf 1035927976698970166)) (node (lf 1237141) (lf 112713566560397) (lf 3195211) (lf 119853881704512)) (node (lf 11208532131) (lf 1761481) (lf 963870384875814966) (lf 1026938369899003990))) (node (node (node (lf 7231862348606289805445) (lf 7453151215494289850380) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1387137825643986964) (lf 974899) (lf 7896026217641687826484)) (node (lf 3288604689) (lf 8412670172895966150788) (lf 3162395) (lf 1026920777310273590)) (node (lf 85232590831888008332066826) (lf 1695943) (lf 3440987) (lf 8412679177889687191624)) (node (lf 125906229436579) (lf 53332690034775) (lf 109960223506504) (lf 125352379449440))) (node (node (node (lf 13490069641) (lf 891795194960723990) (lf 13490069641) (lf 13490069641)) (lf 12416639157) (lf 8523800679) (lf 8412634130898297126964)) (node (lf 12013723795) (lf 1646665) (lf 3260711) (lf 954875276826345530)) (node (lf 1279039888305586188) (lf 14698586323) (lf 3252619) (lf 954875279644983372)) (node (lf 88859811120685952352403462) (lf 1859683) (lf 1035953265466703883) (lf 7305577260705321746440)))) (node (node (node (node (lf 1106053) (lf 891813890416492552) (lf 1106053) (lf 1106053)) (lf 1392780) (lf 15369781444) (lf 918820090991296540)) (node (node (lf 13758603405) (lf 882806693175001126) (lf 13758603405) (lf 13758603405)) (lf 13624729795) (lf 3449251) (lf 1026919679543509044)) (node (lf 117108525670533) (lf 120410282221763) (lf 3522881) (lf 1026930672914726976)) (node (lf 14966841503) (lf 12618104422856248672326) (lf 1035913683047514123) (lf 1026937269984690260))) (node (node (node (lf 2483134469) (lf 999873891047030792) (lf 2483134469) (lf 2483134469)) (lf 3959857203) (lf 66527500755017) (lf 8486466129995403804700)) (node (node (lf 1695879) (lf 108863999836230) (lf 1695879) (lf 1695879)) (lf 117111747322053) (lf 3244303) (lf 900819988146356278)) (node (lf 1515671) (lf 13758922892) (lf 3244369) (lf 125351439925312)) (node (lf 11476983971) (lf 52232909840411) (lf 126450682773515) (lf 1035945570093285462))) (node (node (node (lf 319495) (lf 828747003226963980) (lf 319495) (lf 319495)) (lf 99517749035156) (lf 1666396739890462770) (lf 1026919677798334516)) (node (lf 10805715085) (lf 47834058006599) (lf 3375389) (lf 1026920779055136822)) (node (lf 711654513434574986) (lf 53331750363153) (lf 3440993) (lf 8412697192288196706376)) (node (lf 12148056197) (lf 69825364451415) (lf 112158642372615) (lf 8456585312))) (node (node (node (lf 221195) (lf 828750302701420570) (lf 221195) (lf 221195)) (lf 172627285393450) (lf 16577781975) (lf 8486457135990288580660)) (node (lf 1220629) (lf 57729796874311) (lf 3178801) (lf 112157300195386)) (node (lf 87971467575436) (lf 14430134467) (lf 3449251) (lf 1026932871938179148)) (node (lf 15503646887) (lf 6913024035) (lf 126450951569419) (lf 675614716265152520))))) (node (node (node (node (node (lf 90117) (lf 6125039683181291503624) (lf 90117) (lf 90117)) (lf 101166211170440) (lf 15504007331) (lf 8456585227)) (node (node (lf 1400971) (lf 891797395594592282) (lf 1400971) (lf 1400971)) (lf 105015575691422) (lf 206716307161192) (lf 8486466143189543338036)) (node (lf 10182981046450943836164) (lf 57729259970569) (lf 3522869) (lf 117654858416186)) (node (lf 2214846487) (lf 46734814781461) (lf 3219847) (lf 1026932873683042380))) (node (node (node (lf 1335431) (lf 7305793433487435923464) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 57731273482311) (lf 85769021030428)) (node (node (lf 647215) (lf 101166210678822) (lf 647215) (lf 647215)) (lf 1613893) (lf 3211529) (lf 100059853570102)) (node (lf 10256632915856606773254) (lf 1679437) (lf 3211591) (lf 112157300195392)) (node (lf 10625756967207516225552) (lf 14967038151) (lf 1026919680415924276) (lf 1026937271729553492))) (node (node (node (lf 13221568645) (lf 6124985642184786214924) (lf 13221568645) (lf 13221568645)) (lf 12148170899) (lf 876621) (lf 1026906484061798428)) (node (node (lf 1140957193) (lf 8191246189211708604484) (lf 1140957193) (lf 1140957193)) (lf 117111747289221) (lf 3195157) (lf 8412670160794827784246)) (node (lf 1515681) (lf 5302214727) (lf 3424597) (lf 8053932096)) (node (lf 55528894275619) (lf 122610245001371) (lf 9060679744) (lf 8486529214475047567450))) (node (node (node (lf 1630343) (lf 828753600833699860) (lf 1630343) (lf 1630343)) (lf 105015777091751) (lf 1859763) (lf 7896107282434980642868)) (node (lf 1812111379) (lf 127008023060679) (lf 3244321) (lf 125351036977210)) (node (lf 18143888236565) (lf 1728595) (lf 3441003) (lf 1026930674257133640)) (node (lf 15369281669) (lf 122610177982622) (lf 117656804851798) (lf 125352782266468)))) (node (node (node (node (lf 155659) (lf 828753600028393480) (lf 155659) (lf 155659)) (lf 12349390984) (lf 6778806341) (lf 8412526031313100505116)) (node (node (lf 81000833945388945089052676) (lf 8191246169420499304480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 4765294659) (lf 25636626550) (lf 1035926877187604532)) (node (lf 117108525670547) (lf 110514274869385) (lf 3391803) (lf 1035953265466703930)) (node (lf 10805829787) (lf 186922681532436) (lf 3408255) (lf 112158239965260))) (node (node (node (lf 1597603) (lf 891787498379329544) (lf 1597603) (lf 1597603)) (lf 1433771) (lf 15504007335) (lf 8412634117704157593628)) (node (node (lf 1302673) (lf 909818389563260966) (lf 1302673) (lf 1302673)) (lf 55531042086981) (lf 3178765) (lf 954863182198341686)) (node (lf 14429905047) (lf 44535388872717) (lf 3342663) (lf 1026938369496236096)) (node (lf 2617548835) (lf 9076798001593970114710) (lf 98965107179572) (lf 8412697199984778100822))) (node (node (node (lf 11074183301) (lf 855765302456254476) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 15436726446) (lf 85769960898588)) (node (lf 2214731785) (lf 7822338331541218279556) (lf 3211543) (lf 8412679167994082541622)) (node (lf 32437539397651) (lf 14966972619) (lf 3490135) (lf 918844283602698312)) (node (lf 15369281699) (lf 120410617757850) (lf 1035937872303685643) (lf 119855224012890))) (node (node (node (lf 9740205138888510980100) (lf 891794097059708948) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076653869361651925142) (lf 8121147495) (lf 900818889976905780)) (node (lf 12013707411) (lf 8486466154191170060422) (lf 3227941) (lf 1026930672914726970)) (node (lf 1279039888305635348) (lf 5839151171) (lf 3391859) (lf 109959619362888)) (node (lf 10846928735012479320070) (lf 193520556818512) (lf 9060679776) (lf 5460866824533992112136)))) (node (node (node (node (lf 548883) (lf 8191102041038283653128) (lf 548883) (lf 548883)) (lf 95668988559498) (lf 6778560549) (lf 7822239228152575868956)) (node (node (lf 13758505101) (lf 828755801064947750) (lf 13758505101) (lf 13758505101)) (lf 13624713411) (lf 3227907) (lf 8486529193584326639668)) (node (lf 12147925125) (lf 1663051) (lf 3375425) (lf 126451891093562)) (node (lf 12819095707) (lf 117112082825364) (lf 9060483083) (lf 8412679184486756958292))) (node (node (node (lf 2483101701) (lf 909801898499457032) (lf 2483101701) (lf 2483101701)) (lf 167129056133136) (lf 135805189808295) (lf 954848890023739420)) (node (node (lf 1695883) (lf 6979977264) (lf 1695883) (lf 1695883)) (lf 117111747289283) (lf 3326221) (lf 100062672191542)) (node (lf 10805764233) (lf 13758972100) (lf 3391821) (lf 125351037239360)) (node (lf 11476967587) (lf 1745097) (lf 100064618807350) (lf 1026938370838528086))) (node (node (node (lf 1105927) (lf 666609716033650700) (lf 1105927) (lf 1105927)) (lf 169328347742228) (lf 811091) (lf 8043600170231632674868)) (node (lf 5436088337) (lf 8412670172896167501956) (lf 3195163) (lf 100062672453686)) (node (lf 120407194837147) (lf 1827023) (lf 3277151) (lf 8486466154184659615816)) (node (lf 1482917) (lf 69825498701915) (lf 1026932871938015243) (lf 125352782102624))) (node (node (node (lf 1646729) (lf 8191246163922941165590) (lf 1646729) (lf 1646729)) (lf 12416639157) (lf 8523800663) (lf 918833287144243252)) (node (lf 12013756563) (lf 44535120453701) (lf 3309863) (lf 963882476215304250)) (node (lf 88521223397517) (lf 14295916739) (lf 3375481) (lf 8412679180088710447180)) (node (lf 12282290339) (lf 6913040483) (lf 125352782102535) (lf 666607517010395144)))) (node (node (node (node (lf 1204357) (lf 101164197216264) (lf 1204357) (lf 1204357)) (lf 11409850508) (lf 15369781412) (lf 1026906483658801180)) (node (node (lf 7526974222789667537028) (lf 891813892429758502) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 14161600707) (lf 3514795) (lf 1035926878395613236)) (node (lf 117110136348821) (lf 8043708269824413548682) (lf 3547567) (lf 109959619084352)) (node (lf 1318945) (lf 12618104422856248672278) (lf 85771235967004) (lf 116555346870356))) (node (node (node (lf 4630618117) (lf 5534689831825006821388) (lf 4630618117) (lf 4630618117)) (lf 3959873587) (lf 66527500738633) (lf 963856089278496796)) (node (node (lf 1695903) (lf 999907981276201030) (lf 1695903) (lf 1695903)) (lf 125907840344261) (lf 3260687) (lf 900819989488533558)) (node (lf 1319061) (lf 1695823) (lf 3260753) (lf 125352379449408)) (node (lf 15235080355) (lf 1558297154224275530) (lf 7114014731) (lf 1035945570495938646))) (node (node (node (lf 581639) (lf 828750301761896460) (lf 581639) (lf 581639)) (lf 101167217803412) (lf 2023651) (lf 918833285130879028)) (node (lf 10805715081) (lf 56630687899719) (lf 3391773) (lf 1035927978309894198)) (node (lf 8043492070650799079562) (lf 101553310987325458780586000) (lf 3490145) (lf 1026930672914923592)) (node (lf 15369412773) (lf 105784551419033653416149022) (lf 1035944469373550603) (lf 1035953265735155812))) (node (node (node (lf 352267) (lf 828753601236353050) (lf 352267) (lf 352267)) (lf 172627285393434) (lf 16577781943) (lf 954862084163272756)) (node (lf 46732801122323) (lf 44535120453641) (lf 3211569) (lf 1035944469373550650)) (node (lf 86321998758028) (lf 14430134419) (lf 3473785) (lf 112157300359244)) (node (lf 127005875364007) (lf 15504023779) (lf 126451891093515) (lf 675614717875765256))))) (node (node (node (node (node (lf 155653) (lf 7305631303900850290696) (lf 155653) (lf 155653)) (lf 12349391012) (lf 1035953273856082082) (lf 9060728952)) (node (node (lf 1663115) (lf 828753601639006240) (lf 1663115) (lf 1663115)) (lf 105015575691422) (lf 25233924214) (lf 963869283418030132)) (node (lf 10537312403) (lf 57729796874249) (lf 3359031) (lf 119853881704506)) (node (lf 6375612447) (lf 186922681647172) (lf 3416479) (lf 1035940071595622476))) (node (node (node (lf 1597575) (lf 882780299124572168) (lf 1597575) (lf 1597575)) (lf 3154468903) (lf 57731273252903) (lf 8412616103305648078876)) (node (node (lf 81605370723245044590002182) (lf 999903582021730342) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 46734412161093) (lf 3227913) (lf 1026920777309962294)) (node (lf 10256777031044682629126) (lf 44535388921925) (lf 3227975) (lf 1026937269984591936)) (node (lf 10805829789) (lf 16577716439) (lf 1035926877187244043) (lf 1035944470581657684))) (node (node (node (lf 10000375941) (lf 6272559594774731063308) (lf 10000375941) (lf 10000375941)) (lf 12282388643) (lf 827469) (lf 1026906485001322524)) (node (node (lf 2214731789) (lf 999907975907491910) (lf 2214731789) (lf 2214731789)) (lf 125907840311429) (lf 3227925) (lf 8486457137089800208438)) (node (lf 1515657) (lf 6375989323) (lf 3490133) (lf 8456585280)) (node (lf 1315106069256880132) (lf 122060489244874) (lf 8053587979) (lf 1026940569861783642))) (node (node (node (lf 1122313) (lf 8191102047635353419796) (lf 1122313) (lf 1122313)) (lf 101717107859607) (lf 1728691) (lf 900818887963639860)) (node (lf 5570207763) (lf 127008023044291) (lf 3277089) (lf 126450682822714)) (node (lf 18143888236557) (lf 5839167571) (lf 3285391) (lf 1026930674659786824)) (node (lf 125906229436549) (lf 122610177917086) (lf 117656804900950) (lf 126451891126374)))) (node (node (node (node (lf 286731) (lf 855775197792616456) (lf 286731) (lf 286731)) (lf 12349374600) (lf 6778806309) (lf 8486313007608072929308)) (node (node (lf 9887797105876965343236) (lf 891800694129475616) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 5033730115) (lf 210015244697694) (lf 98963160825908)) (node (lf 117110136283283) (lf 13490512009) (lf 3440955) (lf 125351439925306)) (node (lf 12819112095) (lf 14295916741) (lf 3441023) (lf 112158642618444))) (node (node (node (lf 7158066364012550996100) (lf 8191246156226359771144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12819226791) (lf 127008828350631) (lf 918820093004709916)) (node (node (lf 1433745) (lf 999890383050244134) (lf 1433745) (lf 1433745)) (lf 97926090784102505085681668) (lf 3195149) (lf 963870381587300406)) (node (lf 118209782210711) (lf 5436448781) (lf 3457353) (lf 1035945568885194816)) (node (lf 2885984291) (lf 14430150857) (lf 98964099989515) (lf 1026938369496318038))) (node (node (node (lf 13221666949) (lf 7231790286609372577804) (lf 13221666949) (lf 13221666949)) (lf 169328347856932) (lf 974947) (lf 85770363551772)) (node (lf 3288473609) (lf 8412634141899923931268) (lf 3227927) (lf 963870382929657910)) (node (lf 50031738724379) (lf 1695947) (lf 3359067) (lf 954873079279550536)) (node (lf 12148056227) (lf 999919527894007962) (lf 109960223342664) (lf 1035953265466703968))) (node (node (node (lf 1188989885118226438) (lf 81370840432660) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 9076626847213796245654) (lf 8121147479) (lf 7822338320538517733428)) (node (lf 14161191059) (lf 8486466157489772093574) (lf 3162407) (lf 109958276907066)) (node (lf 1279039888305635340) (lf 5839151123) (lf 3424627) (lf 8412670172889455689804)) (node (lf 10847144907794593103878) (lf 193520556818464) (lf 8053850123) (lf 630578719991365640)))) (node (node (node (node (lf 548899) (lf 891787497708060680) (lf 548899) (lf 548899)) (lf 11476967565) (lf 13134550210374361710628) (lf 8412535038512355262492)) (node (node (lf 10537246853) (lf 101166210220070) (lf 10537246853) (lf 10537246853)) (lf 14161584323) (lf 3260675) (lf 1026919678201331764)) (node (lf 14295408773) (lf 99739700883462732043010058) (lf 3408193) (lf 8053932090)) (node (lf 14966579355) (lf 1761367) (lf 9060679691) (lf 8486466160781729382484))) (node (node (node (lf 4630585349) (lf 999873890375827464) (lf 4630585349) (lf 4630585349)) (lf 1466419) (lf 1108012517094375590) (lf 8043744272225569259548)) (node (node (lf 1302663) (lf 12752191592) (lf 1302663) (lf 1302663)) (lf 125907840311491) (lf 3162383) (lf 900819987475267638)) (node (lf 1319063) (lf 13758972044) (lf 3178833) (lf 7114326080)) (node (lf 12013838499) (lf 14363033800) (lf 100064618856502) (lf 1026938371241181270))) (node (node (node (lf 73735) (lf 8191020978444014092300) (lf 73735) (lf 73735)) (lf 101167217918116) (lf 811059) (lf 819754094670823476)) (node (lf 5436219409) (lf 1630279) (lf 3244315) (lf 8486529194683838267446)) (node (lf 120407060603027) (lf 53331750412361) (lf 3342687) (lf 963880278534307912)) (node (lf 1351813) (lf 69825498701911) (lf 1035940071326973963) (lf 126451891093600))) (node (node (node (lf 1138699) (lf 891795196571336726) (lf 1138699) (lf 1138699)) (lf 1515703) (lf 8523800631) (lf 918833288486420532)) (node (lf 14161240211) (lf 57729259987013) (lf 3195179) (lf 112156629106746)) (node (lf 720662262378037388) (lf 14295916691) (lf 3408249) (lf 963882477557563468)) (node (lf 12282355879) (lf 7181492323) (lf 125352782102539) (lf 666607518621007880)))) (node (node (node (node (lf 1335429) (lf 101164197412872) (lf 1335429) (lf 1335429)) (lf 1343628) (lf 125909249589412) (lf 85769020981276)) (node (node (lf 253969) (lf 909828290939273254) (lf 253969) (lf 253969)) (lf 15235342531) (lf 3547567) (lf 1035926878798266420)) (node (lf 117110136283269) (lf 927853687049044106) (lf 3195205) (lf 963882476215304256)) (node (lf 53330676293661) (lf 12618104419007622332438) (lf 85769960259595) (lf 8486529211176512684116))) (node (node (node (lf 2483200005) (lf 5682263784414951669772) (lf 2483200005) (lf 2483200005)) (lf 3691405347) (lf 7181459499) (lf 1026906483659112476)) (node (node (lf 1695919) (lf 108864000032838) (lf 1695919) (lf 1695919)) (lf 125908377215173) (lf 3293455) (lf 8412634131997808754742)) (node (lf 1220745) (lf 5436465227) (lf 3342673) (lf 125352782102592)) (node (lf 12013887651) (lf 1558297154224275482) (lf 8053538827) (lf 117655798104150))) (node (node (node (lf 1122439) (lf 828753600296828940) (lf 1122439) (lf 1122439)) (lf 1499191) (lf 2023635) (lf 1026919677798383668)) (node (lf 87970662154376) (lf 98530627489893313900199942) (lf 3440925) (lf 100063612059702)) (node (lf 981871590655615114) (lf 12396576851988690042896) (lf 3514795) (lf 109958277103688)) (node (lf 15369281669) (lf 122610245099679) (lf 116557293224020) (lf 1035953267077333092))) (node (node (node (lf 614411) (lf 101165405372442) (lf 614411) (lf 614411)) (lf 172627285327898) (lf 16577650871) (lf 954862085505450036)) (node (lf 46732801187861) (lf 57729259986953) (lf 3375413) (lf 116555346772026)) (node (lf 87971467526284) (lf 14698569923) (lf 3506553) (lf 112158642536524)) (node (lf 8486322024707295297670) (lf 15369789635) (lf 126452293746699) (lf 6125012661583527231496))))) (node (node (node (node (node (lf 286725) (lf 720650712538939400) (lf 286725) (lf 286725)) (lf 11141415048) (lf 1876069) (lf 6715425576528734748700)) (node (node (lf 1155085) (lf 101165808025632) (lf 1155085) (lf 1155085)) (lf 21475369008) (lf 25233924200) (lf 963869284760207412)) (node (lf 12147925139) (lf 12101532526851584983048) (lf 3522871) (lf 125351037239354)) (node (lf 2080595991) (lf 186922681647124) (lf 3359103) (lf 1035940072535146572))) (node (node (node (lf 1335443) (lf 882780300735184904) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 13208400238713586335814) (lf 900805694495195164)) (node (node (lf 1187979) (lf 882796791798988838) (lf 1187979) (lf 1187979)) (lf 55530505183301) (lf 3260681) (lf 100062672142390)) (node (lf 84023517546408279781031942) (lf 44535388921869) (lf 3260743) (lf 1035944469373550656)) (node (lf 10805813393) (lf 14967038103) (lf 98963160465415) (lf 1035944470984310868))) (node (node (node (lf 11074117765) (lf 666609713886167052) (lf 11074117765) (lf 11074117765)) (lf 12282388627) (lf 1892559) (lf 1026906485403975708)) (node (lf 3288473613) (lf 125908377182341) (lf 3277077) (lf 954863183674900534)) (node (lf 828750302433935496) (lf 6375989319) (lf 3539285) (lf 8412634141893413404744)) (node (lf 1351843) (lf 122060489244826) (lf 963880277192015879) (lf 1026940570264436826))) (node (node (node (lf 1188959098322862084) (lf 101165002719252) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 105015642841239) (lf 135255098540210) (lf 8412616116499787612212)) (node (lf 1812127763) (lf 7896134315035445444742) (lf 3326241) (lf 7114063930)) (node (lf 15944730714125) (lf 6107603027) (lf 3482023) (lf 1035937873914544200)) (node (lf 30239724199971) (lf 122609909481630) (lf 1035947767908483083) (lf 126452293894246)))) (node (node (node (node (lf 548875) (lf 7305658325498614562824) (lf 548875) (lf 548875)) (lf 1400875) (lf 7047258181) (lf 810733701947621404)) (node (node (lf 9887797112474236461066) (lf 87967910199328) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 5033746499) (lf 3162371) (lf 98964100350004)) (node (lf 12147990677) (lf 13490495625) (lf 3522875) (lf 125352379449402)) (node (lf 14966595743) (lf 14295916693) (lf 3506559) (lf 8043744303011894837332))) (node (node (node (lf 872488965) (lf 891787499989942280) (lf 872488965) (lf 872488965)) (lf 1433767) (lf 16577781959) (lf 918820094346887196)) (node (node (lf 1695889) (lf 909820590197129258) (lf 1695889) (lf 1695889)) (lf 112713432342723) (lf 3244301) (lf 1026920777310011446)) (node (lf 7896026205551422750854) (lf 12248998395249496195084) (lf 3162443) (lf 117654858416192)) (node (lf 2886000675) (lf 1761493) (lf 98965107228724) (lf 8486529212276024311894))) (node (node (node (lf 13221798021) (lf 7305577262904345001996) (lf 13221798021) (lf 13221798021)) (lf 169328347856916) (lf 974931) (lf 819754092523339828)) (node (lf 5435957257) (lf 8412670170696942895236) (lf 3277079) (lf 963870384271835190)) (node (lf 85231410240267290920763402) (lf 14966972615) (lf 3391835) (lf 954873080621727816)) (node (lf 15369281699) (lf 1826911) (lf 109960223457352) (lf 125351439925344))) (node (node (node (lf 1122437) (lf 828753600967917590) (lf 1122437) (lf 1122437)) (lf 9076653869361651826838) (lf 8121147447) (lf 918833286473154612)) (node (lf 10403111059) (lf 8486466157489704943750) (lf 3227943) (lf 109959619084346)) (node (lf 1279038238836817932) (lf 14430150867) (lf 3506547) (lf 954875278302806092)) (node (lf 10847144912193109417990) (lf 193520556703776) (lf 9060728928) (lf 630578721601978376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 74772159791112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1392804) (lf 125909316706469) (lf 819740901202378780)) (node (node (lf 13758472325) (lf 104465954029606) (lf 13758472325) (lf 13758472325)) (lf 15235326147) (lf 3318163) (lf 1026919679140855860)) (node (lf 14295670933) (lf 120410416455883) (lf 3440961) (lf 8456585274)) (node (lf 12819095703) (lf 52232641372183) (lf 1026906486276390940) (lf 981901273442500692))) (node (node (node (lf 1409392645) (lf 74773770665992) (lf 1409392645) (lf 1409392645)) (lf 3691421747) (lf 66527500755045) (lf 8412679153700431380508)) (node (node (lf 1433735) (lf 107764488405060) (lf 1433735) (lf 1433735)) (lf 125908377182403) (lf 3211535) (lf 8412616117599299239990)) (node (lf 1237129) (lf 112713499443340) (lf 3211601) (lf 1035953265466703936)) (node (lf 15235063971) (lf 1794139) (lf 125351036928011) (lf 1035945569153761366))) (node (node (node (lf 188423) (lf 666609717644263436) (lf 188423) (lf 188423)) (lf 101167217918100) (lf 679987) (lf 8412535051706494795828)) (node (lf 9731940489) (lf 47833655337027) (lf 3277083) (lf 1026920777712959542)) (node (lf 120407194820755) (lf 53331750395977) (lf 3408225) (lf 963880279876485192)) (node (lf 1876133) (lf 69825498701855) (lf 112158239719435) (lf 8053932128))) (node (node (node (lf 106507) (lf 82470352060438) (lf 106507) (lf 106507)) (lf 1515701) (lf 7986798679) (lf 8412670159695316156468)) (node (lf 7748434236364146507923) (lf 40136939708425) (lf 3244331) (lf 1026932871938015290)) (node (lf 87971467575444) (lf 14698602707) (lf 3424633) (lf 963882478899740748)) (node (lf 15503581351) (lf 6913024067) (lf 125353654730852) (lf 7305586267904576503816)))) (node (node (node (node (lf 1597573) (lf 891817188951375880) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 15369535652) (lf 918820090991345692)) (node (node (lf 647185) (lf 101166210482214) (lf 647185) (lf 647185)) (lf 14161633475) (lf 3383707) (lf 98964100431924)) (node (lf 7822230220957683957892) (lf 981896882577490058) (lf 3227973) (lf 112156629106752)) (node (lf 53330676293649) (lf 14967038163) (lf 98959939239947) (lf 1026937270387376212))) (node (node (node (lf 4630683653) (lf 5903624713299868942348) (lf 4630683653) (lf 4630683653)) (lf 12282405043) (lf 1630361895557480490) (lf 85769021292572)) (node (node (lf 7600842271574581133446) (lf 12348883024) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 125907571875973) (lf 3326223) (lf 918834386655871030)) (node (lf 1515669) (lf 5436465223) (lf 3375445) (lf 126450951569472)) (node (lf 15235113123) (lf 1558295504352788506) (lf 9060728890) (lf 117656200757334))) (node (node (node (lf 1237127) (lf 8191246158425383026700) (lf 1237127) (lf 1237127)) (lf 1396180759362289702) (lf 2023603) (lf 1035926877187342388)) (node (lf 1204243) (lf 98531217785703672605851654) (lf 3178785) (lf 100064014712886)) (node (lf 981871590588432522) (lf 12396644407632502292496) (lf 3391845) (lf 109959619280968)) (node (lf 12148056197) (lf 122610177982670) (lf 116557293273172) (lf 125352379498596))) (node (node (node (lf 1155211) (lf 891797393983979546) (lf 1155211) (lf 1155211)) (lf 1414162721943142426) (lf 135805122822326) (lf 8043744285419708792884)) (node (lf 46732801122309) (lf 57729796874309) (lf 3391797) (lf 1026938369496236090)) (node (lf 1302559) (lf 14698569875) (lf 3539321) (lf 8486529206778466173004)) (node (lf 12416508041) (lf 15369789603) (lf 8053932043) (lf 7305604282303086018568))))))
set_option maxRecDepth 524288 in
private def p15451 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1dc0ce816c8a1b14344c1c577090924ce1148932930324c400681ec92ff01fc06c80be92fb0a4418482e692f7012404d4979899212aa181c035019a0c0c0344977806a0bdc16fc2df120b241403440418082026a4bac377078925ce0c880ef02b125c6079815892df032401d832b011925b6214842f08cd25ae2028466853b0a7414d8466923b24740f64969847e09524b3c3410a5d23864a5808a89d7066447041ad835a084427581c492cb0a2c16e44e18342022c25684e091c308c447044c5898a12ba494c9290341258611c827892bb0cac045495b87460b9a4abc291059500ae01582cc89ab049426a815092a70a44177494f894a01a248bc35105220ba22c4c52f12c5161614582de8b071294036458185220b3a2b8c91f00cd0a5e14b829508cd08ce11081ad04660842275c4eb09ed09be2ad83ea84d309a422f826e897b016425e44ed80b213b2248c05b092115be0c1891687c7044c1f14569819e25722b3c341129d130e07184c2811301dc0444565830625822b0c18312ad157603b895a80d3015403441eb80b207aa046c0770119084603d821082a301e40a842df80b60b7a16ec05b05b907c602c81f083df01640f7412780ae049a092c0570249048e02b8122862b01f418a408b80ee022a047c077011d14ce2c2853289b7161426d44938ae2124a275c57109d513162b884c48a5f16044a9448f8b02123a28dc5810a5d146628d85188a1f146c28745038a36140a2adc55d0ab5152e2ae854a8a8b15742a245558ace1582296c5670a5912562c484948a2314442aa453d8a2214f22a9c5650aa513962b284e48a3b160c28e44e98b0613a222cc56f08b112562b48458802f125400b44938926005a247c48f002d246602c8918829f06040a7431b810a0c6a18ec08506390c7e042831e83fb01840fe42138106084a174c06305d104be02f812e813701fc04d415b8102056a0acc08102b10bae03182ea85db018c17642e780c60b9a471c29911c5232603088c8829f01e40718163029d14a6066852892c714d41af42ef80c60bba268c58109a12586070812292bf04a407b44bb8456112a0f6c05903d9029625d80a4898f159426349058a42128225ac0a5120a12d2033c05500cd13b627680a49233089448c45238a4614c62c1853080d7015405284b50b0212840358007097924ae191835c801301540044525814a24ac09244b9814a12d425c85810ae21284292800980120b72190c08506412576180835a92b700bc0464959867a015414782fb05bd00260048068897f12fc052495780aa049246dc3e911b52556252853892a712d405244bd897a07b22b5c5850ad611624a8c0cb00db0154036494f87d20d82276c4ed03dd135626684d49243020c490451f8ae2147a4a6c1b3043114ae288852a896f12dc05248db814a0d8446d84b4898700c402a80cb02c601a42618100844f020c113408980aa030c044806912971294257494987a21f4a285c5850a15251e29e8511096525162bb8516844f06e41138212928723b41f6494188d2120a49fc58b0a9f16142a74579899a13da2bbc5790aed24f62a5855d0b1d15062c28540927708e412749399212093249bc47307aa123249ac239049924ce0c98284925b08ec13d45878b12161c48644c38986160c251490b8472242a277c57109dd24a627184a58ae21292294c0590a51249602b80a51256049a485c24d09fa09ea284c5890a1113ee12684f59212120a119c4f509f608ca294c03100cd13ce4858482895b160c25644ed925213ba24bc0591259124627684f30922125c2508529124924c625c80a4924b2494035492f8ae21492496c1af03d913e605284b5092213e411944fb8b0613ea493c927014913362b884cc92571334494c5710971249e25d81b70245249600482de89931604264491780ae00cc0658067014a245c25044d78aca135a48ec91d09d9248e2c084ec89a7160c26949218366084a290c5810a410576040815c899f133c2b284f0923f132448ec5810941246e2c184c2897b13cc05284970979057e040815e923306bc0f5415f81de057a48bc58109692366040815e8a0f11a446c449d893a141a27ec4fd0a11126e2a28485093615f224fc469121a127c2c3491584f6115c1de4913825609b2488c2a30671243e0a6816a921b11a4246456d8ada1422485c24f121315d427fc58509fd241e2ba8484893315dc24c8517050d127e24f857309092416248853506b9240e1b28386920303e412748ff88ae093a47ec469090923ee0ce83ec91f311d424645138512098428985058b1214122abc5410b0a155a47bc19d0511140628082890932145a47ac58709fb162427e48f3846e093a2a1c5790a8523c607a80f308cd14fe29f854d8b1215322b6c5890ae5154622c85510af215b22a4c5890a9123be2bc850091db15dc2bc855891d70d941c243df85320f7a474c08506920a6419048e780c60ba423c82e691cb149c0dbc565099d02ce05980b9005906d60da81b708cd238e031834905cd23861a980be91bf063c1f048dd867a0d7a46dc5810a690f8e08381cd00590f7e0428349063507961f180bb07bd07460f281d10059157e2c2855e91b3120c46bc48b11ab15cc469c5890b0d23462368484919f11bc24248cd86e60dd401648cb847609e2464c1b9044e07f2463c3690775) (q (ReplayFast.packedGroup 6 0x138616f80370032131c0a180c91012060c1aa84e08a530064054805d0a511fb602e80770a531fb417c87ee896f060c068852485b3132c25b82d902490bd617a801981520b7c01884c70286200406588050a52019c17d82f700c2229c01880e105e202e405a84a10946132428d891b0ae2158400c88ad072a0b5c16c832306620f8445583b7062914a6029852905f60bf445945298306032c07085290446128425284c91246158416d82d91301201617d82fd10c2032c01882f100ce05a4402480185f60bf444745b384ea16ca263c05d098e231440d47f786460b2a249c5eb098a17ba0f3c03700ee03840c187f3018a12bc25584cd092614bc0f381228b0f133409244c7898e02a22b8c189072e0492054c58700c615c445e83051171006605480250032026c16581610fed15c60a185870ae2018c4448063060a22323fbc381020515c640083550b0e0c143fb82df019600c42b8806300be21d2400c7f70b0e0b7c02f806310e20384065803105e22004033480581c200c4400c4a10946132448d856102060e541c083b48fef0b7c05a8063004205840b187f702b221fa3fbc02102c202d416f8587060a05640b18063110515c60c1857086ab0fa41aa47f382d21fca3fac0370fe7031404544e182d213823f8c4610725161e031805d103202dc05a82750506207a17ac06300ba0bd4411882b05fe20ba17ac2f5104e0bcc41b42f585f20bd22b8c92900cd1356030805d1022034c40144c785f615c225ec1af0979125e1128496898b161c4a042df85be131426384d500ba04fc40e44d580ba0be43fb44c585be018c09f84c50ae222e2262c06305f61312263c2df09aa018c02e813f098d135616f813f09a90b7e031805d05be1fc4434830510d50b7e16f82fb0fe90b7e02e82df0fe5149e293892f036e24c4005812485eb0bd441247ff87f6106a3fbc13f10351fd617e886c8b1f13fc129457185fa22fa26ac06311710d56031805d09aa0d54263c819098b0c1445e435589aa018c02f83550b1e21ca1aac4d506aa04fc182806310d615c4178835906ae13541aa83b50702050c18080b50152018c0108019006203842c7888b11860e34262885f098e05840b1809b11020cc41e2815a898f018403188a90062040c26384a70a5222c2262c1690989163e4bb857186aa13541ac813f072a0c14031805f10ea21ac0a1803101c222342b8856086ab135402e8063105a163c1aa8359017202d409f81430fe220143fa839507cd1fd602e806300be1fdc0c180e100c2203c29282231029163e02e806300fa01e441487ff0786236219cc099067106ae0d589bc89ab0bec17c835506ae02e405a805d0b1e20744bb839507ca0be417d805d027e1fd43fd858f09aa050c40444d583060edc07084d5024a200426583c30a62271441949c79286121a4e2c28f0629236605a802111b1270e27f824c92ef02e405a83e6898b022c2628102918b018c02e881905f2207216fc06300ba1fd417c87f0802b005400382de8ff7018c02f805d0ff60be43fb480980c6017440482f9100920e60cd81468b1f018c02e858f118a0c14416458f85f60be441c44cf851625da0f8c1f1099e049a137c48d04de163a4e0c8f9050e26fe28c85908013129c29382fb001126f611184bc892312440f64513830e144a4ddc35b129f253c29c49b986a20ba2225c0af015a112a4dbc331136b0a4c18d49b38542119a4d8c3c307bd13560c380e702c613524cec987090d0eae095847d07620eaa228c44f08a226722f8c2730be10eae1bb83c505a60eaa4d7c3fb083126b6121810d04b10eee1e983ba857f026410c42b185620afc01649ab80fe020c0f0821a9353074c12d491d923a01a24d3c073041926962a4839a8793021404083c888b311642a28384934715d427f89349343021403f8334933f0d9c1c3499d870e093c2a3c5030a8d266e03f8083043112762378261090a12742bf494b805e01a44a5855c82eb01fc0408131026a05d248fc91f024506f60de81bf08cd26662e58320932f064c0ac4995831a02fa2c3c5870ae5264e4c388ce920b241416e493f927e0ef24c4c02f064e022a477c3b90629135e21881fc8963135c258808a8bf725541ae4229810608a405f452580ae14922fcc04f00590bb61a782ec85a70d2416945f1847e095a28bc8ef0a2d17a604c817c8a870d942a145e787aa176e49b85d587da156c2c74543926e0e1c2a1858c8b970ddc1e345c181d2056208dc11b0bf50b4e14c82e88593026410e401f8592007c169459980920cc414982ca8a670f4c1f6411b8be2046c2f4432f86e20e4a15ec1e104b1046e2fc89930aea153c03c811b0a660af42ed85410a16136c03d832f0b3202644c48910865f05b42e042bd80fa01dc2f3839305460af416085cb0baa0d5c19745fd825616e623e83aa8b4b0f541f644dd85821072135c47d025609aa0b7c3cf078d046e07c811b132a176a08dc0f900f201dc08d859902de13742bb8992823703e42fe846902361694242857509fe24ec2dc45e780f201f41b183710bcd265603c807b132615d42858541070e262622b8988932723f42fe499184520a024c7c119072526361ff83fd00592446488838493170dc41e2498984fe16e22f3c3bf0bcd261e4a282888bf3175422185f88be317c422085f8930b08e413f416d80f2) (ReplayFast.packedGroup 6 0xa0c452456f867e15ba4f2c3b30b9d16d624f85b486db03841b6839a93c703f4479427b847209ea4f0c365073116be2c685ae93bf18141ea85e28b6316c41ea85b48bdf03f41c545eb8bde17aa4eec1c1104d276e030805d0415116e231845b04d9276611c84948bdf1e3c2f749d78476097a493c09b0439031e3f8841c80130cfc0044039818e00e2482c057124d144e0c085128a4f015c29344f1830611c20f6c301006a01a2033c4f1094e019c00381ec8ac3002417d81b70ac2004c0028904841b074c1064977883221d4158424f930e120a0edc24f051104fe0ed89770836118c09f825893ab02640eb821c93a701fc042833693a322e44c042c5858a22c20dfc1bf1059223e23d81f9111d0ade1fe82b70831273e20f841b07fa0b2a269c4d309450b6623482d8939b066414049cb88f610d24e4c111114d26f6224821286f311f41bc4805900a24d24ddc2b706e60e4a29fc4790a7d269604289a49223055448849b3809e106226bc03b09ad2696149802c88e3038409242d985b211c2455c8ab079502ce1bf81550166265e45983ca81670f141e3831d02aa02ca4c7c47b1172119a4c2c03100d1260623e853e92ef106c231825492bb0904121802c9173091445c492980c202dc49448b9848e00b23c7c46911710d5e1ab83ee8b731e3c2dc41bf845606fc109491388fa244a3cbc09906691e46095826884b7043c12d45fd8bfa0ed22dcc79107b21e5a096c12d0b7124fe07580ed08cd203e0d3880e927b0634140493993462502494c05f016a0a04134491186fe0f1a238c4710f71242614882ea920311cc48046db8db612020e4c1c904a9207e239881f091102a620080a8920f0ae4199490191a60f6424648ff85660e4a40fc93d073512d606984b48b1b24dc40f858c83b326942b941c98392076401647fb928e0d6a2a9c46f0ff50296052855307b523d6239836907b224fc24648ed829205da2eac5d50919113e1548770877b113c1de48d991f223d4435451785520092127c517049d235e1a583e090d30d344348320918b0f441f648c3853a0bba45fc0af07cd22e646b848486f30de4233475388e21d4a459c34b063922c60ee841e915b0ad420e46c588de11ac36248ab86960f9a36dc46908de11ac36d48a982220e4a453c08100fe05ea356c46f08da1ab2445c29306390d8e1b184571115223e21a888d86a20b9a262c3d50989222e4808392863f0a4c18f4827904e094a3d5c3d30f5522261ab83ea910701cc188488181f21ff243fc3d90f5921de4a1848490eb0ffc0e5841a8f670ebc3d9487388861af20d1c47b034521c622187728ff708dc2b589068a030674280454b85b610e4242857b0aaa109a2a2c55b0a961514239836507aa1fea436c47b04d920ae41588ce82e3021c0b8486b846e0932434c29f1365011e023809a8edb110c220876c88a303f41c3c451070d218622184410ef120d641a87388f03110c220878090bf110c2208720906f19c42218694871323fc1c44835888a1c8a419c4450f1520c614c8349063920be22084430c5520b60eb8216905708dc49c47fd8ffa1212414c10b0059209e4848486817702ec141482587da23b424047ab87aa1eaa411c2c3131d207e23489828b9f00642e745cd8032173240dc193050120660a48984902f026440ac809090d1f1622087c49023115c126447588ea122a407c1a5017d203607c814902f520262ba85411221201e4a0856d12c10a861508293083106fe0df81b30835201647a848a81df0644077815a870f12142ba84ff0a820e1a401c939090d140628088f29003110434c478f87a60f543c747fd8b1e15d23fdc38507320bcc1f5453f86f6119a1ddc367077614fc1c247f98fae0f4c3e447f588821cca27ec98509fa24d23f9c3f5087d1fbe15488ea8fdb191c3ccc19d13251d5616281e30839062e0c580be8a1b11a428645e188721f322c9c1d7083d05ae0ce816a8acf1104394456588821d522aec18b035114a63cc84410f350e1e47f838689c3033c4dd4009819e002216fc46d05bd00e601c808c89af03244ae44d5831e0f9a263c0d30acd0226017808880a70cf402944b7806e1fca117c22f09ad126602b85648927030c2ae4491821e17c21f2c07900f626121cec34f074625f21aac46308690bf6232826c802b005424842f586a606641f242df86ca0e7216cc47708da11cc3f342d788fa11ec175404181ae01020f3c371078d068e23382970153100c0164053851a0c9418a401980be006402e80530ff61fe2029c0a90032017c17d82fd10ed00961b38384803302a416f84c700320094029814300c201740d184d510060d5402e80610286200c0c180e10042079c09284cd09c620340d0816102c6265c3fe41e780ba018405c80b5072a0e5c1f38812834702a416f84c70032009402982f9067e050c07081e7072a20240c180d306aa04942c985eb099a149427182230346126424341e781520b7c2638019004a014c0a1880905be02a42638019004a014c1aa85e1072e02a416f84c70032009402982f906aa124a029c14300ba201c40b805d10620d0c03e80611022038411184b7072a0e5c4bb8834804b02e4012831d05ea0064263814305be0384054806100ba014c19183310fda14a42708811100e060c0b480c50fea12bc25684cd05b2049405182d703cd))) (q (ReplayFast.packedGroup 6 0x24a425e8933108906ae212885681ef04e441d892901be03dc033890481ef008442a800d107a00a405e80f700fa063642883c3064103de0798843027220ec02b8929126213bc1158919108903d6116884a81e7008442a800d107a03d406883531096098c1f3409f830620fc1a984d4813b0d2c2ef402188660082033c02700f6084c4224021804e008403d84891089008609c883b12520624005884f072e037c292400d801a212c12e80590041003642380cd001a002c487884e80b308c4425400d827220ec03c818701be24a4482400b909603cc006884303ee002c12e802181a20a12006c00d0fd603cc210800b04ba04e441d80290042212c04e8189030e215441e834f1266211424b8923094201b4178895a8043211c49480cd004203cc21084bd108a002c425825d00b201e448f400d801a03cc01081391076050441f818310a607c421088490402211c42081ab00f220f4217842911e10036006884280430634010809f01420cec0798421027220ec49480df005201b417882e7072a04940db80670862210a010c06501420cec09c883b01be12842648923024a0e54429833d052e214407b884301ba03cc210802101a2125c4258229108903ce429802901e60bbc09981f1005203cc1748139107606241a081ed061a1faa0f6c02901e60ba417882ef072a04e441d892901be049429281b70006154a079c139107624a406f833b069e0d2442a885110a6062403e81f10a4a214c0f881391076015c19d834f10aa0624494834910a201f429784a100520e541758309061a21340f687ea8017002c1a78855027220ec19d818910a607c406f89290692214403e89048017214c014822f05ce04cc0f88029045e0ba421082e706f60e5409c883b1252037c0c48341124a01e4005883d108603cc216422f930206dc253830d0fd6211c1848303109903de09c802706822154117824711f20a7c07b4981827220ec4c0818910aa0e8c06883e6930304e441d80df02450c0e181885692970f1c190443383e2214a216c42d0866119a093c12711ca02e2494c21f004e084c4228221108d236e4aa894a85c7061417145f980f613e2293c52705b903460c680d110a60c1442b40d181a2063648e87ea81a3063441f885303e2034442a847980da12a4215c53d098d07c606780d303e107fe1798964831b063442540d18332212a066c0d1019a07c6494883e832f065c097400d83fe2122005c00b001a07c2099c3a310a900ce0c48185107620fc09980330fd5098e116802701e6098c233898108f207f2131c027045a10ac13181fc85c70d0446d4297813e028419f833d0682213c428885509a60b8c4234265852e17e206ac84904ca20ea019c943108e03540198069094214841a9834d10aa214405c8397133f04d441d49698066253e0678068929703541b0494385f624a60a087ea84c7098c42444bd80f612f248fc933107924760a28848921f0cfc42948f9878623a202cc22300b213e2035c8530842088c47c899b00ca01ac19f8341109e215403182e301ba13ac42548f98006003448e42e38842063c1a780630862210c42b82231336112405f885301b61fac18288f910a20b8c2df48f980fa0cf403542e385c60d3c26a417f909605fc1404139827221222e0c1110b810c6e067894f0635236606882329183030c4a5411f809a047a18dc32506350d764a3835c914b1494293875380260b72239c4730ea5155e2ab899e90f30674487486583f2082a2b6c8cf0ada232a42dc2c113a516ce2d988f8810701fc041821a83b708e40ed4859840e1ffc0fe435588be0d52410c16503410f361bb83cc902707e413a820484b7074c12d47f185821fc426e415980520df41e5815907890cde1598319066d073e1ff81cf09b918160e982168bd703840c481248bcb157c2f1c9c308aa10522efc3c311bd13d623784f510d5177620a84550499176e06781ec8ba30c9c270424f88de093a2e7c8cb0b87083c10b45bf8746238a14fc29f07820c82015c01d005516d64e8802c8b6301cc10341a39172068a2d7c5b50b5e16c2076c0e901da0f1a138c27112d116d60b485b08a9b030c03444898456084a1dec3d311a615341de84888b6726fc14445b190b6058c42c45af82ce21e22d5c0e7024916561a583c3136915be00d856e82b306540ac456f80520b32269c34905320bba21ac29311650b9617288b912250c6e19e835c84af2574016810704ad0b9620082e5086909be1a5831a835b00c4071816301960544269806881730d0c14782dc816b250c468405f8bd6017c05a85af016a017c05c81ad0bd609d41374553894e01a20d6c05f016a17ac468857311a624dc02f80b511a215cc28285750a82142c27f801908da17441d985df06ca240c07f886b0b7e275c4658553044a10f420681ac8507279c2b940b98bd624a405c826f8b6216d205cc8d10aea13fc030805d10d6070410140b580be1e3c2f2405f8bc617ac02f80f913ca150c302405f817202d41f385eb00be006405b80b500c6017430289df0b2a16ac2e78473076617742f385db0306170c0cf88130b66097446c89c1050609bc11188c10ade2082409c06100ba2294409886504ba00c403480fb123d176e1b2881e80bf17ac02f805d028e066c4ef85da93cb27942ee45db8bb618124f3c8d3126d229605b80b500c2) (q (ReplayFast.packedGroup 6 0x143604c817889f711043b544f98d6e110435c44ef81fa13ca0e4c1c90ec513ae1bc886a824f1184093437983820b2200cc01906f1062e00c818a842300641084225803208921a1c019068509c600c8270834700640d14119803204620f4c01903d103ce00c80f28273006409c415b8032056a054c01901510b9600c82e4800f0064003426580320992006c0190019135600c898e897b00644c642578032095a07ac01901e912e600c880e896300644d244998032257224bc01911710ac600c82b0892700644bf4489803213aa1f1c01907c5074600c81d0817f006405f402d803200b222fc01911991176462855908da260a22cc44508b9102e23683650476102c204c409081e1162205c46d06ca12042ba854103e2102c475402583e2102c012421b8132086a05bc0b70e8e117622087488867248410c41c988821da205bc44508861d8202fc0190391017614582ac80470cfc16e401993b609d402f80b700ba008c00c81d710b1006600c85c90882173220ac4530829017e4ed827700bd10c60cd828880bf0ec402f442d830a0682212c3d510490fb6193849286ff089c10b418b8102062a128c5ef01fa0942007c8a5001e149a0a6c14d11e90a5e236829686fb0cf4193835b128e02321bcc8cd072508961bc85b484230dfc1be802c835f06bc112821087b308542d843d3869a0c721cdc87f0fa50dee46788d508e909ae135852301710dbe1608592848f091c4af436d829a09ea0d8c3d303610d4e2208066836305340d84343838e0754016433b88821e3218dc4410df10c6631784510ee10c0e286827a85fb1a24305819d0cb90bae220874485cf1fd439a42bb80ce187407e86fc856f0704485429f82c60a22128c54704a10a763d184510c8d065e0a4816e81e303c40cb41bd88be11940de89bc85371f143e4429788de11a4367428587a6127a138c109022a00b20d1c129034503160c080c4835b06040d641598632056200dc027003509ae1a189c484c70c144b441ff867e07fa12dc27704b50646017854c82bf06440af40b388da152a00dc01b0165097e148829b0725027e1e1809e818b0314410423d875e16620c3c1870b5508c6024829306620b32117c45d05f9046608c810b0151019e330869f0d42019c114c289128a23f2033c6a10d3e019c117850680cf1a84114869f0d1a1a141ea8066845f06fc34a869f08760ec43344229875e1a1411483b30cd108a634686a107aa19840ce82290c1d08b61b2880883d30b0415b841908c20ffc1c98823105104060d9848880cf19ec342836508da1a342d385a90cc2121443b85750ae615f40ce85410a0a15242ad890311d60e6c1cc836d07d600fc145810109821484264848f00ce12640f4823d04bd08a6346869f11a215f42ad86a10a8a19ec088868d111219cc1f6819b0bd107660ec8480844703e4476420d91c60cca0c9c2bb0b2505760c9815c840324b40b1899283ef261c4a041f1847615aa0f7c9a311f907b611889cc83d70cfc2b041df830606820dcc43708d613ea0d8c90d0b16142c2a7891483570a7417341a9868a23ba058c0a7016206a20c6c1f3122505fe22284430fc1056e4c681e1083903a6074815a808b011404d413986fe0df40e84133869a26da01dc03b018a05942588150825f075410e412786de0dcc44740f592ee21d44c682b1116103ce4ae825881ab08fc139826a81a3083c13c40cd847e09cc48940a183a609c204fc19511ad01ae13b820c80c715cc46983d912190186220870880b3070426e403383320f9a010c1df023a096200ac1d70ffd003611889948017034c4b3400780922692002c84b000a02b40688280800b0054427800d000a0d3c02c8854800b0054427800d000a20ec4258187107a0204031818909d62152002c02110a600544278847000a210c111891d0fd6002c068812f04ba00cc250892303d607bc003842109a6254c428806b109900ce0108853002a213c48e87eb108e03342ed806d109a0bc414882e68043003400a884f004220ec0c48132804300541d4884e801b00844228015109e018c068800d0452212a006c847000a210c11180cd123a1fac02a800d002a213c1a4885100fa13e2010c853001a00544278847000a210c111891d0fd6033402a807b097a24c421084a50bb6213414889b9123a1fac42984a50bb6213400a8309109d003600688550682214a006c015109e0e741d1884d10a624743f580a1002a213c423800510860cf41808851001a134a00ac853108e00144218223123a1fac06682fb067e06ac00a400581ea214c0308847123a1fac068885713360c1405f80f306a2213c0198353069a07f442a885104ba008406a8397024e02e4002852b0952027a079c85701e610c442740f3884224743f58305108e03341a6885101e6256207bc03500d5027e17d894e80d70c0418d4067867e0bcc2c24059830a06244cf883e80670d4c42a805b03e20cec0d881b91082211411080330bf100860c480d4801b0334035400b8052002c427800d107a008419d83470686063442a402190a601640338433004204e441d892901be027c41f81830a4903ce29584a900d9027e005884f128605043f58139107624a402b802100b210cc033817f09710086219813910760e540108855013e03cc42180f704ba212c005884f035603cc421800d107a) (ReplayFast.packedGroup 6 0x114430a401d819a0ecc00e809101aa1e5c15f834d09750356048801d01320812048c09104b6007204ac7ab0735024600e80cd002e028404a80ad012210cc10e40a1802a075c0354095819a005c04a806b03821e3c050869d086e1a6204ac01d008e03344cd8449088e02fc08e81c7012a054c10883cb10620c741498882812b0254033878f1001025606683b1002e070414b80d5090a05242ba857309fe025449a806108821c5c1de870481ab005c0e08297133612e444081768143005c05080950a0615fc242846f08d61b5204ac93510d61a92035c5b11192085a023c095025d007600e8047012608740808218808f0074066807100d603340c98144803b007400b8047069a0ccc19a8447054603540668447002e055c10b81c10f1e0ec40f7415791920f6200ec0cd008e02f400b801d00e6111c1a881fd00d60c442d883b1054607040ab4047819a011c0c9c015032603ea08ec37f0b61011e08e81f50976011a0fac11d003a26f402341458f1e097a08ec241019a01cc03580171336090c0e081c7023a11fc0a2802905de0c4415181578f1e07ba0a2c24904ca230c188411d8482266c22480bf019a01cc0a282430382005c14b806b02ae12142ba85730a82234c1908333054607bc0fa811c82af0334102809700e6090c0e381c1002e0a5c035899b02b208441a182d302ae0cc44a58311079e0b544b68235090a127c2ba857309fe152416f824d13c2108a121c37f040d081610e8219038e26f2050c4370141007600e81c7124d03d610280f483df07bc16f420583c20814083825884830ec406642098f3e1144321420588c6090412182b1083101860308706828b0abc17083108097012c01640cd84aa033400b80d58c0a074c4648277040903361408255087610e406681bf0d25033621c843b04aa03540df87db087210ec00b81bf0daa11bc242857509fe033421c843b002e13ac36a40d5828a095406a836f01f7164c0eb82090439035621c843b002e1b5432080d50f3203ea0a2c1450501011e0238216828b10e421d8255028a09cc34981d705920a1610e8095139d09ce0df84390876095400b86d50fb611bc242857509fe21ac22181c105921dfa0a2c255002e09cc0eb882d119208140a282068503005c0df84f884e710e421d827284ab005412a828083a30dd40e84255802a095400b843b050a0a5c242857509fe0c0c0e0878f0db221ac2a34303802e0a5c24285750a161e3c36c85cf0e210a161d7801505090b7e33e882b0d9107be14b84850aea150447586cf03de20ac1b2868685a708440ab83ca850b0a1412ac1d304ee18140de8254850b0a141aa8547002e13ec36c84510c8e20ac0e082c905c90a16142837b002e195c36186d708a223f430a857509fe110c35e82c9013207044088808850b10ec140c01709f1094625c817c83bb08441e241cb83ba072c016410d87fa0ffc08641f583ea0e12104c44b12f507d61b383650cfe115c1b3836504a218d20f7c49b0709005e0df8016808f011c10c41b1805a12f4096c2b5083103fe1ea88fa81f71cdc21c871881ab10ec2f040cd88861dfa050c44508821e1200bc1ef0f1e0e6421c8765076607bc00b878f0fa5005e0f780cd0732097406a801701421a6206ac25d03de0e6406680d5002e11ac07d86770f2612441ea85590c6103ee13a839908d610e40f780fb0922199c340807307aa0d9440f854301fe175207dc1ef014203ea07fc0f9024220e207dc68105fa179a00bc46b0f1e1c442fa85f30f461ed411c838706ca234407f80fb0aea15cc2b58549002d035606681ef07c503361cc843903de03341d8875a819b0e6421c81ef04120ec43b286eb050a199c24880d5019a18940fa81b110360a044e68759079a0b4c096428586060a1424f814905be1d621ccc1ef04121c2c0f782090fba1f341cc80a10d250e6618182850b1a127c0a487c30f5e0b7e1e785ca83df0f741d881ef041210dc16f83b30f4d0b7e21b820907ee1eea0f7c3dd0762082416f88fd0aea150421b81ef0e020e641d986fa85bf0b7c1ee83b1086e082423484910d161a0c49b858b0a820e641d9867888d310dc104846901421a2a234c4370412154c23480a10c1911a61ea84690ab306742ea455381421a0a16fc3dd076210dc10486e50e5a154c234843704120b7c050865e8aa70ecc39343dd841210dc21d878f0ecd0e6e1cd87c0825b0ddc1ee812c8a9b02ac45f454b86e2119a18cc45f09a9097e0bf825e85cb05fc3c1425f863219d208ec5b91219043608e810c8413097c0fc847b133604ac13a82e50f2201bc2248209127a012c0a344fb887613ea2a3c66b08761a62211c06708231104340440f8e56110439743558e9e10ec3d1425f881e09d423d81f9133621941da813d026e01bc136835504be125a207c27500e62192204c199017d07be20881ee87ef23442ba85410733103c47542df84720d94204410d821a00b200bc36508d6108c1fc83f705be0e6400b8189036e048a085c10b00310f8e39e858d0e5502d61ea80b484e7151c3ce423f847e17c413983e304a9151e34984510c81149e47980668a4713e40e4402586ce009227cc4f90a461e3c293452b8af2061a293c6290e361e643af45238d7618443548229033a1ad227cc4f906f61bbc3b2871b119e264c2ba819b0a161114496874b0292)))) (q (q (ReplayFast.packedGroup 6 0x2672013c1bf004a008402c86bf004e0ebc363801d0dae1b7c4a085750abe026419c82c910120a8c0e0841480b300840128445037e1b5a013c02500421b34236801d0da612042be80270d72016436385450dbd016601280210d9a009c35c86d30222016435f846d003a17a436f819b08490166236801d090215f42ad888907aa1b7a013c021004a009c1d986c6804f11b400e84810aea150447582a306720084012846d003a12042ba854111d60a8c35f84450dae106420f83f100b2009c03340598042009435f844503c21b5a013c01d08da12041b2857313b21a9a012c021003a009c02c806b004a03cc0f080f9021e041c089811d0546121c2ba854107161aac3608613033a03343ff86c480d701640138021003a121c2bf84410a321abc36880a10d5e15fc28c810f086217a202cc1bf00b2009c010801d090e15d427f84410cae0244361881708ae0de412640598042009c035885b0582007405b8655039e031c07c8109022a209c25e8058816f01ac00e8021090e15f42ad857509fe136c2b9802710b60b041d781cf025e02dc06380f90212045407384bd0ca2277426e40c781a2031a073c46d10b603e40848115071e12f426e81c10ffa181c0ce816b08ba194a05bc0210c9e1ab41b189af0d620fd44ec86a280d7009c010801d08821abc368806b075e1b2a035c4870afe14642be855b00d6028647b861480d70264088817d0db2066c2d24027837e00840f5402590b6045c0864021804e11bc00e80a101ea00940f0802101e603e40838113023a0a8c24185750a1615042e7838b0df9009607a806b004e00940fe80b708de0074241857f0a3215cc28285750a82142c3cc879b0e1208ec49688cb13ae09841448513029606bc0b184f71206161a05bc46f003a120c2b985050aea142c32186330c3a08ec49688cb13ae102c130851301ce06bc2bc8124804b009c237801d0e721b9c05b87290816120439785750ae6142c46980250e620ddc3a2892d029205bc24640258a82009207ac02700d603d403380fb00ce08dc237801d090615d428584f304021e6438440fb88de007424185750afe146428584f50c7e18744658993050e067c11940f580ce08dc237801d0c4602dc2778728816f11bc00e8735090615cc46983af0e5e24dc3a240a1804e11bc00e84830aea142c05b81d103c2173c37c802700d611bc050801d090615d405b81d10a1607842e7861d003a120c2be855b0e12067407a83570dd902de03580fb00d6009c033846f01420074241857509fe04fc22280b70c86278c3cf413f88de0074241857f0a3218b447b877a816f009c03580a108de0074241857d0ab6111432187cf033a0d5c1d980b6814301ac07d813e80d7009c237801d0142120c2ba84ff032e01ac2f4819b049d01ae0e8815b075e009c00e825b00ce13d40e087ff00d507460ad8395004e11bc00e84830aea15cc282850b03c6074437c41e382b60e54237801d090615cc28285750a16009c222870d03a308ec49688cb13ae127429581ae832f03e4087852682b706fc237801d090615cc469802702b61dec3c689370ee9056e222817f0f6224dc3e7413f804e20d2068c1e30031028601380a1075e1ca4237801d090215d4285813f0e46026440484570dce034415f413f804e11140df87388143009c3978027003a1cd43a2846f05061202013c1bf003a0284013813f08de120c2b988d30882093c0ad819d08ea1f4a0adc37b0c8d04fe23784830aea13fc275844104b611bc241857311a611d434c4027814204fc0ad89ab01e6044c083811d056a009a079c1e104b203cc23188ac81e707844d5825901e6118c3aa415b803a1104283873c827f06fc09f801d0142056c0e8413f875e04fa0adc46f05920704241857509fe1104435865c814307bc46785750a1602840ad819703c2173c10841978142090c0f7415b814203ec0ad40a184b604fc0ad83af0142065a035c1d700d6065a0adc8cf0aea142c00e8443088219c427a81c10b9e056a0f7c1bf10bd056e2208192827f09040ad81ef046a04fc237801d090615cc469857508820924102836503e21c1c49b871083e311bc0f842498a521e6431841f18ada10f40f8424390c21e644174021822e0082120c1fd02b508d612d815a81f7005407d419783ae0a120b5c8fb032e05aa108c4430c321e6437a415b837e056a0f4c76d08a220ba0adc15b03de11040f482058c6e1e643d641e9888200740f482fd132507a623784830ae6234c2ba850b09fe23cc22081e90c7a080438341e9888224dc3f6415b803a07a410282c902b507a60f481c109ea11041bd869883d311bc241857311a60b24220844303d22182102c1c109ea10420e6c1cd01e5074623784830aea13fc220865d0c42278c392410d858204340a281d1072500864d581e100420af44dd82c7093107f608b8277135103d64d580f483df06fc0f741f586e2265c0f341ef85ce11041f141eb888221ca0f4c9370f05064e22186f682e30bdc40e415b888221c20abc2c1083d043626e885b021a1fc2010c9ad023a107423180208053032c0f5401b8052006a096c3fd025903c613380f0828b0dcc47f400b830a002a097c85b03d104764d5815a81ab025c09740938126087202fc2a9054e1bc2013c2770932095c013805e819b12142ba84db02e20872048c6c30cae) (q (ReplayFast.packedGroup 6 0xbb421781aa8003227c05780ab015a22841a0800107d2221406d84931016217402b8071837a227c06085fb0321015e0008057113602ac05680af113e22841f488850926217419183271062227202bc0ab015a02bc44f88a107d22214249885d00ae227405280ab015a02bc44f83e9110a124c42e80db101606f44604057913e0fa444280ab015a02bc249885d01b6202c1a081bd051e0c9c1f684af095624bc28d80b907a20c52000c8a10002226c001885d00ae221406d80a700e22272053c0db101600bc44f8341037a1384052c89f015e0c8c195888b1131015e03b805b113e06f408e889f068206f444a82211126015c29c8537125e14c425680a5113a0a3c19380b903520c541cb887b076e057c43740a5913e013c01c81011121013e191832b07a60a4c44c404b837a0292001c0d70415000644f88a106820004027889d0532012c42e80d71016015c29c83d3094a0cc4001404b9142227c1a0804b096614f402b404b91420004027889d0532029c087880b01b62254442822111260f4c19188e9007212dc448886301da06cc025410f913e0d040de80570a7202962528190809f227c1a080570a7214dc2528531095a22540de889f0442225c44980a510ba0c9c01c88910366057444c804f0322202c06d810f029622120aec05309ae0edc1dc816102ba21ea087c0af014e0a44185802d05d2239c214893e814b224c44f80d71016228c13182151121000e2ed88988003227c45083410002217406b80d900ae202c442889f037a030402a85390a6a1294005800300d1015e0de889f01820d82000c89f11420d040de80c1015e01dc000886f00ae062429784bf0a6a14441ad832306560c9c44c889d07be0edc1ed839512f9000644f88a1068206f40608001110a036c4058895005e236c0344071901600bc44f8341037a1742000c077113e22841a081bd014a0e540f0800b000201c4087889c80e30154405807111c507860de889f018202bc29a835b065625f444c40a59142061403b889f068206f406081e10a5e029429a83b706b60c8c19381e283c306f402a880b00e20ea42e341bd85e2227c05781e111460c1417f880b1132035c06d829112fa0e7444a885d110a0ba41ca83a9074222841f4818510de015c0f481bd12d907a644f834100ee03042c480a506460c9c1db81e387be22720dec221037a224a0f0c89f1136076617c88a282fb04dc437417b913e02bc1918327111622720a5c4b710c505260bd820f103103ce11c83791005028638987e703b2028449a84ff01e5028605089610a1603ce28a81490fa902860e0820f01e6092c10d80a082931d0447b8649029203ca050c7410d36192401285910142076c0ce87d4814305f41d780a10295077604c81490a2a13fc285893b101a09ea0a4c289033614341648149056d076605b869a83a702dc03341d1878609ba0d1c38d059d056e2a084ff02b505d60d187570dd205d42398239100a122c0e0858b0a16170c13c41a3816e198a0bac0150aca1d42012c5190a06143c012412785420f4a002c00500d104660698360812b008423d8095133605d4454811900420dcc09380470631049e010812703f204644e581c7061a081a0bac99b012a0e34010811903f2272c023829109a904664cd846102320e4c2008407008e0b341d68441088a1dec3ba858d0f190256010809508c205d44e98119072505d6010809508c2208c20081f904ea116c0ba81a2812b025415c82b3075e223a04ac8a908ca0dc40938869120d024604880950f69073e19e83250ad107362648521072e0d1c3a985708123025404841b5802e141a0d8c991043106be24b8224833f155c299419790ea0b140d8418d8c9603f43d4417d8f4a03f4324416f86721e5c15183130775052e16c848c82530aa433641138226113a035c37100d504560fc886c80df09140c6405180de014204bc129048e15740a34051812e0454161805080db2554036410b838e0754085834282130f5408441179276088c13d40e7805615bc00340b387e602ca05ac1bf029602d43c18021002e06fc0a580b50e4218ac3bc819d03ed02d605b81bf0296045c010801708861ce40bf89410ae6234c0cb817d02de039c38380b50dfd065e31e89370c6d05f6340858d0d1105be2ba857f09fe142c28c8024822f02dc1d7814b037e045c41b414b816e1114220878d088205bc2228021002e25040a5857f0a3205f400b89410aea13fc2bf85190a16065c012871f075e163438e41978dc21bd40ce83af016a1bca0bec17d0cb505be05b844502de0d4c22084510edd05f647b866e82df1104316415b81fa094c2098388829725042bf85190aea13fc30f86190c120a1c144880711b224d209fc0b706a504be4538250823b034c171403b830200ea08bc1e90411044e15582a70e9d044625881dc821f03241be410d86d22762084c46d03b1041e0da896a81f7073401640f58fa219140ce873a81e71f94221878681cf1b8c383819d0c350346236846b0f5d033606880cc816f09dc05b40d18f0220ca066c7810fbd031e31b82db0c8102ee05e80ba816f26a40e98605044e04f410140a18fce1f541ea87b8812325243e3406b91560f1a02cc80b11360bec44f4005806200bc002402786e207d414983ca804b09ec14f893a8043008401286d30d66009c30b819d003a) (ReplayFast.packedGroup 6 0x73404e88a0800f0a4c19880490012001c1d982d0800f21d4003801100920004198809b0696244418f40118662222a004c89f00020cc4024809b05260b2c11884070702002c4318035101600c40b08009005e226c04282fb019e01a4251891b09d2040c06f8011039607144484035861e06fc118403385fe228a009c89f0192002c4318037002600d41ca8043113600cc44c81410006221409b889d10de0c9c2788979011500ce19f8032808703240058863006e0c341d183a9114221bc00680e1099612b448d84d70116040c44c83230702010c4ab40358026227c064800b10c600dc01a889b061a238c44e8327067a022c25584b30a3614f41af804502820e7444283e91141011618688e3113a227c44c8053076e079445083e9007305044424035913e002c4318037067e00d444c803386560bcc0194035913e0cfc0058863006e00d444e832703b200ca01ac013026e21bc0a08885113e0764149889f067e002c43180370066012c19188b31141004e44f800b10c600dc4058013065a0112017c30911c5004e44f804f101500360058863072a0ea42f5886e80130cc44188331001206fc073400991360124198800112f60a4c1ca800b10c60bc418783ad1016227c1688031019e21d4034804d000e128429c80df0a42002401c886f074e2442001c293072a0214000800305e20c24187889b1016227c0678191067e013425085390a420b740098009069a21bc1d388a1005e0034442400385260e540058863000601dc2df83a9114221bc0c48471099606dc25684a70322202c0218141110a0ebc3fb84b68007227c001880b075e00d2001c0c9010e226c19f800b10c600dc149839500d2128425485210a7a0b74009800910de0e9c450802f00062212017c00b10c605a41f4802e80070e54149889b010e03240058863006e01a4254853d067e128429082dd00260024001400d801a225a004c009036e0cfc0c3857110f6228449581d0806b166442e80870526226c19f839500860b2c191800b10c6050409b888510de12dc0c180350955021e14983950016218c1788059008608f40a083af059621744428137064612dc43784af099a13c203bc2f10b7e0bc4450808710620bc4471839506920c8c198889f10ba03241a08077075221ba03bc0770016218c00080e103121494238821f0996062c25684b71109021e14983491332238a038c86f01c215c2036c39702f9017619183270596012442e40558bb625540e7404f860a228a01dc323066200ec1ad402f8186064401784a71142139421640458322030c47040358a42132416e8013024900be069802f0322128c25384ad09ca022c4c480c506460292014c0d300d9002e44f803505e20ec409d813d02622214405886f0052226c18488990bb6128428d80451142013c005887a808b176c254853d094e139406983e90682077c2b481610089013e1a7809f032a227404383e08017176c250899b11360154000807900ba002c02788a080bb176c254853d0002087c051889702320fa4450834f081100a609d8885026221bc09e880b113e00a41cb80711141015e000804f8912225a026c5831015012e06983e9039a137c0ef404580020c8c195804510b900d602b813d101604ec44283b50096226401a8089113d00d601a80cb00d212a429e889f009e131c450404b80ae0ed409e880b113e0e54026889b02762214014804a809b013402b858100ba0234075891707f614fc1da408d816e047a02ec99b020a015c02685810522065c16540578766227c02b889f072222640448381075e04f440580350bb6128c28e805d055a226c14688e311390226180813d1015015e1c883291131012e098886e8073226c05c8133113900ce064835d0115000e09a886e8003000c03888a10096221444f83e9068206f4060803906b614dc256808f00ae218c0258885000202ac0b081650065015e44f80711142012c44283e9068206f4060803702d2035c44c817b0ff6022a025c04b095e02ac05680af0926217406d880b005e000444f80c112de0fb40468899113a0c8c4da404b815602b4057849310ba036c025880a800301c40008465076e0f1c02b8161000202ac4b8405780ae2174053888501b6202c0de808881af0cac3fd84d6814f01c44508185113e0fa406081a100e2228444f81bd0856139a02bc89f00e222841a080010182036444283e900ae225c0c280f1072a0f6c28884e70341015e44f80711142036444283e901ae030443781df09c6129402b4087876e014a038c1ed112d015e40581bd12a1013e1d18087113500ee19e889c80730cb444f403381d221ea000c00100ae226c019885d00e200e444c889705ea227c19581bd076e00ec43d83c3113a09ac1ca854c8077227c19580db110a00ec07180dc807300cc42e889f00720c9c027889c80732254019885d113e015c44d833f037a0304053889106ba00e2053c071000206f4053854c81bb04f443140a7861e0e941d3839f04da119c20b852280e300cc42e889f00ae226c19f880b00e20c8c000803310ba227c193889d065610d444c40a590f6165444e4033913e000402b889b01ae202c06c8885010e02bc0198896810f0e541d3802910dd015e02b80038006217202bc001073a226444f8087015e0e8c02b830d1016037446f80f7113a134c1e0896c80af))) (q (q (ReplayFast.packedGroup 6 0x13fc00b8041088a000c38f80490ef90106000819b00ad00060cd83af00b600a42bf851900b20004144873c8003066c1d780290afa156c1f78017138e0d041e7825d0a660f5c007837712ea172c1d583b1028604ec2fe8173084200341a4812f06b2087c0fd8041000101660d383af002e066c4e383cf0256069402c837712ea0ec40a185fd078e0eac1a48173031607ec0d8826880b300a42ba8541001e145c02c405d88821bf202dc0290afe1464144804280af1ccc11487d280ab1cec387805500ae016c07a81da80b71f4432280fd0f421ecc0ce85e70fc501661d8800c80af02dc06686970e1e077439d4055816e1a5a029c9110025013e0df840e800724d449d81c100050136089800c809724d411c857f0a3215d42858289050e236413c400f801e06fc14d400f804206d4007404582fe0cec3c14031816e1a62006c031037e0032018c045004202dc014857508b211043ae876b00ce00c4313815b00961d32018c021016e019c014857509fe157c00e8099009a1d341c38031102901363b5804b803a0ebc2628174809307dc0cd811680630e0c0184045837e072201bc0290db500ce019800a806b00d401b87af13aa18e4022879508a20282022c0370f5e055c01b81d70f5d010e2b381bf0e490016002848e80830014276403b916e05c445e402f854e04a2007c1bf0f8e11043e5400381f2000a002c0050882003c2ba8042801f02dc2858044800b00ec010800500f201ec301800f0aea142c02040058076007400285630aee121a002c04b0236001402487ff089200ec00e807d00f6248409388ae800b00ec010804b023601d403c807d00f601341f8844d08a61154017857509fe142c2a7804f0ffe0704002812d077e135413f824d00a604e42cf4053816e1682027c07b04f216da026c07d00f610fa025c07d00f61fca024c4430ba5011603383e50b75010e01d801d090d010613e85ba807701042ce85c50bda05b426c8509007616f2020c5bd016e16b403c807b09fa070416485d7088617fa01fc17903ce063c035403b87ca02dc2d64039929a087201bc4410f6d00d605b8682806724d40044031859207042ee402f802e120a014c017090d008e14a81a2802b09d4037401387920442006c00d0dd5003e00b8940801b003c0064011841e2582007c7650ec6148c00b89390382170c403400d816e199a005c68f00421a3c0da8690801306fc030400784ea22f2002c9b30835000e04c81490435000610580390016218c0008007030a227c00280d307d22174007889900220c8c4bd81610342138c2668003113600340384003800e061444f83e901a6001442e800f11320004008832312f605840d084e3099a012400483cf0336000c44e800b10c60a4402e82cd131605dc0af886f09e20e5400a89088023003c44c8009002221bc0098029001b226c006813700b10036001889d051e1294497889f01a6002c4318023001a2614405402985220ea44464013800e227c1f480d30006227429c88dc8023002c43180e1001e2264003889f07d2034c001889d068a06141af8539099a13c40918571072a097444d897d0176225a007c009000e227c1f48003113a0d140c2800b10c60a341928033016e00fc069835b0a7214ec28f84e5055a068407e86648013001c44f83e900062274007889b0012226402a830d1015003e178800f00122262007c003113a0a3c003889f07d2034c1a2832500aa0d6c4058539001a24bc011400985e2001442e8007113e0fa4069818500020c3c02684e30a7200240d0400d80da001a004c161007625ea003c8a1000a217403f8056800b002c00288628007002c4318007110a000c42e800582d2004a001c02f113e001c442800d11420fa41a080d30646000c0028962800700bc44f8007110a003445083e90682000c44d80d306460024471835b061a00a4405400d8006226c00388850016218c2df88f905e20c3443d880b035a0edc4744003800e2214007887b030201e40068011005e227c1918003113202140008031043e02fc0cc889680630bcc19f805b0969003e0068011113e000c44c82f3067e001c44280d3010a00040ca80bf043e027c1ca83a710de060c007400d805e227c001889905e60cfc003888501a60c8c45083e906b614e4014892f001a202a008c02f113e000c44c82f3067e001c44280d30646002c431834b062e2284008818507d206841ad816102c614d443d81cd01de21ba017c89f000e221400188990016218c0178031072a0e8c1d3889b10de0cfc179896511ca13c2018c02f113e001c442800b10c60024018889b07be238c4d883b7061a21ec0d6880a806300c44058041005e001c005809f02ed00c644f833f00062264145805b001200bc1e78007110a034c0058863007e0c4c2ed84cf0942148426881ff08ee027c43d807901c606040b184c302a2053c24788c706d208e41fc8550805f001c442889f01a6000c44c88a1030a0fa400881a102c20104405830108f10046001889909c6137c25280050bb6202c008889b061a238a008c0031132138c25285db101624bc450800d80da07fa004c00311320bc417988e31135001e0a0820a800b0e5400188990a4213240ff889b0746003445040038016218c003885d000600bc44d889f002603240b48167110a21ec0a0880b00b20014250813510de) (ReplayFast.packedGroup 6 0x4c00a801d0a010066001800b002206fc00d816f00060edc00c800b002600540ce802300420032011c0130b66000a010c00b0006004400a8013033a067c07c801d0be2019a00fc1dd03a500060008054803b00040c6401b8002033200cc0010ff1005e000878a802b0004325401380021d0a008c0010f51003600086dc801700043eb400980021802003c0010f790016000871480071fa4000c001000602d2000c0090002000c01083b3075e001c0eb81c704ea07540e080290aea13fc00680b7006600440a2800b092e25cc08a800501a200a42ba84ff002e004c49a824d0dfe1c2c22a80148027001400180368023000401080290aea13fc26d8003016e001407c827104a6056432e860b0cb221e4007400b800e07540e380010012117c0108145048e0d0a004c02104ea001c0eb81c1005215d427f8003016e0014040807f0b2e168c12980b10b5d001e00388130041001e00083b3000e0b0c0df80230722008404182b30546000c02080290af614b400b83af001a001410b8275001201940a08307018e221c4338163045601ac43e400984ea000c10181f3012e00b2003c00107660ebc10680830002008400b83b3001a09d4028803b027a04dc1c9801903e608ba001c0011392002c04c8001075e008400882c30566125c001800703ca0b2401c803f02aa0992001c001075e000c0df80050016008400b80b70d0203cc37f400380020084009800b00220b0c01485730012000c201801b1202014c007401b87e206fc01080290ae602dc00285f70d3202a402c8911001d000e000800300420e5400580110566223a004c1bf000a0084014871105060022009c1bf004200a42b988d3000a004c1ca80030022242400682db0036008413a88ba8037000400180210016004416182b3005215ec29682a3001a005c0df839505b6268424b830700ca0014003809106e224442a58107005a06ec13a8202800f002c00080030042004415982d70006008423e81bf001a001400d800705b606d43da40078042005c003401b804211ec23e81bf0016001401a87dd0b1a1f32009c7dd126e1f32008c0110592002a008c00b0002274c08583731151002e0df800b003600041b88003016e0ebc02388a90056009c009815307ce02f4109821703820072005c1bf001e00040108029016e001441b83af05ca002c221873900861c32005c02100520014031877280070ecc000c1bf008a00c4002800b004200a42ba84ff0a1600f407c8011013217a40018001045a1bfa008c045004200a42ba854109fe09d40188011003e0e1422b804b0499007e01780210022011401e80f9003e09d40398147000a013409083830762005c024832902121dca024c021002200a4002804d076215f42ad83eb07aa1dcc2218048809b00a42ba84ff04ea02dc019804b8382269a024c021005215f42ad8031000a0fac1ea86ff0086013a017c00505c9007e0108011076200a42be855b0336007c014857d0ab6001419483ef00ad007e0028783005e1de2008c00d004200a42ba8005008a01240e0850b0062007c0088216809300a42ba854109fe00c4002824d126a115c1c282a50ded002e3c780b7000a002a022c1bf000a1e3c3d140438aea13fc025403d870e00c201bc0b70cba0bf44ce4031800a1e3c0df8030805f16943b9401d803a001441b80451272007e0c9870c802b00a42bd8555002e0b6c2134005888a001400a831a800b1e3c00e8015003e0ebc1c0813f047200bc0b085d90eee025423680370f1213cc2b983f3037200f424a81c306d6039400284c1020500be00a80b4803f008405b801f005215d40e08445088213fc00a8067126a1be200fc01500d2101c00f801704ea22dc02d8043002a02d4034800d016e00a42ba850b09fe005c017804d0092017a02dc407002e01a400a801f001a0aa413a88b6802b016c006813f004200a42ba850b09fe005c0308441002a000c38183af06f21bf415485e4802b01b4220806100ba04fc01080290aea13fc20381590c3a166c31d89350382005406a8813080a06ba036c441027e008401485750afe01bc1d7815b00d901be2208061004206d43df40618882018409f8021005215d427f80710b1e24ec037407180c2008401485750a82016c00687ef00ba04fc27f801701f201d449a807080eb1e3c03081c105921932038c6fd00de0cbc15185e480df0de430e4061804200a42ba854100b600343f7805d027e15f42ad84ff09b615fc220806d06e2018407c893b0dce05ac004406d8dfa00940214061804204fc0368029088215f42ad857f00c200940108017005215d409f805d065e0a8c2f281c100b6003440980b30e7d018620386e701fe0182036c44105d60084014857f0a3223dc3ec405d827e0084014857509fe15cc007805d126a01b4206805880db0084014857509fe04fc02e850b0006150402d800d001e145c0368021005215d4285813f00ba0db4007406d888218cc1d7863a80bb0084014805d075e003c220870300c61c5a02ec021005215d42a0805b001a003c28b805c80d7206c45a405b8042016c0e0806984ea269a02dc05b076604fc1258021005215d427f8441126a0aec2c7405b827e008401485750abe005c16481c106720a8c2f1405988da0432020c0930169002e14e86988003008400084910016002401485750a16)) (q (ReplayFast.packedGroup 2 0x942c8800d0006002c49b8007875e001a004c00d06e2004c002800901320ebc0ee8823007e0cdc03381530b82055407d4011888a0002006c1bf0026002c0108015001a006400780110012000400d815911ee14540ad823f00cd003600680b700ce008400e800a804302dc0338013037e006c0ee8004803b) (ReplayFast.packedGroup 1 0xc0df84410001000e0df8011002e004c0028003003e0052001c009001e000c002800d029a001a004c013000a002400a80b700ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15451 : (runProg 6 (evenMask 217) (s15451,get4 s15451 0) p15451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h54 h64 h76 h84 h86 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u86 (R u84 Z1221 84) 86) 120)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R (R (R (R Z2927 u88 88) u104 104) u116 116) u118 118) 120)
  have u128 := (R u120 (R (R (R (R Z2930 u88 88) u104 104) u116 116) u118 118) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s15451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6777 u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z1010 84),(R u121 Z2547 121),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z7380,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z3092 u44 44) u58 58) u64 64),Z5384⟩,⟨(R Z461 u12 12),Z1831,Z3566,(R Z5554 u93 93)⟩,⟨(R u7 Z707 7),Z2136,Z3866,(R Z5741 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z6853 u31 31),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1132 7),Z2613,(R Z4985 u96 96)⟩,⟨⟨(R u7 Z315 7),(R Z7594 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u65 Z1704 65),Z3351,(R (R Z5414 u117 117) u127 127)⟩,⟨Z493,(R Z1923 u117 117),Z3642,(R Z5602 u96 96)⟩,⟨(R Z780 u12 12),(R u108 Z2217 108),Z4283,(R Z5777 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6887,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1270 121),(R u62 (R u54 Z2777 54) 62),Z5042⟩,⟨⟨Z334,(R Z7779 u31 31),Z334,Z334⟩,Z1755,Z3412,(R Z5466 u112 112)⟩,⟨(R u108 (R u76 Z590 76) 108),(R u7 Z1986 7),Z3708,(R (R Z5645 u96 96) u124 124)⟩,⟨Z864,Z2332,(R Z4451 u96 96),(R Z5817 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7029 u104 104) u116 116),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1364 u28 28) u31 31),(R u121 Z2961 121),(R (R Z5348 u96 96) u117 117)⟩,⟨(R u1 Z389 1),Z1794,Z3470,(R (R Z5510 u93 93) u96 96)⟩,⟨Z652,(R Z2055 u56 56),Z3789,(R Z5694 u117 117)⟩,⟨(R u86 Z908 86),(R Z2449 u112 112),(R Z4594 u112 112),(R (R Z5859 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z6791 u116 116),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R u84 Z1020 84) u116 116),(R u54 Z2561 54),Z4941⟩,⟨⟨(R Z268 u22 22),(R Z7469 u104 104),(R Z268 u22 22),(R Z268 u22 22)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z5397 u112 112)⟩,⟨(R u76 Z470 76),(R u108 Z1846 108),Z3589,(R (R (R Z5568 u93 93) u112 112) u117 117)⟩,⟨(R u7 Z723 7),(R (R Z2161 u46 46) u58 58),Z3881,(R Z5746 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6863,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1169 71),(R u119 Z2651 119),(R Z5001 u127 127)⟩,⟨⟨(R u71 Z319 71),Z7615,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1726,Z3359,(R Z5431 u96 96)⟩,⟨(R u76 Z522 76),(R u54 Z1936 54),Z3649,(R (R Z5613 u96 96) u117 117)⟩,⟨(R (R Z808 u96 96) u112 112),(R u108 Z2224 108),(R Z4299 u117 117),(R (R Z5784 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6891 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1282 u93 93),(R u120 (R u119 Z2858 119) 120),(R Z5049 u124 124)⟩,⟨(R u7 Z338 7),Z1759,Z3422,(R Z5472 u127 127)⟩,⟨Z599,(R u71 Z2016 71),Z3716,(R Z5659 u117 117)⟩,⟨(R u84 Z892 84),(R (R Z2345 u110 110) u125 125),Z4490,(R (R Z5833 u117 117) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z7153 u104 104),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1388,(R u57 Z3019 57),(R Z5359 u117 117)⟩,⟨(R u65 Z418 65),Z1814,Z3489,(R Z5523 u93 93)⟩,⟨Z663,(R u57 Z2095 57),Z3833,(R (R Z5703 u117 117) u124 124)⟩,⟨Z932,Z2463,(R Z4655 u112 112),(R (R (R Z5871 u117 117) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6813 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1046 u22 22),(R u54 Z2573 54),Z4954⟩,⟨⟨(R u86 Z287 86),(R Z7491 u28 28),(R u86 Z287 86),(R u86 Z287 86)⟩,(R u65 Z1689 65),Z3318,(R (R Z5402 u112 112) u127 127)⟩,⟨(R u76 Z479 76),(R (R Z1867 u104 104) u116 116),Z3613,(R (R Z5576 u93 93) u127 127)⟩,⟨(R u71 Z742 71),(R u108 Z2177 108),Z3886,(R Z5754 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6869 u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u119 (R u71 Z1175 71) 119),(R u119 Z2658 119),Z5015⟩,⟨⟨(R u71 Z324 71),(R Z7715 u88 88),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1741,Z3376,(R Z5438 u96 96)⟩,⟨(R u108 (R u76 Z576 76) 108),Z1957,Z3663,(R (R Z5628 u96 96) u117 117)⟩,⟨(R u65 Z840 65),(R u108 (R u76 Z2277 76) 108),Z4334,(R Z5803 u117 117)⟩⟩,⟨⟨⟨Z87,Z6895,Z87,Z87⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2941 57),Z5318⟩,⟨(R u7 Z342 7),Z1763,Z3441,(R Z5488 u112 112)⟩,⟨Z621,(R u119 (R u71 Z2022 71) 119),Z3737,Z5674⟩,⟨Z899,Z2402,(R Z4510 u127 127),(R (R Z5841 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z7273 u104 104),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1422 84),(R u57 Z3029 57),Z5367⟩,⟨(R u65 Z427 65),Z1818,Z3503,(R Z5532 u93 93)⟩,⟨(R (R Z678 u30 30) u46 46),(R u121 Z2115 121),Z3854,(R Z5716 u127 127)⟩,⟨Z943,Z2507,Z4675,Z6741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6841 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4968 u93 93)⟩,⟨⟨(R u86 Z293 86),(R Z7589 u28 28),(R u86 Z293 86),(R u86 Z293 86)⟩,(R u65 Z1698 65),Z3333,(R Z5407 u127 127)⟩,⟨Z484,Z1902,Z3619,(R Z5592 u96 96)⟩,⟨(R u71 Z751 71),(R Z2210 u44 44),Z4103,(R Z5768 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6881 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1242 57),Z2674,Z5024⟩,⟨⟨(R u71 Z329 71),(R (R Z7749 u28 28) u104 104),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1749,Z3385,(R Z5450 u117 117)⟩,⟨(R u108 (R u76 Z582 76) 108),(R (R (R Z1976 u104 104) u110 110) u118 118),Z3691,(R (R Z5639 u96 96) u117 117)⟩,⟨(R u65 Z849 65),Z2310,(R Z4403 u93 93),(R Z5809 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6922 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1339 u94 94) u122 122),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5334 u93 93)⟩,⟨(R u71 Z362 71),Z1770,Z3451,(R Z5498 u127 127)⟩,⟨(R Z646 u93 93),Z2048,Z3760,Z5681⟩,⟨(R u84 Z904 84),Z2413,(R Z4549 u127 127),(R (R (R Z5849 u112 112) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7297 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u121 Z3058 121),Z5377⟩,⟨Z440,Z1824,Z3545,(R (R Z5538 u93 93) u117 117)⟩,⟨(R (R Z702 u94 94) u110 110),(R u121 Z2123 121),Z3861,(R Z5732 u112 112)⟩,⟨(R u84 Z952 84),(R u57 Z2522 57),(R Z4695 u117 117),(R Z6759 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6780,(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R u84 Z1017 84) u88 88),(R u121 Z2548 121),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7381 u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1604 u96 96) u127 127),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5385⟩,⟨(R Z462 u12 12),Z1834,Z3570,(R (R Z5555 u93 93) u117 117)⟩,⟨(R u7 Z710 7),Z2145,Z3868,(R Z5742 u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6856,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),Z2616,(R (R Z4987 u96 96) u117 117)⟩,⟨⟨(R u7 Z316 7),(R (R Z7595 u28 28) u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1712,Z3352,(R (R Z5418 u93 93) u96 96)⟩,⟨(R Z514 u12 12),Z1924,Z3644,(R (R Z5604 u96 96) u117 117)⟩,⟨(R Z783 u12 12),(R u108 Z2220 108),Z4292,(R Z5778 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6888,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1271 121),(R u62 (R u54 Z2780 54) 62),(R Z5043 u117 117)⟩,⟨⟨(R u7 Z335 7),Z7800,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1756,Z3413,Z5467⟩,⟨(R u108 (R u76 Z591 76) 108),(R u7 Z1990 7),Z3710,(R (R (R Z5648 u96 96) u117 117) u124 124)⟩,⟨Z873,Z2336,(R (R Z4462 u96 96) u124 124),Z5823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7097 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1372,(R u121 Z2962 121),Z5354⟩,⟨(R u1 Z392 1),Z1799,Z3471,(R (R Z5515 u93 93) u96 96)⟩,⟨Z653,Z2083,Z3805,(R Z5696 u124 124)⟩,⟨(R u86 Z909 86),(R (R Z2450 u112 112) u127 127),(R Z4614 u124 124),(R (R Z5862 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6808 u28 28),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R u84 Z1021 84) u88 88) u116 116),(R u54 Z2566 54),Z4946⟩,⟨⟨Z269,Z7471,Z269,Z269⟩,(R u1 Z1663 1),(R (R (R (R Z3233 u31 31) u55 55) u61 61) u64 64),(R Z5398 u112 112)⟩,⟨Z473,Z1848,Z3591,(R Z5572 u93 93)⟩,⟨(R u71 Z733 71),(R (R (R Z2162 u44 44) u46 46) u58 58),Z3882,(R (R Z5748 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6864 u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u119 (R u71 Z1171 71) 119),(R u119 Z2652 119),Z5006⟩,⟨⟨(R u71 Z320 71),(R Z7618 u104 104),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1729,Z3372,(R Z5433 u96 96)⟩,⟨(R u76 Z529 76),Z1937,Z3651,(R Z5619 u96 96)⟩,⟨(R u1 Z814 1),Z2241,(R Z4306 u124 124),Z5790⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6892 u31 31),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1288,(R (R u119 (R Z2877 u117 117) 119) u127 127),(R (R Z5052 u117 117) u124 124)⟩,⟨(R u7 Z339 7),Z1760,Z3424,Z5475⟩,⟨Z605,(R u71 Z2018 71),Z3722,(R Z5662 u127 127)⟩,⟨(R u84 Z894 84),(R (R Z2346 u110 110) u125 125),Z4495,(R (R Z5834 u117 117) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z7156 u116 116),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1390,(R u57 Z3020 57),(R Z5362 u127 127)⟩,⟨(R u65 Z421 65),Z1815,Z3491,(R Z5526 u93 93)⟩,⟨(R (R Z675 u30 30) u46 46),(R u57 Z2097 57),Z3835,(R (R Z5704 u117 117) u127 127)⟩,⟨(R Z938 u20 20),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4666 u112 112) u124 124),Z6713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6815,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1075 u93 93) u117 117),(R u54 Z2579 54),Z4956⟩,⟨⟨(R u86 Z289 86),(R Z7568 u28 28),(R u86 Z289 86),(R u86 Z289 86)⟩,(R u65 Z1692 65),Z3321,Z5403⟩,⟨(R u76 Z480 76),Z1871,Z3614,(R (R Z5579 u93 93) u124 124)⟩,⟨(R u71 Z745 71),(R (R Z2187 u110 110) u122 122),(R Z3947 u112 112),Z5755⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6872 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1205 u20 20) u22 22) u56 56),Z2659,(R Z5017 u117 117)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z7725 u88 88) u104 104) u116 116),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1743,Z3380,(R (R Z5439 u96 96) u117 117)⟩,⟨(R u76 Z577 76),(R (R (R Z1971 u104 104) u110 110) u118 118),Z3672,(R (R Z5632 u96 96) u112 112)⟩,⟨(R u65 Z843 65),(R u108 (R u76 Z2283 76) 108),(R Z4362 u124 124),(R Z5805 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z6896 u104 104),Z88,Z88⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2945 57),Z5319⟩,⟨(R u7 Z343 7),Z1764,Z3443,(R (R Z5490 u112 112) u117 117)⟩,⟨Z629,(R u119 (R u71 Z2023 71) 119),Z3754,Z5675⟩,⟨(R u86 (R u84 Z901 84) 86),Z2404,Z4531,(R (R Z5842 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z7275,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R u76 Z1423 76),(R u57 Z3030 57),(R Z5369 u117 117)⟩,⟨(R u65 Z430 65),Z1819,Z3505,(R Z5533 u93 93)⟩,⟨Z680,(R u121 Z2117 121),Z3858,Z5719⟩,⟨(R u84 Z945 84),(R u57 Z2509 57),(R Z4689 u127 127),(R Z6743 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6843 u28 28) u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4973 u93 93)⟩,⟨⟨Z295,(R Z7590 u28 28),Z295,Z295⟩,(R u65 Z1700 65),Z3337,(R Z5410 u124 124)⟩,⟨Z485,Z1919,Z3620,(R (R Z5597 u96 96) u127 127)⟩,⟨Z758,(R Z2212 u44 44),(R Z4108 u117 117),(R (R Z5770 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6884,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1248 57),Z2680,(R Z5025 u117 117)⟩,⟨⟨(R u71 Z331 71),(R Z7751 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1750,Z3386,(R Z5453 u127 127)⟩,⟨(R u108 (R u76 Z585 76) 108),Z1977,Z3692,(R (R Z5641 u96 96) u124 124)⟩,⟨(R u65 Z853 65),(R (R Z2316 u46 46) u61 61),(R (R Z4407 u93 93) u117 117),(R Z5810 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6936 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1340 u94 94) u122 122),(R u121 Z2955 121),(R Z5341 u96 96)⟩,⟨(R u71 Z365 71),Z1773,Z3452,(R Z5502 u127 127)⟩,⟨Z647,Z2052,Z3762,(R Z5687 u112 112)⟩,⟨(R u84 Z905 84),Z2423,Z4571,(R Z5853 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7322 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u121 Z3059 121),(R Z5378 u117 117)⟩,⟨Z450,Z1825,Z3546,(R Z5546 u93 93)⟩,⟨(R (R Z703 u94 94) u110 110),(R u121 Z2125 121),Z3862,(R (R Z5734 u112 112) u117 117)⟩,⟨Z961,(R u121 Z2535 121),(R Z4703 u124 124),(R Z6762 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6786,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z2556 u117 117),(R (R Z4730 u124 124) u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7413 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1605 u93 93) u127 127),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5386 u117 117)⟩,⟨(R u76 Z467 76),Z1837,Z3572,(R (R Z5562 u93 93) u117 117)⟩,⟨(R u7 Z714 7),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3875,(R Z5743 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z6858 u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1141 7),Z2623,Z4996⟩,⟨⟨(R u7 Z317 7),(R Z7602 u31 31),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1723,Z3353,(R Z5425 u93 93)⟩,⟨(R Z515 u12 12),Z1925,Z3645,(R Z5611 u96 96)⟩,⟨(R u76 Z785 76),(R u108 Z2221 108),Z4295,(R Z5781 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6889,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1276 121),(R u62 (R u54 Z2789 54) 62),(R Z5045 u124 124)⟩,⟨⟨(R u7 Z336 7),(R Z7830 u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1757,Z3415,Z5468⟩,⟨(R u108 (R u76 Z592 76) 108),(R u7 Z1992 7),Z3713,(R (R (R Z5649 u96 96) u117 117) u127 127)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z2342 u110 110) u125 125),(R (R Z4463 u96 96) u124 124),(R Z5826 u124 124)⟩⟩,⟨⟨⟨Z141,Z7104,Z141,Z141⟩,Z1375,(R u121 Z2963 121),(R Z5356 u112 112)⟩,⟨(R u1 Z396 1),Z1805,Z3472,(R (R Z5516 u93 93) u96 96)⟩,⟨Z654,(R u57 Z2086 57),Z3823,(R Z5697 u127 127)⟩,⟨Z910,(R (R Z2451 u112 112) u127 127),(R Z4618 u127 127),(R (R Z5864 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6809 u31 31),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R (R u84 Z1022 84) u88 88) u116 116),(R u54 Z2567 54),Z4947⟩,⟨⟨(R Z270 u22 22),(R Z7472 u116 116),(R Z270 u22 22),(R Z270 u22 22)⟩,(R u1 Z1666 1),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z5399 u112 112) u117 117)⟩,⟨Z476,(R u108 Z1853 108),Z3593,(R (R Z5573 u93 93) u117 117)⟩,⟨(R u71 Z739 71),(R u108 Z2164 108),Z3883,(R (R Z5749 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6866,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u71 Z1172 71),Z2655,(R Z5008 u117 117)⟩,⟨⟨(R u71 Z321 71),(R Z7624 u104 104),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1734,Z3373,(R Z5434 u96 96)⟩,⟨Z538,(R u54 Z1940 54),Z3656,(R Z5620 u96 96)⟩,⟨(R u1 Z817 1),(R u108 Z2270 108),(R Z4307 u124 124),(R Z5796 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6893,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2939 57),(R (R Z5053 u117 117) u127 127)⟩,⟨(R u7 Z340 7),Z1761,Z3425,(R Z5477 u117 117)⟩,⟨Z609,(R u119 (R u71 Z2019 71) 119),Z3733,(R Z5668 u117 117)⟩,⟨(R u86 Z895 86),(R Z2347 u125 125),(R Z4498 u117 117),(R Z5838 u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z7165 u104 104) u116 116),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1391,(R u57 Z3021 57),Z5363⟩,⟨(R u65 Z422 65),Z1816,Z3498,(R (R Z5528 u93 93) u117 117)⟩,⟨(R (R Z676 u30 30) u46 46),(R u57 Z2099 57),Z3837,Z5711⟩,⟨(R Z940 u20 20),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4667 u112 112) u124 124),(R Z6726 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6832 u88 88),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u86 Z1108 86),(R Z2584 u58 58),Z4960⟩,⟨⟨(R u86 Z290 86),(R (R Z7578 u28 28) u88 88),(R u86 Z290 86),(R u86 Z290 86)⟩,(R u65 Z1694 65),Z3323,(R Z5404 u117 117)⟩,⟨(R u76 Z481 76),Z1893,Z3615,(R (R (R Z5582 u93 93) u117 117) u124 124)⟩,⟨(R u71 Z746 71),Z2189,(R Z3967 u124 124),Z5756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6875 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1235,(R Z2663 u116 116),Z5021⟩,⟨⟨(R u71 Z327 71),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1744,Z3382,(R Z5447 u112 112)⟩,⟨(R u108 (R u76 Z579 76) 108),(R (R (R Z1974 u104 104) u110 110) u118 118),Z3689,(R (R (R Z5634 u96 96) u112 112) u117 117)⟩,⟨(R u65 Z845 65),(R (R (R u108 Z2289 108) u112 112) u124 124),(R Z4366 u127 127),(R Z5806 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1336 u94 94) u122 122),(R u57 Z2946 57),(R Z5320 u112 112)⟩,⟨(R u7 Z344 7),Z1765,Z3445,Z5494⟩,⟨Z632,Z2035,Z3757,(R Z5676 u117 117)⟩,⟨(R u86 (R u84 Z902 84) 86),Z2407,Z4535,(R (R Z5845 u112 112) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z7276 u116 116),Z194,Z194⟩,(R u84 (R u76 Z1428 76) 84),(R u57 Z3031 57),(R Z5372 u127 127)⟩,⟨(R u65 Z431 65),Z1821,Z3519,(R (R Z5535 u93 93) u112 112)⟩,⟨(R Z700 u110 110),(R u121 Z2119 121),Z3859,(R Z5721 u117 117)⟩,⟨(R u84 Z948 84),(R u57 Z2518 57),(R Z4691 u127 127),(R Z6746 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6846 u28 28) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R (R Z2611 u118 118) u122 122),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u7 Z304 7),(R Z7591 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u65 Z1701 65),Z3339,(R Z5411 u127 127)⟩,⟨Z486,(R Z1920 u117 117),Z3633,(R Z5599 u96 96)⟩,⟨Z774,(R Z2213 u44 44),(R Z4115 u124 124),Z5774⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6885,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1250 57),(R u54 Z2726 54),(R Z5036 u112 112)⟩,⟨⟨(R u71 Z332 71),(R (R Z7752 u28 28) u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1752,Z3388,Z5458⟩,⟨(R u108 (R u76 Z587 76) 108),(R u7 Z1981 7),Z3696,(R (R Z5642 u96 96) u127 127)⟩,⟨(R u65 Z854 65),(R (R Z2318 u46 46) u61 61),(R (R Z4415 u93 93) u124 124),(R (R Z5812 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6961 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1341,(R u121 Z2956 121),(R Z5346 u96 96)⟩,⟨(R (R Z386 u88 88) u104 104),Z1787,Z3454,(R (R Z5504 u117 117) u124 124)⟩,⟨(R Z649 u93 93),(R Z2053 u56 56),Z3763,(R (R Z5689 u112 112) u117 117)⟩,⟨(R u84 Z906 84),Z2440,(R Z4582 u124 124),(R Z5856 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u121 Z3060 121),(R Z5381 u127 127)⟩,⟨Z459,Z1828,Z3563,(R (R Z5547 u93 93) u117 117)⟩,⟨(R (R Z704 u94 94) u110 110),(R u121 Z2126 121),Z3863,(R (R Z5737 u112 112) u127 127)⟩,⟨Z969,(R u121 Z2541 121),(R Z4707 u127 127),Z6766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6788 u104 104),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R u84 Z1019 84) u88 88) u116 116),Z2560,Z4937⟩,⟨⟨Z247,(R (R Z7451 u28 28) u116 116),Z247,Z247⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z5389 u127 127)⟩,⟨(R u76 Z469 76),(R Z1842 u44 44),Z3579,(R (R Z5566 u93 93) u112 112)⟩,⟨(R u7 Z716 7),(R (R (R Z2159 u44 44) u46 46) u58 58),Z3880,(R Z5745 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6861 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1167 71),(R Z2634 u55 55),(R Z4998 u117 117)⟩,⟨⟨(R u71 Z318 71),(R Z7607 u104 104),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1724,Z3355,(R (R Z5427 u93 93) u117 117)⟩,⟨Z519,Z1928,Z3647,(R Z5612 u96 96)⟩,⟨(R u76 Z795 76),(R u108 Z2222 108),(R Z4297 u117 117),(R Z5782 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6890 u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1277 121),(R u120 (R u119 Z2857 119) 120),(R Z5046 u127 127)⟩,⟨(R u7 Z337 7),Z1758,Z3417,(R Z5469 u117 117)⟩,⟨(R u76 Z593 76),(R u7 Z1995 7),Z3715,Z5657⟩,⟨(R u86 (R u84 Z891 84) 86),(R (R Z2344 u110 110) u125 125),Z4477,(R Z5827 u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z7135 u28 28) u116 116),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1379,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5357⟩,⟨(R u1 Z398 1),Z1813,Z3475,(R (R (R Z5517 u93 93) u96 96) u117 117)⟩,⟨Z657,(R u57 Z2089 57),Z3830,(R Z5701 u127 127)⟩,⟨Z928,(R (R Z2452 u112 112) u127 127),Z4631,(R (R Z5868 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6811,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1023,(R u54 Z2572 54),(R Z4948 u117 117)⟩,⟨⟨(R Z271 u22 22),(R (R Z7481 u104 104) u116 116),(R Z271 u22 22),(R Z271 u22 22)⟩,(R u1 Z1672 1),Z3317,(R (R Z5401 u112 112) u124 124)⟩,⟨(R u76 Z478 76),(R u108 Z1859 108),Z3596,(R (R Z5575 u93 93) u124 124)⟩,⟨(R u71 Z740 71),(R u108 Z2166 108),Z3885,Z5753⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6867 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u119 (R u71 Z1174 71) 119),(R u119 Z2656 119),(R Z5011 u127 127)⟩,⟨⟨(R u71 Z322 71),(R Z7676 u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1739,Z3375,(R Z5437 u96 96)⟩,⟨Z545,(R Z1946 u46 46),Z3661,(R (R Z5621 u96 96) u117 117)⟩,⟨(R u1 Z823 1),(R u108 (R u76 Z2272 76) 108),(R Z4310 u127 127),Z5802⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6894,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2940 57),(R Z5314 u96 96)⟩,⟨(R u7 Z341 7),Z1762,Z3427,(R Z5480 u127 127)⟩,⟨Z620,(R u71 Z2021 71),Z3735,(R Z5671 u127 127)⟩,⟨(R u86 Z897 86),Z2401,(R Z4506 u124 124),(R (R Z5839 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z7217 u28 28),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,Z1392,(R u57 Z3022 57),(R Z5366 u112 112)⟩,⟨(R u65 Z424 65),Z1817,Z3501,(R (R Z5531 u93 93) u127 127)⟩,⟨(R (R Z677 u30 30) u46 46),(R u121 Z2112 121),Z3840,(R Z5713 u117 117)⟩,⟨(R Z942 u20 20),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4670 u112 112) u127 127),(R Z6729 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6834 u88 88) u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),Z2596,(R Z4962 u117 117)⟩,⟨⟨(R u86 Z292 86),(R (R Z7588 u28 28) u31 31),(R u86 Z292 86),(R u86 Z292 86)⟩,(R u65 Z1695 65),Z3326,(R Z5406 u124 124)⟩,⟨(R u76 Z482 76),Z1899,Z3616,(R (R (R Z5583 u93 93) u117 117) u127 127)⟩,⟨(R u71 Z748 71),Z2207,Z4100,(R Z5761 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6876 u104 104) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 Z1239 57),Z2668,Z5023⟩,⟨⟨(R u71 Z328 71),(R (R Z7746 u28 28) u116 116),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1746,Z3384,Z5448⟩,⟨(R u108 (R u76 Z581 76) 108),(R (R Z1975 u110 110) u118 118),Z3690,(R Z5638 u96 96)⟩,⟨(R u65 Z847 65),Z2295,(R Z4399 u93 93),(R Z5807 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6899 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1337 u94 94) u122 122),(R u57 Z2947 57),Z5321⟩,⟨(R u71 Z361 71),Z1767,Z3446,(R Z5495 u117 117)⟩,⟨Z638,Z2041,Z3759,(R Z5679 u127 127)⟩,⟨(R u86 (R u84 Z903 84) 86),Z2411,(R Z4547 u124 124),(R (R (R Z5848 u112 112) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7285 u104 104) u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 (R u76 Z1434 76) 84),(R u57 Z3032 57),Z5376⟩,⟨Z436,Z1822,Z3521,(R Z5536 u93 93)⟩,⟨(R (R Z701 u94 94) u110 110),(R u121 Z2121 121),Z3860,(R Z5724 u127 127)⟩,⟨(R u84 Z950 84),(R u57 Z2521 57),(R Z4692 u127 127),Z6757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6849 u31 31),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4980 u96 96)⟩,⟨⟨(R u7 Z306 7),(R (R Z7592 u28 28) u104 104),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u65 Z1703 65),Z3341,(R (R Z5413 u117 117) u124 124)⟩,⟨Z491,(R Z1922 u117 117),Z3635,(R (R Z5601 u96 96) u112 112)⟩,⟨Z778,(R u108 Z2216 108),(R Z4259 u93 93),(R Z5775 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6886,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1265 121),(R (R Z2745 u55 55) u61 61),(R (R Z5038 u112 112) u117 117)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1754,Z3390,(R Z5460 u117 117)⟩,⟨(R u108 (R u76 Z588 76) 108),(R u7 Z1984 7),Z3707,(R (R Z5643 u96 96) u117 117)⟩,⟨(R u65 Z856 65),(R (R Z2320 u46 46) u61 61),(R (R Z4418 u93 93) u127 127),(R (R Z5813 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7019,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1363 u28 28) u31 31),(R u121 Z2957 121),(R Z5347 u96 96)⟩,⟨Z387,Z1788,Z3469,(R (R Z5505 u117 117) u127 127)⟩,⟨(R Z651 u93 93),(R Z2054 u56 56),Z3776,(R (R Z5692 u112 112) u127 127)⟩,⟨(R u86 Z907 86),(R (R Z2448 u112 112) u127 127),(R Z4586 u127 127),(R (R Z5858 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7378 u104 104),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R Z1472 u30 30) u61 61),(R (R Z3069 u124 124) u127 127),Z5382⟩,⟨Z460,Z1830,Z3564,(R Z5553 u93 93)⟩,⟨Z705,(R u121 Z2128 121),Z3864,Z5738⟩,⟨(R u84 Z1004 84),(R u121 Z2542 121),(R (R Z4715 u117 117) u124 124),Z6772⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15451 ok15451)
