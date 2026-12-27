import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33462 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 87046200935750735069642768) (lf 1026938369496236060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 128657893703776) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574827) (lf 5903624713299868942348) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13490004101) (lf 475147) (lf 13490004101) (lf 13490004101)) (node (lf 11208532105) (lf 8855473077860397006892) (lf 11208532105) (lf 11208532105)) (node (lf 15772377291) (lf 16442785800) (lf 15772377291) (lf 15772377291)) (node (lf 7986798647) (lf 7453376395475658784780) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 7895981166252251250712) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 109963377180726) (lf 12819243183) (lf 12819243183)) (node (lf 66526426767385) (lf 16845586458) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260685) (lf 111060741341206) (lf 3260685) (lf 3260685))) (node (node (lf 119307280507017) (lf 864785690750451740) (lf 119307280507017) (lf 119307280507017)) (node (lf 11437512780695877238806) (lf 1117021358502264890) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 195719848542276) (lf 1103490772168654896) (lf 195719848542276) (lf 195719848542276)) (node (lf 3522875) (lf 104464611000356) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 131949851967516) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 136355548954736) (lf 1630279) (lf 1630279)) (node (lf 1080995317913796782) (lf 6493947545257412608012) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887652990688889487364) (lf 1035937874518523976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532267570048622602) (lf 819754096684089396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1646737) (lf 1130493675819008012) (lf 1646737) (lf 1646737)) (node (lf 2056411) (lf 6272613642368306118676) (lf 2056411) (lf 2056411))) (node (node (lf 99516071190661) (lf 1026904284635545624) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333678124) (lf 8486466144289054965814) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107586635) (lf 1130511269347491872) (lf 6107586635) (lf 6107586635)) (node (lf 3277079) (lf 7969732114849716273178) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 1008905279020367900) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559221) (lf 8855419045659984740416) (lf 12953559221) (lf 12953559221)) (node (lf 16040911075) (lf 16846274670) (lf 16040911075) (lf 16040911075)) (node (lf 3162439) (lf 7231979452087373643814) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 94567328481308) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275589) (lf 900814488306401324) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 8855491117547673960538) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 7453205258689818394636) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 15704612970) (lf 1433739) (lf 1433739)) (node (lf 1351106279510458380) (lf 900818889976905780) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569875) (lf 1130493676355878932) (lf 14698569875) (lf 14698569875)) (node (lf 17249018097) (lf 7969759133148945661972) (lf 17249018097) (lf 17249018097))) (node (node (lf 100615582834835) (lf 125354526933016) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466419) (lf 981890277923356730) (lf 1466419) (lf 1466419)) (node (lf 15034171606) (lf 1130514568150859812) (lf 15034171606) (lf 15034171606)) (node (lf 3162407) (lf 7969903251635556663322) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 475164) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 123158724870216) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2040037) (lf 1130514570432561222) (lf 2040037) (lf 2040037)) (node (lf 3359063) (lf 130853695766576) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 1053936880133685292) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 900814491930394668) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 1117021358905032810) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 96766418878476) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 119856096591962) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488486540) (lf 900819985864540214) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134471) (lf 16442900502) (lf 14430134471) (lf 14430134471)) (node (lf 3326211) (lf 8781623037976501747732) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 8855446045267516456984) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347856916) (lf 15301640250) (lf 169328347856916) (lf 169328347856916)) (node (lf 6778806339) (lf 1130500274902138922) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 8781442900588476366880) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 981894675969933340) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305052832) (lf 123159664394326) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9224444023324234498250) (lf 87970057289736) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3391851) (lf 118760409858116) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 123705863954585) (lf 1053965465221333020) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235375299) (lf 126459138850916) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574767) (lf 81373255860236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 106507) (lf 128651921014842) (lf 106507) (lf 106507)) (node (lf 1368201) (lf 1053936879261270060) (lf 1368201) (lf 1368201)) (node (lf 1941707) (lf 1103489669972656136) (lf 1941707) (lf 1941707)) (node (lf 16712130743) (lf 6051225691885624573972) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 810731499703140376) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 9150485880549023481910) (lf 16040452267) (lf 16040452267)) (node (lf 119311441666201) (lf 1130514567479771162) (lf 119311441666201) (lf 119311441666201)) (node (lf 3244303) (lf 7969885235038023893014) (lf 3244303) (lf 3244303))) (node (node (lf 119307817394313) (lf 981879282806915100) (lf 119307817394313) (lf 119307817394313)) (node (lf 855784546461073558) (lf 8633977051981774651456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15369789637) (lf 1130522265537675312) (lf 15369789637) (lf 15369789637)) (node (lf 3375425) (lf 7231979450987862016036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 83571943637016) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 7379508371979579588652) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 9150621006130030886998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 7305604284502109274124) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 109960223506504) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129204361715875) (lf 963869282075623476) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101141137) (lf 1130500272888872972) (lf 15101141137) (lf 15101141137)) (node (lf 2105589) (lf 7231844334202947633172) (lf 2105589) (lf 2105589))) (node (node (lf 810731505810817156) (lf 105563317338136) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702701) (lf 8634058111277509328950) (lf 11879702701) (lf 11879702701)) (node (lf 14698569931) (lf 1130534359092019232) (lf 14698569931) (lf 14698569931)) (node (lf 3162395) (lf 7305676349792728727578) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 98964502642716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1008911878103760960) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1130514569895690302) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 8781541983078813581350) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 229387) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 1053936877918699564) (lf 15369281699) (lf 15369281699)) (node (lf 48933166948361) (lf 1117012562812010586) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023669) (lf 6272631652368769122316) (lf 2023669) (lf 2023669))) (node (node (lf 783713206245867654) (lf 16644104312) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 103915728511147) (lf 125356405981236) (lf 103915728511147) (lf 103915728511147)) (node (lf 47834326425623) (lf 1130500273425743892) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248952513) (lf 7969786154746709934100) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782161559) (lf 136349643374616) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187603) (lf 1080969471201902650) (lf 3557187603) (lf 3557187603)) (node (lf 14631485598) (lf 1130500274633703462) (lf 14631485598) (lf 14631485598)) (node (lf 3309863) (lf 7231862355198526914592) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 131948912001052) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 131954818023496) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2040009) (lf 1130534361642156102) (lf 2040009) (lf 2040009)) (node (lf 3342685) (lf 7305793455477668479024) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1122439) (lf 900818886352863239) (lf 1122439) (lf 1122439)) (node (lf 10847144907794593103878) (lf 125355869110316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270217) (lf 1130485978969063432) (lf 14564270217) (lf 14564270217)) (node (lf 2040053) (lf 7969786150348663422988) (lf 2040053) (lf 2040053))) (node (node (lf 1319057) (lf 1117024658312331376) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 1026920777309962294) (lf 3288719403) (lf 3288719403)) (node (lf 16577650839) (lf 1103490770423824406) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 7969687076654419230742) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 8855464059666025971736) (lf 18143619751945) (lf 18143619751945)) (node (lf 103915996995733) (lf 16643981370) (lf 103915996995733) (lf 103915996995733)) (node (lf 7181459523) (lf 1130511270018580522) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 118757993938976) (lf 3375413) (lf 3375413))) (node (node (lf 1564831) (lf 109959619084316) (lf 1564831) (lf 1564831)) (node (lf 1153027620231053472) (lf 131955757547606) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9224444022773874507946) (lf 96766150443016) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3162479) (lf 118760812511306) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 548899) (lf 548899)) (node (lf 123708011454617) (lf 1035953265466703900) (lf 123708011454617) (lf 123708011454617)) (node (lf 55530236715013) (lf 15301853284) (lf 55530236715013) (lf 55530236715013)) (node (lf 69826438324303) (lf 7453151215494289850380) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155211) (lf 12886007872) (lf 1155211) (lf 1155211)) (node (lf 1450121) (lf 819754092120686644) (lf 1450121) (lf 1450121)) (node (lf 1613965) (lf 1130514566271811592) (lf 1613965) (lf 1613965)) (node (lf 1117028512710705334) (lf 84672327663636) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 29138736029715) (lf 100065759117336) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 123157516910646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136904298930329) (lf 1130494776672829472) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178773) (lf 87971265249306) (lf 3178773) (lf 3178773))) (node (node (lf 972861642219094152) (lf 1080958476085461020) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 123158187999296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 61029808365639) (lf 16845881406) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522881) (lf 96768163708966) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 10201653272) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 819749694074175532) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8486511200076538052698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974511) (lf 6051252709085342334988) (lf 1974511) (lf 1974511))) (node (node (lf 647199) (lf 14362435670) (lf 647199) (lf 647199)) (node (lf 1053936882281627786) (lf 98964502691892) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107619411) (lf 1103489670241091596) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 6272631656766815633428) (lf 2007229) (lf 2007229))) (node (node (lf 47832447000599) (lf 864774699795087384) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460909) (lf 8855446061760190873654) (lf 12953460909) (lf 12953460909)) (node (lf 794715) (lf 1130500274499485732) (lf 794715) (lf 794715)) (node (lf 3178785) (lf 111061009776666) (lf 3178785) (lf 3178785))) (node (node (lf 119857170497674) (lf 12214255644) (lf 119857170497674) (lf 119857170497674)) (node (lf 35738356211759) (lf 8855473088855513284672) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870067985174806694) (lf 1103490773510832196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162443) (lf 118758665027626) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 125353654517788) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 105564659515436) (lf 15369347237) (lf 15369347237)) (node (lf 13490512069) (lf 1080987064327864416) (lf 13490512069) (lf 13490512069)) (node (lf 2007219) (lf 7305649320498383061004) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 1106046) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059277) (lf 136351522422836) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564384979) (lf 1130488178931875862) (lf 14564384979) (lf 14564384979)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075))) (node (node (lf 6715326495144419672198) (lf 8634040080386325397528) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 981894675969933370) (lf 12148170915) (lf 12148170915)) (node (lf 15101272225) (lf 1103489671985922086) (lf 15101272225) (lf 15101272225)) (node (lf 3260715) (lf 8781388857392947822624) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 12885426204) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 8486466154184659615816) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545429098570) (lf 1103512765085892696) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424613) (lf 7969903263730184568880) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122313) (lf 98964502642695) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 136350985551916) (lf 11745419427) (lf 11745419427)) (node (lf 58829979639883) (lf 1103472077786349576) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523817079) (lf 108861046964236) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 900803493189877784) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 7379562420672666271798) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1130534358420930582) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 91269531746326) (lf 3211529) (lf 3211529))) (node (node (lf 10330573015638421454868) (lf 1035911485635477528) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1098981675319574676) (lf 1053962166686400570) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15772475619) (lf 1130522265135022122) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 7969876233336327274528) (lf 3522869) (lf 3522869))) (node (node (lf 53328528793629) (lf 15301640220) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033730115) (lf 125358956118106) (lf 5033730115) (lf 5033730115)) (node (lf 15906726061) (lf 111059801817096) (lf 15906726061) (lf 15906726061)) (node (lf 3375473) (lf 8781532989073698357310) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079192) (lf 1080990361923141660) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15369543875) (lf 15436071014) (lf 15369543875) (lf 15369543875)) (node (lf 132507192090799) (lf 7305586270103599759372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 13422362631) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 7896026217641687826484) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1130534357481406472) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 7969687075554907602964) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182728842672787832836) (lf 819738703521300504) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62126769446957) (lf 131953610063926) (lf 62126769446957) (lf 62126769446957)) (node (lf 1117012018962432152) (lf 16442982432) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293461) (lf 7969714100451206758426) (lf 3293461) (lf 3293461))) (node (node (lf 32437673631771) (lf 864790088797028380) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629418) (lf 131954281152576) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208400242012121219142) (lf 16443326538) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3227973) (lf 108862791794726) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 1026904287253135384) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404707) (lf 8633895976193365557292) (lf 55528357404707) (lf 55528357404707)) (node (lf 963880284776317062) (lf 9150612001129799385178) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2105585) (lf 87970325725196) (lf 2105585) (lf 2105585))) (node (node (lf 1187975) (lf 15301927012) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 8486367063997741006900) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 1103500665357533196) (lf 14698602707) (lf 14698602707)) (node (lf 210015244697710) (lf 6494001592850987663380) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 84023517546404981246148614) (lf 900803496814116888) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953460881) (lf 1080963974583681078) (lf 12953460881) (lf 12953460881)) (node (lf 15101288663) (lf 1103489671851704356) (lf 15101288663) (lf 15101288663)) (node (lf 3178789) (lf 7969849208440028119066) (lf 3178789) (lf 3178789))) (node (node (lf 2214830107) (lf 1116992771199516700) (lf 2214830107) (lf 2214830107)) (node (lf 96111964126363120197550110) (lf 1080969472141819968) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2040039) (lf 1130522266879852612) (lf 2040039) (lf 2040039)) (node (lf 3342667) (lf 104465416306736) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 9329164316) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 864785694911365164) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646791) (lf 1053968765098475622) (lf 1646791) (lf 1646791)) (node (lf 2023603) (lf 91268860657676) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 1035947770123173978) (lf 9731940489) (lf 9731940489)) (node (lf 130303739076749) (lf 9150566944242804670516) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564384919) (lf 1130494776001740822) (lf 14564384919) (lf 14564384919)) (node (lf 3252619) (lf 7969849205141493235732) (lf 3252619) (lf 3252619))) (node (node (lf 7896026205551422750854) (lf 8634058094784834912280) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 819754100241744018) (lf 109959619084346) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 17248821409) (lf 1130514568285077542) (lf 17248821409) (lf 17248821409)) (node (lf 3440941) (lf 6494019613846566944800) (lf 3440941) (lf 3440941))) (node (node (lf 10805829783) (lf 1053947873035026460) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421873) (lf 8855491107652069310536) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307900334283) (lf 7969660047360073564168) (lf 130307900334283) (lf 130307900334283)) (node (lf 3408231) (lf 118760007204926) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9740205143286557491204) (lf 900819990092513334) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 981879285223211052) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519692063694858) (lf 1103475376321282056) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8523800679) (lf 7231979437793722482700) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570256915) (lf 1053925882802176024) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 8265006136212335362102) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 1130494776270176282) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 7969786155846221561878) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 1116976278928293912) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 1053968763756265530) (lf 1499191) (lf 1499191)) (node (lf 15772442787) (lf 1103486374122078256) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 7969759141945038684196) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293661) (lf 16643981340) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 136354072559706) (lf 13356277955) (lf 13356277955)) (node (lf 15906676909) (lf 7305766411889671651336) (lf 15906676909) (lf 15906676909)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 87046201075363972919787536) (lf 1035947767908483100) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 131956428636256) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929871) (lf 6124985642184786214924) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10268844169) (lf 1138746) (lf 10268844169) (lf 10268844169)) (node (lf 1368229) (lf 1035922480751755308) (lf 1368229) (lf 1368229)) (node (lf 129207314768067) (lf 16845438984) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986667575) (lf 8781559983183671934988) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 8412490000317058220056) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 8043681236124437119030) (lf 16040468655) (lf 16040468655)) (node (lf 12691792317210438467608) (lf 1130507970409906202) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3293453) (lf 118757322850326) (lf 3293453) (lf 3293453))) (node (node (lf 88520954912905) (lf 900814488306286620) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841239) (lf 128651317035066) (lf 105015642841239) (lf 105015642841239)) (node (lf 195719848542244) (lf 1130512369932877872) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244351) (lf 107763145932836) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 136347898544156) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 16107159664) (lf 56630151028807) (lf 56630151028807)) (node (lf 131957436268718) (lf 84671790792716) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9887652997286160605194) (lf 1053952273028038728) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 90068884532267569981440010) (lf 864790088797077556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1974497) (lf 1103473177566429196) (lf 1974497) (lf 1974497)) (node (lf 2105595) (lf 6493974571253223391252) (lf 2105595) (lf 2105595))) (node (node (lf 810731505810817156) (lf 1053925882802421784) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11216124826914795126800) (lf 9150548930943806783542) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586587) (lf 1130512368859136032) (lf 6107586587) (lf 6107586587)) (node (lf 3293463) (lf 91269800181786) (lf 3293463) (lf 3293463))) (node (node (lf 50031738740763) (lf 1035926877187244060) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 981890280339488832) (lf 12953559213) (lf 12953559213)) (node (lf 15504007367) (lf 1103489673596534846) (lf 15504007367) (lf 15504007367)) (node (lf 3211591) (lf 7969849215037097885734) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 98965375057948) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 11543199788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 9150639022727563657306) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 7969714092754625363980) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 16107044875) (lf 1302663) (lf 1302663)) (node (lf 1351104630041640972) (lf 117659824472116) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 981902380672499858) (lf 1103473178103300116) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018081) (lf 7231916391796985692180) (lf 17249018081) (lf 17249018081))) (node (node (lf 118207768879251) (lf 126454038577176) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 1026926274868150330) (lf 3691421747) (lf 3691421747)) (node (lf 123159933796510) (lf 1103500666968145956) (lf 123159933796510) (lf 123159933796510)) (node (lf 3211559) (lf 8781623041275036631066) (lf 3211559) (lf 3211559))) (node (node (lf 2214830101) (lf 119852807700508) (lf 2214830101) (lf 2214830101)) (node (lf 105565935550638) (lf 125357748158536) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876169) (lf 1103500669249847366) (lf 1876169) (lf 1876169)) (node (lf 3424599) (lf 7231979457584931782704) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 1080958477897957420) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 117659287601196) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270277) (lf 1117024657439916144) (lf 14564270277) (lf 14564270277)) (node (lf 1859763) (lf 7010555458514021908492) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1035951068658057312) (lf 11879456905) (lf 11879456905)) (node (lf 8707709974640019669132) (lf 12214288438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134423) (lf 16845553686) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 5903651740395191353366) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 1008889887871205400) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 15435874362) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181492323) (lf 16443064362) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 104464342564896) (lf 3244337) (lf 3244337))) (node (node (lf 1302683) (lf 1008916274136809500) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151792) (lf 125358687682646) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9224444023324234498218) (lf 90169080578056) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3441003) (lf 130855037943876) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 123708011454623) (lf 1080987063388209180) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 128658162139236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438324327) (lf 7010429357724455305228) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 221195) (lf 128652189450298) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 9150666019036560490540) (lf 11879620745) (lf 11879620745)) (node (lf 1663117) (lf 1103490769484300296) (lf 1663117) (lf 1663117)) (node (lf 16577781975) (lf 6125012668180596998164) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 900819989488533558) (lf 12819226791) (lf 12819226791)) (node (lf 136903762043033) (lf 1103512760925143066) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260687) (lf 6051252716781923729434) (lf 3260687) (lf 3260687))) (node (node (lf 720660063086346376) (lf 1008900880973791260) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161190) (lf 900825487046672448) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15369543845) (lf 1103512762401538096) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 7969849213937586257956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 83572212072472) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 98967589650476) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1035945570495938646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696987758) (lf 7453178237092054122508) (lf 24696987758) (lf 24696987758))) (node (node (lf 253969) (lf 14362001415) (lf 253969) (lf 253969)) (node (lf 783720904639398026) (lf 981883680853540916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16175079569) (lf 16442818572) (lf 16175079569) (lf 16175079569)) (node (lf 2105581) (lf 7305631310497920057364) (lf 2105581) (lf 2105581))) (node (node (lf 98966046916740) (lf 8412580072309605793816) (lf 98966046916740) (lf 98966046916740)) (node (lf 132503030849709) (lf 8855419040162426601526) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569883) (lf 1130494776941264932) (lf 14698569883) (lf 14698569883)) (node (lf 3195163) (lf 7969759136447480545306) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 100059450884124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 8855464081656258527296) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577781959) (lf 1130522266477199422) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 7010555475006696325162) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 1138716) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 1080958476085575724) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477229061188665412) (lf 9150612004428334268512) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2056437) (lf 90169349013516) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 16643981323) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 126455917625396) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104419557713788998) (lf 16442884116) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17248821441) (lf 8781442893991406600212) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615985488019) (lf 10201579544) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 1116998268757737530) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 16443031590) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7305649331493499338784) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 136347495383068) (lf 2214846491) (lf 2214846491)) (node (lf 105015575691422) (lf 136352864600136) (lf 105015575691422) (lf 105015575691422)) (node (lf 1117024664420122824) (lf 1103500669518282826) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3318163) (lf 7969876242132420296752) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 12080701492) (lf 1237127) (lf 1237127)) (node (lf 10847144912192639614982) (lf 126455380754476) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646729) (lf 1130488177992351752) (lf 1646729) (lf 1646729)) (node (lf 2007269) (lf 8781442889593360089100) (lf 2007269) (lf 2007269))) (node (node (lf 1450129) (lf 136348771008632) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 1053942375476838454) (lf 3288719399) (lf 3288719399)) (node (lf 9076770979996205891734) (lf 1130512368188047382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 87970996813846) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233365) (lf 1026904286380720152) (lf 48930482233365) (lf 48930482233365)) (node (lf 99517816152213) (lf 1032250) (lf 99517816152213) (lf 99517816152213)) (node (lf 15772459235) (lf 1130512369530224682) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 130852622024736) (lf 3391797) (lf 3391797))) (node (node (lf 1318945) (lf 14362001436) (lf 1318945) (lf 1318945)) (node (lf 1153027620096835744) (lf 136353804124246) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16175177963) (lf 104462731952136) (lf 16175177963) (lf 16175177963)) (node (lf 3244399) (lf 130856380121176) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 1080989262411497500) (lf 123708011454609) (lf 123708011454609)) (node (lf 1459205866317692932) (lf 128658296356966) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 110620845065368920025317422) (lf 7969660049559096819724) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269899) (lf 12885426187) (lf 1269899) (lf 1269899)) (node (lf 96768164659336) (lf 7084369478396991160372) (lf 96768164659336) (lf 96768164659336)) (node (lf 1941645) (lf 1103500665089097736) (lf 1941645) (lf 1941645)) (node (lf 2039929) (lf 7010456383720266088468) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 7896026202248525037592) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 125356540198966) (lf 1450033) (lf 1450033)) (node (lf 1117015867454570696) (lf 1130496975696117792) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3195157) (lf 7010483408616565243930) (lf 3195157) (lf 3195157))) (node (node (lf 972865490711134344) (lf 94566456066076) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9076653868811560468630) (lf 125357211287616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61029808365607) (lf 16443277380) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 7305703377987562766374) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 10200743947) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 7084369473998944649260) (lf 15235113123) (lf 15235113123)) (node (lf 118210990497987) (lf 8634085152666482901082) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175194289) (lf 6125039685380314759180) (lf 16175194289) (lf 16175194289))) (node (node (lf 647215) (lf 14630871130) (lf 647215) (lf 647215)) (node (lf 1053937981793255562) (lf 7379562419573154644020) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839151171) (lf 1103490769752735756) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 6493992585651732906004) (lf 1941693) (lf 1941693))) (node (node (lf 47832447049751) (lf 109961363914776) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686289) (lf 1026920779055136822) (lf 11879686289) (lf 11879686289)) (node (lf 745501) (lf 16443015204) (lf 745501) (lf 745501)) (node (lf 3211553) (lf 118757591285786) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 981884780365135900) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356211743) (lf 8855491103254022799424) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023753) (lf 1130512371275055172) (lf 15504023753) (lf 15504023753)) (node (lf 3195211) (lf 130853293113386) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 126453166161948) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 8486367059599694495788) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125765) (lf 1053967665586847844) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056439) (lf 7969732107153134878732) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 1032203) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 12080627764) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748167) (lf 1130491477466808342) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 111060607123476) (lf 3195139) (lf 3195139))) (node (node (lf 7895918115861830975622) (lf 8855401009271242670104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 1035937872303685690) (lf 12148170899) (lf 12148170899)) (node (lf 2105569) (lf 1130511269750145062) (lf 2105569) (lf 2105569)) (node (lf 3309867) (lf 6494001599448057430048) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 1008911876090232860) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 8634112164368642523208) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545429098538) (lf 1130534362850115672) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457381) (lf 8781623053369664536624) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9739988966106397196292) (lf 100059450884103) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 11543756844) (lf 12282290339) (lf 12282290339)) (node (lf 58829979607107) (lf 1130493675550572552) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147495) (lf 111060070252556) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 10200776728) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 105565330604086) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 1130491477735243802) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227913) (lf 93468555034646) (lf 3227913) (lf 3227913))) (node (node (lf 10330573011789929414664) (lf 9150638986443679940632) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098977826827436180) (lf 119855223881786) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504007363) (lf 1130534359763107882) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 7969903254934091546656) (lf 3359031) (lf 3359031))) (node (node (lf 35736342749209) (lf 15435874332) (lf 35736342749209) (lf 35736342749209)) (node (lf 5570601027) (lf 126458467762266) (lf 5570601027) (lf 5570601027)) (node (lf 1974509) (lf 118756383326216) (lf 1974509) (lf 1974509)) (node (lf 3408241) (lf 7969885257028256448574) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079184) (lf 126452293746716) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369576645) (lf 131957099724906) (lf 15369576645) (lf 15369576645)) (node (lf 131407411994799) (lf 5903651734897633214476) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 24740152582149) (lf 13422878792) (lf 24740152582149) (lf 24740152582149)) (node (lf 58827831861283) (lf 8043600170231632674868) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 1130488178260787212) (lf 7449731143) (lf 7449731143)) (node (lf 25233924184) (lf 8781343814799604269076) (lf 25233924184) (lf 25233924184))) (node (node (lf 10182836929063844724740) (lf 864774695634288664) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 62125695672337) (lf 136351656640566) (lf 62125695672337) (lf 62125695672337)) (node (lf 9150593986187843141784) (lf 16845635616) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162391) (lf 6272631660065350516762) (lf 3162391) (lf 3162391))) (node (node (lf 50029859676187) (lf 900818886352863260) (lf 50029859676187) (lf 50029859676187)) (node (lf 1414164371814629402) (lf 136352327729216) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400242012121219110) (lf 16845979722) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260741) (lf 111061815083046) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 1035911486239457304) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 9150404810258172526636) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035937878814244998) (lf 8634112174264247173210) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974449) (lf 7010483400919983849484) (lf 1974449) (lf 1974449))) (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 864790092957876276) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 1103512759985618956) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 91269397528596) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517546408279848181766) (lf 117657945423896) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16174817457) (lf 1116992771602710582) (lf 16174817457) (lf 16174817457)) (node (lf 15101288607) (lf 1103490771363348516) (lf 15101288607) (lf 15101288607)) (node (lf 3227941) (lf 7305793443383040573466) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 100064014286876) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 1116998269160849472) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1892553) (lf 1103512763743715396) (lf 1892553) (lf 1892553)) (node (lf 3195219) (lf 107763951239216) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221798021) (lf 900814492802809900) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 9150666050922397696102) (lf 13490512009) (lf 13490512009)) (node (lf 2056419) (lf 6494019602851450667020) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 1035947770391609434) (lf 10805715085) (lf 10805715085)) (node (lf 6936768500368374268044) (lf 981883683269722164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135804250415303) (lf 1130496975025029142) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 7969876226739257507860) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 981868290106933272) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 14362001466) (lf 1482805) (lf 1482805)) (node (lf 1859683) (lf 1103500667102363686) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 7969759139746015428640) (lf 3457325) (lf 3457325))) (node (node (lf 12819112095) (lf 1080969471201902620) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421857) (lf 1053952272424058952) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407411962059) (lf 5903633718300100444168) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424615) (lf 130854635290686) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9740205143287027277830) (lf 12214255627) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 8486511174787770613804) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 1130496974085505032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800663) (lf 7305766414088694906892) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 1080947480969052184) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 8412580088802280210486) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 1130496975293464602) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 104463671476246) (lf 3178765) (lf 3178765))) (node (node (lf 119307280507029) (lf 810742494416699420) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 1080990361923141690) (lf 34638307581975) (lf 34638307581975)) (node (lf 8634112179769926238370) (lf 1130507971886301232) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 7010555471708161441828) (lf 3391803) (lf 3391803))) (node (node (lf 35736342700049) (lf 1032220) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 14630764634) (lf 13624713411) (lf 13624713411)) (node (lf 1941677) (lf 7969849198544423469064) (lf 1941677) (lf 1941677)) (lf 3539313))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 87046201075363972785569808) (lf 1026943867054456860) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15235342531) (lf 136354475212896) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574823) (lf 6272559594774731063308) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13490135177) (lf 119855827861562) (lf 13490135177) (lf 13490135177)) (node (lf 11879637129) (lf 8855491092258906521644) (lf 11879637129) (lf 11879637129)) (node (lf 1053962173196812426) (lf 1103486371437723656) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130791) (lf 82473304375316) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 8486276976612030644248) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 8486403093894271664182) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930391) (lf 1103490770692259866) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 130851950936086) (lf 3162383) (lf 3162383))) (node (node (lf 119307817394325) (lf 11543085084) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 136347898544186) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603336999258325028) (lf 1130514568956166192) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277119) (lf 118758262374436) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 83571943604235) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 6715425585324827770924) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 16644030584) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436235950) (lf 7010456379322219577356) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11611021453) (lf 1053952273296474184) (lf 11611021453) (lf 11611021453)) (node (lf 96218878664867) (lf 900818886352912436) (lf 96218878664867) (lf 96218878664867)) (node (lf 1843345) (lf 1130494775330652172) (lf 1843345) (lf 1843345)) (node (lf 2056429) (lf 87970862596116) (lf 2056429) (lf 2056429))) (node (node (lf 83572884127876) (lf 1116976278525132824) (lf 83572884127876) (lf 83572884127876)) (node (lf 91882494649641645491191824) (lf 963870384271835190) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107521051) (lf 1130514567882424352) (lf 6107521051) (lf 6107521051)) (node (lf 3326231) (lf 7305658335394219212826) (lf 3326231) (lf 3326231))) (node (node (lf 50031738707987) (lf 1080962874132037660) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685058221) (lf 8412724209487914467392) (lf 12685058221) (lf 12685058221)) (node (lf 16577847527) (lf 1130511271360757822) (lf 16577847527) (lf 16577847527)) (node (lf 3227975) (lf 8781505954281794551846) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 229383) (lf 4630683653) (lf 4630683653)) (node (lf 11611185315) (lf 981879282807029804) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 1053962168028708954) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 8781370831999322030092) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 16107266160) (lf 1433735) (lf 1433735)) (node (lf 1351106279510409228) (lf 119858847760436) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1761367) (lf 1130494775867523092) (lf 1761367) (lf 1761367)) (node (lf 17249018049) (lf 7305703368091958116372) (lf 17249018049) (lf 17249018049))) (node (node (lf 100615985504407) (lf 128653061865496) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 1035933474257109050) (lf 3959857203) (lf 3959857203)) (node (lf 15034171550) (lf 1130534359360454692) (lf 15034171550) (lf 15034171550)) (node (lf 3227943) (lf 6125057710773940551712) (lf 3227943) (lf 3227943))) (node (node (lf 2214830093) (lf 123151745237020) (lf 2214830093) (lf 2214830093)) (node (lf 105565935550622) (lf 126457259802696) (lf 105565935550622) (lf 105565935550622)) (node (lf 2040049) (lf 1130522267014070342) (lf 2040049) (lf 2040049)) (node (lf 3277145) (lf 7969849220534656024624) (lf 3277145) (lf 3277145)))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 119858310889516) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495625) (lf 1103458883646619656) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 7305703363693911605260) (lf 1728691) (lf 1728691))) (node (node (lf 1187977) (lf 1080992562758418538) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488437388) (lf 981884780365168694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118211661586583) (lf 1130507970141470742) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 7010456384819777716246) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 8486529178191163850776) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347742228) (lf 15704342586) (lf 169328347742228) (lf 169328347742228)) (node (lf 6913024067) (lf 16845717546) (lf 6913024067) (lf 6913024067)) (node (lf 3260721) (lf 107762877497376) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 1035937872303685660) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231151776) (lf 126458199326806) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9224444023324234301610) (lf 91268592222216) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457387) (lf 118760544075846) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 106113677861009) (lf 1117015860944044060) (lf 106113677861009) (lf 106113677861009)) (node (lf 1613893) (lf 131956697071716) (lf 1613893) (lf 1613893)) (node (lf 61030076833871) (lf 7231790286609372577804) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 352267) (lf 131950724382778) (lf 352267) (lf 352267)) (node (lf 1450149) (lf 1080958477025542188) (lf 1450149) (lf 1450149)) (node (lf 13624713357) (lf 1130512367248523272) (lf 13624713357) (lf 13624713357)) (node (lf 16577781943) (lf 6272586620770541846548) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 819738698957897752) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 117659958689846) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930377) (lf 1130534358689366042) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 6272613645666841002010) (lf 3293455) (lf 3293455))) (node (node (lf 7969714099905612644488) (lf 1035922479140667420) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107989974220161174) (lf 117660629778496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003074083391570215076) (lf 1130534360165761072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 8781505953182282924068) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 83572212318232) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 8855247897879028072492) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 1080981566769725526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 202317723713584) (lf 7969687071156861091852) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 647185) (lf 14362402902) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 1035926877187293236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131956429357200) (lf 16845471756) (lf 131956429357200) (lf 131956429357200)) (node (lf 2105533) (lf 7969714097152671875092) (lf 2105533) (lf 2105533))) (node (node (lf 98966248267908) (lf 8633941001194523066392) (lf 98966248267908) (lf 98966248267908)) (node (lf 12953460911) (lf 9150566945342316298294) (lf 12953460911) (lf 12953460911)) (node (lf 14698504347) (lf 1130496975964553252) (lf 14698504347) (lf 14698504347)) (node (lf 3244315) (lf 7969786158045244817434) (lf 3244315) (lf 3244315))) (node (node (lf 86871821664394) (lf 864791188308672540) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244527) (lf 1026926276613275712) (lf 35738356244527) (lf 35738356244527)) (node (lf 15503777959) (lf 1103512763341062206) (lf 15503777959) (lf 15503777959)) (node (lf 3408201) (lf 7969786166841337839658) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074084997) (lf 119856096296988) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 94566456180780) (lf 12148121765) (lf 12148121765)) (node (lf 1477229061188665352) (lf 8855473106447699329120) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2007267) (lf 7010501415318493364236) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 16644137080) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059301) (lf 128654940913716) (lf 103915460059301) (lf 103915460059301)) (node (lf 12618104419557713788950) (lf 16845537300) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1157561459784024256) (lf 104463537258516) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 118209782145171) (lf 8265105198911463276568) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 105561572507706) (lf 3959840787) (lf 3959840787)) (node (lf 6510288929) (lf 16845684774) (lf 6510288929) (lf 6510288929)) (node (lf 3195179) (lf 7453223284083444187168) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 8456192028) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 13422805064) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 1130522267282505802) (lf 1925227) (lf 1925227)) (node (lf 3375461) (lf 7453376415266868084784) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 12080021515) (lf 1368199) (lf 1368199)) (node (lf 10847144912193109417990) (lf 128654404042796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564270217) (lf 1103469878763061256) (lf 14564270217) (lf 14564270217)) (node (lf 2007221) (lf 104463000387596) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 774702701744455704) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 1116992771199549494) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 1130514567211335702) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 7010483406417541988374) (lf 3383707) (lf 3383707))) (node (node (lf 48929945329673) (lf 8634112137980363456536) (lf 48929945329673) (lf 48929945329673)) (node (lf 103915996881045) (lf 1008926169741606970) (lf 103915996881045) (lf 103915996881045)) (node (lf 15369789635) (lf 1130514568553513002) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 7231979448788838760480) (lf 3424565) (lf 3424565))) (node (node (lf 18144022470681) (lf 14630469660) (lf 18144022470681) (lf 18144022470681)) (node (lf 1597507) (lf 14362329174) (lf 1597507) (lf 1597507)) (node (lf 15906726117) (lf 107761266884616) (lf 15906726117) (lf 15906726117)) (node (lf 3285391) (lf 7305793463174249873470) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 864779649745617040) (lf 125352782102556) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 11953940559313576148996) (lf 131956831289446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 110621361578709332299202606) (lf 8781316788803793485836) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1400971) (lf 12886040640) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 7379517383576880857140) (lf 1400875) (lf 1400875)) (node (lf 129755929673868) (lf 1130522262853320712) (lf 129755929673868) (lf 129755929673868)) (node (lf 206716307161176) (lf 7231817312605183361044) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 29139004497941) (lf 8412535036313332006936) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 126456051843126) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008925627905540248) (lf 1103478676466827296) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227925) (lf 7231844337501482516506) (lf 3227925) (lf 3227925))) (node (node (lf 972865490711117960) (lf 819754091852234780) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576050203) (lf 126456722931776) (lf 34638576050203) (lf 34638576050203)) (node (lf 65428391780391) (lf 16443293766) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178821) (lf 104464745218086) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 10201686040) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 100067101294636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 8855446081551400173658) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194289) (lf 6272613637970259607564) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 105565196386356) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 1130512367516958732) (lf 5839151123) (lf 5839151123)) (node (lf 1153058959936815292) (lf 90169885884436) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 84022336846697872777953286) (lf 7896107267041817853976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 1035927978309894198) (lf 16174686381) (lf 16174686381)) (node (lf 794653) (lf 1103486373316771876) (lf 794653) (lf 794653)) (node (lf 3244321) (lf 130852219371546) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 1008906378532012060) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 9150639008433912496192) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892581) (lf 1130514570298343492) (lf 1892581) (lf 1892581)) (node (lf 3244363) (lf 7231979454286396899370) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 131950724382748) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 8633941012189639344172) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 1080989263351119972) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 8781388846397831544844) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 1138814) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511117) (lf 963869284760207412) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311441748119) (lf 1103472078725873686) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 118757188632596) (lf 3219847) (lf 3219847))) (node (node (lf 7896026202252887867526) (lf 9150548914451132366872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 1080973869248479290) (lf 12282388643) (lf 12282388643)) (node (lf 1843361) (lf 1103490771497566246) (lf 1843361) (lf 1843361)) (node (lf 3326251) (lf 91270202834976) (lf 3326251) (lf 3326251))) (node (node (lf 4228112407) (lf 1026926274868150300) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 8855473093253559795784) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630361895557480490) (lf 76974940848136) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539301) (lf 107764890763326) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618299446) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 8486484153190006341676) (lf 15503515811) (lf 15503515811)) (node (lf 12175256455500754599946) (lf 1103473177297993736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147479) (lf 118756651761676) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 1026904284635299864) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 7896071254737473241142) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 1130493676758532122) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 96767089967126) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421454856) (lf 1053925884144992280) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9002857884217955877012) (lf 1053967664244621370) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15504007331) (lf 16443113520) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 8781623044573571514400) (lf 3424567) (lf 3424567))) (node (node (lf 35736342732825) (lf 15704342556) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 128657491050586) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 130851011411976) (lf 16175177901) (lf 16175177901)) (node (lf 3441009) (lf 8781541996272953114686) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 1008911880453030032) (lf 1117021358502264860) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15369543813) (lf 136355146301546) (lf 15369543813) (lf 15369543813)) (node (lf 131957436268774) (lf 6051225687487578062860) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 80999653353768227677749252) (lf 1026930675263766600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 8412535051706494795828) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843401) (lf 1130491476795719692) (lf 1843401) (lf 1843401)) (node (lf 1153058410315284696) (lf 6051252713483388846100) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10182836931262867980292) (lf 10201022488) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446929) (lf 12214845494) (lf 62126769446929) (lf 62126769446929)) (node (lf 1117015867454455960) (lf 1130507970812559392) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3211543) (lf 6493992588950267789338) (lf 3211543) (lf 3211543))) (node (node (lf 32437539397651) (lf 12080021532) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814563866) (lf 12885934144) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400238163494748198) (lf 16443441240) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293509) (lf 118758396592166) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 1053925885017407512) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 819749698637578284) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 8855473103149164445786) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974947) (lf 7231844329804901122060) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 15435874315) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 109963242962996) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1130534357749841932) (lf 14430134419) (lf 14430134419)) (node (lf 210015244697662) (lf 7969741118750436147220) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 84023517546408279781031942) (lf 119856968712216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686353) (lf 900825483422728250) (lf 16174686353) (lf 16174686353)) (node (lf 15101255839) (lf 1130512369127571492) (lf 15101255839) (lf 15101255839)) (node (lf 3309861) (lf 7453376403172240179226) (lf 3309861) (lf 3309861))) (node (node (lf 1946378261) (lf 105557411708956) (lf 1946378261) (lf 1946378261)) (node (lf 106115691372719) (lf 117661166649416) (lf 106115691372719) (lf 106115691372719)) (node (lf 16712081637) (lf 1130534361507938372) (lf 16712081637) (lf 16712081637)) (node (lf 3277139) (lf 108863462883376) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7231862348606289805445) (lf 11543863340) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 8486403088396713525292) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 1117019159881777254) (lf 13490512009) (lf 13490512009)) (node (lf 2056403) (lf 93467883945996) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 1053962168632688730) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486564) (lf 1035926878798266420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311441649815) (lf 1103478675795738646) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 7969885233938512265236) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768341) (lf 8412724187497681911832) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140480991253) (lf 14630469690) (lf 29140480991253) (lf 29140480991253)) (node (lf 6913040483) (lf 1130522264866586662) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 7305703374689027883040) (lf 3522861) (lf 3522861))) (node (node (lf 1319071) (lf 105561572507676) (lf 1319071) (lf 1319071)) (node (lf 106115691323553) (lf 1080973870188331080) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407411962027) (lf 82472499068936) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457383) (lf 108864805060676) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9731907717) (lf 12214951990) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 1026915281496997932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 1103478674856214536) (lf 14698504387) (lf 14698504387)) (node (lf 8523800631) (lf 7969849200743446724620) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 83571339657240) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 8633941017687197483062) (lf 11879702699) (lf 11879702699)) (node (lf 53332287234073) (lf 1130500273828397082) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 107762206408726) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929289) (lf 819749693805658140) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503578662) (lf 126452293746746) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 1103489672657010736) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 7305703376888051138596) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293657) (lf 981902372551442460) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 125359358771296) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 8781505937789120135176) (lf 1957999) (lf 1957999)) (lf 3359091))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 106113677910169) (lf 1035951066443415580) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161633475) (lf 15033417824) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574799) (lf 6493920523659648335884) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379382255801213173892) (lf 119856096297018) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1450151) (lf 9150638997438796218412) (lf 1450151) (lf 1450151)) (node (lf 1663173) (lf 1130507969201946632) (lf 1663173) (lf 1663173)) (node (lf 16712130775) (lf 7969669061156398088212) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 9150359763266782461976) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 8633977046484216512566) (lf 12819226795) (lf 12819226795)) (node (lf 123709622509721) (lf 1130512368456482842) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211535) (lf 7969849206241004863510) (lf 3211535) (lf 3211535))) (node (node (lf 119307280490633) (lf 963864884028997660) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322647) (lf 109964048269376) (lf 135802505322647) (lf 135802505322647)) (node (lf 195719848296484) (lf 1103500667773452336) (lf 195719848296484) (lf 195719848296484)) (node (lf 3350935) (lf 130852890460196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 9328361479) (lf 1335435) (lf 1335435)) (node (lf 6644129827) (lf 810742494819418156) (lf 6644129827) (lf 6644129827)) (node (lf 56630687948871) (lf 1026938371241181270) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407344877742) (lf 7231817308207136849932) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11610988677) (lf 1080973870792310856) (lf 11610988677) (lf 11610988677)) (node (lf 129204227498147) (lf 12080070708) (lf 129204227498147) (lf 129204227498147)) (node (lf 1974417) (lf 1130496974353940492) (lf 1974417) (lf 1974417)) (node (lf 2056381) (lf 7010483405318030360596) (lf 2056381) (lf 2056381))) (node (node (lf 98966248267922) (lf 83571339903000) (lf 98966248267922) (lf 98966248267922)) (node (lf 11216124835161333678096) (lf 8486484158687564480566) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 50033349713947) (lf 1130522264463933472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 7969741122048971030554) (lf 3490073) (lf 3490073))) (node (node (lf 85231410240267290920763402) (lf 1116991671687872540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565801316524) (lf 8634085138372831739968) (lf 105565801316524) (lf 105565801316524)) (node (lf 16040911047) (lf 1130512370872401982) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 7453376409769309945894) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 1105948) (lf 4630814725) (lf 4630814725)) (node (lf 12148056227) (lf 1035922479140782124) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 1080983765792981082) (lf 48933166964745) (lf 48933166964745)) (node (lf 1666396739890462770) (lf 6125057699778824273932) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 16643981319) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 123157382692916) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 1103478675661520916) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952545) (lf 7453277320681902964756) (lf 17248952545) (lf 17248952545))) (node (node (lf 118208171548823) (lf 131951596797976) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 1053947873035026490) (lf 3557187619) (lf 3557187619)) (node (lf 15034138782) (lf 1130496976098770982) (lf 15034138782) (lf 15034138782)) (node (lf 3260711) (lf 6272631663363885400096) (lf 3260711) (lf 3260711))) (node (node (lf 1946329101) (lf 125351036928028) (lf 1946329101) (lf 1946329101)) (node (lf 105565935485086) (lf 128656283091016) (lf 105565935485086) (lf 105565935485086)) (node (lf 1974473) (lf 1103512763877933126) (lf 1974473) (lf 1974473)) (node (lf 3178845) (lf 8781505959779352690736) (lf 3178845) (lf 3178845)))) (node (node (node (lf 581639) (lf 94567329153068) (lf 581639) (lf 581639)) (node (lf 10846928735012479320070) (lf 123156845821996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1777865) (lf 1130480481410842632) (lf 1777865) (lf 1777865)) (node (lf 9224480056518695862450) (lf 7453277316283856453644) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879587985) (lf 1117021359777448042) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 1008906378532044854) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 1130511268676403222) (lf 14430036119) (lf 14430036119)) (node (lf 3482023) (lf 7305604289999667413014) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346057) (lf 8634103130781108699160) (lf 48929945346057) (lf 48929945346057)) (node (lf 103915996995749) (lf 16107044922) (lf 103915996995749) (lf 103915996995749)) (node (lf 6913024035) (lf 1130507971483648042) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 108862389141536) (lf 3309873) (lf 3309873))) (node (node (lf 1302679) (lf 1053952271081603100) (lf 1302679) (lf 1302679)) (node (lf 9445602264933595480224) (lf 128657222615126) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9224435015574619766954) (lf 93467615510536) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3539307) (lf 130855172161606) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 123153758814236) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530236715075) (lf 136354743648356) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076833839) (lf 7305577262904345001996) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 614411) (lf 136348770959418) (lf 614411) (lf 614411)) (node (lf 1351817) (lf 1116987274044571692) (lf 1351817) (lf 1351817)) (node (lf 1941701) (lf 1103492968507588616) (lf 1941701) (lf 1941701)) (node (lf 16577650871) (lf 6493947549655459119124) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496403) (lf 7084369463003828371480) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040583343) (lf 119858981978166) (lf 16040583343) (lf 16040583343)) (node (lf 123709622395033) (lf 1103472079396962336) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326223) (lf 6493974574551758274586) (lf 3326223) (lf 3326223))) (node (node (lf 972865490711134356) (lf 1053936877918584860) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107986125593821334) (lf 119859653066816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892455) (lf 16443228222) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 93469628776486) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597603) (lf 900803497418096664) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 810742499382820908) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 1117010363788755030) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 24696987696) (lf 8781343810401557757964) (lf 24696987696) (lf 24696987696))) (node (node (lf 253963) (lf 14362001419) (lf 253963) (lf 253963)) (node (lf 1053937981860438154) (lf 1080962874132086836) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1728595) (lf 1130507969470382092) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 8781370836397368541204) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 8855301930079440338968) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 981884782781349942) (lf 16174686383) (lf 16174686383)) (node (lf 1126020317460381850) (lf 1103478676735262756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277083) (lf 108861986488346) (lf 3277083) (lf 3277083))) (node (node (lf 119857371897994) (lf 900819985864507420) (lf 119857371897994) (lf 119857371897994)) (node (lf 69823350956091) (lf 8634112159970596012096) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143297191) (lf 1130534361105285182) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 107763548586026) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 123154631229468) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 7379562415175108132908) (lf 11611185285) (lf 11611185285)) (node (lf 1477229061188648968) (lf 1035951068054077536) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2007251) (lf 7231862344203410636812) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 1032199) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419007622332438) (lf 1130534358286712852) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 107762072190996) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 8412679151501408124952) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 13422362682) (lf 12282405043) (lf 12282405043)) (node (lf 1843417) (lf 1130507971215212582) (lf 1843417) (lf 1843417)) (node (lf 3244331) (lf 7969732118148251156512) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 900825483422728220) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 8265105225299742343240) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 1130534361910591562) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 7969885249331675054128) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 12080734260) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 131952938975276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1130491476527284232) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 819738698689249304) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 100064014319670) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 1130522263792844822) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 7969714098252183502870) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233353) (lf 9150620972045170425880) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098981675319574692) (lf 1035947767908483130) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15369789603) (lf 1103500667370799146) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 7969849211738563002400) (lf 3473717) (lf 3473717))) (node (node (lf 35736342749213) (lf 15033171996) (lf 35736342749213) (lf 35736342749213)) (node (lf 4765294659) (lf 123159932829786) (lf 4765294659) (lf 4765294659)) (node (lf 1941739) (lf 108860778528776) (lf 1941739) (lf 1941739)) (node (lf 3309935) (lf 7969876249829001691198) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 1008894837821472912) (lf 1053968763756265500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1459221259480481796) (lf 136354877866086) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507192090855) (lf 82472767504396) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1663115) (lf 1035933476740448320) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 100067638165556) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1103512759717183496) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 7305604288900155785236) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004465157) (lf 8486322012608304431128) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416605713) (lf 128655075131446) (lf 35737416605713) (lf 35737416605713)) (node (lf 1117015867454570648) (lf 1130500274231050272) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3277077) (lf 7305631313796454940698) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 98959939239964) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 128655746220096) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808136231) (lf 16845946950) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 107763280150566) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 963853892201398296) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 8264961094718503436332) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 8634103167064992415834) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974509) (lf 6493974566855176880140) (lf 1974509) (lf 1974509))) (node (node (lf 1187979) (lf 15033524320) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 8043645206227906461748) (lf 26941055131685) (lf 26941055131685)) (node (lf 12470404365078690807826) (lf 1130514566540247052) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 69826975227967) (lf 7969732111551181389844) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 84023517438318590189256710) (lf 8265042148516679974936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 1053942376819408950) (lf 132504104607917) (lf 132504104607917)) (node (lf 191321466421276) (lf 1130507971080994852) (lf 191321466421276) (lf 191321466421276)) (node (lf 3277089) (lf 7231979445490303877146) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 1035927976698888220) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 1053947874377547840) (lf 69823216705591) (lf 69823216705591)) (node (lf 1974503) (lf 1103500669115629636) (lf 1974503) (lf 1974503)) (node (lf 3293515) (lf 8781505956480817807402) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074183301) (lf 136348770959388) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 8855301941074556616748) (lf 15369281669) (lf 15369281669)) (node (lf 14564270279) (lf 9150639029324633423974) (lf 14564270279) (lf 14564270279)) (node (lf 2023635) (lf 6494001588452941152268) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 1035945571368353878) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 8265123228703135580212) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564384967) (lf 1130493676490096662) (lf 14564384967) (lf 14564384967)) (node (lf 3227907) (lf 130851816718356) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551489900678) (lf 963853891597418520) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 1117002666804314170) (lf 12282388627) (lf 12282388627)) (node (lf 15101272225) (lf 1130512369261789222) (lf 15101272225) (lf 15101272225)) (node (lf 3391789) (lf 7969741125347505913888) (lf 3391789) (lf 3391789))) (node (node (lf 10805829787) (lf 1035933474257109020) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 1035937873914544200) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407546245347) (lf 81372987424776) (lf 131407546245347) (lf 131407546245347)) (node (lf 3359079) (lf 108864402407486) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740205138888510980100) (lf 100064886734902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 8634058105779951190060) (lf 12282355879) (lf 12282355879)) (node (lf 12175328513094792527882) (lf 1130494775062216712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147447) (lf 130851279847436) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 1035911484024258584) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 8043645207327418089526) (lf 4228243495) (lf 4228243495)) (node (lf 48934106505241) (lf 1103473178505953306) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 7305703369191469744150) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929301) (lf 9150666008041444212760) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098981675319459988) (lf 125352782102586) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15772442819) (lf 16845766704) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 91270471270436) (lf 3522871) (lf 3522871))) (node (node (lf 53328528777241) (lf 16107044892) (lf 53328528777241) (lf 53328528777241)) (node (lf 5570650179) (lf 131956025983066) (lf 5570650179) (lf 5570650179)) (node (lf 1941733) (lf 7231979435594699227144) (lf 1941733) (lf 1941733)) (node (lf 3457393) (lf 8781623061066245931070) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 128651317035036) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 15704506474) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080995317913796782) (lf 6272586616372495335436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887580933094851559428) (lf 1026930675532202056) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90068884478223274941366282) (lf 8855256909476329340980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974473) (lf 1103472078054785036) (lf 1974473) (lf 1974473)) (node (lf 2056427) (lf 6125039689778361270292) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190675) (lf 963853888912834584) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215908654132681342992) (lf 8412679167994082541622) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794139) (lf 1103489671583268896) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 7305649328194964455450) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 981883680853491740) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 8634058116775067467840) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012120989734) (lf 16443621486) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342661) (lf 130853024677926) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 1116976279532273688) (lf 2483134469) (lf 2483134469)) (node (lf 55528357404677) (lf 864785690750566444) (lf 55528357404677) (lf 55528357404677)) (node (lf 1035945575462789254) (lf 1035947769519194202) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 974899) (lf 7305631306099873546252) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 15436177510) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458404) (lf 8486403092794760036404) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 1103472078591655956) (lf 14698569923) (lf 14698569923)) (node (lf 210015244632126) (lf 93468420816916) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 87421443301523) (lf 123155503644696) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827497320592) (lf 12885426234) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698602655) (lf 1103492970386636836) (lf 14698602655) (lf 14698602655)) (node (lf 3326245) (lf 7969885237237047148570) (lf 3326245) (lf 3326245))) (node (node (lf 1946378253) (lf 109955995090972) (lf 1946378253) (lf 1946378253)) (node (lf 106115691372703) (lf 119860189937736) (lf 106115691372703) (lf 106115691372703)) (node (lf 1974501) (lf 1103492972668338246) (lf 1974501) (lf 1974501)) (node (lf 3342675) (lf 118759067680816) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1105927) (lf 1035922481624170540) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 8633977040986658373676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646789) (lf 9150666053121420951658) (lf 1646789) (lf 1646789)) (node (lf 2056371) (lf 7969759128750899150860) (lf 2056371) (lf 2056371))) (node (node (lf 1187981) (lf 1053962168901124186) (lf 1187981) (lf 1187981)) (node (lf 8707655931444491223180) (lf 1080962875072053300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804250415255) (lf 1130500273559961622) (lf 135804250415255) (lf 135804250415255)) (node (lf 3318163) (lf 7969903248337021779988) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 8634085116382599184408) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856932) (lf 15033172026) (lf 169328347856932) (lf 169328347856932)) (node (lf 7181475939) (lf 1130534359494672422) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 7453277327278972731424) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 13422362652) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 119861129461846) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407411765419) (lf 84671522357256) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359083) (lf 111063828348996) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10268778629) (lf 100064618856502) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 8634112148975479734316) (lf 11879637157) (lf 11879637157)) (node (lf 15772246211) (lf 1130500272620437512) (lf 15772246211) (lf 15772246211)) (node (lf 7986798679) (lf 8781505939988143390732) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 94568200896536) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 9150449851752004452406) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769369) (lf 16442933274) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 108861718052886) (lf 3244301) (lf 3244301))) (node (node (lf 119307817394327) (lf 94561892663324) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437512784544503578646) (lf 1080992560946430010) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 55531981545509) (lf 1130511270421233712) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473723) (lf 7969786163542802956324) (lf 3473723) (lf 3473723))) (node (node (lf 87045020344130017658339344) (lf 1008923970718318620) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235326147) (lf 126458870415456) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929895) (lf 5682263784414951669772) (lf 62129856929895) (lf 62129856929895)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p33462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1440986faa2431d044338a1b18f635ac8928445092235a250dc69f012a0c1c157912121ad1d0636f81e500d61a9c351869f0e82025418382af05660f1c86b801b01b2021c0be83ea8e83219c88c86530cb616c40f281b31b4235dc17786a70d4a43cc6a38cfb1ad6126c0728a1b051e0b74696822104d21d04368875f16fa329c888c0d1057a0c8a5bec091009202a2508c98d134608f45084a1b85de1a9c35286a10d3e0a3c16e8d2d044209a43a286d90e122dec5be8a170c02286a5bec199034202d418d8a7496f71a7c5be860116f12a063508b7a8dbf219c88c8da11aee0bbc22086df21ae42e45408ca71a8e35ac068849b206611ac63d4b7b987a2dec0d08a18a06700d487a807704d21bbc00886d10f4210aa540c6df21ae110443386530cb616c46d08d7705de1a7c819846b093e444415c8a7f150618045405111a232329465a8c672226126c87a50338d42035c068870fa036327236fc44110ce194c32d85b103ca06cc6bb8da108d64484879912509160bbc350869f0dc61b7c06b80d518de324481985cf18751b8e24c849b1b811b7e88c86a10d3e1b7c6ab8d071b82444c2e7874516f230ec36c81a322451b7e37191130e9243d436f8c910f524442371c6a10d3e33e46ac85cf07ea2de461d842b03461eac05a86e30e1d43d63a087490da21b7c37787a921e944964339121223236846bb82ef1a8e35ac63d849b01aa122c6b683f508561e843d486d10dbe1bbc3a48077000609a2891c70901694486048869f060e0abc1678292a1eb43d403b511f816a10ac384911d90061e9288dc7490f961ea288cc06500ce355a88bc269222b087c1595113844a09a2888c3f50855443e80d8d16a21b1a9c351865f0ca60e3c1f583c2a2171a842738548a2131a8434f84990936441e6c290551b0506ce04981b2a1cb0f1c35186a707d632b6350901a951b1a7c5408a8d1509219e6d0910721ca435c185806d2212076c1e383cb04f635dc65686a10572219c06482130a89219e34f886710c2182c42f4a8d8c162a32884c30b0d4e1a8c1f590d8a20f439486b90b91ac94416039800102690c9619280b4a207027418f91018dfa43fe40a8760a1fb025c06450fb90061c7a5d8c69f17722ecc3058bb0a1f31c7c87bc8030e110c9638683250ecf1b7c3b350f5800a10aa879c08b011a33ea872c30b012201b40f490e5019143c6048909aa1df204c38d4cc1812206d40548051198143b6031803901a6058c875c073213f02d484f86eea1d31fb439750e78796076c1f550e58d4e1a8c05d80db2125438e1758065016a428c38483cd0db20f0c3a2837904cd43862628548a18343043a050df86160e3a86ec8130e81436e40a872aa1b307a41e350d78d4e1a9434f82e105ca025418390d584520aca869c8130f41434640a8706a19f076c18083dd078d43363988200a12f197c329806b00da0e3c84b50cb80a602a2864c0fb02a1431e39087ed0e8d431609a807321871c6c860c8130ddd42fe40a8712a17b206c3fe50bba0360faa85cc69f215b025485650b7891632f285ac097090942ce36f8748a16320743f0c8170fc142be3a480b50dbe1c320d9c6a1036542b618382aea1571a84854c093035d429e04981b2a14b089413341b3820606ca851c31f214302d43af909f90261c1284ec1e90795426e02880a8a133372482a8dcea12f030c06283caa12b02f41e547f7904218b4373c6e70fed424e1f583c6a12319c437686baa00f09548294777812606ca1e2c671200d0f0e1e280c707851bae3758776a0df41bc3bc508fa0ee1bb63768818a11b05241c7508b8ce61a52844c6710d7941a68348778a10f1a64842c3612107201c3b5c8170ed5420633690808dcb2024372878d07a11bb637688050d31132e33f8425099542061a78370a0ff1a24400507d8ce21a6283dc22b006141e63768788a0ef19f435e50758dda1e241e9507387a60dfc3c4877390361dca838c81920df206c3b4506d86860d82835c13106fd2006362869d8cd21a72393c8010c8d1ba63748726a0d3206c40250678dca1dd41bf47c190361f02832d0630ccd1db6405876ca0c700ac016857aa0c30c1c155505f863a07ec1eb505d8826004c3ca88130d9d416e35c862b20b3206440d87f0a0af025411483070559415604b84010909414e33683a106dd414607d8122a09f0c8c3a0904d90261d7a825c1e709ce150a824c3a30d69411e037843b0d1610e2822c06901c2060c04350438f4e41063f687208b5710ec2d185ab0ccd08b60ee8544845708ac1168666a07f01bc21c503d8d0e150281dc0e103b205f410a50398202130a81bc1dd0a8540d607081d902fa085a819c51f203540c60c2851ca05f05dc10ec0fb0249086610e80bb043140b62aa84aca057031c10d50298d3e2e0a813c0e7067d409618186248ab3156435a45538aa61ad2811c4ad204302ec2a2501f83ba085410b86cb0d694076037845107f210ea80dc1dd0aaa151280cc06901ca1184043501788b610e280ac45b0959097625d84bd0cca193c1b7825d049600c2268c4e309a2063a809c22f0555404634b8583201f201c3e7c8170f9d40362fd86b4a017199432b827b071d402625480c8a00f1a5c35d9005900a400e40d8818a00319dc34c4fff863218ba7fec34b07560e627fdc22f060a09f27fcc319057d) (ReplayFast.packedGroup 6 0x45aa8bdc06b03ce13640a95179872a35ca3ccc8030f311eae3c387aa8597024434f82cb055d45de34f8d071abe45d61819074a24b449405a51738e0e02d28b8cd61072a35ea8b7c095228945b68ab83d6a2d71a7c04a82c7056145a682781fe99df349c677516780c2033404e807522cb411437f516381ea04d28b0c301078d457e046829ca2bb0ebc1e851458d3e45128adc81d0ef7205c3bd50cb80c2034c0e681ff026a43ec39a47038fda1d42169c7530f961c0a06ec09101ba0b4c865515790121e328a2c22f060a0aca89fcacd2277251408a89f4a0f31f2c36e4d279a4e334c0b78c689a4f059c0b28c6e99df33bc6938163192941d631a86228ef341d43bc480990162022386c70d016941361a28360966f0acc6b3461f879a1a7c30f915720511d2e3a5904d063d29e634f8a7894ab1a7c5248a89075e295253ccb470c3f1a7c30f83ab076e2eda30fc69f166e0ebc57e41b387a241e43bc41af8cbe194c34f913f205229e40d7913d1a0206cc8a281e1078e0e3c19d827b16fe2de430f913a835f44fc0d78d00a2af0ed4575515584fe0e2a0d7d0290cbe194c34f81b3071a2bac0d79155168d06be34f888b0d421a9c35181ae94f344fc53c91571a014566841835ea2af06cc81486a70cbe194c351869f07c60e345a38aeb22ab0ed46c85153864e18a430e515183ca0e3a89fca79227d453e33d86bca27f44fc6c8514d868a0d7a8a5c1e3215545262c88da8a28f36a424c8daea28b44f48a1c1e1079545063388696a27f34041d4869f22820edc1d58bb70d4e1a8c89f83e4a28306cc1d49141075e06cc04986a70d42197c32986a30d3e0e3457e81af87ca075c0d751418cbe194c34f838d166d44fe0eb90aa8367077c0d94a7994f2340289ec30f060207c289dc6051b4144e61a583b7073544de06d90f0a26b0c3c66848199036206484447138e2620543785133868a0e6c898c7791036201434b512f99f6173c684512d862607c4890c30f221944662d38626a21b1a7c66850f785d20bac6a34b7d81b22df284dc0bb017e426a668c6270b6e188a50dca1b19a2072c66950e3853e435e05a90d10e9942f6350869f1ada41546b550bb8b22428601a809ea1270194852826d0b2e35aa842c8030e89413e39a904590061bca819c1b503fd1b5603286d49b6b173c6ac4d078d421a7c24c849b1ab241546ab4c5380c602d487c813c9887206c3bc4c3781120af40504bb1860e43622c8c6a10d3e41542c84baf8d3e2ebc5d88605176d2a06841869694f307848554a1b839a074467941f190ce07c4656910c8dfb012c82246d5806e01ca190d0850d2d07c64338da103e20c8450d8d970b2e3532293cd590b2e3702190c3210a4d1b4688080a08b2b205437e4593a1420c8a293c8671a990c866d0886703ca06cc0f883210a4e36d48798a811b42165c11280651aee0bbc6e085930b2a0a7c3a5874d0da21b543af8743214a0de41e183cd063e03442c845959b42165c6bb86a10c1a182c24590d7196a29e452680d10346438a2c9cda10b2e35dc15c8591891632d2293c6a10d3e33e4684859720aa341a190c1e5036607c44338da1064233e42cb910b1a0d0c866d08db503ca07c46bb886707520c848858d570b22173c29286a70d4a1a8434f8527046e0adc16e8a76864336846da85cf03ca06cc87981f11aee0ea42c98321056e1494293c6a10d3e31143028c410b8a16fc6218c370b0642241cbd0030f990c862c98595044a01942e782ef0d4e1a94350869f053e1d2c3a686d10daa1d7c3a190a506f20f0c1e683210c0a2a24622902905ba09442938397046e314c2c18647217a1f326dac1e503e236844338d470b2e442c6b541f183ca442c0f84d41802211d250dc69f012a0c1c1578a1b08ba435c0f2806b0d4e1a94351804901b20a3c04382dd02fa0c1c8494a8d811a01941129113053e2a0e3a188150e992a060f2910a948f43dc3a247eb9a56014c36c474180ca444a36fc0910db3037c05441f183ca06cc6d08d7705de219c32d86530b621b7c3a081f1148e0adc540848b0db2173c14b8dc11a822d4c1478c91092211146da46d98dc64464350869f1876184c3f586d90e8a444c67c85251ab12a0635386a30d421a7c5bd8319052e42ec5d74a4783e21d040468867223207940d98da11aee0bbc5238cf9044a444c3a186d50e9a0a7c2e7848b1a1129ee3008c3e948f1a9c3528741052a291c16e81f1011a219c88c86530cb616c46d08d7705de122c3718a7b1506356411291130e861b543a6829f053a2a043508601187e0a3c0d18c9101aa438a541c6a10d3e2a0a53dc6a70d4a0a5416e82ef0d421a7c314828f14f62a0e2e78525187529ee6ac8c91222603548274a4783e21d0443386530cb616c40f281b31b421a8434f8a75148e29fc2e7848b1a1206844c641f18e82023443391190ca6196c2d881e5036636846bb82ef0d421a7c86b8cad151a40cc15c80d114ea291c53f898d053606845418cf919e629ec0f890e2a06702346528c9b193a444c06b81cb215d2a36350849b196a0ae42a28a8389461a7c53f8a830c022a323a0c867223207940d98da11aee0bbc3a08a1b1a8e35ac63d849b01aa448465380352066111c6b8912f01d244b2897cca719f643cc8948d12a25b07940bf912b8aae085a894c1cb036e449e05a809f224b)) (q (ReplayFast.packedGroup 6 0x1e942e78784844f0c9411383bb83ba34a2113c06103c609ac192886722de466c88290f30392089c35b85cf0de602d438488030f4a1e141dd8d308f0b1bcc05f80610d421a7c30581dd1a4a41542428d2307da0fec21584451a410eee1ca86a116e60c940f1826b22de43cc0e48061016a1c1c384870b102a200c3f6872b0f4a1e141dd83791a36076452a80f514f314cc0d34a5584d6339c6764227a1e606bc11386b783ba344a113c1c9072a40a435b82270e9a205438380b50de707748c042278d3e0a8c150822704460c645bf85c50b7e2e048088b74887314945b8432584d6031c34f84390c46219c379843904d61a7c063862310ce1a8c35381eb07ce0c9452a916f2336078c87981c900c21a843528ba114f234346b99179233a2d045a382e1214611c42458dce94f3078c135916f21e607240308a789743078c135916f21e607240308daf14f3428c34f86030c0e2eda52acd9106321a7c063862304d645bc0f18a55168e29e48bc827b175d295618c869f018e188c52a8b4d0c02368252ac26b22de0a5c6b243258d461a9c0f5826b0d3e031c21c862310ce0f9c8b781e30d420c943798bb917422d245d9829719f6359c0d281a1076e079c66d876382c6432a379c3cf1b210c96135916f0d3e031c21c862310ce466c35186a703d60f9c0f181c900c21a9419283cf0de6340c04c81b705c22642192d0f30d3e0c945dc8b49176618448bc8dae8de70f3c6d786f30932126c8a446f383c609ac8b790f3039201842c9443983d609ac8b786a70d461a948cc886707ce466c21c828305b91b8e3718dc9092e373a21ccce30c52078c135916f21e6072403086f31942079c01a8763057229546818ce5087206dc8b34a55879e467452a832514b21844686476383c6079c135916f0392018467d8d6719b606dc1e780f519fa432c1db89dc8de7018401c80730de6200c3b1832323120adc6b34ca184d645bc0f181c9017601840f391a119ae34dc67a8ca1198234b41ca8cfca3430a0c135519f8e0a02d2671c1e702c6338a8cec3cf072a28fa8cdd18d05da359a8ccd18704d5464e82a8da6a323464417c82fb1a9d46466af82f71b5d460e2cb9112a15f42bc13450758d3e41d2135c26b03ce338a8c0c6a10d3e126424d9180a2c71a7c0639074a22b173c6b34cc58bfa07c2135c26b198a44160ee81e91a391ffe40b87ff0c8d3316662826b03c634c41bd82f7025e0724030807103ba4454677910522c544560ee80f503920184350854f0a82131409e91058e421fb43a391149a6307746794cc584d607746884b378d42460c1d583b516e52bde3508af717460edc5a0426b83d209aa167c061220909ae135816301a6078c0e48061166e0b3c8ca8cc51a0635ec07a916321961c6c0db8813087232bc377807501ba00e469b4cc583922cdc167816301a60bdc86242cf966e078c135816301a60724063806119f2353c07a91631a62432c38f8ca5036a200c662878321360b3c6a382f31a570e541dc42cf856a018416582cf1a9234ac1768039063e01cc8bbd0450ec534c60f18cf9011609ac0b180d30392031c05f80610d3e06dc0ff8cfd0e6e0e543f68d470e020abc15a8035013933f607a808b19fa069a135c3cd04d60de41e18b379a9a0dec59b843903c6340c07a808b02c6034c0e480bf00c21a8434f8d3100ea1bbc40986cf0e36004c09b83ed098a12142a08da90a9645da698c035007634c4657517783c6340c04580d30392018403a86ef0de6204c40186cf0e6a004c10083f122ee369259bc0c7017e1a7c10f8225166d10e635084410872369422284491b4e36ac26b854f0a8110e60f18d0301ea022c0b180d30392018421c81370e36204c37d9177092242846575177836e1244657443981861a8426285410a9e36ac2638da707f210e2698c4911b4933f6350872d0e56200c40a871f0e6604dc10084c50a961502135c16301a6078c0e4806104d633e404591630e361c8440987ed0dde1c2c67e80b51a6234ac882c03900e534c606980bb017e01840398033006a329406e80a91a920b3c87b4cfd83d2353c1e791771a9109ae0b180d303c607248ca8d3119fa09ac67a916b232233ea135c16301a6078c0e480c700c21a7c11090c5220a0be43e58d0d0e9209aa698c1c9232a34c40b180d300c2458c38d88130dde464c654803500e546560b180d305d643128c9c06102c607248b187210fda1d1c38d88130dde034c063869f2326431403982f9000600e48ca826b84d6465e2c78626a32b35cc8b58d44a327058c0e480d323230bc48624d3180c2058c0e4919122c61c6c40986ef0e421fb43a3816301a6072406380610d3e431403982eb05e20be400180391a6209ac165858f0c4e35ca8c8c16301a6078c0e480c7218a0bac1788cfd059633ea8c7c06121d5463617982e91af516be2d78626a3170bec6b95189879e0c9a673c0c7018602fc03086a10d3e41542428ceb005e0fb41fd827d19ce163c222842aa30f031c34f91858b52189a88ac0c7017e1a7c8528267222a344a862c061220a1f2c3a48267001a000c862510580c21bdc3919104948f291c13651838d422cbc1d78ae4a303349482a8d22a2ff1fb43c2517d9af60dec66f50d1802602d486886d28ea71f2c3a950d583ca0e2a698c69f1a62358404a90d4a2f345e4686516b8452) (ReplayFast.packedGroup 6 0x204c40187310e5a069c30f901b1a4a080c0db83cf196e361404882ff23650eee18683ba8c3f33b417990c51ab10a863688a7900f61a8411385450a9615241ca82f303a6022c038869f093211c4444888b0c3e466437191ab2216135c38d87212036128c25288130fda34a46778b7f01921cc43a882ff04060a8418c8d8ca3330c348db461f8d3e089c1d4865f0ca6187c8ba86e32332357c885837b07262baa30fc3a9044e1a9c350865f0ca61a8c34f91bb22160e4c30f8b4720360f9a8ddc3a90d4e1a84351869f1b06406c69183e723730f3c5a351b78d3e128c311407b8d42089c2a2854b03a6018421084970dc6357480d854f221a34946e6830302de36141e7807b209e080a53cc6d105e6074c045822700c21a8405a870910061c7c53c85251b82442c676854901ea131426b813702ce37328d7c69f235146ae35082270a9213140308dc92332135c07a813702ce374a67dc06119f546666e4910b19e1462e0e9808b233129e636882f30116074c03080b50e12200c3d28707102a0e5411386a10a4a15242a284c51aba29e42144d5d888e153c6e64a798e56022c0078a789aaf001403b4763888e374a379c22700c21a8434f85490a8a13142148431088e163c313854f1ba51b460e9808b0d421a7c3b1846f012e4154242802f07f61bcc6a98cfd05660ac417e82b51aae2dd46c18db30076164436891aa9aaf1a7c3509055093636f485b86b7007645940504d53812e1a8434f848507f6089c2a2846f07521a9c35190bd1ad2126c2228d730916426480d849d194e0c0c68983e7036e35841e789ce8de71a841138549098a025c34f848507f60fb4011802f20aa0ea403086f3228a33f4159919105fa02d438287091026200c37787a50d6e354c6758d569aa701842148431088a165c6a946f38d42089c04b869f090a0fb42378061217a462c3d288030e1202d417390990de51d8e0e982270d42465c3b18d5d09361b8c24c8b8100de442c04a9145175e406c683837b1a4a46546c282fd236535763b182fb03a6022c11380610d4202d438488030f4a1c7c6ae916f1ada46846b5910b19b6152407a84c509ae04dc0b38d70a34345bc1fa918b844e018435085490a8a13142148447234135763b182fb0116074c03080b50e12200c38f82270d4246c48c58cd90a4a370488591af19d9336611380610d42355c8858cd90a9203d426284d7026e059c6ae517d80c245f46c48cdf02ce04ea675c0950e12200c3a2870510261d7c37782fb044e018434f8d8323560ad4158802b043e08a41338d3d06f20dec1678ceb02b605428d5c2fb0d420c7c1e7901b1a45462e04a82fb0116074c03080b50e12200c3a287a50e0a204c37782270d3e10848d58d590a4e09a4136821f0022000c1bc837b056610c40398ced018a13148c551ab8116018405a870910061e9411386a107ea46ac2a48545098a10a422391b58a9e35728d5c3f500c202d438488030f4a089c35091aaa36703ac06451b185f6022c0e98061016a1c2440187a5044e1a846b68d47236235ac88591af19b546c611380610d420fd48d5c59721c343842184763a32e0ea411386a10cbe194c34f8d731b9e02548a28d5f23561b8c238910b072633c480d861f01ea0dec6948aeb03421d8a8d5cd73012a45146af83a92322074c045822700c21a8405a870910061e948d58dc9221633c48d7c54901ea0dec2628c52a357089c35083f52356111c6e991ad8a9e15128d5c22700c21a848708428a32f1a7c8cb91a9861a46128cbc6a1044e15240e991752346465c8d3910b09ae44646a38d7119b6059c862c37b2189469e8d28cf31ad5469624b919ca3470bb417b8d48a32f089c0e9808b00c21a7c05a870910061e943a291a3234a35ac88b8309232d46963508549098a074c045910b2232351c8cc8cdaa2331a7c1849118a22f018434f8d571ad602541849116a3471a841138549098a1514030869f233a0fd421884290b1e111c31383092343153c6b8519d99e635b28bac69f22e9466607a837b18a5462e0ad8156a30f165c5bc42cb85fa0b2a8b3c2b9229135de04b86a10d3e03ac6bb848496f71a7c300860516f6068450b46b780c2372435b8dbca29300d4050512fa08a1d3a84cc0970d421a7c24280232132188a882c0d5019a32a26d7c6a10d3e36ba690c69f012a0acc0108d20a133025c69b4d218d4e1a9434f8095055e0acc06482291a4140a6262815b02a536be04b8485094e35de01180c89a6f129c0644d2181be0b9267ec0950d3e0c24159802f0d42121267dc58f215d33ce34f830919a1089e0ee822699cf1a7c31183bb0c6a360a113c22701a6346a671ccf11b5e03d466bc3950355330669186e3036e1642650cce519da2ee6192847a976745bc6b24479a0aa36a42e78478975f33c424c8cec97432e8417982f51b4e0eec6d74ba1a2de359c6b583bb0de52e0685e84991ae529563798a5496eb1a8434f909894ab359c17a8dae8f0b02d438288130dde01da135c06102c604da113c26b050e089a0d7c1af225e343223dc5cf08f51bce179918a8d6f00ec22280768b5f06dc4df43bb8d3e16ba192c2f3072a003c00881ab08e60a8a113cd7704d6461c1929105044e09ac8b7886723360c940f190f30392018435386a30d3e0eec37980b503ba1c246798d1307ce200c1ca8b4d168e))) (q (q (ReplayFast.packedGroup 6 0x237c2e78d6491b703741808227212e066c350865b0ca610848ba8da10b62165c46d91b291b3433c68d482d948e02d2195c2f1214903760cd82270d421a7c06e80eb105a45d48a3832b232520b606e80eb0336022c11380610d4232a40e591750a92464419584c5016a369c384910b1006339438f8db8885f1a8434f8095222a237a195cda11a9e1a8432d86530d3e10842cb85b111b2236c61d8b6f187e032430082fd187a359c195829714e903760cd82270d42197c329869f03a603742a4854522ea152c217876320aa442c26b8393175e2cdc4168d0706f62cbc3088b28905b01c435091ab1ba6406c38d8d271a52204c6e647638d42089c2a2819b0dc6121c80d854f093a36cc6608dc508922782217c6a1044e15140cd81970842126c3718d77090e153c24e82fd111645e45a840dd83a6022c0309175232202d438488030f4a1c7c2178b7f19b2074c0458061044e066c8ba9191016a1c2440187a50e3e10bc5bf870510261cc437786a10a8a152c2a484c500e2197c329918b2036153c06e910b0726334c6778b37040503766918dc502de080416781b71a7a037465a442f8d42089c2a484c50a8a01848d5854f0ec610ba192c32508e91c3e40a87b28da3025417e80c88a4f018405a870510261bbc03b8003215d10be2108429085e0fb41fa8d110a4e373a0cfc1d30336022c00783f503560e548ce419b844e067c0cd80cb01a603540668ca90b5e1b4418080911939066e34f8cc50e1e066c185918510cd066e3878cc522de066c0cf86a10d3e369c6bd90550776466c8a38d168e1f331435082270a8a01c417f8cad1a3a0f2c1c2854f01d633bc0c9870f105a06844154d1d8626066c66282ff19ce089c444819f228e36aa662cd571a3a36bc6624dcd8e62080a6dcc0f504d536be68e819b0d42089c2a285490cbe194c65683010a9e03ac1e59097071e032427381490122348c6e28cb502de06dc4154d1d9aae17f40cd819f0d421a7c6d38d1d20aa451a6abcda122ea355c6d0830f044e43926abc19f0d42089c2a4854522ea066c2a584c5011601c434f8d4f1b4e35ec6ab8ca920aa442c88c901b21ee349c0e58da919ca359c68b847101ea0894135871b0e42204c3f687310ea208040d082a29b572e8468b4d1da322345e0cd86a1044e1524262819f011601846d3910b09ae33946d580f503a2059c5aac0b521f204da0cdc6a1044e15242628545033e022c030819b16aa46bc6d08867093635ec6ab8ca905de111c0e5816f016a1c14384881310061bbc3d28075000a10a25aac19b033e022c0308d171b42126c5bf8b550f4a200c38480b5039607c4654c6a11951345e35082270a8a067c34f8cd11a2e125c68e84471aba355c1878daf0c4534760cd8cd11a2e125c35082270a8a067c35386a5221a0c3c1848d7b1b52359c245901b195e0b8468e849d036e0ae44c14cd18d3e0b9c6684d178d42089c2a2819f0d3e345c22391351aaf153c6d54d178d42089c2a484c50116018468b80b50e0a1c2440988030dde1e946ab84289a2f067c35081cb221a0c3c654d01b1a39066e143819a9437065c0e58a1b1a3a1e861c283ca8c3f45bc35085450a92194c32e8d670a9e0f2c1c284ea8337067c045822700c245d46d0849b19522dfc3d288030e1202d40e5819b195a349468e83011aed066e8ba8da10936022c1138ca900c22dfc3d288030e1202d40cd81a303961e8440986fb08de187c85082a096ff126c21086a1044e1524262854500c22dfc1f683f51a22149c6ae842e9a231a8434f90b499530b9c17a82f92322351c04a80eb193b425c0644b7f89361a841138549098a151403084290862111c2cb91b496ab0bbc17c8d48833f089c350865f0ca61a7c1d4819f0196034c06a80cd0b5e0a841ca86d101222d543878591203634946918d11221645d41c98cd31a522dee1bd85cf15d52d560cf80d3019a1b4404880d50b5e0a841ca80cb044e1c3c245861e8e1f01b417f80c88da31a84387461f88421a8432d86530d3e45d42d8901b1a4a34a468885cf230d16be350910e85431a8480d8d13059632720cfc2270d4e1a84352869f0da20a541ca82a108de41542a2819f0b5e187c4448d830b2246648dd809905722dd430882e11499187e350869f20aa089c2a282950d4e1a9430f91751b06164404c82b920360b8469181b712fd29e637889c9902a1e5c209461f8d3e1a8482a846f0cb6194c5ba85b12036128c66089c916f627322d7c19f05421b441ca849b0c3e121604b86a10d3e12141fd82270a8a0e5414a83a90d4e1a8c35291750916406c2a784a3093a0b841f385af11162d5452083191679222e22384451b7116be6bf8ca91a2e11142d7461f812e1a8434f848507f6089c2a28dbd216e111480d849d0b5e34a20cfc6a1044e0a842a28549098a025c34f848507f60fb482a86d105e6074c0458061016a1c14384881310061bec3d2871f0c3e36cc01d819f19b222246c1859105720282444c2ff1aed067e15080970d421a7c24283fb20aa089c2a283ed0a92131436882f30116074c03080b50e0a204c38488030f4a187c6d9803b0e0e205436986fb044a004c0cf90ba8c3f01842148447088a153c6dc42a18da20e540e9808b044e01843508a790a921514262854b00f60a846e0806f2216135c6768dcd01ea059c09b871b0e3e) (ReplayFast.packedGroup 6 0xae415b847b0c16438223dcccf197a351402b86d8885f2ecc002419fa35e001642683250336022c03086a10d3e067c8c880b50e0a1c1c3848813102a200c377875f0e561d343d98745085e00142938da71a9e368482a8da9222611ec2c783f10b2740746d2452783364644426808b0d421a7c1ca8b710356003414e82b90b22149c6da8d5e8a4f2134045819b072a06ac00080ed0d4222145b9822700c24294889807306f21b8c0ad815119c50016217884d011601840cf9191016a1c1c40a87b303361a8434f80051b4e353c82a8da90a4e40746d283f108e9149e05a8707102a1ecc2c78d41215d0016217884d011601840cf9191016a1c24401871f19b210bc426808b00c2067c8c880b50e0a204c3af832501ba066c350869f0d6e0254293861f018a163c0028ceb0dc631142ff8c470b26171c15a843b005e0ac2371c6a10d3e182c30288e116e100160458061016a1c1440986ef16ea3724002901d00ee36f42208449087e237c6e946b7885e067c6b990bd08de46c230fc095016a1c14409875f0d3e20b48578379043e2cdc15882b5063d149e04a83250d3e149a217c84d011601840cf9191016a1c2440187450e0e20543a6872b0e0a204c3778325084210bc30f83951a9e460c6d0461f8ca6196c2d8819b01161a8434f8b7116e6221c0d58b6f001a03c4305829d199e1adc15a82b900b21b6465e442f8ca6067c32d84210b62464442683250336022c03086a10d3e10bc6a78d671b4202542cb8c3b215e30fc10f860105620ad42c9442f833e21340458061232202d438488030f4a10bc5bf8d5e885f066c0cf86530cb610842d8884d011601848c880b50e12200c3a2870510261d7c192869f0c3e025421786290b260c9c15a8b3705620de410f8266885f194c32d84210b62066c350869f0de6165c371842e8de7066c210808b00c202d438388150f661c1440986ef0d6e121c53a8dce8c3f10843508d732126165c5b783b7187d149e159861f055d067e42680dd01161a7c0cf918d0de6353c1128cfb0a4d1bce0458061016a1c1c40a874d0e560c940cd86a1072a2dcc44381ab001a0a7415a82b9056e1fac03080b50e12200c3a2870510261d7c34f90a519f60ed48a9419f909a067c3798da72232359a379c84d033e0c94045806105da02d438488030e8a1bcc85e8d470c62022c03080b50e0e20543d9819b0d3e18746a08cfa909b074c0e58ca8833f067c06e918d064a066c04580610d4202d438388150e561d344268d4f072a221c0d5800d053a0ad415c82b70fd71fac652484d8e12200c3a280610d3e444c2c785278c6218720cfc3250336022c0308cf319a2359c0e980b50a4e1c1c22288151ad21cac3d98487033e11d48ce461f843e0ad4444432581ba0c940f89121064b03740cd808b00c235ec0e983251b1a0bec05a87070e122054401872b0e9a1ecc38f861f1b06286c426916f17723582426cd7b03a621346a4461f81ba35ec0e9808b00c20c946c682fb016a1c2440187a5044e1a8446d916f1ac2187c22391ad1b11236e5bf8d8c864b1a7c8d480dd1af6074c0cd808b00c2468c05a8707102a1cac3a687b311b6360c50d9119064a358246dc0dd1af6074c0cd808b19e635848b8861f0356111c22280ed01e203d46c48d7f1992337c0bd88da94371a8434f910691c30ebc19348df898a13748c58cf0800b022c03080b50e0e20543d9819b000a11d2444c08b00c202d438488030e8a066c851826706f22cda426c2270d42152427384c509ae45f2379c69f06124464313858f222d1b8e53d8c3a8c3f022c03080dd231a02d438488030f4a1c1c40a872b0e0a204c37782950336089c3509171110a06ac076800f000203d421480752052337a293c08b00c202d438488030e8a1c1c40a872b0e0a204c3af86ef03361a7c6a38d670a4e01dc2c78001000618740d582670c520eac193442f8d421a7c6238c410c1630f206ec19b044e1a8434f831301ba01b417f842f0c3e339c6d080eb0192238430888de8c3f0bfc2108d7722ea1b8a217c0dd05fe089c21781d3195a286a217c0dd05fe45bc03683130336089c350869f0c3e10bc86783c707960f341bc838519ce368437980eb1aee032404888df0b9e213469281b7196d1bce1138d1319b603ac0b180f50192432c04881b7194d10be30f80dd05fe01b4189819b0116089c0308ce7174202d438488030e3e2ebc6d080eb1aee10bc064461f81ba0bfc04582270d42108437983a907960de48ba8da1111203d42a4861f098a0bd462948898de6037411382ff07960e148b7819b0116018466d8d7705ea33b405a8b290e1e1c1a379c0dd05fe45bc0cd808b044e0184350907514aa02d43838709102a200c3d987a5196a2d442a28889148e35741fa8b290de532d66b38da11aee2ca46d4442f885e36a25d7c2ff22de01b40cd82270d4215245d78395110e46ca5d7c4c500c235ac27384d719b635c407a8167026d2d4638488030f4a1c1c40a872b01ba066c045822700c21a842a484c5111210a4523800f19ad2ca61fa847a88f3369c23c8da094eb0fd423a4a478e12200c3d2916f234235b246dc0590249037606e8301044e425c0cd86a10d3e236c0758d7722ea03246ac8da1012a237c2e78d4691b703740cd91751b420c0411390970d421a7c46d8d9720aa03ac6cd80c9012a)) (q (ReplayFast.packedGroup 6 0x1d460368ffa800b001464a474d800a32323a5c00518fd1d260028c6e8e8b0014633472f800a31aa395c005190d1ca618780c88e431d2c14f471f8bee1ad238dd16900e51c5e0ec806b02ee4322385c08b01e206d40d347098aee00c2381c06b0e051c1e3fc875a8e0b0144092470383ce054236ac0d50da91bce24985588dc70e8c16e46d9874a1ade2fd82dc8c3f0bb406b83cf063d184687f874c8b5f1b2c1d1900c8b27155481b4591a03e0e8c10a4527805a04aa242c557043111ee2ab84ac88e7077489544718a8a151c25c852e88731c0c39743e985ee01940e98d2b214a1d14401878287c30fa435683e0885f1e1c3dc43d590261ca21c9c08901a20af401f809c80f7452c03d4325802641e43a442a381de057409a42a1805a0064230841e80f73404656807a850b0a1409e426983b2032209ec005190501ee6c886a30d4e09a41f3807b22de1a7c09e8d851a4a35b41e78395169a2d1c8d78dcf0c02182c5a485b716890a761fc841e827b01ec13486a30d4e0f9c144916f000a31fc8d7813c84d301ec002829d00f6001413482a100f60a1415142cb886a13aa151d16f000a1a8434f8c9918f6173c1ca8438854301ec17f9074853b0a146434269850a32420d7d0d7054501ee03d8d008137013c80c407b9b22366c04d852500f5067e0328268827b001434f8c9918f631bc2e78395237103760be85bb010d02d638580b480f71a9c32f86530d460e2c03d409b8d3e026c05f80c7039203746818d0919f2023c03282f722c606bc686916b05960abc24c8cf519360ad401f80b3019e34c206ec13d1b36067c8c8809b03ba03748b582cb0522022c0028c77193231bc6398c6700ca1264137c03f0347033c89440dd8cbe194c0d18393033e03720d1c1e70135067e8b1809a827b001415040dd8522001463d8395085d026e04d869f012a0bf41598021236502ce89280a08137196c329869f013645d40d781d303a236a46a78d671b42339488585cf0b62369c0cf859703462de204dd0f3000a0c948ba81af07aa0a8432f8653072602cc350869f072a026c6ac8ced1b9e019411280f506f62bbc575860b04de15243a484c50f961c8c09e409b872a197c329839301661a8434f842f01c6026c2928b7101ba173c1bd8d5e81370e54350869f10e621dc5728aeb08e203742e7847301ea357c1128549098a462c09e87210fda1b6c3a88013053a00cc04d82b5015232f223cc9ab076a26f2217c0050d3e31dc6348b7b19310f568ba81af064a02cc00286a118f6359c6a38cdb00ca03d41bd8549098a04f439087ed0e8e0a2c696822104cd0c966b29175064a06ba1ddc32d01910cbe19780c8864b0a44002865b0ca61a7c63b8c87192232641ca85cf221616c48c38c8c816702cc17982f11a9d02ce0598d6685430a4464342278fda1c5a0cdc3cf03fd03760cd8cf0800b03740028d0083571544275419b8b9e336a06ec227215502ce17b8d46801b434c3774005844e0014065800d0166441404881f1061e3272059c00d000a034c46c400d800a035406985af050e0374113819b000a0354066800d01a6032c350869f016632bc6d08091091636a42e788dd01920ca4197832d14ee31045cf83d50f221e4c3fd8ffe833f353c6d086a10cb6194c34f85b11b4e165c61d40b3844e001406586a1033603741ca8887110a032432f86530165037600280d501a616bc00280cd01a60a82059c32d071610ba006d175000a03540cd8d7b0d4e1a8c006807b87c610ba006c22722ea001406a800d1af60e540cd86a101964414048888501920c3432f86530715001606e800503e24484002c00501ba066c35386a10d461a7c0cf807b035602cc1ca8b7116e6184480d83e71a520f3c5a040b3800a01ec350869f228e368482a849b0ec501ee0cf8005044e01ec03683bb061a42640598da7092e36a2059c69f0c46089c0cd86a1072a221c69b407b833e001405880b3044e018403886a100f60c946a78da70a9232a480d84e709ae13146728cef01ea09ac38d872110261fb4377874700e6444c01d858f0b250c9603d8325033e03740cd82270d4e1a8432f86530d460e5480d83e7085e2d041c983cf2216348a03dc19f000a066c11386a1092e01ec6d485451952122c243854f093a32bc44581b713c101ee002848500f50c9600280dd044e0c941868ce72132125c6c2432581ba35ec0cf819b044e1a9c350865f0ca61a8c1928d832036442c1f38393085f2cdc57b4325800a037424b84851b09067e00280dd0336089c35386a10cbe194c351869f033e06ac6d0849b09322e0404a914520361d8c1f3918120aa442c1c98da9079e2bda0d5d1091b19067e002819f1ace06ac85e846f232d06ae6a991a4833f33f488c91a6801b35841848d20800b037400281f12242001619280dd0336022c11380610d421a7c426800522de466c05a8707102a1cac3a687b3033e10bc29384792336213404586a10d3e0e545b888870356003407880f5053a0ad415c82b70b2211ec65085cf22163702293c42f033e21340458061064a0374002916f233602d438388150f661c1440986fb0336149c6d08b291b52122c8b38cae8a4f10bc0cf884d0116018419280dd000a45bc8cd80b50e12200c3d28707102a1d34395819b044e1a8434f839516e22dcc44381ab001e0034078829d056a) (q (ReplayFast.packedGroup 6 0x366e07381dd0191365e17e82c71b1b08a41554d89809a021a6c2c8191009360e80786968b0b157c2c24d7f999e174a6bdc62d1aef1b9c4064d7399b240026b8c42f002535b62e784769ad743a4380809e9a8300fc6a04d69a2ca02726b3c0450231359604a83070191358682a8d5f8bde178a6aec0d500e51c4e22480750e2604626acc6d30de1355e37885950fbd2d560318b549aa7016c0184d4f8ae61a343334d49817a188a6a3c3f107de3f32308c2e9063e18448af4d4585d2088c15b829e9a830af40509101064534f60ef810302b134de26b843e9a631a2434e478d8eda1e32696c2970c023eda695c3b7211d34a618083ca8fef1fdc35d4d278aba160a692c59b1a471ef43e64d2186620faa68ec24d06dd346e36286b4825b03f40d64127825a00640934a8d8c021aea360c6690d822a3268bc5eb0d69344e200843a9a23190c2c24d0d8ee20d7a684c6630b190e761d7839c99f719c42b5848119f61782683c68f0719340e1d0825506ed340636386b499fb02140ca4cfb8bfa1ae267cc343076a0dfa67ac3a10d6933ce1a7837299e30e841b84cef890214ba676c77d0eda4132675c68f02920e32673c56b0bc13396364833b07d5338e18383c699bf19ac38f4cdb8ade15b40184cd9a2ae0f4a66bc345073d334e11482ac99a3023c0468cc0999f20243f14cc986620f8a662c8090d3133062af85d48f530c1c8a1400980ca1ea488e90b3224600240cf4cbd811e12643eb4cb78122036c064445387f2114c81f4a7781d229da65ac42b195f003403b4cad83820272654c5710bc1329e01d84450856003403a4ca59d06165c7404ca1803e1dda64ec1df020606b264dc633067d326604e8b750401325608481ac992307541bd813490e70354178822510e532360a8815909b20652643c1d70359320e1fc8c7f89ce40fa5a8c5ed16a11c262bc870898f717bc5d94c77818e0852639c301067d31be20284030ccd06be04682f3072a06ba391c37b0e4531ae22b843e877345fc1dc4c6981f605e40924c67869e0dba623c06b03ca0322622c1b7013d31062f785e68e470194151872321660caa134c06b04d130fe066803500e5069e1ca81d3034d30f618081e9236530ee0f48728902b088c14f881504852ee6092812d01fe0dba5d9c6250c462ebe2b885e697430fbc2144b9f81f605625c0c1e500d61ca25bfc15316f700b481f4b798402027c5bac5950e652dc640d841e96df139c21f4b518ad6179a5a6c7150dfd2d262f585e6968b413c1004b418b16222a59bc71502310b4e06b81c1007a0b4a594c6f300e52bde1a2839885a70ae4169439195de036c1c84aef8c722a3631b86b494f714bc2a44a778aaa086a53ac0bd01760f1a16cc2d905ae1ad252ad0ef0e21291e3eb90cc94370c3c31249e18232238611386da90e70ae401a887291bf01dc860832a91bb0fcc2c048db8056054a16fc0fb02a10b6e16f86b305b5236618783c691170fe422a841e91130b5c05448878bde1ad2442c02b020a0dc412f4877a08a01ca38dc1cb036a00dc38d4873853e44bc039484d8be20b82169c09d05a60a7a390c08d056e088c390482d81d2085a40dc3ff07fa199a40bc2b50151205639d874e90270bac405c0d1007e0af43fe46f38de2165404f43918de612b21c4c3890cb20e42401d11b08551c8617487208a4f007429347fd8112440a059c08901651fee03290ae8ff319dc89945ab80de16aa3f7c06721e91fb60e690ec81bb01ac06e47eb85da4622151c1cd05451fa603791b284d7073413547e5839a46523efc08922911f761788a8c80ef018403b407380c201ca03cc06100f101d60308074834f022c0d3426780ca099a050c08901410a7e046829e8353022c0d4442d80ce10b2215c06708550276044809c88ef023c23b442980ce10a2218c067086109b6032826c826f018c09b413980c604e209dc063027504d6031813488eb023c23a409f8112027a051c08901451c9e40587268fb7202c3ed47c390161f0a3bac80b0ee91f4640587d08eaf205c3ab46d790061b5a39dc8030e751c5640187148faf204c8cf46cf90261b3a3d8c8130fd11e4e40987b08f231e4c3c847818f261e023b8c7930ee11d763c9875c8fa71fe43f247cb8ff21f723d7c7f90f5d1f263fc87d28c8f206c32347c790361f7a3dec81b0fad1e1e3c387bc896f1e1c25b479f8f0e1e7a3e2c7cb0fdd1cf63e5873c8f771fb43dd47bf8fda1f1239bc7ed0e6d1b8640a86e08da720543694797902a1e5a323c7fd0c8d14de3e385368f7b1f2429b44b78f7e12da3ddc7bd096d1b863dd84b680271b8400946dd8dba004a36dc6db00251b5e36b80128da71b4c00946cf8d9e004a38dc0d300c21c6a1dcc39503a60bcc1dc432b80ca0caa385c1cb0e151ee604a90608f6701bc80b47a581ca40523c1c0e920590dce336837286eb19b41ba45e38d3e178a13ec06d04f90ace04a82b28557025415542ad812a0ab2157c095055d1d8e04a90128563025415845e78d3e179a297c6a10a5d10ee037843a82a301ac0a8415780d6055a0acc06b02b1021e034808681530244054415580d605520a9c06b02a51636335858c8bcb1a7c2f245e98d3e17a22f0c69f0bc10dc6336837086ef19b41bb436f8cda0dba0d6c093035906c604981b0887b01bc21e443f80de10fa3adc401207d) (ReplayFast.packedGroup 6 0x7c0d64b7983822de2862c03d019e18ca3f2c37b0fc92d160b18b4500e54016406869a9fd3155c7b24fdd852e3ff27c1c6050b313cbe30283b51b413c5e77e8def08923f7277ec447088637b241fc4451fc1000606a82eb0fae2d54377800100e5008e178874080130024011883f0aaa01ac0348193220d3b4e80290769d7f36148a0442385d6088415e80b30142108c37f9085033d392e33b8a8120d9238e00f8015025520fe2a78008906f01a40378dee8013002445a48298ed641b2011c02300de3b42011c0090882008c05c806d095a405c76b8ebb0b2e16dc4714023888220dc22284471052008a417c2b5079a0e9a011c06b00d2153c2aa8edb1d0e3ab40c68163105e008c00a85b5083d20a629c806900d6153c2aa8edb1d0e3ab40c68163092232847098e99036e20a241bc0691bad1ede34a864710090b660b284c7106d00262a5800900de01a46f78009088202e403680691bca12b480b82d91be909be24d82f9011609ba31cc6610caa13aa16cc5970b6e22ea0d1c08b0345002e01a90ea8013110406280b900de01b401080091da23aec25684450c523b3c24390171da63b5c24b83f505f2165c3db85cd0b9e0acc75f400980120b640c2800a85b3110406280b900de01b401082d91f3a3f9422284ad202e3f843148feb090e126c17c85971fd20fd43db85cd0b9e0acc7d842d990764492005c44110761472004c441107601ac004815b09fa147478181631ed10026220883b017201bc036806b00d2017c0058193107e209427d8fe51e063e747b48445039a12b40698fe10d3618a4318863b090e20147f58fbf1fd2400c24d82f90b2e0fd430a90c50012453c218400b80161104135c83b0a25002e13584450882445c05c84ad05b2110405c84ad088a13140118015223202e4256806d00d6017c7cb8efd1eca405c31d80d3039a3f8c7dd807309360be42cb904522460024005843085b302e400a80350072392c6c98e6f1f0618e416c80a89c97008c00a841f0922162c725426b898a01bc0358eff1ece034c78b8f2f01ea09ac82086f500e600d401d8e7109223f7278bc0c30259205e1758817064518ce0e086329c5338a478b81bb1c7d38a60e081b51c5144ae33886b8a25312042f0512589f623223fdc2210ff544861d79088a23b0fd423a4dab83a236aa650c0c319410eb61d68398a23316fc20f511781861a842a24f7b8ed60d7a65ac55d0b012d367bd869a8c67027c5a6811880230be41758df50c6637a2001c011000632d288ac3a3066e0faa884c06b00d24422653c3ef194d444e6868d26a21f19e4302905aa21b37cc0b28ddca21344148848dd700d601a4885c15d1bb94426035910500d23782883c01f002a0492882d10502c605a474251059d4a057c7754d6b9ad606a2881c0c30172085a880c3b520ee43fe1e890f98f22208a435c86b106120ee2e490f8905f20ec4178425106d3426684836ea1f3171405c84aca02f02e480b400985d600223fdc2eb0ff51fbe3f7819ea0e707440e99072a1ef0fbc2218428a1eb0884879c2f9033d43b602480d9010d1e8618587a0a1cb03c40dd81a88f8b0bbc06891228f6f11dc30987c50f6d438625d90d78812199a0bbc17702a5433666c869aa1972fdc29989f6a1931f1c3b450c3959227c408a894090d7211c08a886aa17b01ac0a98025019142ee40387cf0b0142de3478666a15f1b2c82450ab8abe1602852c1db1ac9428e2408494a143157c3e687c70ba142662ff85630ba1425e0428190a1270ed41e94baf812e02545d7508f87c641e6189862ca0eb3f8c6fa84451fcd419e6f28f97088a3e62830cf8f1f36173c7cf47d18fa21fd2816c55f0b06343668687d4a053217404880950662093416d501f849a0dda42ec85d110513363e084cca0330fd486850178c6212b2806c5b904f916f623380b7012e024401480170b7a107c31bc4950c6e12b22dec0b70b7a12b243ec5051b99217642e887c91ab08440c748c184220faa42ec85d201a030405f88c1116e0f2c46a83b7094623542e680c1012a23143118d2c9183403445b8f0d1181405680186ba9e1b025c04a8b51012200a400b85ef1e19404e1db8d2ca01b14d44254ffb8bce17a42f586249f6f17f435d4e919d4a3a440db8e089ef7201c3b5904c9e1b125424e841e9d4f160c3e4876e9d43201c34b4e83868604541b042cb8d160b2a30ac4990c2a1f143864e63876e0f12726c2bb056e398a71ac8070ed64532702ce4d05723dea437c0951d0621bc0db81bb1d4121be7418091012a38140da8e34906b212c41a811510dd3a4e341906a8b4316843334dc5874a3712746c7d30efd3a0e04880950126387c78681c11d1938962af85829b8b09341714dc19b823712459ce2511651bae33b86ea916702fc01281591ba622ca71dced9037639f26e0cdc11d4e06ec71d4e81a0ce207a6e2cdc51e251bae1bf86990dd62042721c28b07d533d63368cf49c4b14cc4254e0b9e723dbc0db8e7c9ba7025c0498dcf897214ba6abc0351aae01d26e6c6870d3934861d18d209b931a1c28588009b8b3a4c0e08e249b8306d40db8e0a9b7b06ec7214db9a18604d2118c2310466199a6dac08d05d21c326d9c5510a8d1b3e03282210d9d36be24c83f50b2e10c26d5c0f516a936a609083769b4f07840d64da58b9a0ab26d0c6790d75))))) (q (q (q (ReplayFast.packedGroup 6 0x444d4ee789de2f9a117c22f060a0aca73dc0fd02553986278893a9c9b075c10d4e3b86660b92716c3b72272456c35d4e198c0a398a70bc3090c4538163388677154134ae33e8d2a9933033c64c4c8d83ce323267dc5ef19f506be0e981ae910b03ec44247fd81a21ff26f8c6791f0537b67268e048f8b02243e242d385d20b4a06cc09101b137a60789124986f00fc61b4de780ca44ba656c03d1959037607080dc8e3705a438d4de383c6124a04fc03d013d377e364911482ef07640bb47a183ca1e826eac3b520ed371e2858dcc94ef077453b47df819a1f7a673c5ed19cd21f6361887c8ec70c143b1405380a6097a6e1c5b70b8e10ea001c597000536fe045808d19ad36f618480c888a7135c22942c3847a0b0a6d2c8090d2d35a63f9862c9abb0064016841e9aab43040394d478cca0e3a216c3ef08592e7e0ab8b9f03291fbe15b861e8c430c242ef86208007000c3f74d2583d21512674c0570255328671d8f38802300446de8f18992319fc33a867b18b931a649e853311e52f5e5bc8bd70bfe2f6a5bcc6050c022f4a3f5c0350fd51ca6270854881b301a406c87288277431c09d4b4584420bdc1334889809631a243bc1e3025920de2ba8030858f19c4163482587f240fa40bc5a708751fae0668d6900e51ec62f7857708fe17823a6c0371ab91d0630286bb103e1dd43ed837d0c86166a39ec55d1a4e1814692473b93921e8a392c4f309f23012232c04f08ca021a376c6730aba42ec34b46d58b2e43ca16cc6ff0e76090a163c6ed0d7109ae01e8b78816b1d0c13340af8e86067a02fc1cd01ae2d52010d15f0ea636d2008c1c1036a38b2004c0c301720852000c00900d20044010800102be05846f940018042000403580691bba111c781402180420044004810d0aa24422010c01100120434884815b22050046034806b015e0004004810d00423bf46f9826b0e4a41043d582c703163784412854f00d201ac6ee81cd000201b46f28441017201bc02f84ad202e004431d90751bd2126c06b80b4858f00040348ded07de3bf46f9806d1bca1104061806f0aae405c83a849b0b2e10c42628db284d700040348021015e110477e8df304d6155c05c84ad00da37940358ddd001203bc6488deb190204f40618aef07b6086a135c069015e00040108efd1be600240358ddd01de0434220818b1bc2073409b84c505b220ec28d4021801201a403580af1bba03bc00084911baa00f42438df1092e0fd4010871d04d6074488b8dde8043022403680691bca031402f80210e1e1654369912f08ee08846f385cd1bc60ab415a82c7014203446f4426b815e01a4004806b1bba110400086d501de04dc26284c704d637ca36ac00900d202bc2488dd5007a01ac6ee80ef0aaa378416c81cd013e131437f90fb026d0b66034806b015e37740008009021a062c6f082d90a9e37ca057c0af01aa033400084450daa3eec2488e608dab02bc06980cd000211142238441017218ec25686d509223fa47f046d59c72155c73a46138e7a090a057c009006e01cc36a87410de2165437787b1001200dc00084470882031405c806d00d6008424880af1de23c0c70b8557095a405c24386290c763c140508f011dea126c2cb82ef0c26173c15a85cd055a3bca057c6ef21de002401b800101de1d342ab84870fd604dc09c80af0162074440b91171e61205e377879321a61bc4036805f07ea11d421886d30a3e098c6508f228fd71104262826a8e9b01a4004810d00d61d323a0c06900120434035818b10611b560008445088e3f842a78001088a01b47cb86f70ece1bbc3d890dd0882031405c806f00d2008425690170c5218ec83a8fbb0936165c17783230e82184c15a8da51f5d00060048441018602e4037806d00d620dc0008f991dfe057c3f58557095a405c314863b1fce3ef417780d50daa1bdc3b38327079a086a3f5c00900d60004034810d0e9b06442aa91028d9f0c641eb400180de00047b3463383de0c7a249c52d0eed0a8e0e680d316890006061806f00d6007c00081cd039606b47734001906e00240b480d3006e110405c8493095a0a8c36780010e9a01bc0358ce9196603bc319400181721104256816900de01ac02f849109161d343348ce91b6236fc224808f1b86144c31d8631098a36046e3849900011d3603780690e9a2bba367c0b9088212b403780690e9a01b46aa8aee8547110405c8493095a20dc004806f00da1b3c7cc863b0c5205a40698037018a030c037806b00be01cc37786f10dee43bc2ca8767013e386473282a30fd60bac19383791cf60f341e046cf8172110424984ad106e00240b480d3006e0054248848b00e61bbc37b8767111218ec31480d3006e01bc036805f0c621b3c40b8fa71f520bbc65e481781a602e400a88168d9f01bc7e6808f00de01b40358f931dee3f247be80ef1a8e1b3a249c837001205a40698037092621dc39a44938a9620dc004816901a6030c037801f0402124c0d68e28892701bc034874d0922122c2498f1f1e4a36c42a94f2580de01a43a684491e4a153c6e14f258926154a78fc0b9002a02a40da816901a600dc061806f00da01ac02f801f05a20b5c0d68f3d1e3e3ca479d8f251dce0fc416780ef225e1bc204fc1c1013d44be04682250da5027e067809ea24b00f40dd8118a2331c5439651178186) (ReplayFast.packedGroup 6 0x39b415e8f80a4eb08a4158527383be040c0a8527187f600c2937c0ef026d49b618382b2a4d70e3c1c581e502a549a658884fb1601495605d8548985332446144627861e189a547d255151d33e633e8cf8970b2e141d58b3aa4cf0ebc1e95265869e42da931c0c70a89017e047849900bd20661d7881895ff1a34918866695db2bb457f5261875e2b825c1c3ab1705497e07781cd16a949761fc924a929b32340c54937929a24da92dcb9b075e2da292cc38f24af041c333525598c20a5c5c252538d1e3e4a928c5e70c320aaa925c35106a600c2918c3552495031603680c52461493e0f38192a49b050c0c5524b86ae00c25a5c93309fe2f0257fcb4b076e2bfa602c38f24960e2a27ec94909fa3012925c30703ca0f1a90fd21f1735492634784bd06ae199a265c4b10995301e6038c24a48f05241c452458cca0e2a8dcd1b91735490e7ec8fbf079e3da2920c3af0731249e1d58926a47f2cfc1db8af295db0ed41d78aeca47b0ebc1cc915b0d7d48ee07f81010ccd2c8e3388b22a4730d5c1c5523783b60f1a91ace35228148ce1d78ef6a46301ac06183c7071148be3398c2aa45b3bf4895522b876a4242914cbed129613dc5e65227971a2e1c27b8928a44b0a341b7522387522a32910c4f9128d487e5c684f9125148761da83c4a437296c28088fea4332f1c2808944a42f140449d521594c613e447f521394c613d452d5211978e13d45f3520f970e13d45c6520d97be13d45df520b97d6252427b8bcaa4131c0c2754c2d8ce219d46164b398ce219dc59c5203852a480a3f5c2bd0fd530a633c8c28a40f0cfc149520585fa0a4a901c46f0ba948061fc843ca3ff157c2e851fd82623c0a8fdd1e906dd47e61da83d0a3ef18046bd907c9e6317fc79851f5876a18048f9c31921fd2c8e33d867d164547c687c86baa3df129406451ed89e22f8a625c23d189518fe31f8582906f1a2c33385738ae620da61ccc39006147ae77e91a69b0b19c46c25005a00a160a8bac6c922e934362788a62899b133440245859a1a16128f4c24704a600c28f3d01123cb08dc8294727868619f4393508d8d1e42328f1c4bb1a9d40163e49004a3c3094c1ba402185d200823dbc6770f6d45b624c8474a01f1a548078e24a02b40543f84c51876a18048b64c4f85060e3a626cc4d189e31428efc6011e0147761cb8e24a3b714c453251d9a01a0a4a780cf0123ad130e017802b0985475e2af85d2a3a30d0c816c23d20591e363c6836089e747445de84f3126546be33a91ae89fb13f45e551d58dce1e3a8e9c4bb0ccd474627784fd1275473e30090c097a319e45e851cd863218b28e5c6570a5d313e2ff8c4ea3931aac1f551c78c0219f435c50e9a1d21b6a8e2c6010c55470e18c86e49aff35fc34b51c18cfa1aea603cc0709f62f328dfcc0709fe252a3a0c67d0e8146f61a1867706f946e68dc8b90a3772b4456384fb157946e627d8b86a36302dc25651af8ac617fc34c4fa7a3623e9c8d751b7a36225344a491b58e4a2faa8d8cbe1180a13d45e051af97d613bc5e54b358ce219dc3398b34979f158c2ff85d2929b13fc27884fb126924de49b84f90a022f3a49bc93709ea253257ac6770cea2bd28d6d0b5092946ae24a80df095946a63389086a34f1804895516b8d1a45aa87fd0ff0d7546966bd9140a347181431551a1a28220148019186a33f300429a89f4a33b08f43388c4ba2f2450231fc63f1a1930e634685750ccd2b5e61c853118950ab618382ac933f267c4d0853315ad267e2988535133d466e2c19199a01e1a523fdc0d70ff53b4e1da8ed3200145662998ac4a163182c8ac90b11b411b963728696a32f2e3c8cac53313a1464e5fc853313f146465f8853313e12fbe5f785330a6227ba5f7cbef0a6a27b26c1cd83215546368ac90b1230d462e2cb8a16a313016c20f51878c1619e435c47b786861eda34cc42509ea1a628c2c7db0b311a668c286988f7b1ef44025185901a1f2c2cc4ea7847a15747539162a30715743399010a3030d0c3408646a2ff158c3058f30a2fb14d46025179900e1dac1af8643202145d619d83e2a2e314d4563516f8a6a301a8b6d0ff2181451e346838e80bf03bc02f433da28e4002197c33d065d45ae13d838aa2d319cc34b5167847a458e1a1835ea1af101c86b51598ac6182c2e85153a162174243cc00110f13abe18982dc881310242bd4e9b9d363abc0db8e14a293094416e5147868645628a2c6850b6125760fc81f512b9450e34585b09e530e8c794492b9256275289ac1f911f133163be8671198944ce1d18d1a88470344211512f83f235ce1d58d72915300044545125876a35ca88bc1a119ad4456016801d0251440e25080c8a1e712ec01850c7a2da1a52860c67d076a1aea85dc3af228241a457b5083a09a420c8a0506f9f923bf677e881ea02f077c8534fe981d212b27e6d0e121693bce1988ef29f9319e430286b89f5f306c3028c1297ab18043058bd4989b18043058c4c9f5318043058c149f4f13c427d8bbc9f2712f43334f83a2ae1a5a7becb9f0325346e3348d1a9e7b335c837914c9e7717fc60c4d859b0a1a62798c4250b310b1e30082c69e530cc41724bd996f22f62792c60121213c7e3b8906c9e031f4c41086ba84b7107412d858c9dfb20248a04ef78c0a3682779c25105c924ae0fb892a9137)) (q (ReplayFast.packedGroup 6 0x2772507d2af141e07d44b152af83fa07e447e52238bda4b0a90ac06300ca0e02057cde7015d479e87682928dc717d43715179a1f61b5c259926ea21703ec0aa4d698292064a31fcd690c7a18fa6b4d1790d2d283625a86d29417492c018811f06e1274e339860b0d7126d690a8a70934319b488547d18d3e17bc68d47c98c561f442c040dd93a603743e489a1141a17145058a070d661aac30291e706260cc44c585f70bde281450489b51ad1479e1f183a9234b3bdc6efcddf104126863e48a0701ba17cc8378a0a8f9303742f989d301ba1f244d04c4b968a2a324dac7e123ae0a5c4e249a1941616e44d085f71409268650686710d661aac8a08805200626844c583310be20f8c9118a08934328343388c4b134242944e289b5076e3afa3e4c9d3046e17dc50287c9140e16e450686712022157c2f78a088f931acc355908f14161f242e28a0ca11f181469383970f9e0ea43f9908e8f93349c3e4880d22812d161d48b44a30b081c1df83e0a26f0ea4130838aa2571f2c41050a58742319a6efc60513c71b9c31540dd93a6278c403880d100a1f3c373900301ba16e43628a070b8228146ef85c51416181477b8d270c5a0ea418983e3074644da6efc9e3100e170450285b9140e1f3c95a40dd81ba28142df8a0b1bbe18142da8a069bbf274c4f19185141927fe1d0884f84aa319a06ec9d3141a278c402900301ba44ac506867113fe282c4c58c4b1342213c4f188070ef617f430086051412281c2b885e3138a0a543b1839907520edc4da834f116b1a341c5484f8c860d048f340dd93a627fc5058a0d0ce2278c402877320062034403877b0ed6213c45a83a30662377c79482dd052a429450482a7138a03741e28ef715ee17f450389a10ae232a468e8c6706ee0d0432c8353136a01441be803104c210042d840dd93a60ea41db89b507c246143028a0704f60a4c1c4804901b946164029003225542963008fb89bbf08dc12692d293ff278c403876b13fe262c8c289a11bbe08dc8a689c49bbf27fc4c583a3067622d479482dd014a0e8c3648ddf214a0f8a8c2c3a306761b2412692ad0db20f8c63381db060e0f2a4ffc9e3100e1f3c50685b7140e1b243388c4b1a4e268411b90530cbe33d24f1d1a51416450450685b90b8217245038a0513c6157430289ff06260a4431687f30fea1f3c3ed85811be21034210902520e927fe8d28a0b228228342dc8a070c0a1704502855d0d8a27fc4c592af25aa18b489b91850b060e843ea89c513421dc48a65137931608f415e82b713420e84829837707c60fac1a891370f72397296ac7f30fe21f3c8018d271dee08f41d489a107420f8a957d2af141646962e291a4a55f4abc50382370c0a450450686c50b82281469383970faa1f3c1d487710fe618b418983e307424b4e4e2914d13414abe2dc91a493ff0e8c19892af140a27fc11b91a5230b16e43628a0707c60ea41cb85c514150e5e77b83971a4d27fe9578a0506620e8c1729141141a16e43628a0707c60fac33c855d0752036c0ed82171b9227fc2e285c91416278c77b8605084a461440f52af8b8246968a08a0c9f73157c3e487d3255e160a1f3c6011f720f9c18991a4a0ef1a8467a4e6980b639a2740c67d1d0241da968c1d701264a62967c3f1008e1b6a966c7ab00251e160308784a597025418280c8a593125c1fa8428a58f114464142af81e2072c0d44233855e0aac11985e09bc7040c6f14713806e1c4a1efc3df07b61ad2962c3ef0886104a70bc5df1c2d4b0e2b585e2a5734ae43c552c19f3a0dec7ec407781aa01da8d4c34523514afe838904ca57b43e49334875875e21d295dc2650b354ae63bd92b6908f22d429a8846a56f0d141cd504f81a607fc8278074a56b08dc6934d779aee1a5a959c3450c8d37be6f285971bdd35666ac8076a5630d2c1d5837ca55f475c11b829505b92d1618983e2864b08841928b449de70e8c779473d8cf21cf2954c15d25513e4e2f58f92a55b0e84672425b8bf6096a06cc1e901b130de0688c36a14717bc8514cad819e32b20bbc0fb02ed4aae344929f8d864a7a211c067084541ce0b08b368c2b023c30a4c9b839641ca401c30319351b562cb88030da94aa60e6926e9b57022c6d5404d809a41ea953c5191b394a9602580869a3b0e9468e52a38bfa18aa950c3a50d694a7e288869ca53b056494dc35306e14a6607480c899b3336434b5297868a421e08a9086a52b0cb41f0478d8f1a499a948d2110a724a42949c085029214240c85291978e13ec600528f9daa37cc0af8f02a51b178c3b185b0a5173efc7c28e7510263e72944c091012e1252943c093012e14ba929d23124a54a160498097017e11c2941c141071d4a061d78aa4849315bc124827306aa08d293fc6630caa0e32938c273046949a61c7838d04ee0f1a614c671185124361d7890ca45f49a458d51d383ae1dda5ddc05902512e165c28bbaa25b1a3c8e94c91992248ba885c34f1a9d441630c85e2857f0a5c15f50c9a20a37848858dd69f5743242e9474ba25a1d2a7c9c6170bc53de63458f929bdb37b47d54e69812e49c272fce5f1f5a39a415d8f7e9cbf3de415b82bd1cbd3de672982b91ef149f61da83af146149ee1d7839a85fb0bf415750b7897242da93cc2fd0606178a93bc2fd05553ee61d483c483bf077c0a94f819f72) (ReplayFast.packedGroup 6 0x56c33586510cd219b45de8bcb157a2f0c31f823b0afe0d742e582890522163c6a5908d1aea2c041758677033e1a5c3a18747100e1efc3ff85030a6203cc1f986e09a170884682c2eb033d32ee3788a7b8b2a027a216cc81028e192c682815b085a19ac3348d930b9629ec6ca844700f21bbc2438cba94f7163c71585a70b5a015402d8d9f1a9632ac69990f5019a3552216c10d09da06540f58c81028e192c682815b0cd619a43368449177a2f2c55e8b87178601e453d86ef0b962c0431f90d321ba163c10f823b085a0ec46ca819f0b5a352a682c037007a0114644849118c9192e04284ed0c9604340ca4cf79b5e299a456cdaf1309192e042844102b613b408686490c9e15544568e1d0c9613ac6ca8c81006e01e437786f121a642fc9648d9919ee32ac6f48de319fd33de06d821a99b309f41494cbba1a64b246cc4ca383aa49ba325c085021a13b432588ad8aaa19a45f0866b0d621abc33681dd17d62f8c5618daf0c7e343411b821b01b6039c172464b89ce0642268ce13115911c61088ce4831b14cc5fd4147894613b408686490cd2193c2e38fa70b6e051c275843b1a2600b40c6818e843f19dc66c418d83ba192c0d68470828f16dc5b7818d09da19a47d38dc30cd23e9c0a384ed1c2603240a1815b0d6238548dc8ce522ea40d4183830b061e06b49318dcf0916121c6828cbb043e354467b84d1194532ee65d8dbb09a2342a682cc8b1a0a36c465980cd01e206ec389421f9ac6087c6c94e158cd23e9c0a4922f025e0f3433491b90cda46ec1a18e149b87192432780291b8613ac0a488b2831b12ac2e380e90cda19a48dd810d09da020c7d38a7b245e0d0c3588e2f237206340978e159c2a301a717c20d19c938ae335829c9c4f2ffc27f89429c4719a43368e2195a2252408a89f89c3f19b441a4e1d828e07740c64e15876a3a02709c6490c9e01ac03784ea9c2301149624e0f868a0a5c1cf4e0da3ba2a32703c5f10ae2178a6bfc5630bfe35fa701c3ab1ffa0f4414a8eae9c030c4c7dc4529880e14a485a4dffa47600c26dac8770a5d36be11e863e859f03541674ca5a4a600c252bc34706c1294e52c8a531dee295a5a3c6a10d6906be1ca84990b9e06bc5a381fb12452dee1db834b073129ee0a4819090df18042e947618ae23e4a051c86f01461d82441c7430b2a30da30bc617195121be0e0876084db0bdc13647a18cae4912001c49b00051b5626392a883673ff41d581b284d743e48494205840a06ec0da8e3c840b389c0e08f14815f29ec707404d810a013436580e5029201ac0f380af052241fc1bc81e700d60fac1f092d50d660e8c6b283bd16fa32742a480c9012e4a1c33085e704d6212c4378011040a220c14b929111cd09ae425809710de1c84102826b05723a8c0db8e8e84d7381c7018dff1c02383c70880650656072c06b8497216636d2102d21310c902be072845b207e00a406483bd252901360f3804d08b6139c5bd8158809b013436580e503ce0f34035829107d60f841d18b7d193a21740648b8105ce0c2c0428205015e1b5465287a1101609ac70a47a19d863ae476287a11d953296709880b1d911b5674d86d50e43384c74c81b71d591b561358721044229ec36a8b759d2a06dc7544a7b9d5606dc74b46d589361b52390ce8b036e3a7a135ce0d1c061e8470740af879a1c841358761015d1e8624d82210dab0fbc22186d48ec338e40da8e22815f39bc0578e708e4308dc008928a84d709ac0dd81c11e2109ae4058fbb015e3ef2102c08505220f8436580e500d6079c1f583a310ba03241858b81193a2df46b2804d02b60f342a5828f1d6a09ac1028f491e9e3d2c78584d1837602ba135ce4f1c8e39447248e551ca6087e22183ef044a126c36a40af8886277a051c1bb1e21013636581e70a9601ac9638a7b098a134429c84e90286013419688b3236501362438461009e056c07283cd00d60fac1f086b30d4e1ac41d083a31aca1e8424887770796217496182e7061e107c018804d0bca15f410f85b5014602bc7008e411c3638cc7188e451c3e38fc1fa8daf01e2019402192cc815f09ac01e872105b23c3c7a98f5d1ebe3d640578f608e433d447a28f4b1e163d347a380af8b2e03c41fa80ae84d73a8c16c8e9c81471c84051826b007e081475c8ec71d1e3b1403284970345081606781c1013e2dd4102426b819e3acc1358f1c8147033c16c8ca505724b8c3b08595195a028c0db8e88994b033c78d8eb104d7072c13542d9807e0af416c8c368e43388472c8e1f1cba39c406b8ca5039638747178e2b0b9e1c82652c06504061cd439890850fae008c24b8ca49c4339947038e211cce396c72b8e6b036a173c8c54a7b83ce056469e8107090e29ea979c3a107d54bc618786228ecb1cdc3b2510da21a05bc0b18f02a1b7436c0d452ef806a0272976c0f5026d4bae07a81a8a5d3186c15485e2a5cf08c415552e5806a0a8a971c2b905d20c7a8a5c2310f713b960e78ee48e5f452c39752e188a2209296fc3f5092e10aa96ec03500e90e6e1a5839aa5b728b48268a4aa5b3078c0d652d783ce055a96ac38507c1387e046808b1c3d184611182b70c214b4e17880aea58700bc016835910354ad67cc837b1fad4abe2e490ec83bf040c0ef4129809604a25d4c15702aa02ec00c8086941f283c5d4893103ee))) (q (q (ReplayFast.packedGroup 6 0x1645b8516593e6250c08a8acaa2ab18048eb40ad8f461bc421480ad00e90f060f2830b078145161d583b7171544f606b83cf072a18420d3c08b044643a40d3471381e21c4a657c445195e4b22714c08f1c513f3e27384d91f9d086e05b80bf043544a6139908ca2370a5c5e750f3820243ca886c277077a491a746c5d31d1a0e6261cc34f134230e287cca0f04323da2868c5e7091a0b8a85fc5ef225116be32486530b5d42ce01782ab05620c243d84d6b8082033c0db8d6aa163061c7294d018be6340268bc69f1a2d41c68b190712181429e30c80c8a10f0e841bb50798742429402b9080a0d30d3c0908372a0a30d3c675503b83ea433281bc69b02e21ba44075019869e42327fdc67117f53e4e1d2824d18cd3dee1d0834f214a45541f14f6193ee04545674f5f93da045456247258e4a46d427f8be09ebb1aac35983e29cc339844a44dd7a51e375c742816d1bb9375e0b381611bad3986730893e9eb3195c332838c8b3f10942cf4f53866e0f8a7a8c5710ad6172a3e4c55d0f913d3607584ac9bc344346f04f4b832e0e54297846f21610d8e1a2823d1c1e0a5c16181bb06c53d261a190869e8f1a847a2c66d25413c762ff862a9e3744f41e34f158bf21632788c5fd24453c3e5bd9139053e10e621c81a89e170a5c5bd4efd8be2381c16e85fd20f13bce0f485469dd712046204ecba2fa27e2763c6ab1d6b1b7c24a49278cc619541c5477781fa1dda48dc0d71d6924364868927076a0edc48d4ec586f60c92761c3a1210135b61f88d6c8f4b15443d24eb98b4e10fa75ac2ef22453ace2b5858c88f703a4318847a96870fe45a14eb1860646ca757c5a90c493aae2a785429d530dec1334ea38bde32a274fc5a71a6d3a76069816f00e918d631a84ac9d3708c4159447b88ce11ea74bc1e502b13a5608292569d23073c17687d69d1f10043d94d539036354a745c1e702a52d2e29690548b4316942d04b4388aa205a27ec4fd1696140427d893e96670dbc8408afb80ae04923ded1690f7a1672051c0a31d212ba65c983af16c129365998bad07562dda26dc4db15f60edc5a144db876a0ebc57444d389b6134c3334931926228cc51f83b714b124c693e8a3d07562932493c90d124e24c2486c90d123137867b48de102ce3baa5c2caed170916762ae859c9d1348c46834e6f91fe261408a8a2a9cd741049674e6783b2054a6abc0cd1aad3996028812a9cbb01640954e2b83c2042a02ac0551c552436486890e9cb715c48a24e57875e387a573c3af076a2b9a72ac5451c820322729c0e52549394622189329c9f0ed49304e49963a2dac1d58b9c97a319ec5e84b4980b2414245bc097012a2d22458c8b109e222da0d9c3190365371680090691ff91c8604880951b89004600887209097212c29a84a3116d391e2b88c4091cb17e477943cb818202fc1e588e484d709ac6ea4e45804a005c092484d812202544264e418d424a1271fcbb30bc938f67b181631df538e60af8ecc8f1b0d143c64e3783ea3a8c71b81bb1e1d38a624b9018833b06640ce90d0883717dc8d8841b251102be71480ae9c67025c04991ca9c631b2467a449f893e107a717c0c1012e02547fd4cc9836e0802472c091012a21741d18331111a1aac170488d87463322431c86311ca0a5c4464e2389462eca70fc9c10a6a2d7a70ec02d097e276e96c852e93af276c4ee8ef713ad2e465c8853513a138568cc90aa9c2714d44f84b6d96ba14cc4e049c5938a2db429a89c2938b14cc29889c496a3025404b8b509b870e9412682dc9aab0ebc8f8926686930d2408983609a230ebc95c926699ff19ac32686490cd2172c14385b08fbf45943ef4c4781c23622457cd270b3608dc1308292915716c42e547bf8f9e34447bd47a58a5a40da193d177064d04e607781388dc319dc268ca8122c5051e321835e801b0034964404d809a051c0b0816b02da388c28084d1022a277c2dd85c713e627ec83789f689a319b44358e1f09a1051e02688f3028e192e29a893e828f01342188146896f12dc00944d1957a1ac4354866d19c234646408289052216ec22e903b01c2352c1f18acb1b2a30ec2cb8d9e886314e4634442d847a444a0a3c66d127627ac08a8ac2809b13b4086842d009a02140c88195041a10c40a386b10d520a1c1f1830b188d10c608684ed009a02140c888b3252622c20a3c04d085a02142dd81470d621aa4218832d07c60a4c1d483bd046e19ac33484d1181e308460b839718491346268866b1d7e3042268cb3509a2460c60c44d19dfa1af2218c04d09da10b4042810d09a206540c881d9041a0322026c42d028e13b408684310c961e94108804d031d192e276810d0cd206440ca821109ce3e9a218c42d028e13b408684310f060652218c6b10d5210c4281c29107d510c627686490cd2193c108817d09d63e9a216c42d0c9601fc2818e2b0cd6107c1fd83ed028e19a42e5828f05120a442c78d331a9635d46ca8d9904420bac24b819f223610c2281c6690c96051c21685030cd6172c1478289052234cc2c786e11b26010c335866d17c622bc56188ab081e08ec6a58d7505d6067c4f5874302261b4a370c0430b1e364c2218d951a9635d43d2806504420bac29e819f0e8642cc2ca8c371956122c6cc8539011e0fc436e80ef01e233848538cfe8a07364c216864b028e) (ReplayFast.packedGroup 6 0x22c0e580f501ae126462941af8a7a272c49781ae8e470e541d78723022a24a2391c533156d0e564ad92f5121106be12790a9074a049c26283a30d66406c008809109160b4416b82d50922037c3f280c905ce1c8c18685e5072a3ab474c8ed91d0e3b8475b8edf1d82018c11181ae872b017c0da8f6f1ee63d6c7ba83950b9e256c491405f9e323ba47a08f2d1e86057402f472390d627bc78c8ee91e723cac3918f2693df022c0da80f11dde3dbc7b98f4f1ee23d5c03183f100863b12435cead1d323b6475b8ec1227a3b223f2c12700d201b443587e492b7045455340db98c6272c497824f074a0e8c29e90a913de036c5b9853312b52dce0fa8115174606840938e9881b727bc49780db049e14f48548c6313960e9478c81a112b604540938eac93df093c5b989ca81b7272c12786b30d4e1ac41d2892f18c614f42c880db13dd2dce2998b7293df14f4854812713de38240df8e9898c7272c12783a50a662b6a4e5c92f0d5a27ec63183a9198a36146e689ca998b24bc35689fb198a47746e689f8998b0e8c4e84c63849e0e8c49789fb16da27441d78fd8925f093c282892f214e318c4fc91dd16d9318e853892f0a0a0e941278cc5121607d45688c63154d331666281f5022a1e345b64cc5a2a6388497a8cc5034224f28a9c94923522472853c24f031b06344fd492f8a0a0e8c5ce83a3074a24bc4e8424f8a72093a497c929156a2cfc4978b9a9caf2a8c89c8a92849f093c1ac49ef822a252a2a6c1b907a5093e12783a317220e942a68ac70a9a0e9429a899c8a9b27bc29a854d138127be70f9121075e0d146e7881d10461dac3c8836107a606d44f74dcfa242456c95b47bd8ce61ef2127c24f1d95282667182da92bf0eac1cd48f7875e0eac4dd483ba2e22672285ce5717210d668b789fa849f17041d183a50b924ba485385050a16086409384d91c3a1a1c25c86b10d4e16e429f883b20ca257c6e7824f11ee4324876828f05120b6c118857b1412199c00c835891ef0e8c25c8687074a4ba426c85c9214e16e429f85051076257c35386b120ca373c12783c308de142c10c812711ee454c4868dc0849f4a1c1d1824f24d1454e2e492e90a16141485386870b7220ec16b92af22a523de47b88f9231a23f28a9c6a70d6212e429f90651b9e257c149848b12c1419664a90650359429e282868709724a1c35886a70d6633bc240853f192a06b441d8667003215ac5b890a305a202942f290a709591afe8a986bea5d31ab46e6424f8746031470e848124624ba4053824f05b54bde5ca860b172d331666292b698c7318c83e52f59382045448e52ef8ed24bb68018dd4a5d3338c11783889cab3b347b1815d1df52e9e07790c494130b6c14982b3017a021a4b0c287045e0b6a179c2f705e63e3a4afc32906663952497c671252d24b64968ba7141207d44af41f992c224bc0fc88faa5c71d4413e830d24454afe95f9120949b06d493344db89b6293295bc3af256d4ae632c86510cbe199474d4105820a3a5a59dc10903612c9633b867116492c8e5918683167533260e58cc8a39719e495c514983fa472a754c2f71d51387623e8e1c8b3b19cc2ce511d892e447231ac0eb0c693d1e3629148878317ec7a34385870a0f0296ec0eb100515d62ba92e88dc7033496e4337866e1b8a157c1b5055d4b2e03692ca99231a4c64850b188d242c230bc5eb0c2d41ce0779072a4b30d5c92c52518bd64942932c6750d3135060688d40910b0064442520b8cda499285bc6a1216d32463388c90a23324fc90550e5a1ca44646f4507b80ae41ea664c0cf199149760e892eca26b0ae49774cd380c6075438645df8612177c6694d478cae351a4ecc6c524b924b649681f703fa2762496d1351259472e933915723954b661d592cea06f04c481b52d583ba151a969c5fd24594b3e1a58e92a59b054c95581589af735ec34b52c58c0a0f1288ac15b222947f613d8388a2931a1434e4f5389f247f2631d15724cd31862fc83a306624522624c3a30d923d4a511cc490342288a62dcfb31cee0ae47e04c5798ae316c3058c5e98af18043028c5698bb317463185ff18c138f671e8dea8017022403080cd00154b0e505812121014ae62b1860b0b354a862408db50982049402c805121454a562ae8fc9252744ac6f852178bce1784184862499eb1b2c67a5015a02a18aa3e4c6050f9124fe49f84f5242d24fe49984f9177913ce2798bc1127e13dc5f050e3811a438a948c059083d4a3e27580fb24114a2e7aa8ef102c63792942cf8f072a3e5293ec29324c70c2c13e5261844a4b4a92ec3a124af0dbc32c869ca4a714d44c25247841a46e2759c5ed1d6549161a587fe915f157440e881f0f9e1f6c45744fb89f6296c2e48a710b7629ac8378a729aef19cc6bb862a89f713ec53885b90b8229ac5348a730aba181431587c90fea110c3ed8df09f6f16e45b14147847a1f3c3b581470b0518f62ad863d1f6e178a917ceeb2427198467751f180c601840ba51dd875e36128e5c4ff20f915361d786710d7a3614411854d0f22499a71ace3520f946ee26c81dea3730ce41f551b5839a08028ccc4d925ad462e08a89d09d7b1b141d083e49bb301bc92e47e59db23b247438dd91d5a1f9475e4d6d893235b288ac059222a107a8becc6f207d45de00d802b024931de05e8c76a2d3)) (q (ReplayFast.packedGroup 6 0x91c8f48577098102e636791d5239901ae14a8f1080d303ec0a9401f9d2a054a000c89b0b92000200ac5631e61000600088310002007c00a8125017201ac0348dd708e64422061c28d06ed01b627c90368003211c036800101860a3443a90a51a52229a43ac8e310e9229e1d088a38d9608441f248a18bee33d2448c5ef19e901b644d8069119201b42e185bb052622e445d8237230521fe7f28f9d0b2e3faa43ac00100d601a4108818a8e4717cc71844b7822a0c8218ac5ff239909ae18a80aa818b148c25b40ab8ce617fc6bd4009815601d2000c0091062211c00080c51136143c034806b03261c8c44881eb11a209ac43a472383d62244391821f10fd227606980d5218d000600088c890f34b04781400982b6002488391088013056c004406f8d8e1d72000c0c50b8a170443c85c9112201a4454867d0002229c44e806f21822084373862d062616e445788a080df01bc03685fd0c0a18044508e5b114522a62e488a890f3172443c475d8bea3d121b1c7cd0faa310c3ae877106c530c614188aa979f17842f3830925cd2e8e18392b8971f34345334b738d521ac41f54b41a41e2e6a597c0bf078d18e634784eb0c7219743328b2c964b19d45924b2da25a3292392c7251cc12b6e033849b223d12c62588b8e93433bec1e78ef4880f025c20392c289831a8433384bf898212fc0184407880e268256ccce91cba163255bc697100e1f846bd82b70ba52a6e3398d7e8fcb15ac3f2429f844a0bc414f4a23944607440e681d51e25288e51181cb03a63bb2511cee51dc528263a885e2940f38e46f549ef874a407a0afc15f0015272e3b190ad071504ee0ea837b02763aa24dcc0951b7926ae0f08c94934f035403082ef093643aa06dc0bb0959017e06d805f1399256e8458ccf179d2566034804b1bfd24be27a8a628bd315dc24185e8924702142e545d98cc21764297490992222c3427c8b1a80e700dc069816900e523de1478376906b315c62e47e584a23c523bcc2a70af249c21cdc4811d450e568be85b085af2adc4cc81a11545093e1d5877912bd080e50385331861069e7278b58804300841278bee8043093c26283a500420b5c43e81a704060eac1ca87e511ee2424491877b073620d41d589230ef60e6c078876b22c6010c1a5826b02d604643888e8121de4aa2484c7e513f619dc1d589091d4123de56983ab12461dec1cd899d106b06d413547e5898a3094710815b04d60eac1a5854b1baa4404740881d01ae0734954877b21f60e6c39a87e504010e560d382d704060eac1a5887d049e0e941ca883506c21da48018c43073637545114395834e0b5c101824f074a0e5447b4923903a448247bc67707561a5c40388050ef6400c1cd91211352068456d43958cee0d2c19041afa5de41b20d3c2d7074a0e54127887d035e069c47b8923257e26e42998b2c924723dc4d88923163606d46e74923961e068468849098ef60e6c0d08bfa91ef2a6c299899490d7024416d47e583422fe23c4c3af0e470f4c8ab9140872b0e8c391802109da0e54086814914ee063a1cac24f031a0e8c391802109da14f41d28789072911e61d1916114110e5623c835707291e2610182d70e461ab46e3824f074a07ac1d7878d07a61e24801908910691c8e127872303191d964a589fb022a2b4a391c3a500420b5c10187230eca38841d7908910461e44933816b038623ca3b2c20305ae0e9412787230fca242c3b2899c906b2b6429989a68fcb4afc4a492bf0f1a07d44fc4765875e07d42998ad9257a4222391c6ad004213b46e645918cc619840a6810a85ab1a3c16a40e18d621a9c35980e10b2111e60a4818f1ad2012c095439599d6423418583c685d3186c65442d78746093c5c783a32329043e087873485ab13ac7ac830b1a8d044e06092310225080e1278b6c83df016c5a041af95ca14cc4d541a7965e14cc4dd40db80be11e2010c24f004214f4854850701b63cca0cec3a314ed036e010850701b639d401085070aaa3da40e5853d02b6152c1d283a3056a024424582d105ae0b5424880df035e01a402480c905ce0674732818f02920f0c92181ef1d923f3c7e28fad1efe3f2c0788043036a019c1f781a6833b0b9c0e5815b098a00b40768143031e03fc08983c3248607bc77c8063033907be06b831f0eca080a0d7c193032a050c732419d81163eb47bf8fd11f963be41118e6b24b9043e87d925c80bf23dc02f89dc81b7155401085070a96056c262810f01b5044e34790df1d11043e1d2815b056a050c7b481b703963264019803d02563b5206dcf0324ba43ec39a8cc91ed1017e1db89ac8043036c4e5892f049e0e9415a81270a7a42a402f806b09ce043c74c8edd0116019c2aa80111d5a122c16882d705aa12440e58edf1d823adc7648edb092e0fd41748223008e035c0ce8020821f42a41d2812707460e540d781a11e7e043c63b8cb70e460f1c650410f80ce0e941ca81af034220d485481270746004424582d105ae0b5406f80c905ce3c647a08f2d1e563c8406b80430446044c0f6810f1c51044e4858067022624a40f78e28835f3d7c49e405f849e14f485483a5024e272c49784c507461acc0d783c314ea0f1c671830106f20854173830f0022122c2f287e5072a017c0d081b51ebe25647ad8f750b9e3dca3f2cead1d323a1c7648ee11dbe) (q (ReplayFast.packedGroup 6 0x255c48f89131202253c4a8834b076e0a5c300855f1d1924de0d985bb0d2624dc28d8b250d2a20143b988070fc22bac5fd8b17162647dc8aa900f056e28d25fdd0df1707431c4a24aeba1fa0e846088c1f163a1846592900f17da252c11b8f5322160dda0d9d08903662baa18dd07d100e1f843388f250c0247dc26d893123ae0c6c8078319052e18420d9cbfb036619c45c18b1315c628d458b8af3075e3a625c1c6711eb22e5c5368f8317053d6633886011eb2487459f8a51247e3a527acc4db078906ce5b58c1f14e62c7414b81b3173a2fee1d08bc19012229c0f48d2895d742242dd869315d60f0257ed07d101a1b9c5cb8fff14d92bae7ac8aeb20fa201c3e787e115fa2c5c51a8b131782389257ed0df13ea14cc29c8bf495d72c7433b8695100e1dec3f08c11183e2dac539834b052e33041cf85250a722fea51ccaeb15fa28e287ecb1d0cee1a54403881121fa1e445448b83176d43f63bd90fca2af1dec80f4f598a02486c7ac9219122224744a582970cee0edc8ef50898b1e42248a9c023228b2fbc1d090291f5a42b670e8846a11316ec345858f0d2613f47b886770d2a201480188070f9e2fbc25c8dd30d42384c28e866d0046387c70e83a1215a199c29f835106a6054465b837712b245144a583b7211145163c18de0a27b27ac2998bdea25b094c02c8376a23f2c3c29989b0a2131a54403855f09621ffa522c97f0a662912883c4371e4d28de4be8535146d2bf657e9103863245725c1c31907a247e45c15101983e34ac5b250fda03e40ac5ff50f3875e3c92875ce1d17dd437e33b869521b7203437391c4a18f2d945f383b7259d312e30087f3103a312c31650ad8ab6198c8f28582a14f27ec7348a72a0f72f9c0988944896312c45c64987806203241048f72908f33d442340239ee22fbc5c88e1f0cee147c1d5834b0d2e087c40388050ef61dcc7fe895f00464ac2476cf5b12be0eac6b981b9130e4b3c476464782220bda2b4d02b18210bde3b981311d260e0411082f7033e1d0c36985690966191a81bd125182140ae300922aa03f307c5b58b9d1fba29ca423ca0b0056211a804cc1b184629bc7858b669fa3182c9154fcf8422229c7e5cf7d03ca064a7d6c2530242421a5ffcbff17392c469108be889ff2c4427f89109eff08440ca4f7587460cc44044f73832a03ec0c940f59df6059c6f5402380460dfc0e881b901ea436c3a149638a6a258a590c75105b926ae3398b2085af0b5c72b41e19356078409683709e4f19941a9920897ff294459f8f0b172d0dd61a88374964319d433b8b2095bf3c9c5ff4a2d959a28b45578f0b15bd3dc6588853513613d7e27a8be29eb70a5c6e24f598a0225027abc18507c93d3e07d8e8a9e8b476c5334f43a4760492601cc0309fe251a7a0c21110123cfe61e83e49a9335242564f398412062a5afcb5b09e22d7a798cdf31daa05a47b444a7894e0322796d06324753cae5f284f912853ca683192489e4f14d44f94f2182ee0e2278cc2330bc93c4e776838e9e23430c11e8e6e9df302ec2a34ef582fe0e3a5fed1ed17f93bbe01082e29ddb0d3c0a980fb06e13bae48584f915853ba65f684f912953b960938ed49dc707a40644edf980614d44fb41b181fa06c231ccb3322ee053431c4edb84260ce41f04c398d1a09ec1ab866d1d8230e21abc35725053b661d790909d6f0d3c7618eb701f60e3a764c14100613b1692c926a9d83094c8344eb7996e4292709ce1317f90f9e365821107cd12ee25d88369d63084c8dc4eada2824bb44024ea983b6425410b43c18782238e4ef84a311c53a8610883e09d33180474ac2971e012f068fb82b722a9230619891e71e510f065e583c1169e2f3458089df157a0edc3fc81bd2105202636588c087832f2c4578bcd0ce22d3c5808bc913be0edc40483c10f02208c35d8ef7151a17f45e2839b178d0f064ef913916f6065c14a8535178248bc3658bc707820a5c52d480996020edc5c3821f0372202489c4e878ae23baa404c77d10123a1a744c60111513a1e34b91410cee2c2a740c31923f1393e30d80c8834f069c57881a7228a2cf20d3c1a70756393c585423184620ac2735c29723ad39a60fa86ce9cc30a5c6604b03935e14cc5814e5b865238e619980c89c0302f48154dff83b2055a4dcc34520590e56330866507290dd68bb837487770ce41dd4001800226e231cc0010c71130600084c0897f000425f4b2d80022cb2203c001080d373e000907a822700040894dbd80024b0a197c001065d366e00090f28ae700042b94837800220da61cc001187135fe00090fc9aa700046a94d7b800239a26b2c0011d612bfe0008afe99b7000466d43bb80020eea6a3c0012531343600092d0941700045054cf58002492a675c00123dd333e0009230998b00048814cb7800247a2368c0010da132960008d9a994300046b24c63800232da61dc001187530f60008c3c98bb00048d9425d80020972064c0010191315e00090088063000401847d98fc21f62629c66d1a012efe6d7899a91c714d45e048d19b5e2af2464c2971d1914de5e0853513bd0f561a5895f07561bac64d83d301ea06e40d483d50a6d22ee2b8928c917317ec89948af977e14cc4ef48a98dce3804316489b8bde120477585e50ae2286a43ac7f323991c260008708908f00048fd48318002) (ReplayFast.packedGroup 6 0x295c8af81710ea6334a036c06d127601b43069001101a1b9c0fd801f0b8e04765f48be5062a2a6c055811d14c507ee0369001100e1dac5618e8313d501b63069001101a1b9c17b801f00da171c0bac943128e0c5454d80ab11fe047614a831302e501b630682f7003e11042e385c300da19dc09884cd200101b61ad9001100a1dcc33b8645096a485403688bd1812403c4528e1480db19dc0989001100a1dcc3228381096612d440786e903f6098c03688c3181a05d48078039113a2baa036c1fb181a19dc0989001100a1dcc322838104c620343e584271d260ec490a84b3096a203c37488070fc2403c70a8cd1008e01b436d822702390bde2dd860d200220343e588070fc21dac33b85c705ee250c4a3890b0ac6183c2ff909901560d0c8b1906d0f6e166c2cc831d0442010c25a84c915ce0ecc37542f7a002201c3b5867715ea07ec45e82f7159507ee0fd900095eb2b3c7b0906c8c1b2bcc5c689290c1a1a4c28c81568db32e545cc8015170d055e0ab8ba91ea518362dd85c715ea2e545cc869503f720343738f1c82e7093436c41579ea6055c88581d91e6101b6098806d02e607cc0fd8784884f158c30684270b31183e2b1860f25752cc6128892a85ef201c3b5880522c60bdc836495d85ba0b943a891e68c2b070c367431783ea40ec1eb912523e20ecc1d88317056e330430a91d682eb07d481d837b02e924ae2b18a9b0bfe02ac14a859b06260b6c13091e683fb07f44ae892b17492cbe34983c0964b1a844434b238cea2c8a57ec0cd2269224634f889087fb0ff481c4af98d8a2232082c383020903de07b9178864b01941924aeb80c23562573c0671c5128e61a78b32884700fc2114a05806e41ca4eac03b195d26b633b8f488e2705b4389493f81ae3a42323cf2b182d0d7685c914a80070be400140158cfe005217bc0430ee60d0c90a864683af103c2b08580822316ec00f81270d26163c28c8ed50b6a430c89f855f024e3b5434d9005100e20143f08cd111ea04440e181c7037a3da473a8f3318ee075c631411186ba010c47989eb13622114088867505ed23d60938ed5133a242c54b8ac3037a3d4c9398f3283fb275447a81fd140907de4d681f715f120fe41f8df2926f01448d6492f80b22ee2390d10b02aa0d4c67844f9866227bc126893f1771008e48e84f916b5007e00f8937004634744f7824d06621b641178ba30526060c1f04023926e007c4f78121074a17ec3908847049a029468e86590cca3e4c2c7892f086e008c28384eb0a7a222450980c8925f16ec00f893713de04841d285fb0e42211c70e8b6d1f26447c2db8693078224bc160921109ea398c3008be8925f007c7c989370b6a27bc09083a50bf61c844238e1d16da447c59285b71a3a0d0434a880d0dce24bc14a90cb049a1b64189862e925f1a54403877b16f63ff44974a1384f20ca414940a58bf6029471d496183ea424a49fc0510096258414949378566007a41ec68b0cc620f467a42b38bf609341d289ef1a3a0d445dc80a705ca0b8c19482b2925f2eb48848bb6923f0e645b64901a2823a24406401f8b6a16dc00f44038d26487c7748ead121106fe724923f076a2b9c8a48ae2836719b48b491e116e1007e00f81b3037e100c1d090a51dbe0a344044403837e100c0d941bf803e2ce489888d8836706cc346834f04f60e3c48081b3069e1a3413d838b071e07941d4801f0cda3c6c0df81531d8a03ec2ad8cf3046e2c44616919b175625a481d8a12837f16ec0df41b3803e2ce434985bb078206cc34a88070ef62362489c9f71632227e44f83b5184523668048b18914b011c17b489fa076251a442cb991632306c5378f5b16cd0f9e5958531166106ce2808946803f16ec0d9868d069e09ec1c7801f211a3b0420183a1214a3b0c123817702f605e41f38005080e19b40028b711d8e0a3497943e78d260b041f38fa688070d3c346827b07160e3c0f2840319e645840bc829288071a3413d834f0716100c41cc0c1165d100e1a7868d04f60e2c1c781e51e360d5c7608c39196e15cc20188d90b610b061608bcc803f06cc1a7868d04f60e2c1c783a90b76007c48983a1214a221441c8d84907b10dc2d84839a14a08dc1a7868d04f60e2c1c781e507423bb433883a9123e227c280883d1c1a20e244fc8a51c1a227a48fd079069e1a3413d838b1d6e15cc21b92f12285244e00f834f0d1a09ec1c583a9037e24fc6c241bf869e1a3413d838b071e079478d916114ea0f1c0df80c10635007e1a7868d04f60e3c00f8901874242944428b328c231a846e984b9106d007e1a7868d04f60e2c1c781e51e360ea4336916114ea0f1c06081bf046e0c6c00f855b127e40144b58bad2076285218dc34f0d1a09ec1c7866d029a478c65b41bf99e64a9414941b38b76163c34983c1036606fc308831a87cf0f9c908431b86362c944808695100a400c8d38afc920313d4907892f242247d4586431b863618461d08bc122a50c6e87e82c189ea2fb20dfc1b30b7624dc59286930782240434a88050ee614640df831b07421b2c1608b83162d0c6e59289010d2a20443c8831b1472240418d9100837f240487e8c1f163a0e845928695100e1dec3ab8611037d0b067928b4523ed06fe3658c2712d629f45bb813106960a5c375839f07520f8c50a8313037e0b02480c4f50a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98e33b8697100e1dac83686e1008620143b98343242a20443c887e10ef6157c70a8cd1063a474411d87b7069214cc0e1826309660f5486686d707621d3c3da915f23ae45b46604323907603cc036815b1c2619dc34b880710221e443bd831d0a6a14cc1ea8e1e863b19dc8078e15008e1a5c40387e119a2157c40287730ef61dac1a1906d04761edc90a8323096612d44f04133876604cc1bf429b932e14cc555426b8756257c0da821e81e709ac07985c30b6a19dc34b880d0f961b645c6426b8b7e03ce5c980f3172209ac25186770abe40445cc8a51156e17fc18e426b8cee2e440798697100e157c808823704d60e9434b880d173217ec7448b9c84d70e942af806f09621ffc1a0836e81e72e445c980f3241e128c5cc90df173903ce22086770d2e201c1358ab50cee360c34b88070f9e389402387e119a2157c4028773068608ec90a87ff171a03cc259905c84d720a455a406d80da2c5c0368b971d5a307a036c26b00da1a4c484811d09fd09ae135829b0cee1a5c4029003100e37548ab429b84d619dc14d86968643007c213431d803e2e52135c26b064210c4201806c84d701b428086770d2e20443c8859b04d6277c4b08bcc84d701b42cd831d0cee1a5c408879104d60fcc0fa909316d50fce34b880d0dce007c2e389f31e3a27da135c06d04d624a448586770d2e20443c888070ef61dac34986e120da08dc1c090c30bf2170c88c80211c0624721c0c6770d2e201c3b5906d0dc2010c4028773068648543f0855f19a2360c11d83810ffe0d2429983f30db6004c3dd879f09ea104a190c64b11e509ae03684b70cee1a5c408879104d619dc34b88050ee6201c3b5834306423a0c0b08cf913f512de33b8ab513a20d0c25b459b973a48fc75f438180861a5c40387e10abe33446c1823b0ffe03cc1f988e11acd0c7633b8697100a1dcc1a583ab06fe059410f406f8d4201ba0bac29516f505c61d78ae28223147490440c5a31624a2036c0c5022201b408ec539223d04467b880c5822203140b8811d003e19dc34a88052006306c4088791183e3cbc50b896d12c231620b8c4a3018a05c4088411d8cee031408e869482e73cb40924171925a449460f4111972e031633b8171003e05d434a880d0dce03140b9859b063903160ba8171003e03142fc8173063a40ac60c895b022202aa18ec89f063905ce33b81750d2a2014801838082e303140b9817102ea16d433b8695101a1b9c264859ba05613320b8c1730cee1a5440687cb100e1dac062806d04a216d401081710b3640ac60c85c31255166e290906d159d14867b08946899b29cc18a8c188993308c7e88c14886729445cc8b9522362cfa1c0cb9d234e2e6218bc61d1fd507ee2da8b9482eb16fc06241718b8e05c2062c1fb003e03141c0817518123f44608417583f6007c0628381200220443c8880d0dce05d433b900f200220443c8880f0dd2201c3f0877b0c52407c7e88a6b13e60c5c4a1417582ea244c81590a6884f29ac7ee8b62870319dc34a829b900e1dec5ff40c583f6007c33b806d098a0e0480088070f9e1f84219855f19a2403c70a8427008e0a6c0eb80c51da62daa219c94113e207d481b4427a00220341d2801f0b8e244c2fd902b1e7622a21c0c1fb003e19dc5c98b950d2a203437383810bf60e9419a8fb925ee2e721c0cf1d17310a6e5e28fd11799031680088050ee6201c3bd86770696257c6e2829b248a485407c80c4863b28847e88a1885ef1964793843319e907ee33b806d0d2a201c3b582f7063a07ec33b8695100a1dcc40387e10ef61dac3e784c521563894191890b133a07d48928ad28647459c131431d972629448b38ab485ef19dc34a88070ed601b40b981fb056a19dc34a88110f2220143b988070fc21dec3b587cf098a42ac7128263121609ae4ce81f521262b4a131c04719a2157c33b834320da08ec3db921507e603cc36e86db0ea61eec290852323fe33044af82f522bd07ee56490c320d905ce33b8695100e1dac55a89291d0627420b8c3350bea2572036c06d162e05c400f89ab00da1a544028773128a2e5c5f392d916c905c60368b1700da1a6c08ec8070ed62b3489d906c82230c4c14a8dc280db047403681110b6a16fc5808b0d162a46bc58c41579b5e28d2088c69300da04740ab81110b95055e34985190b6e2c045868b15084a10fc7f2411d8c1a400440686e70d2601b428c8171003e05cc08e815702e905ce3068173200220143b988070ef623b42518e1e82e705c4306900110221e44403877b0d2601b428c83a5049a17d419a8e0305ca43b4002866d074a340470f41718c1a400440686e70f9619dc349806d0a3205c40b9812702223b542e591651662158c18a85ff14b61a6453141738d2614644a3815717d105c6349806d0a32183480088050ee620343e588070fc219dc31485b70b7e05c4807855f1c2a334402381271daa459447a860f068608ec6d787b71e2248541f980f3066a1b747df87670646444444e8e7521da37ca0b8c6930a3225040ab8be280db18340b8801f13561a544088791101a1b9c0368911162a26c40fa83d70626171c58c8315153628d414a817282e301b458686750b8e183434d88110f22203c374880d0dce1f2c403876b00da2c644888a9710f6417c08889b1162a045494b81f52076109c13583151536) (ReplayFast.packedGroup 6 0x74092475397720dda061c0c30ea60e8437582551a062ee402c85f71a11203e47788fd238e23ea3ecc0bd0fb11fde06d909509591f6606382168f6f0e8440483e10a263f2a3a9c3a10ea60ddc0908c6701861bac81488470ebb17dc20c8d088ea7095406186eb8d26007c2e540c3879a030a2fac34f04390fee1d0866d0be9092e6bd83fb0496107a374d0a11c491b6601b80351c111b1e83f834f0d123bd227fcbd709fd1a6693e83e28d0b1d2c1f1464587d6183675483e28b371b2c75844fb92aa25e459184278c0240521eac2211106341218bc535136d030e1d080c3084e1b2c18b84ed223234c44ec87210d3a1964342922906e2187402b8125005a10f414783d517aa3c147f38df5098e059c49a43d59f5213ec6fa4317884e0f5428c86cb0b360c5a2facec314721a3491d459b8742166c1a7868d1ef60efc13d8f128b371c84781894917d604c458d44c98b363f821eac5b9099218341ea87210c3a2f5c7828933160204c45de44c98c1a13242dc83d50e421a642fa86c7161a2fb45ad83b706961912363c1310db117d630e85f51e763c1234cc94b122224741db834b0d310b8e171890312ca1b1c49046458b7213245f2864514c51b6658a8ae3146a0054363c7d922351a662dc84c9128623fc322c5630bfe2322306c3d50c19183e33d917e8c1b2fa461189470e422c6409885b90beb18747d48f04884f17d476584f30a2a0e84362869d24ae196434283710c3a109c5eb8fea8beb3084279851507421b1434e92570cb21a141b8861d084e3fac27fcbd517b913be0ee82168187030c27f84ef114e0e8440483a906262fac61286010cf61fda27fcc2109df0e8440486cb2556144492b828b1f9d030e76583a10d8a030c40089d91e8e196430e83710c1a13bc6268feb1bea14dc27dc449088e3f8c9008fe689df0e8436280c313b2200432c83711e8e1874337865309fe13bc5eb8feb02420e84923824d051a02a427d83e320ae316a277c9d9074217d42778be517da17fc82d45f58bea123c68d44ff87421b144ec88010cb20dc430681211792056c1d084ff248e0934146828301520c9a27fc4ef17d10c9e7f58df31f7e3e7473a82f901aa0c9c61f40c38d8a0e847798f5701860f8a156cacd09fe0ab210ec36f06e2015c10e4435886a1a2c79384eb06de0dc425e8afa8ad3304c1cb8c1e862f20d418b44ff8b923072156cb9709fe0ab460e84ed07421b146e4880120fe276432c83710c1a3f3c5e38ee718010ab660e8569055917d62fa8fe08c1b060c72145f5851e10fc2cdcdf3088a3f92156c3a1100219641b8812113b21b140ad92471a3a0a34141828f048e02a47df83e31f3a37cc73a8873055a3ec22b4c511233d13fe5cb8403183913e602c9291005a0492201c403233d13c6497837689930e8427c44b797b22f6a213c057024a00b421e8fe50b820a3c20f883e880716e443e83d50e422c5c5e38be720f6304c212843f1dfd0f561d090a51d860d3c3448a3901f6313a1d6d15913390c8653e8c551cd225aa18ac6710c022ada171c969002a259214cce1d199d098e6a7857315fd05c614c83ac823b4adc526904c80db01b458b806d04c6047403681710cea2c320b8c06d04c62bcc34b880520062c742518b1902e22a32131c06d1ee1096611b863e80df0edc77b406d80da19dc0378697100e20443bd879104b2098c5b242598cee01b434b88052006375450f406f972e01b6036806f0cee1a5c4088791100a400c403877b04b20c84131c95f03720f4c8498e48843f070c849406d8b7e01b2079c09501220b8a036c06f00da128c33b8697100e1dec70f83ab12be3f74264821e80db128c036806f004217cc33b869710221e44403877b0f9e384c70f82631c4901be03786770d2e20148018b99238e2e72037c4a3172101b6079806d00de0c5424e83d509460fca1eac6770d2e201480184b6864327dc8e789fa862b1a4c20186770d2e201c3bd8315171e3f745af43158cee2ff42af9011046e1a5c4088791100e1dec1d285fb1c062d7a12ccb67239e2daa037c0f300da01bc12c84270a9619dc34b88110f22203437388070ef62214278853307aa290c18a832089e327047ad898484b3128c213406f80da03cc03786770d2e201c3bd83a50bf220443c882591c06166c278406f80da109c079806f074a17ec33b869710221e44403877b0ad2403c11b8e0309fd166e8158b6a8ad315a4606406f8d8e01bc3ae8b6d07860eac6c844ff96d640ac5b3442780da03cc21384ff1c3e3d6c5218985225e299a27fc5f70cee1a5c4088791100e1dec1d282591c06387a278c5bf16cd109e33b8697100e1dec2138e1f1eb6257c6b984c983722612213c3a50bf619dc34b88110f22201c3bd8e131c3e403c131c2371c0501b6131806d0cee03cc34b88052006109c25185c307e612de8e782c089632d3c27a8b5a884f1a4c201c5c31f4d0fce5f484f51791098e03680f304c6170c2da86770d2e20343e584c9205630645e6801517d90ece2128323070314d45f0432393d627cc21289de84c716fc036c0f300da098c1918381158613d424e8abc87032b0c2788ac68647056c1c086770d2e201c3b5906d0ef627c40de895f16c10c767af8bc284c703cc036832304c6128c567902b15a5098e33b815b0a96098c34b88070ed641b44f881c3206d)) (q (ReplayFast.packedGroup 6 0x1212ecd89010e012c1bb40c38cbe1a8c06183a120a60dc414586fd25e500160618005051e4292002c005255a030c1d086fd11ed001621b80c3000a0e843369029200e0954681825d0cb2198c37e859b030e05e4275883f0b1a1aac281459b80963d0a21bc59b018600143369029049a34744f786590cc6012c2de84368b37030c14780c3000a0e84336837720a6012c32c86630b3616f66e48f428b37217421bd05301860e841bb804b0dfa001414482910b9620f41f0830f21390e660c28c5b14b507865808bcd178e404c5a741ab940e3bea061c3a101861b2c0d5868503560e8432f9224835706ac4ff81ab000a1a3c1a780c303c20e641c783a1101219b413d8a3911223ca21ccc3a1101217d20f0c00503561a3c06186cb03c20f747bd41e18356030c00281e10a0e35a20f0c68f069e42941d0821d04fe0e3a0d5c3a10186314c0f0824d03c2030c3658005074221742cd880907d6082c3fb839906e2199432c83530356001443e8255196e10dc2e543998186166c42e81e100ae0e8440486cb07d6082c3fb800510fa09541238d9b0b961a2c1cc459b851a078606180050b360cc40f0459ba052414c32c866507420ddc36583eb08e21c5c1ccc6c70355078606181e10626224445080c3000a14e41d49053068221f42e5801f0dd62da488f859b07321dfc373862f2195166e54782970cfa109c54541e1865a0e84061859b20521b2c1f2820b0191030e09e8005074207846e4868701864294116c34f114d030e00281e10d8a37346e483a117de16f429f80c30fb2329430640c3914a030a0f0c22d1f26078231ccbaf0f610786002822d069e41e476190a503c24ab4817880083c31c8c1168005069e41e476190a5074219b442782470c723ca451c9051077e07848d88b2d1b36102429785448c730014347834f0742213c336907916e23b0c2f786b51d8e46c4689820d0c7120de8d887088e4708b4852800507420c6c13d8025203228e2116c7231e9a08b441b8d030b9520de44e82550b9508b68d8822d000a0e8421b883706ee0dc41a98cb6906f00141168f4d0d8f19b4374805706d6091c2d186c68dd316b4149422d8dd21b242f99077045a4ab2238c3a108e11ba681486e9106e401c2e54837800a0d4c32c866502223eb41d090eb108d1ba62db8005074222a41238253106e0dc43318cf5000a093485982370b6a1a2c61885fd0dd231046a446e99c3a16d4237847f003e2b5c3748c1c906f1a2c336836b1b3620dc08f851d251d22a6002868b07420ddc829866506a6044409088471c3a408a453c21d189d22966948ebc913f2ee400e843a913b40a400283a120a60a4c332865906a2172c93188851eba0f8409088471a120fe4818871709d52216931824b04f918e61a7866d0a3a18e241fd12d1bb120063478c4e8fef1c5c94d81508f6f23cc28089f88f631a7c2b886c79ef212ec0184699a43629c20cfd0f5033e0bac7e944ff92ae254c7928950896f36342f386ab21ce3d72203c5a90525092e3ec83e0830b13fc25b4005830a0e8412583770cda414c33180050d3e1964852902906a2256423f8407049619b48298663000a1a7c32c8665099317bc5e744078742092c1bb81850cda414c331804b000a1a7c32c8f430dfa0d4c33283311eea0f846d3837599de2fba125c28f0309083604b847f108d061600283a10cda1d741068185000a0e8412584c9214a0dd427884071d66172a264c00504aa092c1d087d10b95059e7ce81671de1102e2f787b10aee21ec2f343fb9e2e1322125c0051122061400285710d3e0fec1068fe90fee0f82106c185000a0e8419d828d09e23acc10685cb13b2224428a420d865a0ce419d889101b618d46bf8ea2830b0e8412590a520a60d440c286c9107d061612590a52052414c1a880050742061414984070f6e083410386c725c6172a203c6c50b721a620c2c0051f5a092c82990a5205233d40c28fcf080d0616002840b049627641259087030a3eb482990a5205233d400285b91d7a286c3d8424b800a0e84336824b0ebb1b2468b46c784f20322205c8910a25101e31a87b08497093412382551f5a00141d08283051a20241258f510b96144c203820d040e1d741b58177228e40a44238e4f0f61101e34f83a107c20fac3db86ab080e1ee42f3424b87420a3440480050d8a092c40085ef20ee40f2125c00507423eb414680c305061b1c81488470aee00b412686c507c616e44048247030a0dc4332843f0f72102c1258c40881700142bb840b09062fba441c6250bc521ee18482aa90e74094193c5e30bca025c38440c387421b141f540058742030c1938005255a1bf41bb483f867616dc34c4327864e030c1d08005188e3392002c83f018617142f980c3064e44640028e30905b1564416483f864e030c2e28518864f030c1d08327051e0ddc0c18ce4864f030c36483a1067616dc19390a508e3414c1a88698864f030c7d686c90742491c12680a90506171423885131f4e0cec0ad83cd064d1d768408872864f18a4318832688073ddc72c82bb1f1d0ab69088c1c8187030c15690530cbe21ec20188a10dd71bac60e44038eba030c201475d87420ab485290291f5a211c3ae883e90f7030c8cf483f8dd620fa156c3cd06b6030c12a82ac90e74a740c842ad8dd60ab241fc35b01860f341564829805a) (ReplayFast.packedGroup 6 0xa8c7ec91190a7a482421d8a131c721ba2151c90d170a378403685f10ab100ce390811100660dc432c82a308631b0c34e42a380660ddc1b8825319ea197c39081110cda34040408255078610c46eb890d054610de88c8fd888630d4c0aa82a3886e172a019c72101020f0c41480330b8209541b784f10b7e199432c85b51d6610ec036861d251e2e1441a91191fed00ce41480810e42044494880330b72171415984b705060a3453b86c30d3a19bc43e83c31bc21a144869229244e1af441089470dce40547ff8605120900ce0408a770222128c04083c30e421c8c6f0890d078245dc088854b094a1cac00c803300a2094c2188fef1ede3c1c6fd82a3088a382c7f986eb03591cae2528125015203f44798e0b086310c488c47218a9e0442171c94f05c625a238bc69f110d13ce30e806d170a20d47ed42b38d86495a088c0810432044405b883904ba39140fcc8b30122024c864890d1b8220aa088c1f902220aca21bc659220d07e6088843703f20ddc1b8828f04a633d41a9865901020f0c10c87170d3a0a34141872b0e421a142798f271bb210047634721a4e6054405d80a90e411cae10c8c8d1bc11c5e036872a83f31c5c040806d03f21714395c4fd07863f6457690f883f302041e1806d043219b43918de1121a3b2c39585c10b7218743978253024a418c91d868709e63dbc7fb8a0f125a18040fc472f86de2ee4332865906a6007421d920901b6151a391d1770102087488582df0cb20dac79380bb0dd510de21b837706e2094c1a9824702ee2fba390c3c3043224346e088f2886f10dc38bc04b051e2ee221bc1110e2e094c36f866d010214742e081250a2a1a1c10c84371e8616e483147178d8e14748bb8f4d095a0a4c05e900c8dd7031c23886e909fd12de8bb8081043a0b7c1b580c7017612da21bc3c30e561cbc3a48745036e017a088c111086e27ba363c5c50a390446088825304960dc4092810101fa0dd2125ccf52166092a2f5c5eb24a21782342d24310f2243a238c0c701760cfa088c69f01020864336837706de03fc33286590cc60d441e18bb909e2012c23885eb179e17141e0851d09fa0444885875b1bc224347f786459bf611147f941118b8a2ee40258111113e1ba493b87608bd3031c05d82ab0ec2357c13e880305251426950854088e30ddc5dc804b01020dbc1a8866308e202ec950854488e34a8423844ff867e3362238c4710a8912de19f91d888e3031c155833f1abe3abc149428b8bc61d8c149424b8cc6140c67a4081851600142e480811d9505de70e8e41006102065f7847101020e841258c67046e05dc00285c913fe3eb400f8c910bea142485644718102092c1d08c6705064062125d145010105de1d0866d0eba02041d0824b2102047c6338247000a0d3c7d6847109fe00c404a80c10b760a3414184b7086a05dc8e445099162233227fc4710742092c633824721023e4c27f87b90c8913fe2bb8502896f0e3c8a386551c5d11c604083a10496420408f8c67048e0d3c7c9869f1f5a0014042866d0a1235a4828910d040e321c3dc85bb0c1a10d42ec85448497092c2e38004849717bc238824b010240a41d0837713de3eb427f884688e3092c040902907420ddc7d684b7108d092e0408fad074240a44238577005e092c1268471096e0f8c3dc8502896f15dc6cb850288e3092c238836b049a02047d683a12052211c34f80050cda1aac362828d096e435c2dd869088e30dac0408fad074240a4423802d0d3e19b425d85ef049a02047d683a12052211c23884ff841a12da238c02d1b2e21ca125c005010202141d0824b066216ec2f88b210525092e00283a101023eb4814884708e202141258577005e49dc2814471a0a6196433280811f5a0e8442385770d3e19b4355820d179d0ce6155888281030204145c49d000909fe24189da84970e8463380050b7611c2040c0050b8e00141d0827f06e21724040824d1d8621741298cf50cc60954123824b0e420ce41d487b90b76140c3928517046e0a3c6eb828b12910ce61258081051a0bde96a83e0849700141d08081048e093412a825304fe3b0c1b8885d19ea0bdc2e484ed0cc608dc12587b90b76286c19c85e91a49092e2e484ed046e092c2dd83399d962cd42fa424b849616ec19c424b865a092a19cc2ab11061aac7ae83e5067211ca145cc910d2a201480188070f9e13fc145914f12d5191614682831e420f82306ce2f165914fe34f861d051a07c221ac625064d09fe040843507420dac10e827f0a7e166e1df85468a7f020414183888a0711fc620427f8cda020412a84350d1e0dac1d0821d071e09ec51c827f071a0a043a584371e5110d600285c7086912de2bb85e10bce0c2425b4435886a140c96a8ef307c113ee27d8976886b020412390290742140c3228005049a0dac10e859b086a2fbc29f88850d8a1a8c355866d051e4a8493a861d198a20b41888de107523b2c30685bd1c4e35dc88785ff12e918366c2894a8beb384c807919e8b7b300c4bb459b88ce0012281c28d01010a2e8078d2712d902061d08377051600140408bb88517001482990a506a20a2c14985bb11090a2e19680050b9242948148ca5051510de9508bee85174294143828b0e42145c6f087250a2e244477988788517414c85280050cb2119c22c8f2681872cd434b40058186))) (q (q (ReplayFast.packedGroup 6 0x2e141d283c301ea2df424a40f586d21acc2dc83a50d4e19b407a81211d6903d607a8051092903d68bb82b1024a03ec08080f50b4207e202ec5b9010201f4036809700ba041c1b9823100fe09d2118c05d010200cc1d2830d0b7201f40368b7d020e0dcc07286650cda1a9c32c823106a60f0c043801d216a14e428c911902aa0a4414484fe820f00cc02e80810b7201f40368b8507861a9c3368369009642c4729811f0a52092c2d08fd9055a0acc7ed405d812e16e4040807d00da041c1b9848b00ba09d667a847d2325041e04b803301020c342dc807d00da0e941b48107023e04842b991931c3a00c413a823505fa0a4a125c6a70d1618447e6410780da2e141e18829216a14e4885810701eb03d42ab8e3c820f13ec4b9407d861a16e4040803307860e94359866d175e15c42da83c100fa0db4123825306ce0ba43d8875b0e56140c65b841f094a061c107810701021cac155420f84f20a04064813f827e3ce2083c07d051e020401983c3061a16e42da83c100fa19b41b382470d662ebc12987b1074a0ba43ad872b0ae20db4281841f094a061c65b86a70362083c32b8107072a062c79c861b1a8d083e35982e9090215c435385a11abe0a548c99197223e37145b641b18892110c6fc41878a32446441e8d890c8901f60408033061a16e42b886b3175e0e94353866d030e0dcc33283410cb20d441a98bcf0496120459d807d00fe2534104820f1c9e032426988ba80fb15c403e81b10ec616a42f142ab87863f520d8c72b0ae2152c1e181b1091a013c149847124f2409c0a88dc10ea506c61e0872b090217342c783c30c723e840388b7d0eba0aac184843680fb103431c807116fa01f414483c10e5612045d783c3086e108c0d844378ae2357c2d882950556108463b8dc10f6e11343d6877b123d108e29e8e4e8363146421b41878b6a0204019830d0b720f042b886b3175e0f0c1d2872b0a064a44266811f024200c42ba82750fb20a4c5be88890dfa061c8518495036233ac7ec8a230a7a1d6c7eb84431f1239e47d084231f8513362b88e53099a09e43b187d9101d1336729876109991d763ae87dd1f6920f628c91191fdd20b6063854885d315c41748d8d0bcd13363ec8e5305250c360408033074a0c3411b8255105a20f42dc8e130e563dc456f86810999044630e8110907b20b40408370905b00cc186836704a609541d286a70cda2084415cb71083e195428148218dbe204e8518bee861b0c3440980810a11204e040806d0d0b16e4765430d80660e94359830d06e619b432c86650cc61a9c3428bce901f101c2f1463989160172269d2790dd10c3604084d3061a142639583c30c3a1d12186c6390a120c3404184ac861b00cc26980810d660e9431c85090242047c18691b10e12200e1498801a4f21f6231cc4d300660da41d286a70d5a1acc040866d0c7217043438dc722d220a48bb88010af6199c7a184b9126d200672987f7a2ee0a8e95082a28c73020431c83708eff2df43bf46398066134c35986390ad6485c342c48117dd0c363a8830c83ef07dc342463989a6172a186c6b3106e0c9c186888289a702042dc84d307863e9c289872b1fb1134e04080330b721acc1b483c3074a1a9c39583710d1619b42da91690102134c3e381210c7215d413a87d905262df4041849501b635fa3ecc0eb067d1f1e27e8fd889a715c4345851d09a6061c45d8635080d1dfe1488f8081c7021c0718f80886b1c2421a8095064d1d8693c8292880b344c21d8405242d1d767da8f89057639e2264c5d7099113fe43c8e5f1475132626484ff061a0a4a3a9cdeb1ec63bec9728e6c8e97188c04a83c311ce219444788eb11d22e1469647498aba1664691858283c307845e4474588163f6a0f0c1e114b51cbe12a8eb28bbb15dc281d0b30a05175e05e8624886b187438485dd0bae030421a45eb8aee17aa264c303067d102e2058c231e76307a205cfa91f5d0dde60e82b39842180461240338066132468e865f0cda17ec2a940338066128c2644033806613240408377041a01b415985c10e890ace01984c9041a0ddc040872f08161b0c28882b30d3a08dc33785692322387471988468ad31cac266c5691c4a1f343e78c430f8e1fcc46c84331c1a13322b4c5691835102e040806d0e8908361bb820d1e1a0dbc423824708151cbe2dc808100661cbc03683770e8b464c70e88cd108d1cbe1bb820d0ae20dbc12386ea8e573924391d23f075e0ed457144c980660ddc5f78e1d1c82211a1bbc2531b510dbe34f837706de048433286590cc61322390c02d0052120c25f89da8e07094c123820d0dd615dc8d88a0a8dd717bc620887b0bc116f64328297111d1326336820d099103d607a8fd883f325cc4928977120e34b44bc4033806612740fc45459b82203c47c41f983f2172401941f98066171c0fc44f18e4a3f620fbc879248607dc7b741f9810207e225bc5bd11e612dc1cb8962896f389c4b741f98d9a19b40fc8eca83fb24341e1821903f90dc60368eca854709742a241bf837e2e1212ec0c7017613fa0fec1fd1ec509369218f8b1cfa3e8c7e28e0b102507e638b806c806700cc12e807d051e1d4a088c1851fb500ce04083c30066005c01280b7017e085409281f8806702041e181110cda1c840198d1d049a27bc332865f0cb20d4c15988290e06) (ReplayFast.packedGroup 6 0x6c40fbcb6d232e0554865818d075e19c48e141b1836219cc3388c18836306c40408695100e1f840fc869503ee07f20d8c081006606c434a821b100e1f3c1a792a109020dcc11b82470b06156c375421b90221e4440290031726086c190912116c1086e50a9121138d086630291cc836300cc1a780810cda06c4346827b116a451c00f908d03ca1a7c2b88667107229d472785bb0729038e8cb81552196038c0c641b183621a6a0fecc2308163b645b341f988662e5a0fbc8052006203437381bf881647340df41b1810206c45cc8c2316ce07861d78ebe8363203437381b1173a468c5ca41b1900a400c0d881bf948629ac9198a72836320343738ffe834f0204828901904ee43620aac9850a6629920a1c661250d04fe93f835d113504864af81071ff9044614a867d16f61e0441186bc820f0a540cb922e81c70c648ae8b6c80ff181477b805da0b24732019c0330b8e0172019c05d094600cc2e2805c806702041b8808100660e9402e81070b7e1cac1e080e307861a9c359866d0b6e044403f824704a60d9c41592890dbe125423f8031051e06c42898143097a49340858e011a1901fe04083730cc60d441a98503116e00c403f85e9065e0a4c3a8910504f9041e02e85bf01020dc401980e3020e0e945be812106d21a9c336882b1025041e02e85bf010200cc1d2805d06da038c090811f06d21a9c359866d06e220ac94481068223344c21d802f0bd5041e38486310c760a2a071c05d0b8e01742e2808100ba128c1e186c702221f1a02ec05d0b92038c24e805c81c702041e180e309e6017404083c3020e069c09f8085043204441478373037e0d4c14482910e4a05540fb41bf80ba02141b9865908ba3c9a09fc1a7020e020402e83c30e5604fc2788cfd0322086c70080e904d104fe0718107027e094c12381a700ba00cc1d286b3010206fc67e8191043638040a18709067106fe040805d0b86038c083813f046e1cac0d383c304323f640df8de1096e07f20dfd273037e19841ba41bf80660e9435980e3020e04fc1b382470d4e19b419c80c702a212f42748666834f119c02e413f80660e94359808104b9041e02e846b010200cc1d280e306da041c00d81210545041e019836d06d2038c35983a501021fdc08f813f0af2041a09fc435046104460df890c81c716ec02e407da4f20cfa02ec08100660f0c186805d00fa069c071813f01ea04420d5c51109f103d607a887d0b820e94353866d03560dcc129882a83570e9435386b30cda199432c866306a209e2071c081006601f402e830d07860e9435686b3027e038c1b6824704a606ac34e865503f2187493a81e083f30ce405e80a9214622ba0d5c511051e24cc0d383c3233206aa071c07d0102069c02e83c3022201f401983a5027e02040d3805d0786038c52d877f0d5a1a7432a86590d66041e90b810703f1038e186813f10fa0204019807d034e01741e183a50d6614441258b7d1752038c1b9866306a20ce40638c77192a370472a88f081c72df452d804b01c5092e186813f0a2201f402e8033074a1acc040824b04bb0dcc331835104630ce493c823084974a84457413f878201f602e808100660e94353866d00fa08dc12a825306ce092c09f8b71083e19bc70e8569232104fe040805d00fa095418685cb10fa1cac1e1813f051e10fc0d8424b806601f41b3825304aa017404083c3074a1a9c359866d080a20ac395813f051e06c612581b10c8904fe2a7830c80fb0c3401986ad00fa04fc13a83730cb21a74288809b006602041d2805d00fa1704186887d04ea0dcc332872b0cda1acc35686a7027e196433183510d3a144413c83c306a6055420681ab04ba09c4832826f0f9a400c634852f091a15442a24279979e0ce4240882c84eb01f402e813f010200cc1e180f50c3a1cac3a2427185c6259a137d0ab196a25b207ac5c1074a03d2126c42509ee3f9209fc05d010204fc284424b9fda37dc2238fee841f493c7be413f861a01f401986ad027e0dcc32c820e846313245048292827f0c3403e805d010200cc1e183a50d5a1acc1b4872b04622df424a86fd16fa344c09f90b105120a4443b824d0496110c7eb424b9fda3fc47c48e791e6e3e847b6806704dd04fe04b804b0bae176c09f8087023e08ce2818030846308c412585e50ec64814119424b899215e490b4231820e07e432a820f8a9e1a720fcc5e30ec6200a083c5db027e132203ec05d01020f0c03e84f3020e15ac02e80330d66061e2439216827f385c31282710469041e02e85ca81eb1774948407d80ba020401983c30d6601f4036861d106a2e147f885cb0b1a198c2b6837301ea10ec7fa40f5888a110c6fe90b11fed01f602e872f0b9501762dc83c1010201f403685b900ba0954129810701ea107a083c033074a017412986b31d6a0174147805d048e020401983a5061a16e403e810704a607e425f83c324ea0d9c1b686a70cda061c70e84a5196e083c14685a1062204fc67541f980da464a0c3c03301020f0c186807d0b7201b45c2805d074a0d9c12981070d4e19b40fc85390eb612940c341f9a0aa42d4252802d0976061a083c06d01821d2a02ec0810b7201f403685b500ba121c083929101eb38748c9405d8b72020403e806d00ba03d4083c3730cca0d4c4ed919281eb017401986b3061a16e4040807d00da)) (q (ReplayFast.packedGroup 6 0x6fc3508287051205cc02883990c3a102c83a414b80fe1a24955834f0b8219b48408cf30d4e0a0c138822c81eb01fc2e480f500663e4c2ee807f0d1217142f7813f02863b04134811f06da20dc08981b082871a2428a81bf1a620a0c0fc413f80fe1a242e2908119e61ab469891b104de145207ac0331f26020403f86890b8a0d3c33692ab0d861c5c09f80f506da45dc0df814304ee0a1c8cb814b00d20e1484d90cb031a05545b68319075e37b20a5d0d9071903d60198f9300fe4aac2e285c90d8604fc2f7866d0e2e03d494486890bba02041a78cf3050632dc1c7838b029620b41e3426f85060d5c65b42698e060dba12ac41f2511092e14181be80ff01fc00f84a31d9501fe0198f93003e02046128c17173629c4610925b00fd0836019868f0bde1a7c1a7866d19e6083412382530c1a198421a85912152052c715838c80fb2dc403e803121ae3ad203ec02f00f908d686b849483ef1acc596803103ee10241ff8eb48467007c8c94231883a1632116c689050649aa10ec6ad1a62436426c8d06841b00cc6e98cf304a61a3c1a780810cda08344188277029a092a10dc4250e9108165f58c17084a2f2a0fcc6ad18cd06fe019834f03620e3c1b6821c824b1a242e0834f0cda45dc41490390af6199c3538c670d1208b2089c27304ee0ce2071c0bb0a8501761028b751c11007e00f8f930065007e00f85b5003e095434980810066213c1a78cf30d6601742e180e30b7e163494486550ada01f40d88277050e43641c680fb19b641a4119917b0a723fa427e92431721038e00f82550b860174019834f19e6020433680590832038c08f81130b7e016409281bf0cc24a1c66d41138292044c13441bf80b204940df82c107e607e432b823120de22fa0dfc1251922016434a880d100a1b9c80181f90cae08c444a81bf118904966488125241a22bc29984f513d5049634a880d100a1b9c80190cb037e465a071c01f0b7e007c2c480810d26007c12a803319e601641a781250202170c42786a70cda199c905866f22321a54408879101c607e62438db480fb46b402886de80bb007c12a803319e6213c35386b3069e02043368b510e5e15ac2df805900ba1a3c0fc811f03ee09cc11a807d02f207f65d8838880fb0aa413982930c4a01f485f925483f345dc950882d0671017602c923b03ee09cc40081fc803f007c2db801f094609d400f85f300ba00cc13c85c703f21a3c1a780810cda086c8408cf304fa1a9c12990e110363ad210dc82922ee13e4137821b0e0a46b213ec66d210233cc3538f29196d07e600b81f884f319b4019834f00ba09d480c827304de2fba13ac01f0d2609d425185c71f4d09d600f84a30066017413a8c9104fa007c2fa8537046e09e467982611ca618ec149427984f220343e58e1315be0ecc2ce427d803e128c0198ec100ba0d3c64886950bea201c8cf8bef1c2608dc3f0855f19e6047c0bb82730362195c32a8db5240608d213cc695211619d45f242758b8e007a138d0631d8909a604090d920a1017602e8033003e171c3368253069e1a7c41584a31041083612982470d3e0d3c040866d0d1e18341c7838b0aee053441c8cb680bb01740198cf3003e4a8410641b1869e0e3c86a81b084674364745927e80bb00cc679834f003e02043368ec1023e0174106c4a317dd07e6014849f251107de384823282871d8c3dc927703f20e2202ec05d0e1208c432b8db5090600c41398235055243641c48889028a0cbc149405d828622da00fc033069e0204336805d0d1a09ec8a3801f0716079434f85710cce07dc76284e50b62186c1e341f78102007c34f827b0d1a19b42b89259069e0e2c8a381e51d82423441c81b1196e20c463785b124aa393a0d8c34f07160204679916103f905061cb91370e7901761068081006606c40a0805d069e19b4134824703ee09be70e857b216d09a604080330362050402e868f041a13b41a7866d19e6319c8bb88290d4e15ec33390b717de14f4271872905aa092e86c8d06828305045f7869304950506019808104d2050401280971072276c14187a0828308341348033034e32440d881411c3a32da0a0c23709da047c0a0909703220c7490882c105020e241d48e0d07e509a601981a7041a3b04040869303620d3c679811f04de09a412588b084df09cc137847105fa4584493823484d33874018420d8d2608345f7824b893a172a10dc019029a341c08990d8841b00cc106813e80bb1a4c7748023243e26d458886472466181402e420d8436092c1b68269041a2fba10dc24b048e00cc76081b109da4204359821b086a38bc2818cb6849709a40198ec10d2602046798c67023e1acc21a8271067209cc5f7824b0b9509c613b927904df248c149426980663b040d884ed04d2091c137836d023e09c40498095012e030471785d917660c9a138cec10e4236f2137c2471d824204359821b086a38bc12384bf04fe32da10dc1410436064432a828106720e2418783070bc509a601980811d820d3c3368cf318ce047c35984351c5e08c432b825d8902276a125c0850952481a118c4c104e6301411a421b82820d5c140819083fb0e3c0fcc889052506c6019834f010206c4346827b228e007c1c581e50ae220e453a8ce31c9e357a09fc34f0cda4a842408373048e1bac330865519de327409f41b18102) (q (ReplayFast.packedGroup 6 0x5dc33b8e4b0d2e201c408877b0f22017c07b826b043e2daa07bc6770d2e201c40287731c961b8411d8241167e2e743bd8dbf0ed63a0c1a186770b9a0edc1318b7b227246f41bf855b053e06643ff80f70e9d017e06e86770d2e20443c888050ee6400c403877b0dc208dc7258343056a01b42f785cd00be46f40dc820302423ff44af8e030fba00842ae91810a4604ca101cdd5139906e633b8697100a400c4ee89bd04f2275a0bbc15702ee450458e417782ee06e45718247163906e606e805f1d7e26ea0bbc0dd15e5055e0ba82b501ba09a403685cd1c0a1a5c403880510221dec80187730f2209c4101815705363ff44af83ab25620d2c64d83d307a2019411282f101ae438c0dc89a9134a181c8604157890204845578ab1243a055c0bb420380da2aec5518e570406098c0cb921284e303747028697100a400c5498aa122422a420bac0dd04d201b40ba8697100e2014408876b0ef6400c3c882711b5e24c413a8e4b04fa0f4c0e18dd5132509f652c8a3f14a609e62b8826284eb28f44be8a33023a28c2138c26901ba05d434b88110f22201c3bd806d04e209e4101827d04ea257c1d5854c84fb037402f89a5238625ea13cc77b156a048413acaaf144e3a04558427195262a8454f8a9122062892099c9c313fa3ff44af92b102660a7c0788438834306843fc426989462fbc06e84a300da120430b8b350d2e201480188070ef609a40368b9d1ee204845b5426984d237547b8426981ba2e42101c2d7157505d6338867702ea381206ec01f040603741ac4203840609a413880dd1eea1d94725427181ba2c72137c481164a193c326852f217e078c30c84a684d303741018daf14e5080e06e8ad282eb36bc51e40dd803e080c06e81750746450440685fb1d12201c3bd876b04d22d9c5678b19227206f48264269894608368a0880520063dc433886bd076e387a101c1750746450440685fb01ba3a24403877b0f9e26c44fb8e25046e0cdc14a8b7b1381037600f80dd233e037456681752282201c3b58b1720da3dd489d4175803e080c06e81752282201480188070ef61dac338820d14da09a451a83b722722a340de92da84d3450440686e7238a292a106d141100e1dec3e7919d159a157c7128315145a2a7a0bac0dd0406007c8a08805200619c4134826f076e05d44c78a8d1321080e00f84a3040614d467b883a8407128c456883a82eb4504403877b233a2b34785899482af17f475140dd803e055c2f79141100e1dec13880dd133e36bc37082371e8a0e8c19882dd02ea271206ec271041a055c8a0880d0dce201c3bd876b079a09d41d183e7133e18fc11b906f04063bf414a89c5209a335c0de80dd0a6226ca101c317040509d651b919d133d09c6240827125a63a8a138c20d02ae450440290031dbe3f2456f420d803e16dc3648157041a0e8c5f78b250c9a09c2106c157107636bc106853514cd08360ab9141100a201c3bd898b131a25f44bd855d230214c4257898919de065c89c897e82af1a7c2f78157215e193413888912282201c106876b1eea447c1d68e8318d1083634f85ef02ae42bc3268271223e098c4e041578946055c2b88891041a09c696990be84df25fc8ce899684c74504403877b1cc62dec2fe82951abd055e8a0880711221dec3b5826302ae09bc8368daf037a44e4521426f959e2b2c70c8aa682af055c54b420d841a0eb2131c89104d215f413786e11b5e28441318e1912fd09be4d189971c322692134c97d233a2652131c4a31321094e1b18e2484971bc403c4247900e20443b5877b0f220472119c295046508d601083a6846717f4703422d8ae22bfa10ec295248108366d7815483f31a7c1e1827b0c4e0a1443340f780c603da0fbc5f121a107c62208b4083cb072c6b541bf8cea19cc46b41b3825606520d8d23b15b106ae91c8e8b0711069e19881f082ef2ac45568f2f154505ce1f081e90a91052e0938f3082871f7c61f413f832a06440ec8158824b120490b411f9f0a39d416c8fbe81eb118c2894081982a2fa42128bc880ff088416c407d8d962d1a028c32b15060a7a019c3f51ae2447200fc033069e014413d801f0d160e2c040883900a20d3c040868b04f60e2c8a3814f1e360c6c0d8401f80a216e402880810cda00cc1a7868d04f6451c1c581e51e3608cc00f8ec106ae06c441c8247097e098a00fc23301020144019868d069e09ec1c5914703ca3c6c1d4801f1f2619b4762926b03be01a4330855b0ae200642978a7522c211bc05482150b6e309403f807d176901fe35f8601184101f65438c5f12e6287418c8e3680a3014401981a701ea01f403f80510d0e092a07ac07f00fa00cc1a780510d0e06fc13b8081043a319a03ec033069e3e4c03f80510b8a21f42e0866d041a420467986a7048e094c2e48f29236207da028c0f500660144092813f023e01fc34485c91d823e4c1a785c50b8219b40a18273050605dc63386b30d4e46c403e414380fe1a242e48ec10b8a0d3c7c985c1010219b40d8838f0716091c1b6817b107214fc6de81b31a62435c763413f80660494028807f0b92050a092c05100fe00cc344834f1f261704040866d210233cc35986a704a61724141838b14ea2dc409f80a90469014607a807f00663e4c344834f139617142e0866d25561b0c2e48d311a6e18740a581250356) (ReplayFast.packedGroup 6 0x16d42e180250ada10f42c4856b0b7e0614063829107f5031e012856b0ade19543318251018e0b6c47281b900d9031e12881570b6a00942b585c30b7e06142b6843d0b1219543318661014e336c1fd90ed05120d5c03683a3111a34844048c610f521bf481a810a8067019c047803280ff10947f2402584a23c5424885b504a2009416d811f0ea23c54149809b004a047c07a866b0bf201ec35a85bf027a16d412882db0ea20e8c78a85c10bf219ac2be80c704ee01b430e83c3170a20d47c68fc71cfe01fc7d240c78042152401080c703ba079c0a583fd0a9e063a0a5c1871d3504f62da811f0cd617e403d86b500421704348411f81ea094401282db1e2a16d42e1866b0bf201ec35a80210b8216fc08f8519094a04f4144818105620e2209ec13d0525047e07a8251004a0b6c33585f900f63c5435a83a30042055c20c825b0b82170c2df801f023e4464252814b1cba03ec015817505260c144c34175851207f20a5c15702960a240ba8ca101920e241528ec882970a4c0bb92ca823f094416d8f150b6a17e42be811f1f0a08847ce813d830e08ba07ac2511e2a170c33585f900f6009435a80210b8216fc00f82b50afa3e9c07a811f1cea3e141108f9d051237cc0a1815b1fd2052a012c2d7027a07e46738333050e094478a829106520cc41898419003e17042e185bf0b6a17e415a843b04fa396c368802501222b64777841b05c22334048806d037e0e2434b90bd1022056c0ca879105b207ac1eb889685c3024404985570a32056c16c80a310a509f62e183330b7e12b416b813d03f2339c1438291066217042e185bf0b6a007c03d866b0e3e008453b854f03ce0e240c9806d04f90b5e0f482510bf2396c048847901e507e619485bf0b6a189209ec251090e3c5203dc5f90cba1a7c329865b0cbe1a9c2da85bf04a2187416b81f900f612341728291027907e632f8653034e3c6c1e181f922a10b6616c8df5028639da16ccdef028639c42cb8e5885af19ac2c686a50ccd0b56861805f1c410ace5c2805f09b509be220843e84d70a446fa8597050e37920a2c51f0a81048e2b581130b7e16d412a8bee8227051413581130d96007c00b802516a2048c13782d509460aca16ac3a310990ace08983bd0bde025c04a8bb31e3109be0488093003e0cec19883d9219e028c42888551086210442c823d233a423c42b85b910a509ae08983bd1eea08440a2809704d60cec13785ef1e3109be04b809518f509ae04b809504d6388c78c414584de044e365888d05660b544518ea10d660cec16b8113028a0eea16bc095012e179c143892685ab007c0298027004a025c05f815324fe1baa159c53920361b2c4468f0d09463b6c1f283e10d660cb4089814f0191044e1c4927f23fa044a158c1e919410aae1d48af885530a5c7d5904c85470ebc8d2429f828e21d208ec7910ee21e0408e429ba5022aca145c6d900e90a1606b82bd072607d418f428189d612e481042298452007c12f421d8c86087431e427f8d96337a13bc5b5024b15ac2fb812484db3c7c3ea42138cee08dc26841ad89c613a411541ab858230920ccc689086104ce49c8971084a255a029c0530b86014c2e081330b7e16d428c8127033245943b2906f0a4104ce02985c10a3244640938e211da9014e099849d00a5066676a80231dd2420c7754133824e014c0cc85bb0522014c2e485170e4a3b540d581330b921c941d485c91c421d9484885c7015d04ce1f08133071106ae144819980a617242208199066206ac09387250a2e37cc1e68ed5006e06b41ee8f691e6209b4325904e835b3e741bc83891fb2077c79983e90e363ec47b4927703b2236a0d5c28703333bcc02985c903321c9428b8fd91f7e3c0c0ea81271e0637cc1bc8dd71daa1d340778db883330f84099c1d90a8d014e029828104ed015e3f485b080a706ac0cc86cb042609dc1df805307b23cfa029c6cb1a421a34099827b0526097c029801900ae054c0d690c9014623ca0d5c277033206ac13f4281877e0ef407280c884ff0efc1de85cb09560322109c19904ee0efc1de8213019109de0d5827707c20cec1968c5d03ce47f42e542778332082c13b868d04f647f491c815284ef06641058edb04ee021c00c815305120e2213bc199041606ac13b833b0b9509de365888d1db609dc1c4829302a600ac00c825e84ef09dc064426d839a072c78181df1e6506660d5859b236e146c0cc85cb06760bda0ccc27b1f3a1a34099858f079a0de47ec91fd033209b40ef833124ee1d1c79983b91f6109be1df83bd19d506ae0d583bf077a33ac13741ab8d1209bc83f81ab050e15441f040af8a421d94302916480bb16f4473401180ba004422180ae84fb14647109119024e20d430e8ee084f319ec8c3912b22fd09d62b590be84e7106420e8cce84e3494c533426f8a2a41fa135c6ab0d660faa122c3550489086e11e821a84a708f412942698eb6209424a4263828a08240c94245848a1de212ac5ef024908b613d91468037120485186eb00361b7a112c3552251087e34f822c8407025404882e0837349b4117838a833309ec34683e123fa48e47334029802e00a412a4177828a3ce20bac145031e076c1c44157812a21aa099c02b06aa09cc93541218e563f5a07bc6cb1e81037636483a304dd017e00f826901ba01b40ba82b502ae))))) (q (q (q (ReplayFast.packedGroup 6 0x124a05dcd57186e0ad415c8f770bbe3e3a044cf9b0112038c7cc40898dde434c05b8f9f01ca379403080df1cb202240748f5501d63e4405d849725924b7c49f84c50b1e3e5450d84ab0a8d038e05b8f9f0c62169c2eb40bd81ca37940748f550176056c0b7928b02d23e7475d84d900d102de0728de501be396401a80e91eaa032c08280bd1f3a038c83380b700ea056c945816909b23d3c75d40b781c63e6424d80eb1f220bbc0728de500c2037c72c808901d23d5406586ef016e1f5c0e58f2281c702f47ce80eb1f220bbc0728de500c2037c72c803501d23d5426b845701c61d6c7cd849903463c8c05b8c3e81c7039407480bb02b64a2c26e8b7e817b032c07280df1cb203a47aa81051f2e379401a84491d3a1bc42ca80b7188a3c8a05bc6ef01d63e4417780e51bca018406f8e59011203a47aa80cb016e24fc3eb8f95039a3bc40818da6816f03ac06f8e5901d23d5408586f10b2a02ec05e80b71a96353424d84991f323e6c200852d19d6128404f80e31a26411c75d84e10b4648ec6e7410b8de216547c88c371eed04160758f9105de03946f2806101be396401a808901d23d540658d4b1a9a04447cc849b02163e742238e9d0dde1bc437b90d3127e1f5c2ca87671f2a072c0e68f231de204147bb8393057a18ca082c10301ca03a405b8105032a32340ef868f070606b46a94105820602dc08284c509d2138c21483ed1b9d041608180e501d202ec05b8b9f020a0e1c6a9822b0a56130a085c10b0a9e3be2085c0e91eaa042c0e6811f89b23bc2085c1111f32126c0758f9105de03946f2806101be396401a808901d23d5406580bb016e352c6a687c522e61f5c82285950ebe463c039815b2516042c1428ebb09aa137c0a68f770456354c1b58bba8223114c22880eb1f220bbc0728de501be396401a808901d23d547ce816f19063bc40888499090e3e6a088c1cd0196463a085cf551bca4a2c0b482df1d75041e24085ef076e041c2fe81110bc903762dc85c515f218740d340c7868a0ebc33c860b0ac63684746881d0ef61ffc95b84af1e95029605280c71dbd029605285fd06b22fbc302860115be0e6c8cf40a597de1a84052811f1c26017c76580dd17223dc41ac813d233e22e41388e1f0cfa0edc74a40dd823e384c09e919f0abe0d640528f712182207440f810b0ef609c40ab83a5004220ec70f814b06861c9c93d819701b9055e1ac80a51ee2430408582710cfa047c709813d233e0ed47808295003e20ec83890ff046e0c4c35b413d814a0d645f78f71020e387a085c81d0ed6047c70980a51ee2459c08541078cfa0edc35d881d0ef62dec0839138823f02947b883590cfa2fbc350813d02ae3b2c45c82711c3e0edc08f86bb103a1dec5bd91391e160a540cb922f233d047e5f783590bfa09d48cf8601023d055e1ac80a5041904f61ac80a51ee22fbc5c883b50b823b2c03682750bfa0f1206ec0a51ee21a0c5f784af0c8212cc25a8cef0a5e467c23785d10fc61f9c3b687750f221e040528f7106862fbc28f83a31722387c1d5916312be41b46df921507a6090411d90e9055d031e09e80a500be171476540a586b22fbc35080c7014a1b0476580dd04e2007c41d919d027b16fc70940dd97de1a8406380a50d823b2c4258359228204f440280dd2006387c8908b90827b467c5f780a50d42031c3608ecb2282201480189d315be16dc052cedf02ea3b2c0528adf20de0d62052c01f1076031c76f81751d9616d47098daf04e217ec052813d233e24041ac40a58b6a2fbc00f883b04f605d476580c71c2636bc31f8271046e17ec19882e5014a055c14985bb014e021c14c908d230a151a09ec5fb027905d62e08e131dbe031c5f786a1003e20ec2dc8175172222e43e88e1f04e226e48cf417595be0d641518e1e818f031c085c01f1075031e063827102162b7c3568175035600942e28e130dda3b2a0d5c0c704e21ab40d580251c2506ae0ba810b15be031c1388021029619fc70f834506f215742e38537084a104420785c51d961a5c8c192650f7a201c11d82f900ca099c3bd87ff0e8636fc506417582162b7c06382710042052c33f8e1f068a1ab40128e130aba444c120823b02ea11042e48ecb0d2e1bb4403877b0ffe36fc25984b520ba019403387bc82eb14dc0858adf018e09c4010814b084a1ab476f80251c264a541ac414b870227aa063c35b105e031a08fc5bf1dbd031e0858adf17220e8c06382711c3e0d640a58ecb233a45047098807024616fc3f0811e8297042c5c883a3018e387c1a2827115be17042168e12823f3b7c88d919e8217047c5c883a3018e0d640858271233a1a1208fc11f04e2387c3598021079a16e476585b70b763b7c7d3813d233e43cc1ac413d97de120465485fd06b2142c1e2411f803e16e441d8ecb1b5e042e2da8e12818f0e8441d40479266277c08a8abc804b01ec2fc866b2092094406385c10b6a305c01285890ada15ac32a86630ab6170c2df807b0bf20ad4335857d106a187435a843b0042309461480470d76207c3ed82050b31011e1d48b8507160de41178046818f17e4063802100f619ac35a40c78b86170406380f58a9e144a023cfe31f663e1c7f38223008e0fbc12187390e7e43743cf832b082a3e7c1449074818f16d42e180250ad617042df80c70c3a48b40d58fea818f) (ReplayFast.packedGroup 6 0x23c074808900ea3794050917305ce03ec77880ef026a03f404880c91dc6078c7ca8f23076240ca07ec0890056119c2a7863681f7079c0c090bc81c302c40158f9b01323e641fa84970f46153c065c70f00563e6c0a28474816302647cc802b1f36003c75d84c509b24b240588ef0813302242a78457095a16dc69b402b81323d54080802a8163410c9544099819600ac04c81890aae11a43638fe88133038404c802b1bca033426b8de5098a121c7cb802b001e3aec0748f9920ce0a2c37790d321de2e84058926f023d0386243802b0112038c07084410eb6419a070c089001e00ac2438ebb01c23c8c0dd80e31bca3e5c022813681c7062408540e18f4a00ae01580cb89163962015c00f1d7603a40158f5501963c8c6f18ba71de1032e0158f55001e3aec0e08f9d0196079c07087150205038639a80fc805700ac0ee8de51f3a0384791852d21510386066800f1d7606ec07d402b801e3aec0748d4b01c6100422d87b302ce03842628ef100563c8c6f48a5524b900ae8e98d130eb6025c015801902121ec45a540e381c63e647ce846b02de3bc4263800f1d760fbc221816d21ee1e0c24d86311f3d05be7ce80e9011205f4043804f1ca23e5a0b6c03d0e7503860ec817d1f3a03a40448d4b1a9a344c6c48f77003e16d42dc84fd1216250411e848911fe03842ac41678eb6147c0078ebb01d2139c2968ef11e460744872416585223e420a5cf77057a052c7c8415d830204a20a5c00f1d7600f407482911bca0334594413781d2052a096cde51eee03a43f58f908253003c75d81c1007a03a477880ef166e003c75d86ff013d043e0078ebb255229ec38e4101890e122c0808f971cb21bfc38090fb0e6e04a40878f228253003c75d80e901e2332429881e4821f003c75d81e30a5a3aac26284d925523bc2081c00f1d7606d407880e91ace038a080c00f1d76122c07fc09f1cb103f60448d7f001e3aec396870b01fa3e443688301250903f60078ebb01e2072c39681a90a3e02246bf80fd1f3e03a406b802104023e5418380ff1f3a04047cc840108ae41546b08571087504060e5808b00ce126c48d40ff8a96121c7cb800f1d7603c407480cb1ace1c448698543209613147cc849b21ed03f60748303061e3e440108f948197003c75d80cb1bca034c07dc71301c7121c7cb40cb83d6003c276818f1de23aec07880e901363e5c6b3871121de1b5492e8f99098a3a3a010c0d70335003e05b815d001e3bc40108c7f1f3102de24e80a4801f00847cc800f1f2e029407480b7005a03f479180cb01c6379401d81370dde43bc92e849d0221038e05b810101fe00b40108f991a96353422d85aa8197040407f802d00423e646a58d4d088216aa05bc00f1f2e055c7ce80cb089202da065c12f10ee3c8c05e80cb016f02dc6f240cb9eaa003c7cb81571f3a02942a580e900e201040c986f50e6e33243828e58817b155405240b78096032a020c03b1d3900860208e59004203ec7784021814a055c7ce800f1f2e110c2638021093a2ef2010c0890082396487885fb014a352c6a680210aa501060ab8f9d001e3e5c22180a50a9603a424e80411de2131c5de85390a7a15543bb8f55016e3c8a020c0a5093a003c04c84a302ae3e747cb844301d222240208de51f36125406684970bde329c2c78128816f043c664404182ae3e740078f97014a22246f2855503ce3d5405e8040801f055c7ce80a50a9603a40718f99092239642438f9b02ca003c6f286e3001a1bd426387371de215540f38f55199204b4791400f82ca038c7cc84871f36125c2488e5902ae3e74052854b01d2118408186fd1de23d5426380cf001e2ef40db85390a7a02da0b2c0e31f32124472c805902ae3e74052854b01d211042238de502061bf414782911de2007c7aa8f771f22073401f82bd193206dc73d8f2282bb007c29340e382ba038a0b0c4911cb105761fc8455020203fc6a58d4d0b55055e2a780a482a716d414e400f839a46d4263800f0e6105367cf82ef1f21010602080e90892052e37180cd0de504f6314863b0c623e447cf82ef222103ee07d801f1cc904de6f280e900f1003e86990ef0852003c09b4129830a18747cf4111898a40fa082c3f10825040e0bc809a801b111c00686e281d303a47aa8129020a37940b38f9d02da3aec081808902b60764088821482071274081412981d23d540ad808908e504460028126820b03a47aa815b01120414085c4690aae085c36380da820b11ac0828f9d01d23d540ad80891ca6021c75d8019003e05840238ef10a0207640a9887d1c4104160ad81051d7611ac729410581d23d547ce8161206a3bc2081c0e91eaa056c04484ee81d3040c778815b02ba3aec0748de5009602240b281051f39040e0748de502b602240818ebb02d63e748bd8019020b11b4043410381d237940ad80fb003e04a2074c1691d76056c00f8126817b070405e40e380b2032e00f812a817b038c75d40b78eee3c8a050c1cb039a3c8c77881812375022606f80e51cb2379405e8c3f016e3e7c07280e91eaa037c72c80eb1f22032c3788595011232ec75d8de5006a040c8338059186e02847bb82b50572162c1148f8e820702ec7ce84411d3d02ee22484471f2e2d0c7cc40898de2165405e80b71f3e03946f280df1cb203ac7c880bb0111038e0db8f2301fa)) (q (ReplayFast.packedGroup 6 0x3c8a006cf970012116c0008f551a9635341478f77001a39645be819d072100360078ebb01de018c0158f9b07e201140008f55011e00f400686dc807b00ac7cd83f1001e3aec022803d082e03bc0008f5501d208ec08d800d0e3100f60008f550f3a00363b3813d0f0500260008f550aaa00f40008f55001207640158f9b1f320fd40078ebb01d2022481a82171bca05fc01b8f9d001a111c72c80ad09221e5c7088f96807b00047aa800903b213142a380010aaa3d52004cf9900023d540448ef1001200f426380e31f3900f67cc802b1f3600f438e870f223a01042928f22808300ac7cd80011eaa0774387911d0a3e42a201ec02b1f363e6477883f5092e00240078ebb01de019c04780e90272497465183791e463e541478f77008600f423b87b50dae088c3d48f8e807b02240498c3b00561ea483040099de23e640158f9b001e3aec0748de5006e010401e8009259100f6020803d1bca3bc40158f9b1f32125c0008f550882111c7ce8557000f003c75d80ef00023d540158f9b011e03a40448d4b1a9a1e0c248848f000e39640668b551b5607547918f9507be3932020cef11f3200047aa84c5098e3e740ee8db2807b003c75d8de5006e3bc40158f9b1f32125c0008f5501d23e5c833803d098a164c28f911d0f6a411403c403d808a2e84004c7a70f56410437c800924dd00862248932800f18ec318814c800307ac0158f9b001e3aec02d8f9d0002125c24c8f991f3e001c0108de5006e3a7437790ef007a3e5c2288c8307f23bc408892a8807b07ac02d802b1f36000424b8f9909323e7c0038f9d001e3aec0108de5006e3a7437887970209008602d802b1f36000424b8f9909323e7c22d802109ce3ae2010c00f1d7607ac0748ef1031e03bc87690c51cb1001e7ce800f0112110405d8de51d72205c273801d031e021a000c0071f3e016c7ce80210176379404f844100ea3e540e781eb00563e6c047800f011200f47cb809b031e079c64180011f323e3c17980670e1a1d9c14782911eee1fbc7c8403d800e3e7c02d8f9d004202ec6f2844100ea110c7cc80a11d72396426284e7021e3bc2010c0071f3e01d47ca81cf00b63e740158f9b011e003c75d80890042379401b80d31d3a02c437886f505e6165439b8001007a078c72c8f23036a1c4c020402180ea3e5404f804900420bb40b2404980ce3e6422d88988043001c7cf80751f2a073c0158f9b011e003c75d808922e61c343eb85950ece1cc401e8e590122012401081b501523c8c15a81e301920c0c30f8f908043073c0158f9b011e1f5c39891230f3203a452380210a963e4431a8461013a3e5a01ec1cf001e3aec07481c1195a00840ff82b51f220f3496e400780ea3e540e7805b1f3a07ac0158f9b011e003c75d80e90bfa0bec0038f970132396401e80cf0382032c0588de50136063c9638f9900ce0fd456d8cbd04d61cc40108f908163018405840cb801e3aec04c8e590382033c0038f9700ea3e5417d81cf00b63e740158f9b011e11040658de500c2111c8918f99140a035e6418ef08197110404c8e59001e3aec0e080cf000e3e5c03a8f9505f6073c02d81eb00563e6c0478089009e021c0c792c71f32019c8b98595051e052c65640b1a13e3a7204cc007008312447cb400780ea3e5417d81cf00b63e740158f9b011e003c75d80e90082379404c8063000e019c7788f99218a3964050802b1f360fc40078ebb008a03a420987950f361e4c11384750232147c0da90171e4502660158f9b011e016c7ce80751f2a073c17d80411bca003c75d809908863e640508e59019e29ec8b940a188823e5402d8f9d03d6003c8768291031e3e441f084e716de0f3c2dc81f0813300ac7cd808f00b63e7403a8f95039e0bec0208de50132027e06b8164813b00ac7cd83f1001e3aec0228412813300ac7cd808f039e0bec1f8800f1d760114891879908250106030844901a6427c020407580b63e740158f9b001e3aec03a8f97008a0fc404c8de5089229e40204099801e3aec074808901323e7c06c8c3b1cb2024c86280f11e4502660078ebb00ea3e5c02281e9011232847c781eb05ea026461e809301223c8c0518e59104e068a04cc02b1f363e3c2e78f971f220a3c7bb8d450eaa10bc6b6407580ea37940f4808919423e3c015828f05223ddc7c880991f3e18c418786231c8e286a04cc22300563e6c0078ebb0b9e0b4c0b0407583d202246508f8f00b63e740158f9b011e003c75d80e901a601d422380bb1f323e7c97092c705ea131492f8ef080eb034c0078ebb006e07a40448ca11f1e016c7ce8e9d0de216542488e590382027457e8403051a3e4202dc07508ce00ac7cd80991f320fd424b8067011e003c75d80891a9635342a784ad00b6419c050863b0c623e447cf80d705de45cc387859508ee027c8308e5900922bbc16880a880b7119c2a78089095a00ac7cd80991f320fd424b800f1d76124472c81c1013e1bec3c9847700b60574232405b8056352c6a6863b0c622bbc096906100b6162c166822880eb003c75d80e90162032c6f2803701a601d43788595092203fa065c089016211940c0849102523962058c46700563e6c04c8f9907ea125c070842b0a9e02c406980d71f2218d413540b180563e6c04c8f99092e0fd40588f970a9e032c399871d0de2003c75d804500ce) (q (ReplayFast.packedGroup 6 0x40e4fc81f51735040628280a481fb007c56240fb803e0eb2060c04d1995028e2d385ca80e732ec039408f8cfa38b2022c083008901ee1d1807b04fd020e04780832282234a047c807003e1dec4408dbf10d902362da825481170294955890a8107234c04188931102023c045808d073a1e044119233117a16e4465408f918617144654083814a232c007850d000a14444368833109204544408ced1b7d016e00f8ab4809f049c16a80108097025404b80c11c7d011e7de8fd7079e3d9a008cccb199a1ad2007c5c5003e012c83f800f01f6013c025907f001e2a8400886c51b9a2a642e48a95084a4a52007c5c900961b146e6800f1552016c02780470021003e027805b0022012c0078aa5008f0edc8d2400f8022012c007890b014a09e40238acc80b7012c569400f809600440078f470d8a373483f85c901062b5402d8ac08107013c00886050d8a1a743378ddf0d71016e0ad8131084a13dc1378f0922163b72027c01f159e012e3628dcd009617145f4804f0b8a012c00886c50d3a19bc7a385c90b822f2460680a51eea011c537840b0435013e02585c50d8a17240088dcd20fe013c58c92291792251c27b8082809f0d6c0078ee480970044007804b081a023c027826d1969013e0518011009e3f2440e876b011e016c3628dcd0b82253c7418a00814700440278fc9103e1f6c3e1808f0c0a012c31486c50d3a19bc7a38dcd0b9217049008bc30b3e10941308df10c82133c95a8a1b1fcd023e2e4804f0096103400887c90d8a37347a3804b2402016c008907f011e170448a824d163d016e051829100b61b146e6804b0b9217046ae80a3052203f483f8e9706b60f6c07fce5d031d03f675080a481471b146e6907f009617042e48d5d027e0d6c72e404f8b9202943628dcd0096003c34e8657009e028c14880fd1d4207a42a485c10542121c4ed40fd9ca63b52051c04f0d8a37347a3804b2402003c83f80a31daa442c7f281330aaa3782051c6c51b9a41fc108820e809f012c1ad86c51b9a41fc2e080a30422083c6ae8291009e04ac7508e97031d028e3628dcd2451012e83f804b163a170402586c51b9a41fc586907f009617245898b010022181402586c50d3a19bc83f91a504360ea44468a34809717247a386c51b9a012c05185c106862f0c36280110d3a194c21688b914b5028e21f83fa80971b143148f4700220d6c007829105120a3c000826501fa012c051840a81fb003c7a386c51b9a41fc75c80fd0dfa3b3c76a8ed108862ef42638e8502fa37fa07eca1b07c1028e1a1800f06c20044302876f0f5e2f3400886c50c520a2400085970c0a01c46e6844d2452011c052404b879a3b5c7e08f870dfa012c6908f6b16fa39ec73b8f35036e202a008cf470022171460a40118b820042023c6c51b9a41fc108820f0d3a19547a38255052205ca008c62900221b1434e86550ca63d1c4f98c0916c614cc5f982551826094c45c8a6a8023007c7a38aca801f011c007810d0d8a1a7433786571e8e373483f8c19014a1274251821111aa3dfc2d78d3d05222df421f81731d4214bc24083a9090e028c0088bc4814728642138a16808f003c362869d0cb204346788f4722c9003e2e286c51b9a011c0078bed01072fa48d283b716b5011e362869d0cb2043467885c50b9217040238abd0d8a1a7432c8cf1084a2b4c56792951591011e052810d0d8a1a742e085c90b8a1964678866f1e8e16bc04180af008e430c10d8e6e81071b1434e85af0cae17147a38dcd20fe084446a8f7f1a7a020c1488b7d02e614ec1f080a31c6614bc2408ca1170226142058c5a801f03f4362869d0cae373483f89b1022a003c4888d3d014a084488f81bd038e070c297848b1c3503f683f86c50d3a19640868cf1152d03ee2e08a9c801f41fc362869d0cb20434678800f1222235405240ef803e2b3a074c693016e0ab405b80a50582450440686e7094647141f940e39c4a2b32070c01f159503760a387f31ffd0336066913281b316e44a5910f1285035e2e08bc281a717145e440cf876e4702066c69f01b900be339802e8197074497540bb9e7e0faa058c221033d02b6220869881430ebc10e409f978602762e08099979a2f2c2da85bf2282201480188af19f60614916408f97862c2c2df85c10b6a2f24584906f160902263408605076a47ca043c697100e20343ab86e700d73fe403591cc80f301e411e8319058a021c0e38364810f1dac3c581c50d9d01e611e87590e0e1db43c7861506c9011611e855f068a0a5c8a68f3d0b0a1dbc3b480450e0e1f4c62182c3057e174c2ea8af701a206ec17d849903a6449a03ac27b0001018e19883a300b7202405240498d860292020c05f007b044c05240378a1e083a017c6790cfe30ba015c17b1691008625180a4801f045454b400d8a960292004c02f003a097a003c3af078900060008009000e11547cb4007800211040078ebb001a379401b80e90496003c75d800d1bca00ac7cd83f1000200dc22089c8800300040038f97001a3794004800f01d2139c26b819100423e72000c0011eaa07742aa8546800f00241fc81110012035c004802b1f362d0c7cf8499001a37940008f550aaa001a006c00908b6003480e804f02a50036004845b00023d540078ebb01d2003477881d902fa40d45bf90ed0a72396447990170376) (ReplayFast.packedGroup 6 0x33845cf8d3d0a5e164a00bc66b0cd21164051401180de004400280530892013c02b80270cda005c72d903f005a007409583351e9a01c402e820902ee00dc0b34053809e004402b86af04d201546c9404f9b2a0044002844500e2013c00b863b19fe3594029814300d3364c2488caa80bb004402b8669254d014e0ad809d0131013e15a8027804e015c008903f003a03ac35780a904d1009e00b80110d621aa431d8cff1aca009c96e40378aa22532013c635041602ea00bc0110cd61abc01440118d621abc0088017051a03ca00bc011012a1abc32680970bce024400b8027062619ac334866d04be358c6558d330b8e16ec02e82bb10c6217c05588608023015c008804f00d2014c01b4069810a0042029c32d0b8e16ec143805301160332029c011010a013c02b8037814a143c01b826318ad013e02786490ca20a1c0298d8f07161caa029c301246d013e0088211040e015c2a3401180ae19b4008806900a6013a034c0e7013a0852008c06f0cda049c35886a90cd21abc034894912160044189866b0cd219b416a90c30eca05248ce880d1cde1b9c19a862f0a4101a6038866d024e432402b81e700d102666408d190d621aa4357866d02d2027a034cd190d621aa43578c81013205a40348010813b192432881db03b20e34027406f8522320202bc05700dd026604e8ce080df01bc04c83cb0775026606585bb01a601bc05f804f0132036a027c66b0d621aa433486af0cda013a06ec04d197d034e19d806f819616dc02b866b0cd2034c0758c7300dd035e293929081a7034c02b81e906520f22069c0570cd619a4037405780ae053c06586510459015e324865100ae0c0417f838a80af032c13d85bb0cd61abc014864d0c92359402b40cd8c9a192432886690d5e0c0493c830307162e1441a8dac819719a4335863b017302dc2e5408b8c9a192432886af0602022a04fc1270021027664081631a31026635880f6811f131444484dd0209022e93c838b00d9020e28380a480df0acc6c740498cf60edc835400582f22f145e680490106001404c801f145217145e480cd05364692024c0990b8a01245a783b70686020c33c8bc90c0a01bc047881d103e1dac3bd87e10eea458c8268af7242a0df41bf8043037a03c4111826503a222bc28f80cb1e1e1cb42b19099021e0fdc922404982fa020c52d8049000a026433480a501162b844d78b03028a1a848578af0811702642a78d308093012404c40838116238c5e480830132027c216823d06820d1457086890281022e00f8abc8107022c04e8bc30aba007c33c809911c62f243028ea710d22acc09e8aa5020236841cb834b011e2ef440e823f04721ffc07c84b30f9e020c65a408b813202240694005813200145e486a50d661b02002c01f01ba060400280d7156602642f785fb159a28a44cd8601017207d4045418181ae2b0206ec0d701ba035c54a800501ae2acc5608c51063217ec51440dd8bde2b3206bc1810132034c2fd80d714c2001406e8b8a81af17ec00280d7149e17bc5c4902d068a2cf206bc6a501321acc06b86c11791035e2fd80d714b50516919811d1045035e14f80790c0217bc4f340058bf6035c04c80050d6605143e88acc828b1acc0a280990b72035c2fb8bc30fa22c1c52f8ea717a506062fb8bc282f316e404c40d782fa035c0a28005013a2f0c5608b0b068640b42fd8a6081af026406b814502f2001404c85b9160a2afc33e8343205a109c1558a5c82f3180435986ab0cf205e41d483e3062618b43f890030d7105e633c8426828b17ec04c8689000a04040a2885b00a64a7c052414582f202642dc810117a217045e1814502fa2de400286b30d560604847823d159a2a9462587e11cd5060604c85c1178616e4002814517a62d4c4dc8abe82030404007417d81a602620bcc09901ae00140a28ac117b62d644dc8a60828b026435987d081332f2c0a280a501322f0c5e6805f029220343738bc7238a128c5e44145814a2f2c597811317960084597801f179205140bc89e91336273c4df906f2176001c11989e482f3007c55e8bcd02ba05241238b4e828b2f2c0bc8b2f029220445e1801f028a05f44688a2914c20474527417d977e260a0bcc5bf0ad616d412a88ae82eb08ec1af417384ae08c20aac01f02aa0eb46d791908223159c2b28613022105be29989f282db165c00041679ee606ca0b2c05f2321030e0a480c282c306f4127415d803e05740b28b9282bb2ad40b38b9b0c7e090459f815d02c22e5413d816717360524403876b13a20d243bd87cf209a06f42dd8cd7170e00040eb926082cf05842dc8b9480b705845ca85b902ca2e4c5288b9b1b5e016a0b2c1fb02c32e74010910f173105760ae8b9500422e645ce8723234905762dc8b9b0b6a017c5c94153884a1ef20a6c155075a051c2da919082972fd43008bf682931a6c8a0814905821a5c33a86730b7630aa0a4c6970ce6450460c914102961a6c27691410d26301c8df814920160b2a0a5c53903190516520801f16ae2f0c5ac919d154904fe33581b0827b2b041db8aa4816b046c05a41398c9a19ac45540838106417209bc083134d04d604187fa8263020c49f412d81060c92094c0830f09047e04186da8027020c009411b81061b4a08cc0832245044604186dc821f020c36b410b81061fb2082c0c11b39)))) (q (q (ReplayFast.packedGroup 6 0x2fa41308421010621fa01acacf15a628ac553829710dd00b62df80268057002c589402782ca017c01380a50a720c72013c02700be30446958b60804f017c58940178a660032004c3af001242ea008c5c3000900360069193031a005c00880a52556009c0158b2b136603f42dc8b27028a2b92015c18d002e375400b818d076a0294008851101fa207440f88230ed61dd43c8906d19f20f4c086812f03d6063a013c5c5001a464a008c01118d1003607d800d002e05240c689ed048e2db200ed0bb16d900360069197004e16fc0c6911f21960ed496285b517e50046015801d002206340028bf10b7e16cc5fb906f17e500ae00f83ad13da007402f818d0292204400b811d16b900765fc80110b920012008c01f075a00448c989ed1ff6140494b8b5c8023029443e8011003a27f427b84410b7210fc03f8a02803b056c00f812701fa045400880a5003a2f7c27b8ed4803b1b0c6e640118022005c0fa89ec802f00348cb4011801a056c00f812701fa00742428ea4801b0294006802d002200ac8c98149100a400c8d3818c801b005c006802b02aa464a016c01102262fd2006c02b2326063475f83a91892003400185f10d3e42bc052400d8056464c0c68ebf0752003401a802d186500d6008802b2326063475f83a9001a05244029003234e30d4016c6cb111900ae05280fb00224aac2e2818d127a16e4089861d003e049c00e814b1dad007608a89ec802300740089192805301ec052401d804e0634338801d0c52447c6d2877d103e2db45bd80cf052a17f4911814a803b00448c9801d004f017c5f8401d8b7e2fda00bc5bf21950046008800f014a141489e4011801e0294288818d01f627b4587893d06863a0c3b4877300922d72005c37900be2e4c756837900be3042004c671078a420c91a86e50c12010c15b88148007000c00888890006002c042801d09da002432486690c9e11742dd82891b3e365427580168023000c0058085003a00243348011098a11742dd82891b3e365400bc16d0c8d0046060801c8017001400e8009000600446cf8d7505de002c6ca8443002e0a3c3148d331a8201a2005c00301ca00446ba80091b3e009c14782891a660004005843f0eb640fc2c78d9907da342c24c85b70e861c3c23a851f0f0600446ba8d19026a07242a4400b802235d46998003003a0a24000822102b613b4004864d0ca21ac433486af098a4234047810519c2060c09d8b731b1e07a465085e305ba358c036800a804f007427680030cd244642628e53020900760ab8d9c802f002400186490cd20a2409c400980120292005c2b714e1002624e8003094600446ba866b0cd2001414780170b9634cc6ca82890b1e00041ea80690886153c6ce40038042029424e800b000600443358669000a055c2e5858f001231f46498c71003a32242218c8b0b4e16b464b8c751a160f543a18c650e1e024406f848b191e35b463c83071dc50076638801118fa19ac3578491005231940528c37094a1bfc0f490850192342c1858c748013000c0ab8005003a009c6a184491a72209400484c500b20372013c66b0cd2000c0ab80110b96163c00e85ad0b4e002c0158027104a002402a84c500b2013401b8cc6804f001400581570cd619a400185cb0b1e00742d385ad0056112432686af0076354401a8d0b091643742f086ef004d00ae03080111b0e37446ad80d505de02c41ea8743210a32e438780df091601546e58db71ada12646b781190392328200ec005009e014c6ce400b990200b4233800b005a0074001802b0072153c3c186690316147201cc6690072155c818403980221ba400880050072056c203803f088a365201fc057007e36c202bc01100ae35e468a8d8b19ba126c17d810a80af018416786ef007e368c68f8dbb093604c201fc66b0cda035a01cc669007100ae0168669005600e62a7851c805700140058039005a007400180110ca2056c8b5817f02f61ba4203802b1b2a11146d18d7d1b76347c0e78136805719ac6ae8c8c801700b400e8003002219b46978d3508ce0bb4002803f1a76111469c8487092234fc64f849700ae33540158cbf00ba056c0bf800b039e343a02ec6690a3a155c0398d0e80af004469782ed0cd619b40ea815f0016445465f403f80221ba2016c01d0b7600b40018005009e367400280030022014c63e8c8519160bb403384431912121c2488c8f18ca125c01f80d1057a02cc0e7878318d9014e00280110d6219a43578449088e36c46c0849105ca32cc15e814302b602b2027cc711a76111c6a1403b802231f42248d7c805b00b400e403799860f5470440359aa20f54658402d8022000c37440278cd211241678dbb0a020dda00ec66b0cd202e2001c28300050026335888a800700746c98c8100c200446ba80d50cd619b400082eb08be07bc0018005231236542438069088e00246cc80351b3a0ad424b847b028602cc68c81ed03e61ff200ecc81003a19a414180010006116400284491b3a135c07a4003802235d406a8d9f0cd619343248669186236542208002803b004414180170c9219443368d75190200046ca80d500760bac22283ef000a01dc2dd84670de2286c1c58d8f003a18846b188df1bce0dec0768ce103ce05642628ce9020900766ce8c81088a00ec0088d7501aa193c6cc849713aa04a426281c9098e) (ReplayFast.packedGroup 6 0x4634f802716a216fc0088033046e005c75982730bda15ac0b98039009a16d401a800520fa20143e0880d0dce0954006803702de181426591cd14c500de60a84cb17d100ce83e880d0dce201c3ab80231c6a2d9c013806b1485005e01380230ce200b411b833d006e021c51a4011804e16fc0198017002100d62e18026802f009c2f6856b02e62d4434f86710a0213d400b8149101a1b9c01a82370b6a3acc1398039009a298c5f2821917d100e601385b502922034373802304920a5485d8b63148608645b340358292201c3b580270bda15ac0b98b510d3e008c8a6835f068200d402b891c806b009c531808717d1005e0138b19005a005c51a403380460de4109802d8b8600b2013c003004e00ac0a48027003e0062013c003182229a40118b61014a009c0a481132106201c605877b1c1e06f44f84027814a12740134023803e000c0118ac8806308bc4604023803e16d42df80230ad609541d64023803e2b3402e85bf23d62b3a00ec5c30061006e8b1914d15c500660018c1102ba2b244f8824716c1005e11b80868027011405240038026000c02f8149101a1b9c0528b6b238a128c5b340138006017c0a488070abe006c00b863f0f9e02dc002823b0482075c00c86a10a3e1dec3b58811100a0de41a280a50a9601540ae8171003a00cc0118013023e02d429c8c910f0e4acc12387bb02a63062019d04d069203c495b89fa803b0074467402386f202d403a400380321a8400d8023014a01540018c1f03c20572011c00316c9006602f8149001a000c40686e70a6627d40c691a1238a27cc2db89f68007005c12c801902b60084020801700be0524403876b003609140ae8003068e05d2001c01b0bf6017c0a48805200600cc70e804b016e15f43498023081a428c05384bf0006172a019cb6d22420632011c05f0292201480188070ef61f3c00d85fb00462db40c680a10b01008e00b805f0292201c3df8241016e001440687af00360ad428f8481006a00e4225844f0066050c0114039800a029427a853917da07842584035802e017c0a4880d0dce201c3b580ed069200f44fb40239fbe1244739401d823a211200cc01b0042010405280b7002e0d6c02f8149100e1dec349801900460a5401a8481001a057400e803a806b1a4c02f80b70042005c1ad8149101a1b9c403876b0afa172c75185fd0c5614848268b6680470b6c2458f511881006600d85fb06b61a4c1948019046a0b2471f848100462db200cc01b0bf6010a00bc01f00be052400b8acd101a1b9c0108acf238a2b4a00bc021003e00640498095108648bc00b4019803e2b3c01a805f003609140a48805200600e40248019075a12fc0018aa715a641bc8908ab88093052440686e7075a00f612e8661254642fa01cce1d075900d600f805f007a017c00d801f006a2b3c1d185fb12022b4a01ac3a30bf60cc41019175077e0ef4253401b814a128c0248a6f0092006c01c8a89006a292201cc04900be052440686e70c561804539403580b2017c0a488070ed645341208049209a006c3bd87cf100a0de4338803523d600e413d800100a2335c57b80f10259006e020801a80b3006c02f801f009228bc02c803d807a2b3202cc05f21b60522024c01b00be052440387e10ef61f3c05281470092016400f8113159a038c85586010c0617fc11f823910e22b7413d8001156243d473082970e860fc4387811b08ea0d340d2839e80b3017c0a48059100d012602f8149100e051c077805f0292278c40640358ac22374959401b814a007c1d38061003e0e9c02f8149100a400c01a801b047a019c350804900d2290c539824702b901a64c0899312fe263c4c88601000d019e0068a450a6626048908992806b007c02f8149100e1f3c01a90ab00ce2b3201ac01b003e0e9c02f8149100e1f842bf8067159a0eb435080490069019e1d380618bde010e34f80428037007c02f8149100a400c403877b0ed61f3c71285830b0e156c321840d06be2b342f7801b001a14cc4cb8999014226a202ec01f15a501660a380ee80af089402640558bf60112029c1490059000e001821e809f000c03e404d80062cb2024c0031a01011600190ae8087000c2a940238afa049c011805f0085008e0228949121605240118b4d100a031440c8764808b01140818149100a400c0ae81f5224227ea022c15d008a0124568878915a50126826878d0ee220440a48c24808b38843c4876480870f0c71082b31d9900fe02282a8807329fc542906f1511008e0a488110f22201c3b586930046487c774904d24ce04740b588f2806f0cf458c403184a200b601380370ad600b40468027006e15ac018801f005a3acc2fb818d2282201c0a681868063009c00f802d006e15ac75984190bee08c45a88031001a029403d872b00722b4c4fd8b1d03422daa01cd141100a400c01c403b95a627ec88b8b6a80730034052911f0a66063403d8dd513a100c600182551d0e42fc15385a5006212fc260810919dd00de013802d0b6a102c0618805200600dc05280e90a72447c01c818c806f001400f802d004e16d401b803b18262c5c60f8e1916c900ee002801f005a009c2da80370186201c3f0806d014a01ec1638c1914e6446c5b54039819e2db201bc0c3101a1f2c2058b350c3a2b3c60d8c1513ee308c58c89ad0ac6183c8e589470b32)) (q (ReplayFast.packedGroup 5 0x16e42e280e1159e18146aa8aa68037003c001801f014a4aac09386c3001213140ae85b90b8a1724698801b010214846358ed08037000c05280d903ea04542ab8ea48013003c00180a50a6600245f6815d00422fa400f8ac30b722d6c0a28be48033162409f40178b82000a007c0a5001e000a008cdeb1fb200140088fd724023f52006c047001a490a00ac5b90005004e6ee8f03000a3bfa007c54f001d0016223800480231124002400d88860012005c4250009002629c800c800f3edc0094003814a008c00a86a100060154010800b02ba004c1d78007234a009a003c0230012001c00a8003014a004c350805502ba00641a2839b1d0e17f414a923c8013004c00a80210016180405280230d42000c02a801902ba0ebc008811d10461aec33d85390035000e05280030946002a001c009000e00a400e80030032005401180a50022004c0838017022601e40ae4009805200740018019002a157c3008009007e004a00cc01f003100762df800b0b6a02940118629004e170c00e8125000e158c0128539005e16643ed87f51e39009601180a50a72009200ec5fd04ea0072001c003181d00a60018a70804f000c60b402580060812011c0032325007600188348037000c5f5401980062b4200bc003163500560018c248027000c5b44011800627e2005c0031841002600188c6800f3074001c0110012000c2fc85c304a20074003812300623182003c0030b86001400585010b7e16d4011815d000e2d345b38b6b20de2d8a003c00b000616fc2da80090046007c3b280af022a001c4e0400b8022000c01286a30b7e16d42fc80090046004c63482771296250c4a2815d018e2472001c0150006007c0058b130032052200ac0a500220e8c00191910bf6013a004c011002e00a40048011002e0944029880d0f96201c3bd80250d5a16fc2da8005003e1a4c366801b183200542b587e504ee00340fb8295007500566118c1f002a063429c8bec803705740088017004a1ab412885bf0b6a17e4338801b078a1b942fe840b0626339c3f2848d05c9006e00880170b7e1a4c01286cd02ba0ebc0048011002e0944029880d0f9616fc2da800516da14e45b1827716b6183c5b240178006304400b8ae91d7d005e03180108013004403180030b86171c0158003181a2e4c6088ae9029220148018003182219c40118a8d00122d82008c0a5004e16fc0088a7318462dac00b8149100e20343f086e70b6a306488d8c1f02263ffc02d40178022008c013802d04262c72008c0270ce2008c008815d002e044c01682371502006a00bc0270b6a009c2df80168023009c2df8011004e16d400bc40b2459) (q (ReplayFast.packedGroup 4 0x5400980bd00423d3400680108027344c8d5400580460a042564001817a005421f8001001a0014009809b0021004e00280e5004212b400a843f017a00040068017003e00446ae80ff03ce00aa008cfd51f760f3c7b24005817a083c000802f25ae02f49218015087e011c002800d002e37840998011098e26846ed401197ca1f244a7400185220a1c00a843f005e02f410792d71bc20044009800106f624648878916805f008400d400380060292016c00913e5006629380192521000e0cc800280574b34001402990fa000a013cdcd00050096286800280471a1c001400f801e057200ec00f0785006e00489f6801727c4004c0030036002400385c9000613142dc8c190016003c21f83c30241001e00780030012057400d801f0b8217142e485b9003a001c58c8b15028a2b8a003c00f0006002400d801f0b8217142e485b9003a05740d7800f0006001c2e285c102ba002400d801f0b9216e400e81c3037a34445b34007801e000c004801b003e17042e285c90b7200740ae802325de41b400381c302c1008e1da800b1e5e18140448741103a207c83880650ed61f6c83683491be2045c2ae8110803b003c0ae8a97159e2b2c564800b1e5e1574949401b8006003c00f800902ba0294955801b15a6242c33d81f5001e000c00f8ad302ba) (ReplayFast.packedGroup 2 0x42029400b8015005200040128003000e002c016801b06464a52001c00913f5000605b8003001e007405e8017002a008400f8001004600a401380db0d561a8c006901d1aba00140a884ad01ca00640ca400d8002009c35580210052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33462 : (runProg 6 (evenMask 217) (s33462,get4 s33462 0) p33462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u103 := (R u111 (R u104 (R u71 Z2012 71) 104) 111)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s33462 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,(R Z5023 u78 78),Z780,Z780⟩,⟨(R u65 Z1698 65),(R (R Z5770 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2827,Z6886,Z2827,Z2827⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R Z4383 u42 42) u93 93) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),Z5304,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1905 102),(R (R Z5990 u28 28) u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z3033 57),Z7016,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4775,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z5444 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2262,(R (R Z6256 u28 28) u92 92),Z2262,Z2262⟩,⟨Z3376,(R (R Z7251 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z581,(R Z4924 u78 78),Z581,Z581⟩,⟨(R Z1365 u28 28),(R Z5582 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6506,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3596,(R (R Z7522 u28 28) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R Z5055 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R (R Z5786 u42 42) u106 106),Z1765,Z1765⟩,⟨(R Z2874 u103 103),Z6921,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R Z270 u38 38),Z4494,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1047,(R Z5326 u127 127),Z1047,Z1047⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6048,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7070,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z480,(R Z4820 u93 93),Z480,Z480⟩,⟨(R Z1204 u20 20),Z5476,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 Z2300 46),Z6320,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3427,Z7316,Z3427,Z3427⟩⟩,⟨⟨Z609,(R Z4945 u78 78),Z609,Z609⟩,⟨(R u126 Z1539 126),Z5629,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 Z2640 116),(R (R Z6568 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3642,Z7597,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4056 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z884,(R Z5223 u93 93),Z884,Z884⟩,⟨Z1818,Z5832,Z1818,Z1818⟩,⟨(R u57 Z2945 57),Z6940,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4576 u42 42) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5362 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z6116,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3301 126),Z7114,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z522,(R (R Z4862 u42 42) u106 106),Z522,Z522⟩,⟨Z1235,(R Z5513 u93 93),Z1235,Z1235⟩,⟨(R (R u111 (R Z2448 u103 103) 111) u127 127),Z6380,(R (R u111 (R Z2448 u103 103) 111) u127 127),(R (R u111 (R Z2448 u103 103) 111) u127 127)⟩,⟨Z3498,Z7384,Z3498,Z3498⟩⟩,⟨⟨Z663,(R (R (R (R Z4969 u42 42) u78 78) u93 93) u106 106),Z663,Z663⟩,⟨(R Z1600 u93 93),(R (R Z5665 u42 42) u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6632,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3716,(R (R Z7696 u28 28) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4240,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5257 u127 127),Z917,Z917⟩,⟨(R u104 Z1857 104),(R Z5871 u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2961 121),(R (R Z6982 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4648 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1126,(R Z5419 u93 93),Z1126,Z1126⟩,⟨(R u111 Z2226 111),(R (R Z6194 u28 28) u92 92),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3327,Z7169,Z3327,Z3327⟩⟩,⟨⟨Z550,Z4886,Z550,Z550⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5545 u42 42) u93 93) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2515 57),Z6452,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,Z7443,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R Z4994 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1653 u92 92),(R (R Z5754 u42 42) u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2766,(R (R Z6783 u28 28) u92 92),Z2766,Z2766⟩,⟨Z3803,(R (R Z7744 u28 28) u92 92),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z791,(R Z5038 u78 78),Z791,Z791⟩,⟨(R u65 Z1704 65),(R (R Z5774 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2834,(R (R Z6891 u28 28) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4406 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5309 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5998,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u121 Z3048 121),Z7054,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4785 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),Z5452,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2277,Z6272,Z2277,Z2277⟩,⟨Z3385,Z7274,Z3385,Z3385⟩⟩,⟨⟨Z590,(R Z4929 u78 78),Z590,Z590⟩,⟨(R Z1388 u92 92),Z5594,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u116 Z2589 116),Z6520,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3614,Z7531,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3974 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z5196,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5809,Z1787,Z1787⟩,⟨Z2878,Z6925,Z2878,Z2878⟩⟩,⟨⟨(R Z294 u78 78),(R Z4510 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1062,(R Z5331 u93 93),Z1062,Z1062⟩,⟨(R u104 Z2074 104),Z6060,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3200 126),Z7074,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4828 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1209 84),Z5484,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u111 Z2332 111),Z6348,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3441,Z7336,Z3441,Z3441⟩⟩,⟨⟨Z621,(R (R Z4951 u78 78) u127 127),Z621,Z621⟩,⟨Z1553,(R Z5637 u127 127),Z1553,Z1553⟩,⟨(R u116 Z2646 116),Z6580,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3649,Z7617,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4083 u42 42) u78 78) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),(R Z5231 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1833,(R Z5837 u127 127),Z1833,Z1833⟩,⟨(R u121 Z2949 121),Z6947,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4582 u42 42) u106 106),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1104,(R (R Z5376 u42 42) u106 106),Z1104,Z1104⟩,⟨Z2204,Z6128,Z2204,Z2204⟩,⟨(R u126 Z3305 126),Z7124,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z529,(R (R Z4866 u42 42) u106 106),Z529,Z529⟩,⟨(R u57 Z1245 57),(R Z5518 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u111 (R Z2453 u103 103) 111) u127 127),Z6408,(R (R u111 (R Z2453 u103 103) 111) u127 127),(R (R u111 (R Z2453 u103 103) 111) u127 127)⟩,⟨Z3505,Z7403,Z3505,Z3505⟩⟩,⟨⟨Z705,(R (R Z4976 u78 78) u93 93),Z705,Z705⟩,⟨(R Z1604 u127 127),(R (R Z5669 u42 42) u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6652,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3749,Z7705,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4265,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5271 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1862 104),Z5964,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4724,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1132 7),(R Z5425 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u111 Z2234 111),Z6206,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3337,Z7184,Z3337,Z3337⟩⟩,⟨⟨Z557,Z4891,Z557,Z557⟩,⟨Z1320,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1320,Z1320⟩,⟨(R u57 Z2524 57),Z6464,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,(R (R Z7449 u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5001 u78 78) u127 127),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1657 u92 92),(R (R Z5758 u42 42) u106 106),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2771,(R (R Z6829 u28 28) u92 92),Z2771,Z2771⟩,⟨Z3818,(R (R Z7755 u28 28) u92 92),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z803,(R Z5042 u78 78),Z803,Z803⟩,⟨Z1728,(R (R (R Z5778 u42 42) u106 106) u127 127),Z1728,Z1728⟩,⟨Z2839,Z6895,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4430 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5313 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6008,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3069 u127 127),(R (R Z7058 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z443,(R (R Z4803 u42 42) u106 106),Z443,Z443⟩,⟨Z1177,(R (R Z5466 u42 42) u106 106),Z1177,Z1177⟩,⟨Z2287,Z6300,Z2287,Z2287⟩,⟨Z3412,(R (R Z7297 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R Z596 u92 92),(R Z4934 u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1392 u92 92),(R (R Z5610 u42 42) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2625,(R (R Z6536 u28 28) u92 92),Z2625,Z2625⟩,⟨Z3619,(R (R Z7578 u28 28) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4010 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z5208 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5818,Z1791,Z1791⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6932,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4556 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1074 u93 93),(R (R Z5339 u93 93) u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2095 57),Z6070,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),Z7083,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z503,(R Z4837 u127 127),Z503,Z503⟩,⟨(R u84 Z1219 84),Z5491,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6360,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3469,(R (R Z7356 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4956 u42 42) u78 78) u106 106),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1558,Z5644,Z1558,Z1558⟩,⟨Z2665,Z6602,Z2665,Z2665⟩,⟨Z3661,(R (R Z7648 u28 28) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4100 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),(R (R Z5237 u42 42) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1845 104),(R Z5851 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2953 121),Z6952,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4586 u42 42) u106 106) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1110,(R (R Z5380 u42 42) u106 106),Z1110,Z1110⟩,⟨(R u111 Z2216 111),Z6172,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3318,(R (R Z7130 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z540,Z4872,Z540,Z540⟩,⟨(R u121 Z1270 121),(R Z5524 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2487 111),Z6418,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3522,Z7410,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4981 u42 42) u78 78) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5675,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6698,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3778,Z7719,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z141,(R Z4309 u127 127),Z141,Z141⟩,⟨(R u84 Z944 84),(R (R Z5275 u42 42) u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1885,Z5974,Z1885,Z1885⟩,⟨(R u57 Z3019 57),(R (R Z6994 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4739 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),Z5431,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z6232,Z2248,Z2248⟩,⟨Z3352,(R (R Z7217 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z569 u28 28),(R Z4897 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1337 u92 92),(R Z5562 u93 93),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u121 Z2544 121),Z6480,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,Z7464,Z3570,Z3570⟩⟩,⟨⟨Z762,(R (R (R Z5015 u42 42) u78 78) u106 106),Z762,Z762⟩,⟨(R u1 Z1666 1),(R (R Z5762 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2807 126),(R (R Z6842 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3826,Z7775,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z807 u78 78),(R Z5048 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u102 Z1744 102),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2855,Z6910,Z2855,Z2855⟩⟩,⟨⟨Z247,(R (R Z4473 u42 42) u106 106),Z247,Z247⟩,⟨Z1038,Z5318,Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z6028,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7064,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4812 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1197,(R (R Z5470 u42 42) u106 106),Z1197,Z1197⟩,⟨(R Z2292 u106 106),(R (R Z6310 u28 28) u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3418,Z7303,Z3418,Z3418⟩⟩,⟨⟨Z602,(R Z4939 u78 78),Z602,Z602⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5614 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),(R (R Z6546 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3635,(R (R Z7590 u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z871,Z5218,Z871,Z871⟩,⟨(R Z1813 u103 103),Z5826,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 (R u104 Z2921 104) 116),(R (R Z6936 u28 28) u92 92),(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4566 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z5347,Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z6086,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7096,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z517,(R Z4848 u127 127),Z517,Z517⟩,⟨(R u84 Z1225 84),(R Z5507 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u111 Z2428 111),Z6370,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3488,Z7366,Z3488,Z3488⟩⟩,⟨⟨(R u46 Z656 46),(R Z4964 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1574,(R Z5651 u127 127),Z1574,Z1574⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6616,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3670,(R (R Z7688 u28 28) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4120 u78 78) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,(R Z5246 u127 127),Z908,Z908⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5865 u127 127),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u121 Z2957 121),(R (R Z6961 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4630,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1121,Z5395,Z1121,Z1121⟩,⟨(R u111 Z2222 111),Z6184,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3322,Z7141,Z3322,Z3322⟩⟩,⟨⟨Z545,Z4879,Z545,Z545⟩,⟨(R Z1282 u93 93),(R (R Z5531 u93 93) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u104 Z2500 104),Z6428,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3530,Z7423,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z736 71),(R Z4987 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1634,Z5702,Z1634,Z1634⟩,⟨Z2751,Z6744,Z2751,Z2751⟩,⟨Z3786,(R (R Z7737 u28 28) u92 92),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4322,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z950 84),(R Z5291 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1895 u38 38),Z5982,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3029 57),Z7001,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4747 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1148 7),Z5436,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,Z6244,Z2252,Z2252⟩,⟨Z3359,Z7244,Z3359,Z3359⟩⟩,⟨⟨Z574,(R Z4903 u127 127),Z574,Z574⟩,⟨Z1341,(R Z5577 u93 93),Z1341,Z1341⟩,⟨(R u121 Z2551 121),Z6498,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,Z7508,Z3589,Z3589⟩⟩,⟨⟨Z774,(R (R (R Z5019 u42 42) u78 78) u106 106),Z774,Z774⟩,⟨(R u65 Z1689 65),(R (R Z5766 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2816 126),Z6849,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z783,(R Z5031 u78 78),Z783,Z783⟩,⟨(R u65 Z1700 65),(R (R Z5771 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2828,Z6888,Z2828,Z2828⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5306 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1914,(R (R Z5992 u28 28) u92 92),Z1914,Z1914⟩,⟨(R u57 Z3034 57),Z7026,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4778,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),Z5446,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2264 u42 42),Z6260,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3378,(R (R Z7253 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z583,(R Z4925 u78 78),Z583,Z583⟩,⟨Z1379,(R (R Z5583 u93 93) u127 127),Z1379,Z1379⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6508,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3609,(R (R Z7523 u28 28) u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R Z5056 u78 78) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R (R (R Z5787 u42 42) u106 106) u127 127),Z1771,Z1771⟩,⟨(R (R Z2875 u103 103) u127 127),(R (R Z6922 u28 28) u92 92),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4498,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1049,(R Z5327 u93 93),Z1049,Z1049⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6050,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u126 Z3195 126),Z7071,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4822 u93 93),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1205 u20 20),Z5479,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2302 46),Z6324,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3428,(R (R Z7322 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z615,(R Z4947 u78 78),Z615,Z615⟩,⟨(R u126 Z1541 126),(R Z5631 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2642 116),Z6570,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3644,Z7601,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4060 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5225 u42 42) u93 93) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1820,Z5833,Z1820,Z1820⟩,⟨(R u57 Z2946 57),Z6942,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4579 u42 42) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5373 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2131 u106 106),Z6118,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3302 126),Z7120,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z523,(R (R Z4863 u42 42) u106 106),Z523,Z523⟩,⟨(R u57 Z1239 57),(R Z5515 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 (R Z2449 u103 103) 111),Z6386,(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,⟨Z3500,Z7394,Z3500,Z3500⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4971 u78 78) u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5666 u42 42) u106 106),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6638,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3719,Z7697,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4244,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,(R (R Z5268 u42 42) u106 106),Z932,Z932⟩,⟨(R u116 Z1858 116),(R Z5872 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2962 121),Z6983,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4654,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1127,(R (R (R Z5421 u42 42) u93 93) u106 106),Z1127,Z1127⟩,⟨(R u111 Z2228 111),(R (R Z6196 u28 28) u92 92),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3328,Z7173,Z3328,Z3328⟩⟩,⟨⟨Z551,(R Z4888 u127 127),Z551,Z551⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5546 u42 42) u93 93) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2518 57),(R (R Z6454 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R (R Z7444 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4995 u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1654 u92 92),(R (R Z5755 u42 42) u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2767,(R (R Z6796 u28 28) u92 92),Z2767,Z2767⟩,⟨Z3805,(R (R Z7747 u28 28) u92 92),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z794,(R Z5039 u78 78),Z794,Z794⟩,⟨Z1706,(R (R Z5775 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2836,Z6892,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4408 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),Z5310,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6002,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z3058 121),Z7055,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,(R (R Z4789 u42 42) u106 106),Z436,Z436⟩,⟨(R u71 Z1172 71),(R Z5453 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2278,Z6290,Z2278,Z2278⟩,⟨Z3386,Z7293,Z3386,Z3386⟩⟩,⟨⟨(R Z593 u92 92),(R Z4930 u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1389 u92 92),(R Z5597 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u116 Z2602 116),Z6530,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3615,Z7535,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R Z5198 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5810 u127 127),Z1788,Z1788⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6926,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4553 u42 42) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1070 u93 93),(R Z5332 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z2076 104),(R (R Z6062 u28 28) u92 92),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3201 126),Z7075,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4832,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1212,Z5485,Z1212,Z1212⟩,⟨(R u111 Z2334 111),Z6352,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3443,Z7339,Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R Z4952 u78 78) u93 93),Z625,Z625⟩,⟨Z1554,Z5640,Z1554,Z1554⟩,⟨(R u116 Z2647 116),Z6588,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3651,Z7634,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4084 u42 42) u78 78) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z899,(R Z5232 u93 93),Z899,Z899⟩,⟨(R (R Z1839 u40 40) u52 52),Z5841,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2950 121),(R (R Z6949 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z334,(R (R Z4583 u42 42) u106 106),Z334,Z334⟩,⟨Z1105,(R (R Z5377 u42 42) u106 106),Z1105,Z1105⟩,⟨(R Z2210 u47 47),(R (R Z6130 u28 28) u92 92),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 Z3306 126),Z7127,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z531,(R (R (R Z4867 u42 42) u106 106) u127 127),Z531,Z531⟩,⟨(R u57 Z1248 57),(R Z5519 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R (R Z6410 u28 28) u92 92),Z2454,Z2454⟩,⟨Z3517,Z7404,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4977 u78 78) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5670 u42 42) u106 106),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2713 116),Z6658,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3756,Z7708,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4274 u42 42) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z5272 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5968,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6991,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4732 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1135 7),(R Z5427 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2239,Z6208,Z2239,Z2239⟩,⟨Z3339,(R (R Z7192 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z559,(R Z4893 u127 127),Z559,Z559⟩,⟨Z1322,(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),Z1322,Z1322⟩,⟨(R u121 Z2538 121),Z6468,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R (R Z7452 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z758,(R (R (R Z5012 u42 42) u78 78) u106 106),Z758,Z758⟩,⟨(R Z1658 u92 92),(R (R Z5759 u42 42) u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u126 Z2800 126),(R (R Z6839 u28 28) u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3821,(R (R Z7765 u28 28) u92 92),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,(R Z5044 u78 78),Z804,Z804⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5779 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2848,Z6897,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4431 u42 42) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5314,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6014,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3071,Z7059,Z3071,Z3071⟩⟩,⟨⟨Z446,Z4804,Z446,Z446⟩,⟨Z1182,(R (R Z5467 u42 42) u106 106),Z1182,Z1182⟩,⟨(R Z2289 u106 106),Z6304,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3413,Z7298,Z3413,Z3413⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4936 u78 78) u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1393,(R (R Z5611 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2626,(R (R Z6538 u28 28) u92 92),Z2626,Z2626⟩,⟨Z3620,Z7581,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4011 u42 42) u106 106),Z35,Z35⟩,⟨(R u65 Z856 65),Z5209,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1793,Z5819,Z1793,Z1793⟩,⟨(R u116 Z2911 116),Z6933,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4560 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1075 u93 93),Z5340,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2097 57),Z6074,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),Z7084,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z512,(R (R Z4839 u42 42) u106 106),Z512,Z512⟩,⟨(R u84 Z1220 84),(R Z5498 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6362 u28 28) u92 92),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3470,(R (R Z7358 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u93 93),(R Z4958 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1559,Z5647,Z1559,Z1559⟩,⟨(R u116 Z2695 116),Z6604,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3663,(R (R Z7651 u28 28) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4104 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z5242,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1846,(R Z5859 u127 127),Z1846,Z1846⟩,⟨(R u121 Z2954 121),Z6955,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4587 u42 42) u106 106) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R (R (R Z5381 u42 42) u106 106) u127 127),Z1114,Z1114⟩,⟨Z2217,Z6176,Z2217,Z2217⟩,⟨Z3319,(R (R Z7131 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z541,Z4873,Z541,Z541⟩,⟨(R u121 Z1271 121),(R Z5527 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 (R u104 Z2488 104) 111),Z6420,(R u111 (R u104 Z2488 104) 111),(R u111 (R u104 Z2488 104) 111)⟩,⟨Z3524,Z7412,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R Z4984 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5698,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6700,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3780,Z7729,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4313 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1888,Z5976,Z1888,Z1888⟩,⟨(R u57 Z3020 57),(R (R Z6995 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4741 u42 42) u78 78) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1143 7),(R (R Z5433 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,Z6236,Z2249,Z2249⟩,⟨Z3353,(R (R Z7228 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R Z570 u28 28),Z4899,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1338 u92 92),(R (R Z5565 u93 93) u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u121 Z2547 121),Z6492,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z7475,Z3572,Z3572⟩⟩,⟨⟨Z764,(R (R (R Z5016 u42 42) u78 78) u106 106),Z764,Z764⟩,⟨(R u1 Z1668 1),(R (R Z5763 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6844 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3827,Z7778,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z808 u78 78),(R (R Z5050 u78 78) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u102 Z1750 102),(R (R Z5783 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2864,Z6917,Z2864,Z2864⟩⟩,⟨⟨Z259,(R (R Z4474 u42 42) u106 106),Z259,Z259⟩,⟨Z1041,Z5319,Z1041,Z1041⟩,⟨(R u7 Z1996 7),Z6040,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7067,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4813 u93 93),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1198,(R (R Z5471 u42 42) u106 106),Z1198,Z1198⟩,⟨Z2293,(R (R Z6312 u28 28) u92 92),Z2293,Z2293⟩,⟨Z3422,Z7308,Z3422,Z3422⟩⟩,⟨⟨Z603,(R Z4940 u78 78),Z603,Z603⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5615 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),(R (R Z6548 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3637,(R (R Z7591 u28 28) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4030,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z5220,Z873,Z873⟩,⟨(R Z1814 u103 103),Z5828,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6937,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4570 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,(R Z5351 u127 127),Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z6098,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7097 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4859 u42 42) u106 106),Z518,Z518⟩,⟨(R u84 Z1226 84),(R Z5508 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u111 Z2431 111),Z6374,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3491,Z7370,Z3491,Z3491⟩⟩,⟨⟨Z657,(R (R Z4965 u78 78) u127 127),Z657,Z657⟩,⟨Z1579,(R Z5652 u127 127),Z1579,Z1579⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6626,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3699,(R (R Z7689 u28 28) u92 92),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4208,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,(R (R Z5248 u42 42) u106 106),Z909,Z909⟩,⟨(R u104 Z1851 104),Z5866,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2958 121),Z6971,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4632,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1123,(R Z5396 u127 127),Z1123,Z1123⟩,⟨Z2223,Z6188,Z2223,Z2223⟩,⟨Z3323,Z7148,Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z4882 u127 127),Z546,Z546⟩,⟨Z1288,(R (R (R Z5542 u42 42) u93 93) u106 106),Z1288,Z1288⟩,⟨Z2507,Z6434,Z2507,Z2507⟩,⟨Z3531,Z7430,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z739 71),(R Z4988 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1635,(R Z5704 u127 127),Z1635,Z1635⟩,⟨Z2757,Z6749,Z2757,Z2757⟩,⟨Z3787,(R (R Z7740 u28 28) u92 92),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4331 u42 42) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z952 84),Z5293,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨(R u57 Z3030 57),Z7002,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4748 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z5437,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,Z6248,Z2259,Z2259⟩,⟨Z3372,(R (R Z7248 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z576,(R Z4921 u78 78),Z576,Z576⟩,⟨Z1358,(R Z5578 u93 93),Z1358,Z1358⟩,⟨Z2556,Z6500,Z2556,Z2556⟩,⟨Z3591,Z7513,Z3591,Z3591⟩⟩,⟨⟨Z775,(R (R (R (R Z5020 u42 42) u78 78) u106 106) u127 127),Z775,Z775⟩,⟨(R u65 Z1692 65),(R (R (R Z5767 u42 42) u106 106) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6852,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z784,(R Z5036 u78 78),Z784,Z784⟩,⟨(R u65 Z1701 65),(R (R Z5772 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2830,Z6889,Z2830,Z2830⟩⟩,⟨⟨(R u84 Z187 84),(R Z4390 u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1002 84),Z5307,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1923 u103 103),Z5994,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z3046 121),(R (R Z7043 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4779,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5449,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2274,Z6266,Z2274,Z2274⟩,⟨Z3382,(R (R Z7256 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z585,(R (R (R Z4927 u42 42) u78 78) u106 106),Z585,Z585⟩,⟨Z1384,(R (R Z5586 u93 93) u127 127),Z1384,Z1384⟩,⟨(R (R Z2585 u54 54) u58 58),Z6512,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3610,(R (R Z7527 u28 28) u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3895,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z5193,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R (R (R Z5788 u42 42) u106 106) u127 127),Z1773,Z1773⟩,⟨(R (R Z2876 u103 103) u127 127),Z6923,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4500,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1050,(R Z5328 u93 93),Z1050,Z1050⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6052,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u126 Z3197 126),(R (R Z7072 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4824 u93 93),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1206,(R Z5480 u127 127),Z1206,Z1206⟩,⟨(R u46 Z2304 46),Z6328,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3430,Z7325,Z3430,Z3430⟩⟩,⟨⟨Z618,(R Z4949 u78 78),Z618,Z618⟩,⟨(R u126 Z1544 126),Z5632,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2644 116),Z6572,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3645,Z7604,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4081 u42 42) u78 78) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z891 84),(R Z5227 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,(R Z5834 u127 127),Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z6945,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4580 u42 42) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5374 u42 42) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,⟨(R u126 Z3303 126),Z7121,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z525,(R (R Z4864 u42 42) u106 106),Z525,Z525⟩,⟨(R u57 Z1242 57),(R Z5516 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u111 (R Z2451 u103 103) 111) u127 127),Z6400,(R (R u111 (R Z2451 u103 103) 111) u127 127),(R (R u111 (R Z2451 u103 103) 111) u127 127)⟩,⟨Z3501,Z7398,Z3501,Z3501⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4972 u78 78) u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5667 u42 42) u106 106),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6640,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3729,Z7701,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R (R Z5269 u42 42) u106 106),Z935,Z935⟩,⟨(R u116 Z1860 116),Z5954,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2963 121),Z6985,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4712,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1128,(R Z5423 u93 93),Z1128,Z1128⟩,⟨Z2230,Z6200,Z2230,Z2230⟩,⟨Z3333,Z7179,Z3333,Z3333⟩⟩,⟨⟨Z553,Z4889,Z553,Z553⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5547 u42 42) u93 93) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2521 57),(R (R Z6456 u28 28) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3548,(R (R Z7445 u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),(R Z4997 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1655 u92 92),(R (R Z5756 u42 42) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2769,(R (R Z6808 u28 28) u92 92),Z2769,Z2769⟩,⟨Z3806,(R (R Z7750 u28 28) u92 92),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z801,(R Z5040 u78 78),Z801,Z801⟩,⟨Z1712,(R (R Z5776 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2837,Z6893,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4412 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5311 u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u102 Z1957 102),Z6004,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3059 121),Z7056,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R Z4799 u93 93),Z440,Z440⟩,⟨(R u71 Z1174 71),(R (R Z5464 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2285,Z6292,Z2285,Z2285⟩,⟨Z3388,Z7295,Z3388,Z3388⟩⟩,⟨⟨Z594,(R Z4932 u78 78),Z594,Z594⟩,⟨(R Z1390 u92 92),(R (R Z5608 u42 42) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2611,Z6532,Z2611,Z2611⟩,⟨Z3616,Z7538,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3996 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z5205,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,(R Z5815 u127 127),Z1789,Z1789⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6928,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4554 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,(R Z5335 u93 93),Z1072,Z1072⟩,⟨(R u104 (R Z2081 u103 103) 104),(R (R Z6064 u28 28) u92 92),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u126 Z3203 126),Z7078,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4834,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u84 Z1213 84),Z5486,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u111 Z2336 111),Z6356,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3445,Z7349,Z3445,Z3445⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4953 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1555,(R Z5642 u127 127),Z1555,Z1555⟩,⟨(R u116 Z2649 116),Z6598,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3653,Z7639,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4092 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),(R (R Z5234 u93 93) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5844,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u121 Z2951 121),Z6950,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4584 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1107,(R (R Z5378 u42 42) u106 106),Z1107,Z1107⟩,⟨(R Z2212 u47 47),(R (R Z6132 u28 28) u92 92),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3315 u127 127),(R (R Z7128 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z535,Z4869,Z535,Z535⟩,⟨(R u57 Z1254 57),(R (R Z5520 u93 93) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2467 46),(R (R Z6412 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3519,Z7405,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1606,Z1606⟩,⟨Z2719,Z6660,Z2719,Z2719⟩,⟨Z3775,Z7712,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4275 u42 42) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5273 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 Z1864 116),Z5970,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6992 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z387,(R Z4734 u78 78),Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5429 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨Z3341,Z7193,Z3341,Z3341⟩⟩,⟨⟨Z561,Z4894,Z561,Z561⟩,⟨Z1331,(R Z5559 u93 93),Z1331,Z1331⟩,⟨(R u121 Z2541 121),Z6472,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z7453,Z3566,Z3566⟩⟩,⟨⟨Z759,(R (R (R Z5013 u42 42) u78 78) u106 106),Z759,Z759⟩,⟨Z1659,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2803 126),(R (R Z6840 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3823,Z7769,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z805 u78 78),(R (R Z5046 u78 78) u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1735 u38 38),(R (R Z5780 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2850,Z6900,Z2850,Z2850⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4432 u42 42) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5315,Z1023,Z1023⟩,⟨(R (R u102 Z1975 102) u110 110),Z6016,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7060,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z452,Z4807,Z452,Z452⟩,⟨Z1191,(R (R Z5468 u42 42) u106 106),Z1191,Z1191⟩,⟨(R Z2290 u106 106),Z6306,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3415,Z7299,Z3415,Z3415⟩⟩,⟨⟨(R Z598 u92 92),(R Z4937 u78 78),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1461,(R (R Z5612 u42 42) u106 106),Z1461,Z1461⟩,⟨Z2631,(R (R Z6542 u28 28) u92 92),Z2631,Z2631⟩,⟨Z3632,(R (R Z7588 u28 28) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4012 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R (R Z5212 u42 42) u106 106),Z859,Z859⟩,⟨Z1799,Z5820,Z1799,Z1799⟩,⟨(R u104 Z2914 104),Z6934,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4562 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R (R Z5342 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u57 Z2099 57),Z6076,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7085 u28 28) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z514,Z4840,Z514,Z514⟩,⟨(R u84 Z1221 84),(R Z5502 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6366,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3471,(R (R Z7361 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨Z653,(R Z4959 u78 78),Z653,Z653⟩,⟨Z1560,Z5648,Z1560,Z1560⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6608,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3665,Z7652,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4112 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z5243,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1847 116),(R Z5861 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2955 121),Z6958,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4588 u42 42) u106 106) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1116,(R Z5389 u127 127),Z1116,Z1116⟩,⟨Z2219,Z6178,Z2219,Z2219⟩,⟨Z3320,(R (R Z7133 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z543,Z4874,Z543,Z543⟩,⟨(R u121 Z1276 121),(R Z5529 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 (R u104 Z2489 104) 111),Z6422,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,⟨Z3525,(R (R Z7413 u28 28) u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z722 7),(R Z4985 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5699,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6721 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3783,(R (R Z7733 u28 28) u92 92),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z163,(R Z4314 u93 93),Z163,Z163⟩,⟨(R u84 Z947 84),Z5287,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1893 u38 38),Z5978,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3021 57),(R (R Z6997 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4745 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5434,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,Z6240,Z2250,Z2250⟩,⟨Z3355,(R (R Z7238 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z571 u28 28),(R Z4900 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1339,(R Z5573 u93 93),Z1339,Z1339⟩,⟨(R u121 Z2548 121),(R (R Z6494 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z7485,Z3575,Z3575⟩⟩,⟨⟨Z770,(R (R (R Z5017 u42 42) u78 78) u106 106),Z770,Z770⟩,⟨(R u1 Z1672 1),(R (R Z5764 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),(R (R Z6847 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3828,Z7781,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z810 u78 78),(R Z5052 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u102 Z1757 102),(R (R Z5784 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6918,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z268,Z4490,Z268,Z268⟩,⟨Z1044,Z5321,Z1044,Z1044⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6044,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z3120 u92 92),Z7068,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z465 u42 42),(R (R (R Z4816 u42 42) u93 93) u106 106),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1202,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1202,Z1202⟩,⟨(R Z2294 u106 106),Z6316,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3424,Z7309,Z3424,Z3424⟩⟩,⟨⟨Z605,(R (R (R Z4942 u42 42) u78 78) u106 106),Z605,Z605⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5616 u42 42) u106 106) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2637 u52 52),(R (R Z6554 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3639,(R (R Z7593 u28 28) u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,(R Z5221 u127 127),Z882,Z882⟩,⟨Z1815,Z5829,Z1815,Z1815⟩,⟨(R u57 Z2939 57),Z6938,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4571 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R (R Z5353 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z6100,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7103,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4860 u42 42) u106 106),Z519,Z519⟩,⟨(R u84 Z1227 84),(R Z5509 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u111 Z2434 111),Z6376,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3495,Z7377,Z3495,Z3495⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4966 u78 78) u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1584,(R (R Z5663 u42 42) u106 106),Z1584,Z1584⟩,⟨(R u116 Z2703 116),Z6628,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3703,(R (R Z7690 u28 28) u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4216 u42 42) u106 106),Z87,Z87⟩,⟨Z910,Z5253,Z910,Z910⟩,⟨(R u116 Z1854 116),(R Z5868 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2959 121),(R (R Z6972 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4634,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1124,(R Z5411 u127 127),Z1124,Z1124⟩,⟨Z2224,Z6190,Z2224,Z2224⟩,⟨Z3325,Z7154,Z3325,Z3325⟩⟩,⟨⟨Z547,Z4883,Z547,Z547⟩,⟨Z1296,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1296,Z1296⟩,⟨(R u57 Z2509 57),Z6436,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z7437,Z3534,Z3534⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4990 u78 78) u127 127),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1640,(R Z5706 u127 127),Z1640,Z1640⟩,⟨Z2758,(R (R Z6754 u28 28) u92 92),Z2758,Z2758⟩,⟨Z3789,(R (R Z7741 u28 28) u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4332 u42 42) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z969,(R Z5302 u127 127),Z969,Z969⟩,⟨(R u102 Z1902 102),Z5986,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3031 57),Z7005,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4750 u78 78) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5439,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2260,Z6252,Z2260,Z2260⟩,⟨Z3373,(R (R Z7249 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z577,(R Z4922 u78 78),Z577,Z577⟩,⟨(R Z1363 u28 28),(R (R Z5580 u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3593,Z7515,Z3593,Z3593⟩⟩,⟨⟨Z777,(R Z5021 u78 78),Z777,Z777⟩,⟨(R u65 Z1694 65),(R (R Z5768 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z6855,Z2825,Z2825⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,(R Z5037 u78 78),Z790,Z790⟩,⟨(R u65 Z1703 65),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2833,Z6890,Z2833,Z2833⟩⟩,⟨⟨Z189,(R Z4392 u93 93),Z189,Z189⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5308,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5996,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z3047 121),Z7049,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4782,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),Z5450,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2275,Z6268,Z2275,Z2275⟩,⟨Z3384,Z7261,Z3384,Z3384⟩⟩,⟨⟨Z587,(R Z4928 u78 78),Z587,Z587⟩,⟨Z1386,(R (R Z5588 u42 42) u106 106),Z1386,Z1386⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6518,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3613,(R (R Z7530 u28 28) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3898 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z830 1),(R Z5194 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1782,(R Z5806 u127 127),Z1782,Z1782⟩,⟨(R (R Z2877 u103 103) u127 127),Z6924,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4502,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1056,(R (R (R Z5330 u42 42) u93 93) u106 106),Z1056,Z1056⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6056,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u126 Z3199 126),Z7073,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z4825 u93 93) u127 127),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R Z1207 u20 20),Z5483,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2313,Z6336,Z2313,Z2313⟩,⟨Z3437,Z7328,Z3437,Z3437⟩⟩,⟨⟨Z620,(R Z4950 u78 78),Z620,Z620⟩,⟨(R (R Z1547 u78 78) u93 93),Z5634,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u116 Z2645 116),Z6576,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3647,Z7612,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4082 u42 42) u78 78) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z892 84),(R Z5230 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,(R Z5836 u127 127),Z1827,Z1827⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6946,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4581 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R (R Z5375 u42 42) u106 106),Z1103,Z1103⟩,⟨Z2198,Z6126,Z2198,Z2198⟩,⟨(R u126 Z3304 126),Z7122,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z526,(R (R Z4865 u42 42) u106 106),Z526,Z526⟩,⟨(R u57 Z1244 57),(R Z5517 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u111 (R Z2452 u103 103) 111) u127 127),Z6404,(R (R u111 (R Z2452 u103 103) 111) u127 127),(R (R u111 (R Z2452 u103 103) 111) u127 127)⟩,⟨Z3503,Z7399,Z3503,Z3503⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4973 u78 78) u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5668 u42 42) u106 106),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6650,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3742,Z7704,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4252 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5270 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5956,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u121 Z2964 121),Z6986,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4716,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,(R Z5424 u93 93),Z1129,Z1129⟩,⟨(R u111 Z2233 111),Z6204,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3335,Z7181,Z3335,Z3335⟩⟩,⟨⟨Z555,Z4890,Z555,Z555⟩,⟨Z1319,(R (R (R Z5548 u42 42) u93 93) u106 106),Z1319,Z1319⟩,⟨(R u57 Z2522 57),Z6460,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,(R (R Z7446 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4998 u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1656,(R (R Z5757 u42 42) u106 106),Z1656,Z1656⟩,⟨Z2770,(R (R Z6819 u28 28) u92 92),Z2770,Z2770⟩,⟨Z3809,(R (R Z7753 u28 28) u92 92),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,(R (R Z5041 u78 78) u127 127),Z802,Z802⟩,⟨Z1715,(R (R Z5777 u42 42) u106 106),Z1715,Z1715⟩,⟨Z2838,Z6894,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5312 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6006,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u121 Z3060 121),Z7057,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z441,Z4800,Z441,Z441⟩,⟨(R u71 Z1175 71),(R (R Z5465 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2286,Z6294,Z2286,Z2286⟩,⟨Z3390,Z7296,Z3390,Z3390⟩⟩,⟨⟨(R Z595 u92 92),(R Z4933 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1391 u92 92),(R (R Z5609 u42 42) u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2613,(R (R Z6534 u28 28) u92 92),Z2613,Z2613⟩,⟨Z3617,(R (R Z7568 u28 28) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4002,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5207 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,(R Z5816 u127 127),Z1790,Z1790⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6931,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4555 u42 42) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1073 u93 93),(R Z5337 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z7081,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,Z4835,Z493,Z493⟩,⟨(R u84 Z1215 84),(R Z5487 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2346 u110 110),Z6358,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3446,(R (R Z7355 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4954 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1557,Z5643,Z1557,Z1557⟩,⟨Z2658,Z6600,Z2658,Z2658⟩,⟨Z3656,(R (R Z7644 u28 28) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4096 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z5235,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5846 u127 127),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z2952 121),Z6951,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4585 u42 42) u106 106) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,(R (R Z5379 u42 42) u106 106),Z1108,Z1108⟩,⟨(R Z2215 u47 47),Z6168,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3317,(R (R Z7129 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z538,Z4870,Z538,Z538⟩,⟨(R u121 Z1265 121),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u111 (R u104 Z2485 104) 111),Z6416,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,⟨Z3521,Z7407,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R Z4979 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z5673,Z1614,Z1614⟩,⟨Z2735,Z6672,Z2735,Z2735⟩,⟨Z3776,Z7714,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4276 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R (R Z5274 u42 42) u106 106),Z943,Z943⟩,⟨Z1871,Z5972,Z1871,Z1871⟩,⟨Z3018,(R (R Z6993 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R Z4736 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,Z6220,Z2247,Z2247⟩,⟨Z3351,Z7198,Z3351,Z3351⟩⟩,⟨⟨Z564,Z4896,Z564,Z564⟩,⟨(R Z1336 u92 92),(R Z5561 u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 Z2542 121),Z6478,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z7457,Z3568,Z3568⟩⟩,⟨⟨Z761,(R (R (R Z5014 u42 42) u78 78) u106 106),Z761,Z761⟩,⟨(R u1 Z1663 1),(R (R Z5761 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z6841 u28 28) u92 92),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3824,Z7772,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z806 u78 78),(R Z5047 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5781 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2852,(R (R Z6907 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4452,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R (R Z5317 u42 42) u106 106),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z6026,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7061,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z457,Z4808,Z457,Z457⟩,⟨Z1196,(R (R Z5469 u42 42) u106 106),Z1196,Z1196⟩,⟨(R Z2291 u106 106),Z6308,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3417,Z7300,Z3417,Z3417⟩⟩,⟨⟨Z599,(R (R Z4938 u78 78) u93 93),Z599,Z599⟩,⟨Z1464,(R (R Z5613 u42 42) u106 106),Z1464,Z1464⟩,⟨Z2632,(R (R Z6544 u28 28) u92 92),Z2632,Z2632⟩,⟨Z3633,(R (R Z7589 u28 28) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4014,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z5215,Z864,Z864⟩,⟨Z1805,Z5824,Z1805,Z1805⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6935,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4564 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,Z5344,Z1077,Z1077⟩,⟨(R Z2105 u42 42),Z6080,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3229,Z7091,Z3229,Z3229⟩⟩,⟨⟨Z515,Z4842,Z515,Z515⟩,⟨Z1223,(R Z5505 u127 127),Z1223,Z1223⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6368,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3472,Z7362,Z3472,Z3472⟩⟩,⟨⟨Z654,(R Z4961 u78 78),Z654,Z654⟩,⟨Z1566,(R Z5649 u127 127),Z1566,Z1566⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6614,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3668,Z7659,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4116 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5244,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1849 104),Z5864,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2956 121),Z6960,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4604,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,Z5390,Z1119,Z1119⟩,⟨(R u111 Z2220 111),Z6180,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3321,(R (R Z7136 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z544,(R Z4875 u127 127),Z544,Z544⟩,⟨(R u121 Z1277 121),(R Z5530 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2498 104),Z6424,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3528,Z7419,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z733 71),(R Z4986 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5701 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2746,(R (R Z6738 u28 28) u92 92),Z2746,Z2746⟩,⟨Z3784,(R (R Z7734 u28 28) u92 92),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4316 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z948 84),Z5288,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1894 u38 38),Z5980,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3022 57),(R (R Z7000 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4746 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),Z5435,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2251,Z6242,Z2251,Z2251⟩,⟨Z3357,Z7241,Z3357,Z3357⟩⟩,⟨⟨Z573,Z4901,Z573,Z573⟩,⟨(R Z1340 u92 92),(R (R Z5576 u93 93) u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u121 Z2550 121),(R (R Z6496 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,(R (R Z7491 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨Z771,(R (R (R Z5018 u42 42) u78 78) u106 106),Z771,Z771⟩,⟨(R u1 Z1677 1),(R (R Z5765 u42 42) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6848,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3829,Z7793,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R (R Z5053 u78 78) u127 127),Z811,Z811⟩,⟨(R Z1762 u106 106),(R (R (R Z5785 u42 42) u106 106) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2873 u127 127),Z6920,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4492,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1046,Z5324,Z1046,Z1046⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6046,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7069,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z469,(R Z4817 u93 93),Z469,Z469⟩,⟨(R Z1203 u20 20),Z5475,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨Z3425,Z7313,Z3425,Z3425⟩⟩,⟨⟨Z606,(R Z4944 u78 78),Z606,Z606⟩,⟨(R (R Z1472 u30 30) u61 61),Z5628,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2638 u52 52),(R (R Z6566 u28 28) u92 92),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3641,(R (R Z7596 u28 28) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4042,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R Z5222 u93 93),Z883,Z883⟩,⟨(R Z1816 u103 103),(R Z5831 u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u57 Z2941 57),Z6939,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4572 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5358,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z6114,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7108 u28 28) u92 92),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z520,(R (R Z4861 u42 42) u106 106),Z520,Z520⟩,⟨Z1232,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1232,Z1232⟩,⟨(R u111 Z2440 111),Z6378,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3496,Z7379,Z3496,Z3496⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4967 u78 78) u93 93),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1585,(R (R Z5664 u42 42) u106 106),Z1585,Z1585⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6630,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3706,(R (R Z7693 u28 28) u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z88,Z4236,Z88,Z88⟩,⟨Z915,Z5254,Z915,Z915⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5869,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u121 Z2960 121),Z6978,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4636,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1125,(R Z5416 u127 127),Z1125,Z1125⟩,⟨Z2225,Z6192,Z2225,Z2225⟩,⟨Z3326,Z7159,Z3326,Z3326⟩⟩,⟨⟨Z548,Z4885,Z548,Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5544 u42 42) u93 93) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),Z6448,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z7438,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4992 u42 42) u78 78) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1642,(R (R Z5753 u42 42) u106 106),Z1642,Z1642⟩,⟨Z2761,(R (R Z6769 u28 28) u92 92),Z2761,Z2761⟩,⟨Z3801,(R (R Z7742 u28 28) u92 92),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4366 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),Z5303,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1903 102),Z5988,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z3032 57),Z7008,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4774 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z5441,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2261,(R (R Z6254 u28 28) u92 92),Z2261,Z2261⟩,⟨Z3375,(R (R Z7250 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z579,(R (R Z4923 u78 78) u93 93),Z579,Z579⟩,⟨(R Z1364 u28 28),(R Z5581 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2570,Z6504,Z2570,Z2570⟩,⟨Z3594,Z7518,Z3594,Z3594⟩⟩,⟨⟨Z779,(R Z5022 u78 78),Z779,Z779⟩,⟨(R u65 Z1695 65),(R (R Z5769 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2826,Z6885,Z2826,Z2826⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33462 ok33462)
