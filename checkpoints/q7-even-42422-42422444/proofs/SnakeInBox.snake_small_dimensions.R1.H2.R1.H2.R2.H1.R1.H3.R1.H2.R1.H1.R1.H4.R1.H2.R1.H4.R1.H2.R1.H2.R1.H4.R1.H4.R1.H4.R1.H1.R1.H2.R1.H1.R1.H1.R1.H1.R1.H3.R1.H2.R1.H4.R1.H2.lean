import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s19739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131948912345099) (lf 90117) (lf 90117)) (node (lf 99517413499013) (lf 1117019159478976612) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707800064226900869260) (lf 7969930296323065118788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147479)) (node (node (lf 42334217805837) (lf 9150395800859894513704) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 5534653800828964536328) (lf 7449468967) (lf 7449468967)) (lf 52232641372183) (lf 3522861)) (node (node (lf 14295474325) (lf 1116987273641754668) (lf 14295474325) (lf 14295474325)) (node (lf 1405189058732671016) (lf 7674512144379207122956) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 53332690001951) (lf 963856091224653852)) (node (node (lf 1302559) (lf 9150620990736868098106) (lf 1302559) (lf 1302559)) (node (lf 116561924366468) (lf 7969849206241004863510) (lf 116561924366468) (lf 116561924366468)) (lf 827433) (lf 100064618643510))) (node (node (node (lf 1204363) (lf 1117021359777448042) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 1103458883646619656) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 16040730831) (lf 208915397509180)) (node (node (lf 385035) (lf 105564391079976) (lf 385035) (lf 385035)) (node (lf 3959873587) (lf 7969669054559328321544) (lf 3959873587) (lf 3959873587)) (lf 135804116066455) (lf 3506497)) (node (node (lf 12282224791) (lf 8855301945472603127860) (lf 12282224791) (lf 12282224791)) (node (lf 4094124061) (lf 6272613637970259607564) (lf 4094124061) (lf 4094124061)) (lf 123709890961617) (lf 864783491727163403)) (node (node (lf 14966579355) (lf 12885721152) (lf 14966579355) (lf 14966579355)) (node (lf 4765294601) (lf 7231889373497756303386) (lf 4765294601) (lf 4765294601)) (lf 15906726093) (lf 102263910334522))) (node (node (node (lf 11074084997) (lf 9150341751067296202780) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 1103490769752735756) (lf 11342766217) (lf 11342766217)) (lf 132506252353741) (lf 3211535)) (node (node (lf 2214731785) (lf 1035920280117870632) (lf 2214731785) (lf 2214731785)) (node (lf 134152566751380) (lf 7453250292487068925960) (lf 134152566751380) (lf 134152566751380)) (lf 8120901717) (lf 3318163)) (node (node (lf 87970997764232) (lf 7084387493895012302902) (lf 87970997764232) (lf 87970997764232)) (node (lf 105565935583414) (lf 7231979437793722482700) (lf 105565935583414) (lf 105565935583414)) (lf 6778806341) (lf 1008900880973791243)) (node (node (lf 12953329821) (lf 9150666036628746534988) (lf 12953329821) (lf 12953329821)) (node (lf 729097) (lf 7231979450987862016036) (lf 729097) (lf 729097)) (lf 131957436235982) (lf 1008918476045942860))) (node (node (node (lf 1630343) (lf 864776897073512476) (lf 1630343) (lf 1630343)) (node (lf 1351112876580225060) (lf 1103490771497566246) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 1728707) (lf 3211553)) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161190) (lf 8191246156226359771144) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122060556353690) (lf 3252619)) (node (node (lf 15944730714125) (lf 1116992771199893558) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 8781343814799604269076) (lf 15235342531) (lf 15235342531)) (lf 1108012517094375590) (lf 98962757812235)) (node (node (lf 12013854883) (lf 131955623329876) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 7305766430581369323562) (lf 44535388921869) (lf 44535388921869)) (lf 2007219) (lf 117656804687958)))) (node (node (node (node (lf 286731) (lf 819211) (lf 286731) (lf 286731)) (node (lf 810742502000967812) (lf 1117024657037197412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1695823) (lf 8781623065464292442182) (lf 1695823) (lf 1695823)) (lf 16712130743)) (node (node (lf 95118293082253) (lf 7896026211044618059816) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174817453) (lf 7231754255613330292744) (lf 16174817453) (lf 16174817453)) (lf 119311441748167) (lf 3211577)) (node (node (lf 99516339626117) (lf 136350985551916) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550665770) (lf 5682272791614206427148) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15101321375) (lf 1035913685262712860)) (node (node (lf 6375612447) (lf 9150666026733141884986) (lf 6375612447) (lf 6375612447)) (node (lf 118211393151171) (lf 7674728322658879438870) (lf 118211393151171) (lf 118211393151171)) (lf 991273) (lf 1035927979182309430))) (node (node (node (lf 1597587) (lf 1117024658312331376) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1103475376321282056) (lf 1384489) (lf 1384489)) (lf 14966972615) (lf 16376496348)) (node (node (lf 1187975) (lf 8633995053186144632872) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 6125039683181291503624) (lf 12148170899) (lf 12148170899)) (lf 9076770979996205891734) (lf 3195211)) (node (node (lf 118209782210711) (lf 9150539922645040398388) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 7453205258689818394636) (lf 4094074925) (lf 4094074925)) (lf 1013431976714698912) (lf 1035920282600914984)) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (node (lf 729159) (lf 7969849208440028119066) (lf 729159) (lf 729159)) (lf 15906480301) (lf 1116994971229945914))) (node (node (node (lf 13221601413) (lf 774704904525938716) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 1103489670777962516) (lf 58827831877675) (lf 58827831877675)) (lf 1008921229322190992) (lf 3195157)) (node (node (lf 10805715085) (lf 11275108392) (lf 10805715085) (lf 10805715085)) (node (lf 4228309031) (lf 7305766411889671651336) (lf 4228309031) (lf 4228309031)) (lf 136904298930391) (lf 3490145)) (node (node (lf 118757994446984) (lf 8855301946572114755638) (lf 118757994446984) (lf 118757994446984)) (node (lf 1581121) (lf 7969876222341210996748) (lf 1581121) (lf 1581121)) (lf 7449927751) (lf 1053936877918584843)) (node (node (lf 12953329809) (lf 1008922871475208276) (lf 12953329809) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 7305766428382346068006) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 202317723713616) (lf 1117004867103031372))) (node (node (node (lf 11342585993) (lf 1035913683048103964) (lf 11342585993) (lf 11342585993)) (node (lf 11611234469) (lf 1103489672254357546) (lf 11611234469) (lf 11611234469)) (lf 12544308436063486623764) (lf 3195173)) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (node (lf 4362526773) (lf 7969930263337716285448) (lf 4362526773) (lf 4362526773)) (lf 1843421) (lf 3375485)) (node (node (lf 10478020867438799912972) (lf 9150666024534118629430) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1613893) (lf 7010510426915794632724) (lf 1613893) (lf 1613893)) (lf 8121016421) (lf 12080701492)) (node (node (lf 8338730055520019054755) (lf 8634112172065223917654) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495237412451287052) (lf 8781541985277836836906) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859795) (lf 14362402902)))) (node (node (node (node (lf 1106053) (lf 1117019160485757030) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 128658296356966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5302214727) (lf 1117028512710705334)) (node (node (lf 6346382602072256233604) (lf 100066832859176) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174620817) (lf 5682272789415183171592) (lf 16174620817) (lf 16174620817)) (lf 122610110881943) (lf 3522875)) (node (node (lf 7822230220957683957892) (lf 8486322028001467220020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104466155454634) (lf 7674521151578461880332) (lf 104466155454634) (lf 104466155454634)) (lf 1843297) (lf 1116978478823964700)) (node (node (lf 6375596055) (lf 9150539929242110165056) (lf 6375596055) (lf 6375596055)) (node (lf 963883583311200390) (lf 7674755344256643710998) (lf 963883583311200390) (lf 963883583311200390)) (lf 131407546245323) (lf 12214919222))) (node (node (node (lf 872488965) (lf 16643981323) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 1103496267042521096) (lf 2751782921) (lf 2751782921)) (lf 6510223439) (lf 3178761)) (node (node (lf 1695883) (lf 954855486690852904) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 7010510420318724866056) (lf 12550824099) (lf 12550824099)) (lf 53332287348821) (lf 3490125)) (node (node (lf 14563860629) (lf 1080962874132430900) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244535) (lf 7010510422517748121612) (lf 35738356244535) (lf 35738356244535)) (lf 7181475939) (lf 1116985075893731368)) (node (node (lf 10625756967207516225552) (lf 1008918473428697164) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 663621) (lf 7010510433512864399392) (lf 663621) (lf 663621)) (lf 110620845065368920025317422) (lf 12483387450))) (node (node (node (lf 7231862348606289805445) (lf 8486313007608072929308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167022243) (lf 765696607303057434) (lf 129205167022243) (lf 129205167022243)) (lf 5839167571) (lf 3293463)) (node (node (lf 1187977) (lf 9150638995239772962856) (lf 1187977) (lf 1187977)) (node (lf 34638307581975) (lf 7305793433487435923464) (lf 34638307581975) (lf 34638307581975)) (lf 16711885013) (lf 3506533)) (node (node (lf 10671595675) (lf 954863183272247350) (lf 10671595675) (lf 10671595675)) (node (lf 12953567392) (lf 5682272796012252938260) (lf 12953567392) (lf 12953567392)) (lf 131407143526599) (lf 1116987274916986924)) (node (node (lf 2617548835) (lf 1053958868151599188) (lf 2617548835) (lf 2617548835)) (node (lf 15772262603) (lf 7969876236634862157862) (lf 15772262603) (lf 15772262603)) (lf 132507124990160) (lf 116554944118795))) (node (node (node (lf 352267) (lf 9150666010240467468316) (lf 352267) (lf 352267)) (node (lf 15906218149) (lf 1103492972534120516) (lf 15906218149) (lf 15906218149)) (lf 9003002018649834406084) (lf 3260711)) (node (node (lf 1220629) (lf 918828888695078956) (lf 1220629) (lf 1220629)) (node (lf 8120705079) (lf 5903624713299868942348) (lf 8120705079) (lf 8120705079)) (lf 15101305045) (lf 3473789)) (node (node (lf 88521223348365) (lf 918836585276473402) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 6272613643467817746454) (lf 55531042086981) (lf 55531042086981)) (lf 991335) (lf 864791193073483830)) (node (node (lf 55528894308389) (lf 136353804124246) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886871693) (lf 7969876249829001691198) (lf 130305886871693) (lf 130305886871693)) (lf 991349) (lf 1053965465221333003)))) (node (node (node (node (lf 1597573) (lf 15436177510) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 9150666053121420951658) (lf 127004935774371) (lf 127004935774371)) (lf 7449862223) (lf 136905708437720)) (node (node (lf 7527046286980775231620) (lf 9150422822457658785832) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131954281644176) (lf 7231799291609604079624) (lf 131954281644176) (lf 131954281644176)) (lf 122609976631495) (lf 3350935)) (node (node (lf 10256777044238822162438) (lf 9150422829054728552500) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 855786745484361882) (lf 7231817308207136849932) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401054597152) (lf 774711497837576203)) (node (node (lf 12819112095) (lf 1035933474257403968) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 7231844337501482516506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071986469458493610) (lf 864793392365174842))) (node (node (node (lf 1409392645) (lf 7084306414808068325404) (lf 1409392645) (lf 1409392645)) (node (lf 335909) (lf 1103463281961631756) (lf 335909) (lf 335909)) (lf 7584096337) (lf 3293449)) (node (node (lf 927828394321723526) (lf 9150548923247225389096) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 33538661720085) (lf 8191102041038283653128) (lf 33538661720085) (lf 33538661720085)) (lf 66526963769431) (lf 3473749)) (node (node (lf 10805747849) (lf 9150620987438333214772) (lf 10805747849) (lf 10805747849)) (node (lf 106115691405471) (lf 7453250294686092181516) (lf 106115691405471) (lf 106115691405471)) (lf 15504007331) (lf 819749699509993516)) (node (node (lf 12953329823) (lf 13691027532) (lf 12953329823) (lf 12953329823)) (node (lf 565257) (lf 7969849211738563002400) (lf 565257) (lf 565257)) (lf 132507192058063) (lf 12885426187))) (node (node (node (lf 581639) (lf 9150404801462079504412) (lf 581639) (lf 581639)) (node (lf 8633913990596238000266) (lf 1103490771363348516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14295916691) (lf 3440925)) (node (node (lf 1712273) (lf 136350717116456) (lf 1712273) (lf 1712273)) (node (lf 105015642742935) (lf 8781532959386884407304) (lf 105015642742935) (lf 105015642742935)) (lf 14832787611) (lf 3285391)) (node (node (lf 6862900449933387776138) (lf 1008906378800791606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161584323) (lf 6272586620770541846548) (lf 14161584323) (lf 14161584323)) (lf 135805189808295) (lf 819754097556504628)) (node (node (lf 11476967587) (lf 9150621005030519259220) (lf 11476967587) (lf 11476967587)) (node (lf 15772246211) (lf 8781541983078813581350) (lf 15772246211) (lf 15772246211)) (lf 811091) (lf 14228185172))) (node (node (node (lf 1400971) (lf 9150359772062875484200) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1103496271203270726) (lf 3154468903) (lf 3154468903)) (lf 9003002018649834291348) (lf 3375405)) (node (node (lf 14295408787) (lf 9150539918246993887276) (lf 14295408787) (lf 14295408787)) (node (lf 8120606761) (lf 7010429357724455305228) (lf 8120606761) (lf 8120606761)) (lf 14832803997) (lf 774704900767711243)) (node (node (lf 990879889489084564) (lf 1008908577824047162) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 954875284410613892) (lf 7969741119849947774998) (lf 954875284410613892) (lf 954875284410613892)) (lf 925797) (lf 954863185889493046)) (node (node (lf 99517145063587) (lf 9150666047623862812768) (lf 99517145063587) (lf 99517145063587)) (node (lf 121510062301325) (lf 8781623061066245931070) (lf 121510062301325) (lf 121510062301325)) (lf 2040053) (lf 15033491552))))) (node (node (node (node (node (lf 155653) (lf 136348502524004) (lf 155653) (lf 155653)) (node (lf 810742502202319010) (lf 15435874404) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8707854109071898132620) (lf 7969903275824812474438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986798679)) (node (node (lf 80999653353768227677749252) (lf 98967321215016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 5682227753418909384712) (lf 7449600047) (lf 7449600047)) (lf 103367511432038939215151174) (lf 3424565)) (node (node (lf 12147925125) (lf 11543543852) (lf 12147925125) (lf 12147925125)) (node (lf 1405189058732654632) (lf 7969660049559096819724) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 12913153249393488019486) (lf 1008892084880637963)) (node (node (lf 2214846491) (lf 126456320278586) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 8191210135125922136086) (lf 1630279) (lf 1630279)) (lf 991345) (lf 100062269456395))) (node (node (node (lf 1335435) (lf 15704342539) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1103463281693196296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13893198023) (lf 2007277)) (node (node (lf 647215) (lf 7822338313941447966760) (lf 647215) (lf 647215)) (node (lf 12282405043) (lf 5903651732698609958920) (lf 12282405043) (lf 12282405043)) (lf 9076798002144061571270) (lf 3547567)) (node (node (lf 14429708439) (lf 9150449850652492824628) (lf 14429708439) (lf 14429708439)) (node (lf 4362575925) (lf 7010483400919983849484) (lf 4362575925) (lf 4362575925)) (lf 123709622460577) (lf 1008898684836642856)) (node (node (lf 12819095703) (lf 9150620994035402981440) (lf 12819095703) (lf 12819095703)) (node (lf 5973352519) (lf 7305676349792728727578) (lf 5973352519) (lf 5973352519)) (lf 15906726061) (lf 1035930178205564986))) (node (node (node (lf 13221568645) (lf 92369446043676) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 909804098797781004) (lf 11342749833) (lf 11342749833)) (lf 123709085556881) (lf 3244303)) (node (node (lf 5435957257) (lf 1053934678895788072) (lf 5435957257) (lf 5435957257)) (node (lf 1098977826827436180) (lf 7674611221371986198536) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8120967257) (lf 3342687)) (node (node (lf 972865490509791368) (lf 837769592960401462) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105565935583390) (lf 7969849200743446724620) (lf 105565935583390) (lf 105565935583390)) (lf 6778560549) (lf 94564711235595)) (node (node (lf 15100813469) (lf 136353133035596) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 7969849213937586257956) (lf 1663051) (lf 1663051)) (lf 131407344877774) (lf 1035940073810214988))) (node (node (node (lf 1122313) (lf 8855301932278463594524) (lf 1122313) (lf 1122313)) (node (lf 1351112876580225036) (lf 1103496269055787046) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 1728659) (lf 3244321)) (node (node (lf 10134659219) (lf 7084387488397454164012) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 8781541966586139164680) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 122060556288154) (lf 3449251)) (node (node (lf 18143888187405) (lf 12214632502) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 6272613642368306118676) (lf 14161633475) (lf 14161633475)) (lf 1108016365720617126) (lf 1035926879670681652)) (node (node (lf 15235080355) (lf 136353669906516) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 7969849217236121141290) (lf 42336231399437) (lf 42336231399437)) (lf 2023651) (lf 117654455762955)))) (node (node (node (node (lf 548875) (lf 1138788) (lf 548875) (lf 548875)) (node (lf 810742502202318980) (lf 16107044964) (lf 810742502202318980) (lf 810742502202318980)) (lf 5436465227) (lf 16577781975)) (node (node (lf 112710479126669) (lf 8264961092519480180776) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174653585) (lf 7453115184498247565320) (lf 16174653585) (lf 16174653585)) (lf 119311441748119) (lf 3227961)) (node (node (lf 117108525670533) (lf 7084369478396991160372) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178115550791936065562) (lf 6272568601973985820684) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123710025162911) (lf 1053928081825431563)) (node (node (lf 2080595991) (lf 136351925076026) (lf 2080595991) (lf 2080595991)) (node (lf 127007486173379) (lf 7674737329858134196246) (lf 127007486173379) (lf 127007486173379)) (lf 1925227) (lf 1080963975456096310))) (node (node (node (lf 1597603) (lf 16107233392) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 1103489669972656136) (lf 2751782949) (lf 2751782949)) (lf 16040714439) (lf 3318163)) (node (node (lf 1302673) (lf 9150503887250951602216) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 7453205256490795139080) (lf 12550856883) (lf 12550856883)) (lf 9076798002144061472918) (lf 3375437)) (node (node (lf 7896026205551422750854) (lf 116560312827956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 7674566187574735667212) (lf 4094074909) (lf 4094074909)) (lf 1013431976446263456) (lf 1053934681110429736)) (node (node (lf 53330676293661) (lf 8486457149184428113996) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973270537) (lf 7969903251635556663322) (lf 5973270537) (lf 5973270537)) (lf 1080994218401956012) (lf 1116994971498381370))) (node (node (node (lf 11074183301) (lf 8486276978811053899804) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 855766400827375638) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1080978823360118928) (lf 3162391)) (node (node (lf 1187981) (lf 8855473075661373751336) (lf 1187981) (lf 1187981)) (node (lf 4228309015) (lf 7453340364479616499720) (lf 4228309015) (lf 4228309015)) (lf 15101272279) (lf 3514795)) (node (node (lf 118757994430600) (lf 9150449851752004452406) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362592289) (lf 7674737324360576057356) (lf 4362592289) (lf 4362592289)) (lf 7449927719) (lf 1080958476085461003)) (node (node (lf 15101075617) (lf 9150593983432754987092) (lf 15101075617) (lf 15101075617)) (node (lf 13893214411) (lf 7969849215037097885734) (lf 13893214411) (lf 13893214411)) (lf 16175194349) (lf 963886877550231636))) (node (node (node (lf 756683911430455428) (lf 1080949679992897564) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611234445) (lf 1103490771766001706) (lf 11611234445) (lf 11611234445)) (lf 12544308436063486509076) (lf 3309861)) (node (node (lf 12013723795) (lf 864785693166534700) (lf 12013723795) (lf 12013723795)) (node (lf 3691421737) (lf 8781587002582412951560) (lf 3691421737) (lf 3691421737)) (lf 1810645) (lf 3391869)) (node (node (lf 88521223397525) (lf 131953610063926) (lf 88521223397525) (lf 88521223397525)) (node (lf 5704884293) (lf 7453250299084138692628) (lf 5704884293) (lf 5704884293)) (lf 843877) (lf 12080021515)) (node (node (lf 1351717) (lf 9150621006130030886998) (lf 1351717) (lf 1351717)) (node (lf 1495239061920055308) (lf 8191264189316566958122) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1859763) (lf 14362435670)))) (node (node (node (node (lf 1138821) (lf 1117019160754192486) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 9150666050922397696102) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 6375989323) (lf 2039929)) (node (node (lf 7526974222789667537028) (lf 7084387486198430908456) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174817425) (lf 5903633718300100444168) (lf 16174817425) (lf 16174817425)) (lf 135804250415303) (lf 3244351)) (node (node (lf 1237015) (lf 8855256909476329340980) (lf 1237015) (lf 1237015)) (node (lf 104466155454618) (lf 6125012663782550487052) (lf 104466155454618) (lf 104466155454618)) (lf 53332689952801) (lf 10470088732)) (node (node (lf 6375858207) (lf 116561118134336) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 6125039693076896153626) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130307900137643) (lf 12214255627))) (node (node (node (lf 1409359877) (lf 16644137080) (lf 1409359877) (lf 1409359877)) (node (lf 335911) (lf 1103500665089097736) (lf 335911) (lf 335911)) (lf 6510223437) (lf 3211529)) (node (node (lf 1302663) (lf 9150539916047970631720) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 7305658325498614562824) (lf 12550824083) (lf 12550824083)) (lf 5973401685) (lf 3539277)) (node (node (lf 10805764233) (lf 1116991671688265780) (lf 10805764233) (lf 10805764233)) (node (lf 11732417495893667069982) (lf 7453232280287582666764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7181492323) (lf 11275395112)) (node (node (lf 10805829789) (lf 9150593979034708475980) (lf 10805829789) (lf 10805829789)) (node (lf 5436383241) (lf 7305658338692754096160) (lf 5436383241) (lf 5436383241)) (lf 13503521126143398363182) (lf 1053947873035026443))) (node (node (node (lf 73735) (lf 9150395794262824747036) (lf 73735) (lf 73735)) (node (lf 837764100167843978) (lf 909811795379175450) (lf 837764100167843978) (lf 837764100167843978)) (lf 14430150867) (lf 3326231)) (node (node (lf 14026940553) (lf 128654135607336) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841255) (lf 7453367386077380771848) (lf 105015642841255) (lf 105015642841255)) (lf 16711950553) (lf 3359083)) (node (node (lf 10537361555) (lf 9150539923744552026166) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 6272568606372032331796) (lf 1597507) (lf 1597507)) (lf 127008828350631) (lf 11543085067)) (node (node (lf 2885984291) (lf 1080980466318475348) (lf 2885984291) (lf 2885984291)) (node (lf 13893198019) (lf 7453376409769309945894) (lf 13893198019) (lf 13893198019)) (lf 1007715) (lf 1053958868151468043))) (node (node (node (lf 614411) (lf 136349911810076) (lf 614411) (lf 614411)) (node (lf 15906218125) (lf 1103496271069052996) (lf 15906218125) (lf 15906218125)) (lf 9003002018649834406036) (lf 3309863)) (node (node (lf 46732801187861) (lf 8486421102795223040044) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120623145) (lf 6051198665889813790732) (lf 8120623145) (lf 8120623145)) (lf 15101305037) (lf 3506557)) (node (node (lf 121506840682645) (lf 9150503897146556252218) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289283) (lf 7010483406417541988374) (lf 117111747289283) (lf 117111747289283)) (lf 8121016361) (lf 864791188308672523)) (node (node (lf 55528894341157) (lf 15033204832) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301381) (lf 7674737351848366751806) (lf 121510062301381) (lf 121510062301381)) (lf 958565) (lf 1053965467436007520)))) (node (node (node (node (lf 1204359) (lf 1080992560946429963) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 131957099724906) (lf 127005875314855) (lf 127005875314855)) (lf 14027448523) (lf 16712106200)) (node (node (lf 139275) (lf 102265856147496) (lf 139275) (lf 139275)) (node (lf 131954281611408) (lf 7305586267904576503816) (lf 131954281611408) (lf 131954281611408)) (lf 118211661586583) (lf 3375425)) (node (node (lf 10256777044239291965446) (lf 102266661453876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575931) (lf 7305604284502109274124) (lf 4362575931) (lf 4362575931)) (lf 123710025179345) (lf 819747494782369803)) (node (node (lf 14966595743) (lf 1053947873035321408) (lf 14966595743) (lf 14966595743)) (node (lf 5436399685) (lf 7453205266386399789082) (lf 5436399685) (lf 5436399685)) (lf 1062978719843958954) (lf 954865381221548043))) (node (node (node (lf 2483134469) (lf 8264898035527627112476) (lf 2483134469) (lf 2483134469)) (node (lf 335881) (lf 666609718919331852) (lf 335881) (lf 335881)) (lf 123709085573325) (lf 3195149)) (node (node (lf 1187857) (lf 117659019165736) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 8781397851398063046664) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8120901719) (lf 3490133)) (node (node (lf 14563942549) (lf 126455917625396) (lf 14563942549) (lf 14563942549)) (node (lf 106115691372703) (lf 7674611223571009454092) (lf 106115691372703) (lf 106115691372703)) (lf 15772442819) (lf 837764092583575563)) (node (node (lf 15100813471) (lf 8855473095452583051340) (lf 15100813471) (lf 15100813471)) (node (lf 729169) (lf 7453250307880231714852) (lf 729169) (lf 729169)) (lf 131407411994831) (lf 12886040640))) (node (node (node (lf 1122439) (lf 7084387479601361141788) (lf 1122439) (lf 1122439)) (node (lf 1053944578863022218) (lf 1103496268921569316) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1761491) (lf 3473693)) (node (node (lf 1204243) (lf 9150395803058917769260) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 7453376393276635529224) (lf 135802505322663) (lf 135802505322663)) (lf 14966939803) (lf 3309935)) (node (node (lf 1286173) (lf 9150593966940080570422) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 7010456383720266088468) (lf 15235326147) (lf 15235326147)) (lf 1108016365720846534) (lf 864790088797028363)) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (node (lf 8634004080183119200394) (lf 8781559997477323096102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023669) (lf 14227767307))) (node (node (node (lf 1663115) (lf 6715425583125804515368) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 1103500669249847366) (lf 4228243499) (lf 4228243499)) (lf 1761367) (lf 3440941)) (node (node (lf 99516339626131) (lf 9150548925446248644652) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705065) (lf 7231790286609372577804) (lf 8120705065) (lf 8120705065)) (lf 14832738461) (lf 819740903416971292)) (node (node (lf 990879889489084556) (lf 9150593969139103825978) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 112163408068740) (lf 8191102048734865047574) (lf 112163408068740) (lf 112163408068740)) (lf 7584129065) (lf 963870384875814966)) (node (node (lf 99517413499043) (lf 136354475212896) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886822541) (lf 7674737355146901635140) (lf 130305886822541) (lf 130305886822541)) (lf 2007253) (lf 15033524320))))) (node (node (node (node (node (lf 286725) (lf 136348770959460) (lf 286725) (lf 286725)) (node (lf 774711505958748292) (lf 1117021358502264932) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707854107422429315212) (lf 8781560015069509140550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712130791)) (node (node (lf 81000833945388945089052676) (lf 7084369471799921393704) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953428137) (lf 6124949611188743929864) (lf 12953428137) (lf 12953428137)) (lf 103367511432038939215151126) (lf 3522869)) (node (node (lf 14295408773) (lf 9150620983040286703660) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 8191020978444014092300) (lf 1531963) (lf 1531963)) (lf 15101321431) (lf 85770967482396)) (node (node (lf 2214846487) (lf 9150639005135377612858) (lf 2214846487) (lf 2214846487)) (node (lf 6912925767) (lf 7305793441184017317910) (lf 6912925767) (lf 6912925767)) (lf 8121098281) (lf 100064887078966))) (node (node (node (lf 1597579) (lf 15704612970) (lf 1597579) (lf 1597579)) (node (lf 1035927981128999046) (lf 1103469878763061256) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14966972619) (lf 2007261)) (node (node (lf 81605370723245044590002182) (lf 7896125290236420390952) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 6125012661583527231496) (lf 12550840499) (lf 12550840499)) (lf 8191327264458147414166) (lf 3293511)) (node (node (lf 14429905047) (lf 105565196386356) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 7231844329804901122060) (lf 4362575917) (lf 4362575917)) (lf 1013431976714764496) (lf 92365687947275)) (node (node (lf 14966579351) (lf 126456722931776) (lf 14966579351) (lf 14966579351)) (node (lf 663623) (lf 7453250302382673575962) (lf 663623) (lf 663623)) (lf 16175177933) (lf 1053944574500093963))) (node (node (node (lf 10000375941) (lf 6862963500321660567580) (lf 10000375941) (lf 10000375941)) (node (lf 92919873962120) (lf 1103496267310956556) (lf 92919873962120) (lf 92919873962120)) (lf 132506252353681) (lf 3260687)) (node (node (lf 5436088337) (lf 1080956277062664232) (lf 5436088337) (lf 5436088337)) (node (lf 134152566636692) (lf 7969759126551875895304) (lf 134152566636692) (lf 134152566636692)) (lf 123709622509781) (lf 3375457)) (node (node (lf 118757994446996) (lf 864791190724673590) (lf 118757994446996) (lf 118757994446996)) (node (lf 105565935550622) (lf 8781505939988143390732) (lf 105565935550622) (lf 105565935550622)) (lf 13134604253569890156580) (lf 94567328940076)) (node (node (lf 123705863938193) (lf 8265105231896812109908) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175202411205714526218) (lf 7305676356389798494246) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1974385) (lf 1053954470104891403))) (node (node (node (lf 9740061023700435124228) (lf 9150449837458353291292) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068316684945203691532) (lf 1103512761730449446) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 46734814781461) (lf 3277089)) (node (node (lf 10403094675) (lf 837764095402262572) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 7674755336560062316552) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 120960373571738) (lf 3187075)) (node (node (lf 10478020867438799962124) (lf 9150620988537844842550) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15235375299) (lf 7010483405318030360596) (lf 15235375299) (lf 15235375299)) (lf 9076870067985174806694) (lf 1080962875944468532)) (node (node (lf 12013887651) (lf 9150593984532266614870) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 7305793452179133595690) (lf 44535388872717) (lf 44535388872717)) (lf 2023635) (lf 1035945571099918422)))) (node (node (node (node (lf 286739) (lf 1053968765970890854) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 16643981412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5436465223) (lf 16577781943)) (node (node (lf 112710479093893) (lf 819747497869492264) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953395345) (lf 7674476113383164837896) (lf 12953395345) (lf 12953395345)) (lf 122610110881991) (lf 3277113)) (node (node (lf 117110136348821) (lf 7822239241346715402292) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276699) (lf 7231799293808627335180) (lf 105015911276699) (lf 105015911276699)) (lf 14967038159) (lf 1080949679992307723)) (node (node (lf 4228112411) (lf 8265096213702441074752) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 7969885235038023893014) (lf 127008023044291) (lf 127008023044291)) (lf 61030076604459) (lf 1116992772206690358))) (node (node (node (lf 7158066364012550996100) (lf 16107266160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1103490769484300296) (lf 22542605918217) (lf 22542605918217)) (lf 16040845519) (lf 3416479)) (node (node (lf 1695889) (lf 7896161319033439420456) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 6125057697579801018376) (lf 12282388643) (lf 12282388643)) (lf 9076798001593970114710) (lf 3440973)) (node (node (lf 10805764245) (lf 9150548929844295155764) (lf 10805764245) (lf 10805764245)) (node (lf 4094009373) (lf 6272631652368769122316) (lf 4094009373) (lf 4094009373)) (lf 1013430876934635680) (lf 1080956278874701864)) (node (node (lf 10625612834976808796176) (lf 8855392030659290234956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 581641) (lf 8781623041275036631066) (lf 581641) (lf 581641)) (lf 1957999) (lf 12483354682))) (node (node (node (lf 13221666949) (lf 8855211860285916020764) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 1103489670912180246) (lf 102815948431523) (lf 102815948431523)) (lf 1080987069898670224) (lf 3227927)) (node (node (lf 14026940557) (lf 9150620980841263448104) (lf 14026940557) (lf 14026940557)) (node (lf 3691307031) (lf 7674701293364533772296) (lf 3691307031) (lf 3691307031)) (lf 16711885015) (lf 3424613)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702560) (lf 8781541968785162420236) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 6912794663) (lf 1080958477897957420)) (node (node (lf 8265006124671624773776) (lf 123159530176596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13758980291) (lf 8191210143922015158310) (lf 13758980291) (lf 13758980291)) (lf 16175194321) (lf 1008922871206674443))) (node (node (node (lf 106507) (lf 10469802012) (lf 106507) (lf 106507)) (node (lf 15906218155) (lf 1103489673596534846) (lf 15906218155) (lf 15906218155)) (lf 121510599237829) (lf 3162407)) (node (node (lf 12013756563) (lf 8855301941074556616748) (lf 12013756563) (lf 12013756563)) (node (lf 8120623157) (lf 5534689831825006821388) (lf 8120623157) (lf 8120623157)) (lf 1810637) (lf 3416479)) (node (node (lf 88521223397517) (lf 136351656640566) (lf 88521223397517) (lf 88521223397517)) (node (lf 6778626117) (lf 7969759133148945661972) (lf 6778626117) (lf 6778626117)) (lf 8121098343) (lf 12080734260)) (node (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082885) (lf 7305793463174249873470) (lf 114912724082885) (lf 114912724082885)) (lf 1728691) (lf 123152013983755)))) (node (node (node (node (lf 1204357) (lf 15436144742) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 131956831289446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6375989319) (lf 991321)) (node (node (lf 7527046280383705464964) (lf 8264979106917989695528) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564660367504) (lf 6124994647185017716744) (lf 105564660367504) (lf 105564660367504)) (lf 119311441649815) (lf 3277119)) (node (node (lf 10256632915856606773254) (lf 9150404814656219037748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155389082) (lf 6272586616372495335436) (lf 104466155389082) (lf 104466155389082)) (lf 1585320401457315920) (lf 10469212171)) (node (node (lf 10805829787) (lf 963875880085143616) (lf 10805829787) (lf 10805829787)) (node (lf 1035945575395639430) (lf 6272613645666841002010) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1071986469458690250) (lf 12214951990))) (node (node (node (lf 2483101701) (lf 6715371533333206204444) (lf 2483101701) (lf 2483101701)) (node (lf 2751782921) (lf 1103512759717183496) (lf 2751782921) (lf 2751782921)) (lf 7583965261) (lf 3227913)) (node (node (lf 1695879) (lf 116559507521576) (lf 1695879) (lf 1695879)) (node (lf 1482805) (lf 7453232278088559411208) (lf 1482805) (lf 1482805)) (lf 66526426882133) (lf 3375445)) (node (node (lf 14563942551) (lf 12080414772) (lf 14563942551) (lf 14563942551)) (node (lf 11732412989545260630046) (lf 7231889365801174908940) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15772475619) (lf 11274616843)) (node (node (lf 106113677910173) (lf 1035940071327170636) (lf 106113677910173) (lf 106113677910173)) (node (lf 729157) (lf 7453250305681208459296) (lf 729157) (lf 729157)) (lf 132507192090855) (lf 1116998270033264704))) (node (node (node (lf 188423) (lf 6863008536317934354460) (lf 188423) (lf 188423)) (node (lf 1053936882281627786) (lf 1103489671583268896) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1745107) (lf 3195163)) (node (node (lf 1319057) (lf 9150666016837537234984) (lf 1319057) (lf 1319057)) (node (lf 105015642841239) (lf 7674728314962298044424) (lf 105015642841239) (lf 105015642841239)) (lf 1117015867454570708) (lf 3506539)) (node (node (lf 12550643867) (lf 116560447045686) (lf 12550643867) (lf 12550643867)) (node (lf 13356277955) (lf 7010438369321756573716) (lf 13356277955) (lf 13356277955)) (lf 135805726941383) (lf 11543863340)) (node (node (lf 2886000675) (lf 1117009263874310228) (lf 2886000675) (lf 2886000675)) (node (lf 129206509461699) (lf 7969885243834116915238) (lf 129206509461699) (lf 129206509461699)) (lf 1007699) (lf 1117009264881107028))) (node (node (node (lf 1155211) (lf 774711501595705384) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 1103500669115629636) (lf 130303739076749) (lf 130303739076749)) (lf 9002984002601856041108) (lf 3326247)) (node (node (lf 10182836931262867980292) (lf 9150503889449974857772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362510377) (lf 6124985642184786214924) (lf 4362510377) (lf 4362510377)) (lf 15101304989) (lf 3539325)) (node (node (lf 121506840682637) (lf 954865382295502906) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289221) (lf 7010510428015306260502) (lf 117111747289221) (lf 117111747289221)) (lf 843817) (lf 864791193341919286)) (node (node (lf 88253503491431971867082756) (lf 8855473106447699329120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323589) (lf 7969885257028256448574) (lf 130306155323589) (lf 130306155323589)) (lf 958549) (lf 1080987065200279648)))) (node (node (node (node (lf 1335431) (lf 1080992562758418538) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 136355146301546) (lf 127005875298467) (lf 127005875298467)) (lf 14027448519) (lf 1007723)) (node (node (lf 647185) (lf 864783494143279144) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 7453160220494521352200) (lf 1466419) (lf 1466419)) (lf 135804653068487) (lf 3408193)) (node (node (lf 84023517546408279781031942) (lf 864790091213045812) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124085) (lf 7453178237092054122508) (lf 4094124085) (lf 4094124085)) (lf 123710025179297) (lf 819747500486737960)) (node (node (lf 10671579287) (lf 1080969471202197568) (lf 10671579287) (lf 10671579287)) (node (lf 5973270597) (lf 8781370839695903424538) (lf 5973270597) (lf 5973270597)) (lf 1071985919098699946) (lf 102263641899066))) (node (node (node (lf 9463472261) (lf 8486258964412544385052) (lf 9463472261) (lf 9463472261)) (node (lf 11342766245) (lf 1103472078054785036) (lf 11342766245) (lf 11342766245)) (lf 132505178595533) (lf 3244301)) (node (node (lf 1140957193) (lf 9150593959243499175976) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 7231889363602151653384) (lf 99517816152213) (lf 99517816152213)) (lf 6510288981) (lf 3539285)) (node (node (lf 14563844233) (lf 9150666023434607001652) (lf 14563844233) (lf 14563844233)) (node (lf 105015911309471) (lf 7969759128750899150860) (lf 105015911309471) (lf 105015911309471)) (lf 15772442787) (lf 918828887084204043)) (node (node (lf 123708011454623) (lf 9150621000632472748108) (lf 123708011454623) (lf 123708011454623)) (node (lf 5973352457) (lf 7674611236765148987428) (lf 5973352457) (lf 5973352457)) (lf 131957436268774) (lf 963882476215304203))) (node (node (node (lf 1237127) (lf 837755299309240348) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 855775196920397862) (lf 1417261) (lf 1417261)) (lf 14430134467) (lf 3490077)) (node (node (lf 1543675923) (lf 98967589650476) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 7674737322161552801800) (lf 135802505322647) (lf 135802505322647)) (lf 14161633435) (lf 3408241)) (node (node (lf 18143888236565) (lf 1035927976699265078) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 7231817312605183361044) (lf 13624729795) (lf 13624729795)) (lf 1108016365720846502) (lf 864790093830291508)) (node (node (lf 15235063971) (lf 9150639019429028773972) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 7969930279830390702118) (lf 1679437) (lf 1679437)) (lf 2007267) (lf 14228217940))) (node (node (node (lf 1155085) (lf 7084360464600666636328) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1103512763877933126) (lf 7449468971) (lf 7449468971)) (lf 52232775721031) (lf 3457325)) (node (node (lf 117110136283283) (lf 1035922479141126188) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405158271735988264) (lf 7305577262904345001996) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 1826911) (lf 954848891969896476)) (node (node (lf 990878240020267148) (lf 1116994970223149114) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 116561454579844) (lf 7969759134248457289750) (lf 116561454579844) (lf 116561454579844)) (lf 991333) (lf 1008906381149601846)) (node (node (lf 99517413531813) (lf 1053968763756265572) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132676) (lf 7969885260326791331908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007221) (lf 128649974808587))))) (node (node (node (node (node (lf 155659) (lf 1106020) (lf 155659) (lf 155659)) (node (lf 810740302977712260) (lf 15704342628) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8707854109071898083468) (lf 7969930297422576746566) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712130775)) (node (node (lf 81000834017446539126980612) (lf 7822239234749645635624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174653609) (lf 6272523563778688778248) (lf 16174653609) (lf 16174653609)) (lf 103367511405016791359471638) (lf 3178809)) (node (node (lf 14295670933) (lf 9150666019036560490540) (lf 14295670933) (lf 14295670933)) (node (lf 34638576050203) (lf 8781316788803793485836) (lf 34638576050203) (lf 34638576050203)) (lf 15101321423) (lf 85771235917852)) (node (node (lf 4228128799) (lf 128655343566906) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 7453367393773962166294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 925737) (lf 1035927978913873974))) (node (node (node (lf 1335443) (lf 1117024658043895920) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 1103472077786349576) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16040714443) (lf 1941725)) (node (node (lf 1187979) (lf 918826689671823400) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 7453178234893030866952) (lf 12148170915) (lf 12148170915)) (lf 9076798002144061571222) (lf 3342663)) (node (node (lf 100615985488019) (lf 9150503893848021368884) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 7305631306099873546252) (lf 4362575901) (lf 4362575901)) (lf 1013431976714764448) (lf 92368305684520)) (node (node (lf 14966841503) (lf 9150666030031676768320) (lf 14966841503) (lf 14966841503)) (node (lf 5436399625) (lf 7674611231267590848538) (lf 5436399625) (lf 5436399625)) (lf 16175177901) (lf 1080966174479351866))) (node (node (node (lf 11074117765) (lf 7084324429206577840156) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 972854493581082636) (lf 1400875) (lf 1400875)) (lf 1080987069898670284) (lf 3293455)) (node (node (lf 9731940489) (lf 1116985074618499112) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 7231979435594699227144) (lf 1499191) (lf 1499191)) (lf 14564384981) (lf 3408225)) (node (node (lf 118757323341960) (lf 8486367065097252634678) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015844192414) (lf 7674728317161321299980) (lf 105015844192414) (lf 105015844192414)) (lf 1892455) (lf 1035922481624170540)) (node (node (lf 123708011454621) (lf 9150548947436481200212) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291179273090748661770) (lf 7231979452087373643814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584211025) (lf 1080976068271767563))) (node (node (node (lf 11342520453) (lf 9150503880653881835548) (lf 11342520453) (lf 11342520453)) (node (lf 1351112876580175884) (lf 855777395541000234) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 12544308436063486623812) (lf 3178789)) (node (node (lf 14161191059) (lf 9150422824656682041388) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 8781559980984648679432) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 122059885199514) (lf 3219847)) (node (node (lf 10478020865789331144716) (lf 126456051843126) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8338874188302428700867) (lf 7231844334202947633172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584145509) (lf 1116991672963498036)) (node (node (lf 15235113123) (lf 1080981565830103126) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104460) (lf 7969885246033140170794) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023603) (lf 1053959967663112203)))) (node (node (node (node (lf 548883) (lf 1080990363735162982) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 9150639029324633423974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6376005711) (lf 16577650871)) (node (node (lf 112711552966797) (lf 9150404808059149271080) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174817449) (lf 6124985639985762959368) (lf 16174817449) (lf 16174817449)) (lf 135804653084887) (lf 3359035)) (node (node (lf 117110136283269) (lf 819754094939258932) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 7453160222693544607756) (lf 105015911211163) (lf 105015911211163)) (lf 1008928926440472734) (lf 1116978478555529244)) (node (node (lf 4228112407) (lf 954868680830386240) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 8191246163922941165590) (lf 127008023109831) (lf 127008023109831)) (lf 13355992207350703931434) (lf 1116992772475125814))) (node (node (node (lf 1089541) (lf 16644104312) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 1103492968507588616) (lf 2751782949) (lf 2751782949)) (lf 1712209) (lf 3383707)) (node (node (lf 1302667) (lf 8265096200508301541416) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 6272640657369000624136) (lf 12282388627) (lf 12282388627)) (lf 1777753) (lf 3457357)) (node (node (lf 10134659209) (lf 123157382692916) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 7453223273088327909388) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 1116985075625295912)) (node (node (lf 10625756950164884652048) (lf 9150539935839179931724) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973352517) (lf 6272631663363885400096) (lf 5973352517) (lf 5973352517)) (lf 62129856929895) (lf 12482723851))) (node (node (node (lf 13221798021) (lf 9150359765465805717532) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 765696606900404250) (lf 129205167038635) (lf 129205167038635)) (lf 1080987069898653840) (lf 3277079)) (node (node (lf 10805715081) (lf 126455112319016) (lf 10805715081) (lf 10805715081)) (node (lf 7986405415) (lf 7969849198544423469064) (lf 7986405415) (lf 7986405415)) (lf 15101272277) (lf 3457381)) (node (node (lf 85231410240267290920763402) (lf 8265096208204882935862) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575585) (lf 8781559983183671934988) (lf 12953575585) (lf 12953575585)) (lf 61029808136231) (lf 1116987274648551468)) (node (node (lf 1335331) (lf 1035944469373681748) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 7305793449980110340134) (lf 129206375243971) (lf 129206375243971)) (lf 16175177937) (lf 1008922874092453972))) (node (node (node (lf 221195) (lf 9150620974244193681436) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 1103490773510832196) (lf 11611185293) (lf 11611185293)) (lf 121510599237781) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 9150449846254446313516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362526761) (lf 5682263784414951669772) (lf 4362526761) (lf 4362526761)) (lf 1810589) (lf 3441021)) (node (node (lf 86322065875085) (lf 864793389747929146) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778691653) (lf 5903651740395191353366) (lf 6778691653) (lf 6778691653)) (lf 925799) (lf 837769595577647158)) (node (node (lf 55528357437477) (lf 9150639020528540401750) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510062301387) (lf 7674728344649111994430) (lf 121510062301387) (lf 121510062301387)) (lf 1108019663920054450) (lf 123154631262304)))) (node (node (node (node (lf 1335429) (lf 15435874315) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 136354877866086) (lf 100616656707747) (lf 100616656707747)) (lf 7449731143) (lf 16712122612)) (node (node (lf 7527046286980976582794) (lf 837761896379007016) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131952939434128) (lf 7010438362724686807048) (lf 131952939434128) (lf 131952939434128)) (lf 135804250415255) (lf 3309887)) (node (node (lf 10256777031044682629126) (lf 100067638165556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 102816283967642) (lf 7010456379322219577356) (lf 102816283967642) (lf 102816283967642)) (lf 1585320401457315872) (lf 10470121500)) (node (node (lf 10805829783) (lf 9150593972437638709312) (lf 10805829783) (lf 10805829783)) (node (lf 1035945575865442438) (lf 7010483408616565243930) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1071986469458690218) (lf 864793387331960843))) (node (node (node (lf 4630585349) (lf 6862945485923151052828) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 666609718516678668) (lf 2751766537) (lf 2751766537)) (lf 62128917192781) (lf 3260681)) (node (node (lf 1695903) (lf 8265105207707556298792) (lf 1695903) (lf 1695903)) (node (lf 3557072917) (lf 7969741112153366380552) (lf 3557072917) (lf 3557072917)) (lf 6510288983) (lf 3424597)) (node (node (lf 14563860617) (lf 8855473082258443518004) (lf 14563860617) (lf 14563860617)) (node (lf 106115691405495) (lf 7305676342096147333132) (lf 106115691405495) (lf 106115691405495)) (lf 15504007363) (lf 11275427880)) (node (node (lf 123705863954589) (lf 1080976068271964236) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973254153) (lf 7231979448788838760480) (lf 5973254153) (lf 5973254153)) (lf 132507192090831) (lf 12886007872))) (node (node (node (lf 319495) (lf 7084369465202851627036) (lf 319495) (lf 319495)) (node (lf 1053944578930204810) (lf 1103489671851704356) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 14295916739) (lf 3391773)) (node (node (lf 14027071633) (lf 131952670539816) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 7969876220142187741192) (lf 100617327796375) (lf 100617327796375)) (lf 14967087259) (lf 3539307)) (node (node (lf 12550660251) (lf 963870382527004726) (lf 12550660251) (lf 12550660251)) (node (lf 13624713411) (lf 6125012668180596998164) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 819754091852234763)) (node (node (lf 11208532131) (lf 14227898452) (lf 11208532131) (lf 11208532131)) (node (lf 15772278987) (lf 8191246172719034187814) (lf 15772278987) (lf 15772278987)) (lf 1007667) (lf 1117009265149542484))) (node (node (node (lf 1269899) (lf 8633850937998068514856) (lf 1269899) (lf 1269899)) (node (lf 1062944631225090188) (lf 1103503967650562116) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9003002017000365523092) (lf 3162411)) (node (node (lf 12147925139) (lf 954857685714108460) (lf 12147925139) (lf 12147925139)) (node (lf 8120705077) (lf 6272559594774731063308) (lf 8120705077) (lf 8120705077)) (lf 14832804045) (lf 3383707)) (node (node (lf 720662262378037388) (lf 9150539925943575281722) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 116561924366530) (lf 7305658333195195957270) (lf 116561924366530) (lf 116561924366530)) (lf 8121098341) (lf 954863185621057590)) (node (node (lf 95119098552483) (lf 9150621011627589025888) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912724033677) (lf 7969930293024530235454) (lf 114912724033677) (lf 114912724033677)) (lf 958517) (lf 1117015862219309152)))) (node (node (node (node (lf 1597575) (lf 1117021359509012586) (lf 1597575) (lf 1597575)) (node (lf 819747502366670982) (lf 136355548954736) (lf 819747502366670982) (lf 819747502366670982)) (lf 14966989007) (lf 1007675)) (node (node (lf 253963) (lf 9150449844055423057960) (lf 253963) (lf 253963)) (node (lf 3959857203) (lf 7674521149379438624776) (lf 3959857203) (lf 3959857203)) (lf 135804653068439) (lf 3440961)) (node (node (lf 12282159251) (lf 8486367063997741006900) (lf 12282159251) (lf 12282159251)) (node (lf 4094124077) (lf 8781343810401557757964) (lf 4094124077) (lf 4094124077)) (lf 123710025113761) (lf 837761898996252712)) (node (node (lf 12819095707) (lf 1116998268758032448) (lf 12819095707) (lf 12819095707)) (node (lf 581701) (lf 6272631660065350516762) (lf 581701) (lf 581701)) (lf 16175177963) (lf 102261292744715))) (node (node (node (lf 10000343173) (lf 8633832917002489233436) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 1103489670241091596) (lf 92919941079177) (lf 92919941079177)) (lf 132506252353743) (lf 3162383)) (node (node (lf 2214731789) (lf 123156577386536) (lf 2214731789) (lf 2214731789)) (node (lf 134152566751396) (lf 7305676339897124077576) (lf 134152566751396) (lf 134152566751396)) (lf 66526963769429) (lf 3359063)) (node (node (lf 14563942537) (lf 136351522422836) (lf 14563942537) (lf 14563942537)) (node (lf 864796144299327646) (lf 8191120057635816423436) (lf 864796144299327646) (lf 864796144299327646)) (lf 1053968771877191842) (lf 954857684640038923)) (node (node (lf 10805813393) (lf 9150639015030982262860) (lf 10805813393) (lf 10805813393)) (node (lf 663561) (lf 8191120070829955956772) (lf 663561) (lf 663561)) (lf 131957436268750) (lf 1008918473160097803))) (node (node (node (lf 1368199) (lf 9150422815860589019164) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 1103489671985922086) (lf 24741897609229) (lf 24741897609229)) (lf 14430134419) (lf 3522845)) (node (node (lf 1812111379) (lf 9150404810258172526636) (lf 1812111379) (lf 1812111379)) (node (lf 855784546461073558) (lf 7969885227341442498568) (lf 855784546461073558) (lf 855784546461073558)) (lf 122060556353738) (lf 3482023)) (node (node (lf 18143888236557) (lf 1080963973644058678) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 7453178241490100633620) (lf 14161600707) (lf 14161600707)) (lf 1071983720075411622) (lf 1008905281906409524)) (node (node (lf 11476983971) (lf 9150666041026793046100) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 7231979454286396899370) (lf 44535388921925) (lf 44535388921925)) (lf 2007251) (lf 1008923970718318603))) (node (node (node (lf 42334217707533) (lf 7822230227550390878248) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243495) (lf 5460866824533992112136) (lf 4228243495) (lf 4228243495)) (lf 52232775720983) (lf 3506477)) (node (node (lf 12147990677) (lf 1080958476085919788) (lf 12147990677) (lf 12147990677)) (node (lf 1405189058061565992) (lf 7453151215494289850380) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 53332690001999) (lf 954848888546885643)) (node (node (lf 990879889489035404) (lf 12483067962) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 954875284410613892) (lf 7305766419586253045782) (lf 954875284410613892) (lf 954875284410613892)) (lf 8120999977) (lf 1008906381418037302)) (node (node (lf 99517145063557) (lf 1080990361923141732) (lf 99517145063557) (lf 99517145063557)) (node (lf 8117504253868195217548) (lf 7969903274725300846660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023543) (lf 128652189450340))))))
set_option maxRecDepth 524288 in
private def p19739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c434682fc8deb10ac05c46ed98561512373c02701d60b0410446e5859a31943278c6c8dc70d541bd46e1819a0fdc04a46df86aa0df21adc35b06b217ba13ac2750c511b6e06b844885cf1ac437942df85be179c17343018c2a0c0231fc05f0c7d16ce20c85b28db30064654420b80ae082a34ac0570d291b4e0c28c70849701c4125469384fe1a4a366c06118dd021e036808680cb014c032458f8c3a163a2a2c5f30a89083602b820c810701b404143c780e60f1a1c3c059070d084602b8210842b015c10a420f80ae083a109c0570425047602a811c822f015408b411980aa046208dc05502350f1603983c4810b01b404242bb8bee0aea235c5f508d511a62fa8468879301cc1e443098c3e0c22185c61f0615119e2fa84668d97218c42646a38dc61b3232bc6ed0cad1a2e370868a8cdf1b9433746918d461a42342c6a30d091a0635186808cbf1a8c32f46c98d961b2235dc6cb0d751ac636586b08cbb1b2c32e46af8dbe1aba367c6df0d9d1b0e37b86d28d331a6436146c18d821b6a335c6c10cd51a3636c868c8ccb1b6433246698dce19a2310c6f50c411bce37986208de31bc43104c878182014c6434c6580ae3192636c0e100aa31b2626c4f91899306e0308c1a813301d404c409580ea0252161c5fd0585302e02f8c0a843f017c10f43db80f60f6a113c05f044d088e02f82228443017c110422580be089212dc07904b5094e03c825284ab01e412a4c1780f2305a12cc07904b111ce2fd8472872701841c9412b80ba04aa049c0750125024603a8090812f01d404b44798bf611e223ac5fb08e911c62fd847088ef17ec23b42c18bfa0b02162c5fd0589185e2fc861682b301dc0ac439580c20e521cbc061072d0e460308390995f181430c4c2f8bfa30ba613c35d184d321e6438064995b14ec0164cab8b4218a233ec6df0cf904560c6805705a20452654c02b0411329e291844c873301841cc4ca58a1e328e22d84e48d2f1b0434b4003859a000a650c0770342193264fc029002a0df2035c05b00d512ae02084aa993b065c05c437f80560dfa322c1d70409029632280a498df036420e80b88c9b0364321c41f017118fe02980a500a618fc32186e50dc218c43268c6e993714742544c6f98de0192320c0a50d52190263bcc7703611a5634a80a498cb09e46324c9981b2325a354c6e70d51325e03c80b898eb029463a811698e7017c05c4693831a01bc3494c6b85a2000a349c0e105a23212043c031010d19be31f80a48417082c10743338cde1b8434983328d4f014c116803500c919ce1a583328b67060405585b3066617141a4829a8007014c00186c10ce60834006800518d5000e02986390ca2000a34acc730425195636c86948c931a64353414f860e029432a814e81eb192407a4c87990e06b264ac0ab052918f631a863c822b038408a424b860e092a63bcc770cc5316e02d803f18b531f603a80cb04de31f2649c1cb0a59324609683508c8f191c0524a119422159c503469b84360b82347c69b0d1d323e11e82e4991b07040bf4171819205c2317c62f0d1d192632486e70c65322e21080b890a3031c42846778dca19da644c6e10cdd321e33186358dc218d2642c055014a31d408e4c838dee1a3a640c0b7068d27a624089e88c771b9c31d46ef8dde188263ec047012131ce639866e90d3015c63e485180ea00f4048484b909621440f9886898ff190c0524c7d83aa083a630c05518c1000e0328003022931ee03d841b017131e663a80a498c331840524c778dc2193263ac64d18e71b843214c618c8a30c408a417180ea05c4630464b8dca192a638c055006a0304631c065014a318c3184c6f8452087c163811498db062c08a466d8dca19b232ac6550dce1902327c64f0db219c2635c11500ca31a632586e50c61095e03c825698cf015408a462b8c5619ca105c673014a18ac32342038406005c1054c6583aa0832631c6e50c7d3186022809098bf017c0eb821e98bb016c62dc0d100d530760218c1c83c707840f185ee98b3134430c4c5780d2052262ac12505c9314e07f86e98bfa314a317c62f0c071ba431044838c060e142414c5385460b02628c1a706851bae30486188d8f1b1c316c62d0dd61882627cc2900591a6e317869a989b06fc0808178989717ec22984c709f204042394c498bf60a9408382c0988f13b43144c458c0e133430cc5f90c31310e32c86b78dc61ada620c5f90c0a185a61fc0d5052930f624186b58d6a1afe37b86be8d070c4c18a82b104a9113e3718682838b0a4c05c408b89f6022c0e2817a888f111c056844e987717d4259845108cd076e0ed81d9062d30e618b8c3780f2076412a42bf8bfa0afa61acc3515d20e9456f4c3587760ea456e4c3380c20e4c305839098631b643274c2f854a0afa616c0b1016a00b2615c6210d9a1b8c3774c2983b607742f74c2780c2108c1c84c25885a02e2611c4f3080d30862d486288c3717e430d44ab80b60344121806a894b12ac2f284a4983f107403083550725307602d80d300d5306e20e8390983313ec3144c1783be094a60ac2610c4219f436f86f0982713cc3144c118bda179410d82e49817155c60548ed8bca177c269861890c70c9c19688ec909b218c192884c981f115c22c802c981b187c150833106360c22605c1df044d26ce21a84391365) (ReplayFast.packedGroup 6 0x1a4418582490ea91ce62e4876f086e2d6c36e871706420cbc313874519221d6414784910e720bcc39b4491815e0084095807b00ee124239cc5f10c3e01ec03c87390c421a441858249104a166c29a87850ad21e223a6c07500f201dc58a8b9502c62d623a2c76f0df61b722e4c6dd0ede172414486fb962e1e522e4cb5b0c4e01e43b784370e2e02c403d8cc10b3217244128615064201d403b87450df62eb458f8131026a2d840b18b9c8e8b01ec03a807717562c74098813516be058c5cd46fb8be2187c2c686210d220c2c15087948b9302bc010812b0ede10dc5ad86dd0e2e0cbc03d80770b923244248c6fb167a116c24884e68df701ec67084eb0ff612fc3ee45c996b6189c03c807504ee029c14d81fd0b911b7621b86dd0e2d0c2630f831f06111b7637d8b5b0ede02bc1a38c910c4e1d1419085f10c3e0084057812b164606a40e586f30d921b74176876c8dbb01ec03b877f08b6139c27584fd0dba145a3a2c07b00f20d4409682c1058a1d642f5859b0e8a07f4144874d0f0a0bcc393474d8afe15dc39647458026008c102828f0ffe1d342bb87448fff0c845b2881d0aee1ffa5b2c5f10f93187c184477583fa09da37dc0af067e1f2421b86fb004204ac053807b0eea2c8c67081cc8eeb02bc19f87c9086e1bec3ba85c9004204ac03d812d0262041c67086dd0efe06ac5dc4b2380ea01dc410cb2310411d6614e82a1053e0b043ac4b5b815e00843ae812a967b01d403c8307167a05845b64b239b122d940b08b22962f0cc43dd4821962e2e5a07ac0bd01ea01923fbc4ab05891f5e22684028f930bc43dd476797522ee40af8b428ebb01ec03b8ca2886f10dc3b3875d015e01d403b833f0f1f0704277817a8ebb1d743bcc1c106a11d9e03a80770c4e05ec096817c8ebb17242fe875189de18a236ec779097e1dfa316c07500ee13d40e1817a8b9317243ba82f70eb1172617882ed0eb910de01080af16b604ac625876f00ea01dc21b81c1025a05f43138d270f1e1f5c3da85f506620c6c150861f00f601e417482ef0ece1cc416282c103fa17ac3a8859b0612208221bc021015e2d6c0958c4b0c3e01ec03a807900ee05dc0bd80ff0c4e189427d84f51a4e1f243fb878f0fae1d9c15085f5063a0ba417587b50e6235241978285051e1d4441484370c5a0c2436e88210b9216b42cc4b5b80ea01dc098813502ed1eae68586ee8f3334a4233476f815e00840958799188a1eac3b7828f0f4e15dc3d0476f8ede02bc010812b188a1eac179871e962f2d6c0b18b169b1305740af8af88f330084057812b0f3231143d547998f320bc43b74d87847a19126c2c1d7047a08826c1c049012922c6458836d11450c2612483089b0307940f385ee9aff14742874c7581c231d26bec27f032631fa116c22d03a207d26bdc103058935e6065826b012935de0cf830f02b135d606a8d73833202e26b8c0d5033602e26b7c42b072d35b612a82970b3e16526b5c26903b2094a6b4c5310a89359e2ab8226810718f40414d6581ba03845774c7580aa31d26b1c04f0059358629b860d0bdd0cce13d81d505a20ccc10a4d5f815a16fa6aec0ad1ab708846acc01700d5355e0ce80e9025535562468d5388520e5a697c4231a5d31e60c28c79023535460cf830f067d353e18782529a9b0cb404083eb0cb6059a6a5c0cb012935261a881730c51351e19b82ab0621246e27d808f02fd23a648d832911d13516269861a9a5b072c2788d2c9a8719342964b7985962de26a0c451096211a269fc0ff058134f62f38d3b820e0b0269cc5e7058134de27884709a6b03940ac4d3388aa11c2698c59f0c5134be1ae83929a5b14b4293864d06a10e06026837a86ef0ddc00c83809a57033404a4d298d761bca693c6070c31349635783e69a4713ac22a84729a430a9418b4d1f88aa11da68ec06d00e2098a68dc2a50581346630782e28d87114c23946798d8619e268bc60f024a0b8a68ac5fd0c51344e0e383509a2313b41e884de9a1f13bc686c15509c1342e35b84689a13197c3104d0783fa3332085c10b08ed180e36186029a0b115426f4d03821a0b0a680c0f302cd33fe340826499fb0a941884cfb853e0c2a67bc07300da33da67cc07300e233ca67bc43707cd33d6037806d064e06ac0b24cf38a62163a32dc6af0cb533c627684e48a3f0c1c19a40d781ae147a321c19b01ae190a677c5fd040d33b629a859499d713d40bf4b2999d62aac05e8b2899d7030405f8a8a8a1b143422d84de99d30674074815899cf16a42024ce58596319a31dc0830c7606ba671c0ed054a0562670c45b09d2141426f4cdf825612440a54cdd81ca06540b5815899b7080c10282a70581336623f811c995b14f46564cd78aa215542f74cd586c20d7c2f7414f80e209ec0a74cd389e60ff208ac2d1022a193c1064cd1869e333e0cc8342999b0a8c15f4ccb80ba068c05c4cc98b42166a64ec05d1939331e2e786288a3f147c0e64cc581a200f40354cc3867202e2326c1a70c9930960d38c24998317042df8cbf8a6a166a65ec5b701711986071812a810b06bc042863b8c76198265dc04100d532e61ad837c861318bc1844cb786aa0e4265ac59f0b35319621483908def1bdc6324cb3859a31b2658c41d089132a61aa837898e300ac1bd4c6f98520812431c5f90c51213661482088def)) (q (ReplayFast.packedGroup 6 0x119e1b8846685731dac3e382b90d621fc23d2c15509c2138c2f683170b26208a358c7c70dae33dc35986810d621d4c19482648dff1f8c37f85a30f491f8e2fb861f063a1bc237fc6ff0e770c74194873a8dff17dc378861f0df1099603680710ea6099440446f980da01c43cf82650e751ac62d188228cff0cac194870b0b461be232ec32b06521be215cc76b0c4e0ae40e5852684cb07cc13242b98f8e1b5c267865d0572119a21ac07300da10d41b583e70d5a1adc61d84cb0fcd119e039806d086a0dac1f386ad0d6e30ec26587e2857312bc36b85f700e601b41b883e90d5a1abc35186b708d6119c2ea846505721bc232ec6d70c4e01bc039806d00e21f4c2d1873f0fa20ca40f982650cfe197435883e7085e14a40d481c702ca1bfa3f8c6d700e601b403887f10b461d043f68d0b865233be0f982650cfe32fe358836d07d11f1e3e386d700e601b436a86b1194710d41f34c91838e1d623e3ccf910111f162fb86028e7b349437846d7901201b4038857919221cf42d285a110361d2c67c81f3065233fc36b473d992201b403887c70e7a167c0f983290f8a099433c8cf89923169c2d487c698eb0aac170422383ae088a623c5eb0ac130d62f682e4983308f462f4be98cc2052a5ebc1d10456083235ac04b0221121e2288487096a1ad2243c4b508a2121a5e6c32b065a236a5d6c4f108e52eae2bc856f0b062802584cc35075a2c225cec5870b06231a041c03101052e6e0e8827f04192e5e0ec8204972b11542704b938bde0d6c5c7c53900592e0e1aa8c1a96fb0c5c1a34083817a020c0324b71818201925b7c5a10a760f3c2ca4b6d852a169c14d4a8d89ea2a325b2c01907211f3e2a787ce953f017454f83a1074e2e22042c4f708ed00e601c80848d8f1b1c28c4b638a4218a2599c06d00e62cca5b0c19116bf120408b4b5b87720efc5fd4b59877229ba5abc01f002213b4236837896a713b42014b51850209e45f4408582c6021259ec06100b62c5e5708ad107622b7254fc05d00b62a641cd8a9e95c30e945704b1184923032586c3a9076a2b42585c3b907822ff20eac1d5041521a613c8868951b169c31443e395ca0f8c5464b09877e0f046034ae1873e2b52527c5fd183123b613f8c6a8ac7158c2f1855e905b0f442ca47f5816a007c3fa480f831631d23fac5a50b3e0f6a241c4830c2e1fd4407482989da345240ec01f00220df2407c06100b60e941df8ae08fff114423347fb8c1214523fac0b50166181c28744838906186a08ec2150c9e04723c3c0b501521124623877d816a02a422685a50891120e26684d1095e1dec620877d09061e1a3bec0b3016a1334287877d0c2e181440a83850fd11df6030805f00ba2e3c1668bd68ef7182430b477784d20a52362c2890409145602f805d05460b92241c77d0ef61ddc22884830a2a1afe35f86c48fe733bc13b47ef802e087a3f5c4ef02fd1f760e887cf8502083a3e0cc2d072509b60ef826d04aa167c14b47a7815a170a19ac1e3043d064e0c9828306691e560c780dd19c91e3e135877f83be0952286c4ed079614323b7c5fd1841050e02e805b0396050a3afc60f0bdd1d6627a85288e9b066464b44658bb211942a24731865a020437886af07d51cb62678d228e53012404c472780f601e465f471f8e3e0c2c14487270e5a15d440747278e3e161c2b787288e3f0c2c14487310c0a1d34393871e8e630c2c14486170e621d36414878b05e61cb2398c7310e4f15dc2c287268e63185c38fc7310af6201238bc30b05121e9c142871f0af61e82185c7b10e2e1d341854755816201ec03c85e30c0a1c723a6c4e900f601dc47684e486170c2c4194717861620cc38b8c450fd51cae3958b1107be2c32395c3e107c62e22391cb83059a2f3238bc47b0c2e1bce05880af00f601dc2f2850f09cd1726269861889931324693430b8f2a1b743aa830b086e1cac38b86f304920a8418f85f100ea01e418485c90ff60b2c585815f03962dc2379c75506161cac39187170e9a1fcc176875f0bfa1bcc65587c08de7187c3e7831f0be21fcc3f786f30d6202041b8875907d6167c21a87f48edb072c1a8475980f601e403b859b0bd213923a2c07b00ea009400985a10e891c8e18584e905e61c8c14787ef0aee1fd235dc6bb08cd0c2e18587170e5701d403b878e86170c2c36e87dc8e3b166c2ce859f0b810c2e3aa830b0f0a15fc2bb871d051e1e2a185c80b05e612fc18f85f10c3e10dc03a80790c421a4418585770ad21d64395828f10391d6603d8079105a167c147859b0a6a1ca2185c2a1063e0924184830b05962c2c5be815f02c22dc409d8b528e9b02bc0e5834706a11d161be840489231d14591830709211ce603a80770e71197e27884c50d85059e310865f02cd124603a807709222c8a3a2c0790e9a1d140af816116c51d163a6807500f22bdc0ae8b208e7313d40e3817a8dbb01ec03b84eb0db91ad635a84688df71a1435e46dd88aa1392248c49105a22d445b78163161118be0188064892301d403b8b9316ae058c5894437886e0084057812b092213344194491815e008409584370921172630f807900ee0c2c527862e8923349c4194437886e1dbc5ad86dd0e2e172439c8745065e1bec64884908e8b1c5c190832f0c4e17c430f80b100f601e466086fb0b32324441287590c42) (ReplayFast.packedGroup 6 0xcdc37f47f18c1e049425347e7852202e237fc77f18e91abe023809883cb179c30b40898fce1bfc044877f00f6027c0aa817b016e0f4c61684e102fa1a0c0f285e5025a070435747ed8c1a31d23f3c02704a91f8e179887c8fa713a431447d188360f6a3e6cd2908d51f1e22887aa8f8b0aac6b047b386ba108c1ed47af91020bbc48a47a58b1215c44604525883614923cfc5fb0c51042e27b837502151e6e176895e8f2f28542b58a0a8ea7048c252474b833e0d0a3a4c2f705f22282301c2f70c051d1650d8577140d1d0e09684a48e831174016473f85ee268239ec2f1123d1aae355891c8e7706cc05c47258c1a0b8238cc32b06462192386c853064e248a251c4cb09451c2e68481688d8f10e436346f9867a0b8a379c26904891b9e302855a8daf0bd417488908dab013c1be46b397d20522358c36f187519fe33f89a08d5f0b941a246ab85e2243a33fc2f71419197602a8c788c770dbc6b4460385da2512300c1ab134d17de490891305e224f22c9c1950399163e1b785448abf15e4438453385e2245a28fc0bf0c7513760d28cde829f06340a7448781c61b9a233c601090d00e605f8038886b188c3f940038462000a1f4c0571af90cce0c7833287cf09ec28f411584fe0452173c3ad15c10ae61d68b0a8323064466c422d806a08b2132c19b1afd092e0c78ce4845f09ec125416f89de05ba0f3c4f30e89059630386f281af066c06b4087817a021a044c55f0e150106020859f02ca20043b586d700da01cc03885a31a161d2a020c1650ed60994020806d00e60b9c36b4041811201b4039804100e22ce43b585a704aa0764597880903e61d4a0d7c3db08aa0d5c23b40418ed6059411782b901121b5c1ee862700da01c402081af03ce106c2118b3b166e0f9c59683e9074e2a1a1f3c06d00e22cec0378b15167e0adc57b816b164214a4289874103e61fb20f3c08900e201b4313876b0dae0f741178165057201040d7807307b6119c015801906ae0d7439d8209166a2cdc59681e7085e0f9c3558543190619fc3cf41e780da01c41cd8b3a835f01bc036877f013e109c211825504ae079c0aa84e116262c7c58d85e50d5d027e1ed802b06c6343412c40418ed6059415c865d0ed60594132861d0dae17dc039806d013e0104217873c80831dac044806d00e21b5c1ee8b3b035e00641ed8423166e0e9c5438041007e2cb415b8af6835f0224036807116761dac0b282b900de2c5436b83dd0c4e06bc2118b37074e2a1c1f48b2d056e2bdc072813d022213741e9837b08e10fa61218202835f01b40388b3b07b60d5c1ae8b3507362cda04fc76b02ca0ae4132877f0dae0f7412a802b07b6109c211861d00e601c42b188170f8a14cc2c740898ed6059411780890196099421a86d707ba025c313809f02de1cea04fc3dd012a011c01e809702b618742fb809b0002027c037807300da01c438c8beb174a2eec560816d0d622ed403286370cca06bc289873c82df055427140898ed6059411782650dae0f743138593015a03341ed802b00320d5c1b184e10112157c04c816f08ee1dac36b83dd0132119c39d820907d102262fb85a701121c3419586028b271b5c1ee86270572360c04b8095002e0064023859307b6106c12a84670e760fa2233c62702aa13842f6831687d31b5c313806f00e20fa42338b9f177e2ef40b68529175e144c3f683710f99119e233836b0fa1119e0f984668d6307c40f6874287d301bc039806d00e20fa45d086ab0d66055464186810cfe1be215cc43504cb1b5c039806d00e2099419482b88cff01bc0388cfa8b27011468f455f815a095401583da845f05943b586d700e601b40388593045e099415cccef0ff908be3b581650b2617dc03680710c3a1ac4117855f03d6188467f82b88abf01c40398bbb00da2ce42fb86d70c060f7433f8099008a157a33fc07300e201bc5d2806d167205bc2afc2b716d508be358876b02ca19fc2fb85930c0601cc036877f0abe09540ec829101962ccc597822f0da9157e3b585f702ca164c30186b10cfe1c94037806d00e62c740d0877f1666172c5a782550a9600740f38817192e10a42af47258dae1c661ee870b812a1bfe00b82548dab1c940f987188d631dac0b285f70dae164c30183dd00de01b4038842507b600ac00c835706ba136c12a8b1517422e8c695839b174d1abe2a78565102d19fe2fb86d70b26180c1ee85aa8c0718742d388010c0633e22c9c32904ca0ae636b807300da10d415c8742886b1b5c039806d0b4e0b9e40082b999f232fc36a42659036169c3a441658ed610d43b581650b260b9c132861f0b461b5c1ee807300da136c15c8a430cb7032c04b45938b460ca43a9446786e21cfa173c76b0bee0b9c3b586d700da01cc65144358f8e208a15cc1550f5d0996037807300e2294c2c98a5082cb1dac15c81650d620994191831d0f2d09960b286b10f8e1b5c313807300da119c67b83e70fe210bc29284350b460992233c6b30d5e1a0437f42658f8e1b5c313807300da33dc1f483e70fe210bc29284cf08ce1e6c39f87e30cfa34720b2c6d700e601b465181650b461f1c33f86b30d0209920b2c7c70cfe1b5c38587b302ca1fc467b865b19e9059636b862700de01cc03684350a4a149c21781a907ce196c0b244358f8e1b5c26784350fa51ac63e386270f49))) (q (q (ReplayFast.packedGroup 6 0x369e0fe82be86f301341bc4da582560aa41604bad899e2eb26d1c1fd185d36862cb8c170ac9367e03a807b0809367603b807b09c933be15c8cef15ad366e08f82e49a3304943f8c7f10bda34626ccc60d04362cba063c0c70129365e09f817e9b2b04841a14d93883611224a9c60d0ac1227e44f895292db25b44d44d91833205da22ec45d06cd363e1558c4c84ef096c13b4d8d83ae31326c5c2a31ac1362612482609aff040439649878c3e18744c34d7d8b6a165a6bccc171a51352603b8079062d342e03d8d0a9a5b069c1894d298ac624ac6134ba392562e8a692cca509c51afe05586be9a3b02b414a4d0d83b20962685c3570059237618f831d11b9265e4cb89c29a1317b4160489f8986227a67fc4411a5533ee1108c4c99f3272c2724cf788520e4a5d2cba5121133d6240880e92db262c198896c8ebf0a8c3af4cf385f60bc44484cef873e2b7a485c90b09c9339e3068a990bdd320e1aa8b8897d3224444d83311141137626e8140975f02ac1a14ba5943a09244c54ba184a6166a07dc0fb00592e2615382a900592a661568a988dc3017c3f1449780921b82245c497091617ba54cc2af00591d2620f8448836705440d98178862b0c543a488d905ea26a2543ca8709822eba4cbc36b13c5264609282de92b703fc162495392b6254a4a7c94f132212f44cb494f8982253a543c9e3097a27ea529c4ef02a2139239dc19b0a1d06fe0df873a862b0c5449f4a1389f6339a4c9c4ef09bd1b5e44186d71141223e219888e8fc70174059834305bd1ebe3f187ae911f0dac25e8c008f5f223c3d747e3974a1f8a4aac579120d24ae305855c922b2e2454c83a717091fd60aa84e48dff02ac1a24683920a07cc49c41f183e607c443c46798bce1862284c35507290fc62b58a12811315f404443c38c1a1572131cc79057d022634184f5011217b42f082630c520f0c27a815509ca1fd439c8d0f0a12141c0e242638112098c0db43c3855617b434184f502aa343c272850900f62a1a131c6830bce17220bdc99312560ba44aa409f920e07cc49e408b877e289a044c08b0112055434181c709ea294c18b817b002e35e2044c155062e027c585868309ea0554529801701920c5c3bf802b003a2e8404481c30a0e2fa429683db026213942f282e4813f1a0c27a80b70a12027c0b7408b87e21bfc04541b78af2287a045ca1d121226a4192868309ea055418b8247011614240db816f02f60f0c03e8cf30cf2098a1f8c3f10dff0554189833901150fc634184f510c60fc437f833d01172e84341815514a6022c00e80b90796141c0b74443888610ec05c4683990633bc34182ab054a2452677ccef1666320c3418d3f122b245449a4cef99de1a0c6418c530e7f1cfc49a4cef99061a0c355c9a105e2258a301c6030d55113e2f9844e99cb15e44fc4cdf8bd2115c5974cd98c1617bc5c7c537171d32fe570802c99470dcc23b4c9780560812641c57d0d051ff62bc893c8d071ff462587fd08aa1a0a63cc1f903fe00b25ffc88305da2242299c53305da0bdc4a649e585e2264a3fec9e5141a27944848bff177a27942f98923127e1ff450e4c75927e26a4174896c989b183c62a4c3b88ba35825ffc9e513c5237e47788df11b5279662286830bca185a4e3c04b0c89022627781550112138a341c4ef02aa343c27289e513950fc6277815517422c2c0d9868309c60fc40bd437186e2271a5f5ccd507312d261b58c0117fe0f845a44be99a56190c0bd4bbf815a143a35fc0b70891145e35f8516977b0a9469f4bbb8d6e11a407882c0976b0dac3cc4b0b868a0c4a491c61d1439242e21283da82fb0dac61d40c982f205f4064809486ff005c1bf487b9616248c19288da8fc721ec17887e290f721ec17d890a975f130c4e6495b897a256a5d3c95305d622ca4c6c2f905da221a4a7c4c31319227e260894e911f223c17482eb113d2e9617b82f905da22124f2c0af0d05272e212850e8faf01d403d80a701621f5a4e3c4510f3127164e284bd0986271a4e2c9c5098227924e2c9c50976272a5d1c3910ac52e8603b802314a5279625989e4938f12dc4e34b1b89f204042688b1b08e521f627c8101189a360c0be47af8f5e248a18ac87d12490ace03b807906290ac615882b30059252e03b807502f9223e44782f512952e7e176879096d7134430d4b4f8202323234dc60d0d352cfe19b8c74966f182462c4b33866e1de2597c5610aba2cb621583908d07069c34146ff8556182437f4b218b5618a258fc33706a12c7609d8350943328642bc8a049637179462c4b158c4e1742227c32903e6113a589c329109d1bfe37f831096170c8c19488ee95c3183429c85ee950f0d143414045808a032c0484a5384aa0c5a299c5331249294627c810108ed290e2fd85a509ee18a248fc3bb076a0ea45fd444f8dde113c35182bb123e15121c0c4eb08aa0e02490c4cf1a59237e17488de870311c469183570701247e1b480f108ed1e7e275879e923b13ac22a804f009611da368c5f9055618242f746bb8d761b42352c6c10d49245617689629227070c3ac490f86ae1b523f6c33704361fb23fec32903e61ff243ec2fb1105214e06480909047176c2ee855a903715f449a467d89022c12133c0810de219f413348098556200630682e48f3317d43cc47fd8de21b3c31d47f39a8e) (ReplayFast.packedGroup 6 0x3b40ac47658762301a3b1c01700560df23aac7e50ad61f8202cc0590afa202a3a3c0ff12951c9e03d80791969124603a80790ee9016602c883281c302c4057807b00ee349202cc059004a0084009802318821f0203fc5a30e4d016606f8d2d00fe348402c87a30ad61e8202cc49100fe159c02c80e10f69159e6908d8c80b301646c580e181c2185a02cc0af00fe34841a4833f1a5a008c113849100b2018c4098789066209142b381fd0e8e092440687378eaa185a2b3c079075a2f820b5c5e70bd6156a03fc059092220cc2b387bb18821dec03180130046089c122816b0ef61cdc03f878b05d21d9239bc76305d21e22383c3ad16b5159e057807900ee1dec30b8dad0bce2df2248c05904761cda0b2c54d15c5016602c80df02ca20ca208c5e7188d05960578079004601dc30b861b027e179c3028137027a2df418c822702ca15ac40c416580ea01dc0bb87850e0e12443d0414f9a72185a070c07b00ee17940b284e909c9037e3bd883280ff159c405405980b234b403f877b102501fe02c856b0ef6201202ccd2d19f6209402c854d0c2e204a02cc023044e02c4057807900ee2abc55280590b861c742f58b7d15620c6418387b080b3008c113807b156a104403a8a8500ee2a9403c8aaf00b202bc6d78abb0a92204c40685990b3a168c2d085eb0c321d1c3e18b7d01be020403f814f1561037e03b8aa501be03845478131152920962f185e7015e01e403b8b7d06322b2c412871d816201ec03c871c959710dc0118227016201e42c585c3159636bc2a688189b5f2abc2c68aba9597008c113807b15962a7455a816105a21e22159c2b3131936b61598d8d850a0c2a690c07900ee348267dccfb1a5b31044194cfb99f634b46c5c56b1009362622d84e69a5b185c05880230eaa18242e1822715c6152c5594cfb9026008c3bd82270f122acc057807900ee185c2f38b7d05922b22678c1fd12b5334e014846119e22e365c684de87970f2c28384de98ef032c0494ba7985e346c025824e90a31594613859484d709ac428463d8a2606240d840878c7a021a4c6c289061524a60e584d4921b04d4171487f8bf217ec2fe887f174e24a243fc5fb131a17ec2fe890d05e621fa21ac5e1004601e400980751a9210d41854c71838e149a61ec63100c9249e0798926980b17ec5398a3114f2010c36f4bdb8bf61b7a2c9c57913bd0c4e0e0814a84a3164c189424f849e09441024b9998be087c0f082be96cf0c7c6c44b5d802e31c20b7c3d102dd2c960d08d2c963313b426f418b80a6015402c8a9a8307062c0c18a92818f114c3078125095100f601e80c69427011c6954933809a11c23ffc7ff08a230f2465c5351425230627c84768b0b1104669457f8b6a33b22bbc27f042515ce20e839682c305845e9854917b505862a6854b180905762b9816102ba2c922b9cb1902c62e622b6cb5d02be2d9a2b4c56911a907be463888103e621e20f6c1ed03de24ca2b4c5730ad223142b688c08ad315a42bb88ca8ae715cc2bf858513fd235663b88c70af2235263bc5870b0228225eac02506f52f266c08252973f03642254b95815602dc2254b8d834205625abc18518ee319a25bc2cd096d2cfe0ef821e967b108c1ae83989347080c32289658546012c16046a581b2090403545b18a920e1c35285b092730f4467845258a0e149426f4925824a0522479c7ad15323132478c04f0411207638988f511e2185c302856b11e507960f282be8fc72e2401680f705811eb629b838d0ac11dc61518d8d19f51c4e2be88f08daf17f46c546bd820e0b12342c5350ab911be1ec84de85f3013c68542f58dae0be417582f512990be649282ef122d0b9e4b289a305d224e211fc19502b105ce11f8c5e82d70a1c10440a989d62e5200dc16b05ce017c02e801b0ed20bdc17680a900be017402d8b9f05be0d3c0a0401b8fd205ac00d82e70ed2017c02e82f705da05cc054c77101521f8a0b9c2ed05f203c405a80b30a1e017c02e87910e662cfc17287ad0bda0a7418e81730e2611bc40e84e082e7017c02d86bd0d0a0aec0f5824482d70b9c30b882e81530aac172401b80ba016c0a3816b0ed20b9c27580b50166143c22a84e10152017c02e805b003604040a48159039a316459f8b9f105d05ae3b480b50166143c173805f00ba016c00d8011022205240e0816b02e61edc27082e90bda0b943c842e7967a20bc17387b70c121da41748790967b0b9c3db82f70ed12076059805d00b6006c40e833702b207040808140903b017c02e82de85cf1da417382ed0f2218343bec57110291c4e3fc805d00b61f646a080f101e605040e087128a33030c28c44b785962f22173c4b7105e36bc5c685db00c2016c59e86290efa20741734b3d8bb6018402d8b570f0e0b9e59e82e716b52e3630480b300ba016c00d80111b5a1aca25bcdaf105e1fe4030805f00ba18243028791102a1fa41c284b709a22f541668b8c96f70b2c1648b7a9b5f181c41787690c1e2e7a6d6c147038204426bec05f00ba17ac2f182e48a2b183428a4d33859a12045e747198aae0882386c6e9040d0f9e38c870c831b06341f34a138b3e35f2047c08f14251fd627787f48b9313ac69945b38c121722200c2830b650ffe200862707fd36ae1648b9a841f19c431b8065000a083a407c06f101d36a622085b507b5)) (q (ReplayFast.packedGroup 6 0x2ee0cb81190235000e57880db14fd0006093864b0176001c0c081a3033e06345768d6515fa000408b8b070006359a0c6c1810346067c0d38aed1aca2d7c5824127800e18c404d824114fd026e003809b047a2bcc01a818716e22bc41d6819715fa2bb42ab8001160d02ee003821b017629fc1dc8afb077e0eb40938b00830f019406183b9075a2c0457d8127983e2bf208dc197032a0c3c57640bb8482001e003811b14fe048405d411b8236001c0cb8af10182014c0d28b05033a2bbc0d18af90136060405580650c6218d433b8127043e2cfc0e78af7154a08bc20c840f04ba0a5c58385cd1601049e09080068237001c05980af147200d401b8af315f6075c110821f0c1a0b5c093835a800f001c05d811b01563562003caed000e1004576400795e2066457c819b160a065457781870442087c0038547058e2c1c63682130ca1061e578819915f20654577809b016e02cc0578a37147607840ef8af706320c1c0df81b9106e224c193870a82e702dc0558b6500d502ee05587ee8137026c05d817304722bca05dc0bb02422bb205dc1870176026a0c3c229043e005c055806b013502ee05d821d0226046a05dc2290156356a04dc23b14fd001e38c800715f901560d2819b15da10045784007830e02ac3d18982800308a4000819901762bc2000c24115f208a453f80550002001c04d80650c62192c125405594fe2be42008af100aa00d411e8af280ab066c5828419032a35945778283045201540c080b70156318c0618b010596092c3288697031a064c57b83050782077c1298b03050e329a05dc19f15de01bc1208a7f07320b6c05d840a85b7069c5828419033e2bbc0378d65030202dc53f80c1073233d416d8afc8c7f01bc630463d84d20a5a205c1d715e510060d4811302810e6605b80ab016609f41418af715f21d340d1814085b701bc407863f08f600dc65b8afa84f7014c140854b041619bc0028c3c817706640d38af10f422c12001c023003a000c2ab80bb0cfa2bf2001c1df15ee075c579847b0056008c00e827b15fa12045828003184909ee2158398842b068c0954187875a29fa08dc0d104820884035804315f600642a38aed01b62bc40c3824100b20b1c51c814507620e7c5808afd0aae1b3460d8553160e11ec246849902362c14169865115f2084e34b86c10801059e061863c81d315340e880db15e203140c2805b042219c461881670236319c07484811aca0a045828077160e0344612419183a21534108416781b62bc40628185146e28ec61886650d1a31b40d682fd0656059a08ec00718cd04661658aec81b7064406d8229019e08e465d8af281b704cc0068059019e036c582819b085231ca06dc00d048213f4576813f160611fc09f800d023a299410f87f111750036530882504f600341d48afc801b036c0998aed042a08a457a8059001a307c5c18af70a8e11ec4348acb03021b3206dc21504522bd402c805b14722c1c2a582db027e010c581813315da0b3410983bb075219c45808afd1862307c5c1841d06aa182c5d1847b0bd217ac08c80db17250b6e57d83b514c109ee1dd8b00842b04fc58183bb16020ed460e8afa823b04740c8cafd027e063e1d48b02823b016c067819900b202e420e8b0107762982006c42b019e016c03c874d15f202e464e827f033606545768b0505a2359400686510c562f5c579824304d206e461f400d83222982004c18f00aa0b440048c7f190a322400682148013001c004811c830f06140c38aed05b22be205dc0ad0156029c05d8aad14fd078e1d18b028177155c5ad400381a229fc01a80d515e2036458080bb030a000c57a827b081610340f18aff15fa08841138b3d04520b1c23d806518d2046a13dc0bb01a229fc06a8af100062bd40c2803500e202b451c8be115fa2f6c110822704520b1c03286d30c6209ec3258af902360b4c16d847b17d52f860688a7f01b20e9c5804bdb805602b41c941e39472102c206840f15fe2bf458281e31679000e0c2827900052dee1d38a7e96b70eb457e4acb8ce230c4166811a84270a041668212955b016c06880b8954b01c413d8c7e951f09e464c8af686b70d6c6b14a7d830a04dc576447d960a120423e8aed026e2c0a532c0d11ab119f6612867c94c304fc5814983873e2bea4bfc2410fdf1fbc035494b826e29fa187cc6d15dd03a64a58af700f203a453f834901a20c3c577806f0d2a082c16681d115da2bcc665824304d23472187c94b15ee0c3c3a5494b80e20752074c05712fe03a44a5807100de0d241638af71aa22bba074c20f0cca000c0d68aed02b6252c1648af912fe01c40378af715de03a46bb497f8cde082c318800516e1252e10986950cda000461e483398d62bb2412c3b515f5206664d84ac9027204c56b83a71801204e1cd83a115d119fe33f89348f930c7c15087c8901b26944c1833112cd12764b189a1066225fa24cc493091217ba0f1c499093a078a405ca5b14ae0f9451e41298252201630784a68fcb155c6b747e19836006435247c380320e4a3ddc287051217e42fe83148f6b013408847b18f62152c2a68a7c8f6329942a48a608f47010c03547a188321b4a024c04917b51e2e1d283bf14591e261ab837c8d0b16d43424785847208ec556472396f61c8a18bc317033e0c42295c1bb0a551dd607080b881db) (q (ReplayFast.packedGroup 6 0xef456840c5818a2ff20d8c5e30bd606c21c3c5f50f550d2e27a8d431a250c6627a8c70861f11445da40c5818a301a183c5f7060e252417b8968860f0ba417689a6845714cc63a402f884200ba066c22b059a1e543278b9a800b1074069805b04821a943f0800512fe004c3058d750c8603342534305823a1f8a133c32d04cd0c062e0859485c713dc23842db833e0d1216bc679057d0b4601e814085870cdc1558d1685631ba466681030c890a0e1b7822084ff00ac597427b86de0db44d642698b962e82125c5cb0c5108e611c88470636211211cc325063e216a117c061190508862fa87cc84272b541f08ad2841b1cac5c341e383c60834453421199aa0e42106c36b1161082e0268cb883c70dbc45841e1814e02bc0e640e781ce1d020e8c1c918ad073e15186d7197d06c666a8394834b15f44dc419d8bfa2e242f7419b8c16086c62a8991024a363c2f684a709522ebc21481a7017106661988c0d0d1e0d320cac2330f0906465d581910afa15c44ff41919756064450441938b4220b20c8cbab07e1063e0158252831b009c00a8204830f1694609417388a6115c6cc416782420aac37c412786ea021208ec9651999046e15181030585046629b838d0ab5045601680f70e19044e1518c4c81d30a8c66686e905c2012c6c340db89e214b2066c5e50bda0b8a062c81307662b7a061c4c70d8502ee1558d0f0fea2c944e540a587a23322051c02d181e0dcc46040a1819a024204dc19f1b21015e2e68298801f16a4005c4ed080d00262de85c1084e166a003c44b013a3082001c66b0c71000602c800314fe00041d6809b15f900160358d5d0f85000e0038b01000a2bf40018c1d1305001e05080058006001c056841d16021e8c1d88afa80070164000800900062c04366822904862bcc120800100b2016c0048003160201940028b068013090457a805b0016003c1408b01160e0024050400b80b2000402d800b160e019400480a11601002e02c8001155a10241208af500ae090c579822901b62bc42a587dd1912028c63f8189160a107c53e84291602002c58140a395ea152c2d68073102e2bfc211856281430e9457e409d889613cc226409b8d9a026a032c0d9191501562a985590bdd003e1408b070002108454740098856001a002caf503a22bf43e786710cea18ac6188649001211f457a8afd03a21f3c3388c311912105c140805701b62bc40028b010006002c581813714fa2bb463f82cd0239002e1d18afc8013105c140854f00ae036c57883870016003c0048b05000a2c0400183a30c8e29f4581400996c22bb409b818e800b107c002400780020164556400580b600040698059017100060c0800115ea00145808003013a29fc06d8af1000e2c140d281a703422bb457c8aef1aca09fc168806f18c210c40324007800a2c0404e8a7f01b62bc4289840f0006000457a80570302001c57681a3033a2be4577827f00de02943328054800f0014580840f013a29fc06d8af10006001c57e800115ea02dc050819f15f209fc16880090a8e0e5c697847b15fe01cc32e40a180022bd404e8a7f09562bcc0e88aef000a2c0406d8af10a26103c0038afd030202dc1668cb304561944329862b0d3208442a3839708f6140a04ec00501370efc580406586962d5a02ac34b036100260008af5000a2c040018055030209fc0038afd05a2002434a847b045205ca02ac0051602000c0038afd00022bd405b807300de028457f8aef06ba06740cf8aed15f2002423d83908007030c0628002801b07641348254800f00145808b7b000e2bb409b800503c62c02003c005160210340008af50302001c57880c5001a120458281a703422be45778d6504fe0b4431f400d801a2be40028b01081a0e9c53f800115ea12ac579822b059a03a2006c0051602001c578840d018a000457a827f0a9a0022003c005160210340008af5001a06540cd819914fe2bbc5828af901861204349400580022bd41198007000a29fc0008af500aa2bb40d18af91b5612ac579405580aa001453f80db0226051202ac007000a29fc0008af5016e02ac2558af31b56074457c81a315da0b34106821103220a042a38afd160e0e5c2e684cb0899001e0028a7f01b62bc40008af5030219c46188655000e2bb465982cd15de067c57c827f0ce5001e0d18af900aa001c5814055800a252a003c6710d1a001453f80db15e2000457a82c906960c02002c00115ea08d400380c115e2065c0ca819915da2bbc57c82d1023604543288c31000a18ac31b81870a8e15da017c5cd0899001e5ad809b15fe01cc0008af5046a01545828007030202dc05980af147209ec58383c1160602741dc86a700ca2bec579802f000a32dc1aa8c1f0c1612242a385510bde082c15882791ad62bda04ec07300022bd431886350c960fa457c81a3033e2bb46598aee8137026c1dc8afa8137309c1f686bf0cbe0dda003c00115ea08d405b80ab013a001c5838055160a10542098afd15fe0d741dc8d2f15f60fb435f8da9089501560008af5030206940d38aed11da2be2003c09d0146000457a818108322c140d281a710662be2000c0070302049c325824114fe000402a805301362be458286370c6a199405d8af101820d2c0d8840102ce14445768b01033a2bbc03781170b9a2c1c1cc841918fd045e05b80ab0899) (ReplayFast.packedGroup 6 0x82405a84af0166065439782850e9e0854387832d0be6017402d848d0f52187c099814101e2041c14187d4826702cc0ca872f050a1d3c387832d051e209c0d481cb026502d6059819509821cbc02d828f016a018416580c1161113060ca80b30e660a3c2c1882a8977168425bc4f31a290cfe030805d00b62a7c48a833f171506562c481950b0e209a0cac2290329101e11d8233156d0e160868d030bda11ca10ac0b300ba016c0e08214832b02cc02f805b002200743628194867f0ecc54d433189a60b2e059805d00b6072c0a4426789d6347a10ac0ff0281059e0868d09118102ce3db80b305e2101c2be878081671edc0b38407070a12bc10a80b30f1a123419f87a90662099c1d682ca891b018402f8c2f1a3631240f580f10faa200c1b7846b0d721b3c6b4856b103e20442bc85630b6a209a203c167042a101c41744778bea1f1a203c5150ef90e1610a81670f6e11dc370805d00b605246298c49105e145402e805f073235f42038385091a130425d87ca891b017402f83991afa101c3f481a900ba017c16f832f05461f64193845117761a7c1a6438580c2007c00886fd0e121c04260838506fa1c141b78bfc88ef059c3db882f05e21e4210ac1670f6e1da417b882e82cf059c10a426780c2017c02e8474842b02cc1a2806100be017410a826705960eb423ac4b716fd0b2e02f805d00b62ac41668a9684cf018402f805d00b60b2c1648a95075a2dda10ac7810c2e18142b5881482cf02cc02f805d05be0e646be86d1068504ce36387f881a7169c68a40179a760b1400b81670bce17ac15484d101a631e4292805f0ac210da069c0d3058a07ac69d85ed0c6a07fc2188133051e11d42c185f10c3e08542be88ff04ce26da23ac01709a2133c69d85ed08620a3c16281ff0c6a04cc06984750be633942bc89c106da1344219890910e6187c3984475802e1344506446d8b82165a21bc28f03210b461688d3b0bda041c16284eb05f211da1f5c3eb0aea160450043eb918e15ac46642f9809e336a169c4ab19a20502168c107058a09c43cf426d8bd6179c2f683350ac1059e08386e91892159c38f4017820e1ba41628c49002e029c2b384371976051a00bc107058a34ec2f68475009e08bc23984f7175a005c0b3844704d90a565e4859a84db12ac5844167809e0a3c36241438512193a069c1070dd2312438b80d31242133c0a140d39a7617b408380d309d611da069cc49020e34ec2f38c5901a618d40b3897d0b0222620b3cc49020e1ba4069863502ce15f44a1416785e615f444b40d3820e0b1402780d318921ba438b8d3b0552005c0b3826d0f3a00b2136c107058a013c1b48d3b0bce316415485ed189210c41ab8971026623944be843310ba1ca426185f101021cc4523846d0a65059e08382c5009e0da40698c490dd21c5c69d85e718b207ac15485ed002e15f447387a905f200b4218813312e6217c219808107d615ac33286ad13021a8c2078d69130904ce08386e909f2312c06481c102fe355c16840d3989234ec2f38c5912f615f44bc4017854e34ea002c65504da0b4c002803f0d49001632a826d05a6005c099813f0009005e120865504da0b4c069838f00d6004c00b812318e5005e23e865504da0e3c16980d300d6004c66284ab00b602e42ac8167071e051426584490b4a005c32982950f7609dc31483ef081d0b4e1c7805b01a2090423e806b024a004c01f82d3091a35c40a242d38ab2155c23e805b01a20e3c120806b002602e40b3803f0cd6154c338813f05a619cc1a882948ce7169c2e842d385a61262338c1251a3233440a2466f899614aa136c65518360e4405680b7085209b42ab8c270ba2189c271426d8aae0904035803f002a11f4662866f02b217441368d4716d919be2e88627191a2db2335c6230ba1195612086548ccb15e44c4465f8afa160c2a7465d8e8a286232ac47d0ef6193a329c33b06a119463408b668c9f23542be8b9d0b122312324c39f0ec901ce2f985f513a901c6038806d00e62ce225fc07b097e0c12323c5ef08c7118c230802c8c87190c4b0888d05f62512321c643118e0bbc4cf464385e60bc444e463f8c7e190c42b82f310c9190e17782fb10b118fe41a884105e220e225fc3630dad0836395820d161e0f945c844b5896a12fc45b4237846e2dc231cc61f1315060e0c18aa3030a2a4231ac1fd058918c6274852881df118c077430d833e0c34076462f93560dbc4da44a788b6129a315c4b313e111360d1819706a23252060c0d9089902f606080bd164d033e0678cba8c03004c5ea41298a1604a22fbcb230e2116b62be889c8b0b253417988a08aff02f4317457793f2180443842bb8df60aea2a8c9310f3628222a7c79b126108562be886a81d703ac10a4533971a1392292c4c70722309c21484128a2703e4082802c8a070f34669448789d214920d8c5dd036100be06c802e890316a441441198c16046223ec0d112fd015e06c8056886313dc65143cb89d20f2a211c5a50b0910660ee88f0818f131c06344158c161eb2209c4eb1a09103e2cf857e84ef169c13b440d86563402205c015090d101e2fe875e836713bc0d94401855a2b821f8c57d0f490fa66138b8308050ebe37a85948747012c62743998bca30d2062c0c510260eac1d1839d15a903160628399076e0ebc56e439997f6))))) (q (q (q (ReplayFast.packedGroup 6 0x17b43b240fb854a03ea1f8cc530d290fae1f883ea803b14e400e405d888201721c2c4f9070910c6285866e846f00d411b42d589da140a039c5f100e503ae16a80ea840f115c2184115822a081a2d8c60f0cd5014e0298c62839f17f40e74417882e16c20ccc31b03310b9e39e82e68e132504190885687b70d9c2f28560811b1c241ed80b71a6a1c32028c08d00a11d763ae845b0ce11df60838d0917591dd61fd8cea8ed3348434c410f821e14541624765854e043c093855288b3154c3b2424d8bda116422b80b48433086412647658b4e009c05a475f84de352a07dc0fb1a351d560e5876d0e9f1acc0d181488e9b07fc6bd424d849a07a23a2c1cb02951b860a580e30291055e0ab86e089c7055c3a284e30bda2c923a2c15709c909b62f0826c836b0d440da81c48e3325d44a889d111ee2c444c746a58e321a94430473d8e8a0bb439e4745928e0bdc48847419a6a0b02084c8dd11d1007e08481ff03f2007a084c2bf058a04242a947079832158a00fc553003e0b022c2ccf30b090b6e1528c2f0e0e0b6c61c4707854a30bc61b8310865f184c197870703211cce01485a68e0f15c42be832f02360fc44ae82f1051e1c5a36bc5710afa273a317c36b0c5d1b063848d228a9f160c08d854e8c871c1c58b41a18342143a197c32f0c851a9619688ea8c87046c30ac57d0d550cbe19780170e6615f43a043198632227a301c4cb038d0aee19582ba88d313a4299432f88d21854321857d0dae180c352832f0e821d145de89e51a3603c417885f10d8223ac4308451065a1eaa3a2c57d0dae1d0408d849d0be20bc4475899b0f9225ba34ac5fd1a7e03fc34a895a8daf0a3c36b47418236258a301c57d0236180c147872a8e670bb440d432f865e15f408d86130b061ccc327895f05e20a144ce4733865e190e2be811b0c260a2414386428b5b0dac4db432f865e046c2be858312c6282c14782f113410cbe19785ac8e5f19cc2ae432f8c26193c08d872f18be1cfc19786130c9e046c2f880590b1215f439988c310ea1f2444b86430e630ce40e245ad8e5e184c327811b0e821cc42d6474180b21c7c60c873e8e5f1cbc162872a8e7f16e41c785628e5f046c39581030e5e0afa399c11b0afa2232398c11b19e51cbe2fe805904da0e342a9472b82361ca62c48bfe8e3f0d440dc81c48d5b02b414c448d83960d44293848d0a59187605582968973187446944b5896a12e2222c445087e332a19dc33b0d591c2e19d870a819f051c0678144839b02b405b81cc8e330c9419388488e2f15c44cc46e18022139a11cc2390dc20c8419688e28e2300ac00c82048e1f174431384de8237046c2be857114051c3605484250e11036e26781cb01b51c2e0da83508e13115427580e58a660394272446f88de17ba382c8cb0d0a0a2460b470190da240c04089b88dfb02ac5df46fb8b3e16d42e846f98bf611542f744b9915a12e445746ad82420b7a19ec33d0171043e08786ac8237046c36b447189ee1be4239847106e6144a37cc4f708ae11bc289837508f11bd629c85e90a6e144c23946e1864e08e236bc5890afa2322369c6270a4217420ddc1bb02911b4649984728b5b16242d6411b88d2046c10d860d00b204943358991051e202403382450d8f333c02581408d8b15742b1853718c91b062be89948d7315f44eb410b8202042a353c4550d4d1a7e0338244823711a4147857d0e7e086c30682af00b217f4151811b0d3d11a62be84688d5b03f401642af855e366a1e5c50709be0f2c64883d307ae1f42077c15301dd1a9e2fd891d10991a9630e8a068d3f19cc4a98cd51b3111a62c18a0a8577114407982bb08d1046e0ff811a8d33346c15282bf03f207fc2fe869781ce03dc338469585521a52253c505094d1a5627a81c319d62a340c38a13007a1374294469381fe0512347c5a5149d0d2e59f8d2886330bc44a741c7838e1ce41a583188cfb0ddc1b3467989e61dba33bc5bb0171118e6c0825887cb013c23742d1851a02e200bc107002e0b421f1c12700590f7e109859c8037006c1f183df07ca2a2a085c10b0145104e1c0841282e717a40b940118022118a25fc011097d0e8e00883a28a27004428943af80220eba182c01106090d2e008834a8ceb00443f3411580220452073c01101cd19ce0088b8e8ce3004466c419b8022066a335c01111e50676008819c839f00440e74655802232f2329c01118f50d6e008835a80cb0044032464d802235ca051c0110145191e0088ce68c3f00443ba45a780221f8a0dfc011037d161e0088d0a8ab30044661455380222e22221c011088514960088a988a2b004463c44c3802235d2260c01118491236008864c8907004465041c58022071205cc011017100b6008802c88df004460743c380220194648433f8bfa0a8c10843318a6a3682165c21b0225098e2168ca4842b0044231846f0059084e0088cac832b118426f4133898e348a07dc0f7016b004413140b3802207e463c853b0c8d01862d08b5280bf13b4655405d8b4a308a02dc37305c5007e008810901f5007610e83c28037084c5444011803a0cc4622801b003a3114008875518820072008c01d0662016c268801d09061fec2fc87910f0e1f64030805f003e00441be8807067e0dbc699405b8c36007626080b3032a1cbc142805f00b60914008801d1006) (ReplayFast.packedGroup 6 0x185c2f382c102622c7409d83530bc63104309823d18fa07f40fc822906920ad400d83770b4220a200dc58b0c86309c1cb8d6f0606167420486890d0e1a2c3468d4f0d52192c33186370f020dcc00d8359030602fc1e381ad02be2a9a075c447005e2dba004c2810011008e4d989c113be223c4fc40098012007401182bf185e07942f3870507d5008e00480eb01ee040c00e859f041e07240dc828902e219540118204841f002407580f7020600742cf828906a205c42db85cd0b6a0e5c116820f042108b603c87311ad5084665a853d0409083e3c4864280ef167c2e880770b290616129818482e32e5c0c240098c9e00240f24003800608b2004c00902e2346c09d861b0c9d00260b88d21003a346c02580f70426002461382a50bfa2e9c2ce82351add002600481711a42007468d804b01ee084c2fe8ba719fa351c3a784d5014a13a41bb86290b460b8c321400982e2348400e8d1b009603dc1098c41174e00242d1820500560e5400e8695041d00260048596841f17f402f820d86ee111c32141d581aa0a5a0b8c1710c9d06162cb859900f6084a0b8c01d0c36185c620877b0bce178c160813b06a218746408d6b0b4611b2018cc01077e2b5a00ec0310f3a00c42fe80eb01ee007466682bf185e179c30b8171051e072415f82a701d6040c6668c2f131a169c2f3861707d609b41c5864d0e3d05c62f68289051e075426a8161030e0ddc3218c2708d1007601880eb051e0072075c2c10bce185c02781b9039613540a3404f81d60d4200ec03101e2012c07b801d0372072c09d812d0c3627141448171009e361c00683eb05be0acc0e28349056a151c33985b90ac634a41c186cd071617442d383330b4a0dfc10686f6809f0d3c00ec2bd01ee012c01885fd05120d44027814903aa007430d83ea803b0b7416c801d0b9a08d4584401d8ac60074108404f8062013c34a8131030a172c17e41858bfa00c4027828902c2061402586d30a523554337418580620a2402789c7057a012c2fe8161030a083c11acb2d0aaa3352107c0310512013c02585fd02c219ba0c2c5630da614a4214820500560e420b0c5cf16c5013e098804f09a902f666385cd02c201de1f78d92809f00c46208d850c2e17943098c7d05260d441448c3700960d2415a8787033e013c3378c271ade354c387404f80ee02e420485cd090615cc21e86530316078c1bc8353009e02f411988cf02cb152c0b240bd95722acc55d8a950f1a15244f4404f80e20eb411a8b51017a013c11a8637041e15fc2a58b4c80e301c41d68b7717662f645e98bc5017a06142c683c904fa19020f1c7910f0a1e840f188a9107e21dc0408a888f231e9411881e3075a2f943c88b848f4b0eb41dc8bce8f0f00c4620877b06a20a2461b82bd009630e45be87870f4a19be33786428f4b17f466384ed0d7d1e862c0857513f91e7625582c5007e0a3c62e41478dd2051a233c04b18dd0bf60a4879b09a908361ff823105fa0b3410688ab1146119c45246f7956e2f441d98bdc85fb08c437b82fd0d1a18dc2bf8b3507662cea3cdc4e91a291e1e640839685931e1c16682c917011e1e5bc8bca8d6735bc1b3428189560a020a3cda5028d19be64b837c806300c432e80311882284450d463d8dd20a8c4d1813105c90cce5628ab715420ccc5674031865e00c22e3cb63088616aa018c031090319bc50f4441847a02e41c58563005e2c221e2c2110ac10cfe20e80c08503316c162421199aa30b41084223854617f419f8cd5185907560a4844d0d65058611d83c480630d240b0866b0c2e179c15f82c100961dec62082230b7a186c34a813b18fa120401881d50a121e2400683c505020e9457185c711ad0f16119878c83ab190c6138397015a18f414083b10f0d00c615a83c50a12075411d803108810f1611d83c50f01120622380d909020a5a335c4ab0cd503ae16080eb02811e56019803100011e4616686f68f1b36bc55a41618d2a05823c2c787073e1e123c3cabd15b21634569478595b62b8c2c68abe88830c0c346863716e215fc22043c58c6e013e3468302809b013402782c482c30584620822906920ad43a6828d06061a2434686a90c6e1dec30d8617050a159c2de85e50bce178c0488459057e0b0409e8c37078a045c2b9865306cd0f163c083c5184e2c5a1e2c35306ce0e5c20483c48f0315fc1df83b9168d0f1600d8281078a0ec4569466b85ae04f4162435995022a146598a8282c33104284837704520d2415a874d051a0a14181809106fa1a24346802b06a60d641ab86a90c6e0582140caeb15ca16345614161850a3104114877b0c36185c2de85e7058204ec09e8131163a089c12a866b07ba0a042768160850315fc0eac3bf075a2d2a0b0c07109ca137c0cf850f08120f140b08ae7153a2ad45948ac11556061414081d48ecb15bc3a0c5791405110659583a7164d0dce5498aa919662a8a171c0d9052d093627b824d05c611cc1b980fd088202d239ec5eb06cd1c364ba824911ed1c2612488f88d2b16cc26982d709561d52337c579141919ae1fa83f310c518761a8861d068d129e2b789fc8517183c2658125094d02a622a80a906ae139213bcd610ce6191a049c28b012609da281c5030e1117c667187408a1713c40838d0908e502a622a890b0151034e27480d28a070c9c18d88548883)) (q (ReplayFast.packedGroup 6 0x4c02a834f052e03640ce40138036001c0048055069e004c03a8377096e0acc1fa8431068d01d6005801b00aa0d3c003828d03f2012c00484cb0b4e052466583890571002e003800b0012132432740558eda001a005c0070012002c1a784cb0292048c11a404d92aa2402009c0090bfa131412684c509e20c0a005c2c5057e001c14685670bce17b40048351025a06f440c80b9071e069a003c009188a002c1448007199a002c0fd80550b52341c004860f054604742fe80171972003c0098770801f01d400787d680270a8c2fe8c3b0229002e0048007023a333400580070012333411e8112801f01ec05380b1013a0ffa005c6450225001e007828f07d6003c144801b051e001c004838f038a11340a6800f051e0a2400d800700120e3c0e2844d00aa17f4022800b00960af410281b905ca0522005c009071a0e3c305828900360a3c2d285fd057e17b42f5804d066a002c0178ba2801f001c00b805500120cfc009800f058a0b0460c8c7d0bd60aa402683ff06ba34bc28a8071925601fc16e400f80aa005c003833f0026003c0384013802601d403d86df07fd01c63278d2f050a01140d381ff0dbe0ffc08b86cc801f001c00b8055001217f4305838f071a0304038817118fa012c15e80d51972003a06ac2bd009617f40c686730ce2126424d81d5029101c600380090c16005c2fe8071057e082c0fc81ff045e0b72038c009000e0e343a68552800f005c06a800700e203f614783ea81d30bf406040d5802e001c0388190800f17f40098025014e02c4690830b131a001c1be864280e3002430580d500e203f4160804b01d207740eb856081fb09b406ac00900aa03540fc81ff01d20b0460c841081d317f415e869681ab00243b482c502060b5422c407184da0afa02ac00901d2333406a818b0ee20024038844701d23334374811d01aa03f415185fd0226015424482e281fb0a8c30785fd19aa114c07e8c2907461f0430080551002125416e418b8546002430785fd19aa04746668d0703f2062c3e08cf70042117c205822f1009062e165800881d303a4622800881d301c4223800901d2159c146818b01aa005c0d381f903fe078c171822f8bfa12641b085a683c7002415e855307120b8c05c8495037205020d3c2bf033f09141538226831703a42b3800901aa0e340c581f903fe169a0c5c567058a05c615f81030aa503560388447002e03aa03fc42b001212540a080d503720a5c05c807f0b7d03a6038864e817b0bf4388839280e300246228009051e0a24038860f01d20d3c3078ccd0c7a2492038c28f001202f4038838f07d50536162871f1a360b4a05ec28900361c7c03882930512006c05c80090bfa15640d3819f1b12116c1ae80bd18662f22038c01700e203ae1bb8642809b013411740bd8f66232c69740718526002435f8cb108921d2420d8071069e36242f88d1b163a1d0a038c2930892102420d802f0e92173c2fe8cb10d7e10bc00482890cb60a3c23d8349056a0d441a38b99046a0a9468d873f009603c400b80f702e2116c6c48c3708ce05342f1823b0916078c1b4837906a602f40c5807104620b6419788791a9a22aa05ec293005e32c414785c501d602f41198ab315762abc13e841684770a4c224841b005e32c4147833104760cbc1e083ad11a22f9c601858d18110cc6149802f19620a3c0758233156e0ea455940eb865e03ac466431399621d2425243038a5a149c06c8cc7083e112a16cc3030b120b62181c83d0ae2210217ec0ad052d0b960ee849885c72c2465482dd80620f041da83bb15a90ae667782b91619060e16e818307420ecc5f942dd97de2b1c1d38bec85b315d443742b38672110c0cec5050c61013e30584150ce60672004c0090fee013a004c0ff001108d66668c2f068d08b610883770c022d74086838507ca11ca111c0ff062500c601883b107722ba2108c4f909f60dda027c009038203fc027420f8b6a103c1a588ca839316d4198418395920e6c5664009802e00220b2c5910ac902fe61380be803b167c2da88508037348418540098012006c147866b0322006c0048165057e00746138241082100760c181650bfa0afc2f5801d0bce30bc15485ed03470a54313853283070a1400441658956006a0a3c07b079e1162075c1651566152455d401b80120a3c004874d003633342b382bf0aa60a9c15485eb185e0b1400e828d050a094c0af824503ca089c0a3875501d6031461385570b39051e09d84d509761db40a38b95034e190c2948c270aae189c676415f86ee161c664401b80120a3c00d41478a76089c05c867707160f542ad8b6f0bca19f200dc0090e9a08f400d815f0306072c0dc834f028e0af40d1856708b20a34220819083471c940c841838012057c3708149051a07f40fc874d003a0d443a781a3163e094c0c184bb035a13a464941ad8896108432980b107bd060e004815f02960af42fe814906a21d3c16e820b03f21d34370822300362714677415f8012006c11e828d03f21d3400e85fd09aa24a425d876d009e0ddc07b82bd0262057c2b384590322084c1e285e50306190c6138cd7071616742ac8d6a8307112c5ca86cd0842158a0afc23d051a07f40fc874d163e0cec17283991002094c2f1871d08b202e41ea8367017f35bc2ce401b803a1a54004874d0ef6159c22c80eb0c36) (ReplayFast.packedGroup 6 0xddc223899717de008c4d9813b0aee2eda01fc00b050e1d3400585a3092211640fe86bd1b4e17ac2d1800707b2166c2ca84910c6a0aa42f681fd06820ddc22383670856302c18086f3009e04f409789c5059200fc24e895912be10e45fb403f8682003c5e1854317e1003e087896c8017002c6a2800f001617f40c3803f000e01e40ce8a0c80f3001c005877d06ee00fc3a68099068202c42be856b03162d044de8905010221ba01fc00700161df4039800f013a01e41bb803e80f30cbc4b68122807f001c197896d0e9a002c3be83410316016422c802b04b22f7c1978ba4801f002c0078d45032100b63be874d028e079c083845903f214ec0d3400f801600b4003800f007e0cbc005877d00e625b4091877d00e6261c11c86ef0d460cbc4b6807903d6287431d857913c101e603982bf053a19743328309009900fe3a681470a6a041c0fc81a6801f002c6a2800e805b134c657400f801e001c3558a0c8037116400880290035003e016861b032200b43a6809900161df40038239001e32bc2f9832f12461bbc351896d06820ddc0c58b41007e07ac02acd690cb900fe2fe82bf178217b42f3846317be097c026402d80161df400384af0996134c01f800f005a1d342f5853b03620b0422c80f7027a01e405380af035a03aa01fc5f304720cbc491814d0c421a442bc8665009a269c5888968801f002c01f850b195e14d43a685fd06ee003c0fc84e902e20b0407b875d0182116461680a7072202fc29681390189003e29a800e807f14d4016c0070016134c26784af0472003c0f5802d0afa18e2016c57d017a062c2ec87990b25003e3a682c5057e03dc08e400b80aa00fc00585a509da218a005c07f00aa003c0cf8a0b000e12743a6803f022a32bc2de898704720d040168d0d035e27cc31086910e3212f40058bf8805b0b1415f80f7054e00b208ac03f022a07e40ff81b8835f17d4533870d13a1002e0058a06833f0154620856b0af2285208ac05518820b1415f80e5827a067a01fc0550c36001c02a8115007e185c2f382c1027a18142f185e5099a06bc0ff81f900fe0ddc07286bf0ae601640da85a681cb12741bb834101c9045602a84af035e003c03f80070472261c30b86050be61bbc35185e7058203c40f58114836b0d9c1e9867481cb060c6138d6f162a039208ac56b022a163c4ed403f895e003c0d786af03d601fc00382390682075401f85bd036a282c50184a70b5e1c045a241b58472261c0da41d5930e12740dac0bd0bb215e42a0879913c106be0f280548347089c122403f98820152007c05500fe00fc08381f903fe003c0a386170bc6026a083c2c5057e040c2f685e70bd6041a01fc03f0c36015201fc055007e07940fc81ff0e6e169a01fc055099a068c03f8377000e00ac29d81af03aa310401f8447068206d20eac0190a7600a415f811d8bda179c08e41a3834601520d7c53b00560f6404d41a3800e3104058414d93ba26fc1b889ee824725f44b08a0505420532060c53b005200941ec8011018218440d140c1805214d41ec80110a66189c5d04055818207ac003807f047206bc02a8122837300b416a80210b4d048e31c8073143a1bbc50686a30c76278a02ac055018207fc0fc81230a7601642d3412383fe07e409141b58956060a0d7c00700aa0cbc04e819d8afa15c438b82f112b901562408007018201fc1a0832f021e003c0ce844706ee0c645f88bf70afa01d421c8054801f07fc0fc85fd028e16840d385eb0bc614ec160820b001e169a0d3c2531991067603f84d5000e0cbc0878377088e067429a8190833b001c1a085fd033a0b0424c813d03050676060832f03fe05c62f685e705520472060c2bf0bd6179c14e85ed058a040c07b80f1000e01fc11c807302e225b431c819d018228740a68a870505067608180f70239062e1b6836f135d05c6197811d8bfa068c03d811c829b25f418489008183030447c412381361c9c08ec3d908b1043e2be849c820f17f40a385a1052901fe0038341020e1af416081f90bda179c154811d18b225b4091810f040e13ac03f853307a606ba091c1e10bed047608382c1055217b435e81f9065e1b7403f810e822b174c2ec852f070e276a074c32d064a2192070c3a5073e2fba06accab05b503064ee830912ed02fe5ca8253035902f62f985790de209ec3678544816320342b5849c813b232c29a840f0b6a35e204dc59f04d2165203fc02909d60f642994071959e0e845fa403f84a602fa016c2d509da0384016401b87b211a200bc3cf1991004e29d859c801716bc501400999f21382003c007001212ac666400980121e740034009800e002414282808013001c2558009188a006c15f8007058a00fc2a9800908fa10540c840078016314c003400b800e0024301800b0512002c00380090382005c07f82230282246c24a820c8017001c69f800b00260a3c388801b000e0a9415e8553008e01c4640877880e3071404d81b48027001c69f800b0036004c07482bd05f230642f58643017a01c400440758b5a274a02ac9c906d626c2009c2bd000e002414681ff0382050409187eb017214343af400b92b6001e00381cb0016001c00484cb1249002e00381cb0012001c005828900360d442658149088a0672005c0070016004c138879a8027001c004801309961d12009c0070012))) (q (q (ReplayFast.packedGroup 6 0x4c0c84017801634fc009800f001617ac38e801f003233c407f895b038600b43af8cea8027003c009800b09ea03fc4ad81c302f2355c12181408027002c69f860b001e002c2f684f51b3a3384282801f06ba128a007c00b177a002c0398013050e002c009803f001e008c197801b06aa005c018c0291419006e0158259000e0cbc1a08167007e25b4506801b023200a62b58a168037271426a8bf100362f8a011c2870045006e1b7801a80470064014802b0b3e0612009c00b002600fc0c8401b93ba1c244bb4013801e004c5b7832f1882120200bc16b1a7d004e009801706aa002c0b3800700360d0401187651415008e22385790ad626ec13d89f508662fba00dc0070161004e00b836106aa002c0b38077001e001c1a0838d088e004c1978c41138a13544b6802317ed005e005801b002e17f40184017802e002c0128d3e806308441bb810d0c6a2c82012c5ed0e79005e0078365002d006e007853b0036004e2ca85a3031e004a00dc00f0a76005e00b86e706ae111c0038341016203845f683b117e5005e1ab83630016059c22380eb00f2135409e8d3f19e2179c018400f8016003c03b801b09f61d1c00f8355002e1a3c1af805e8037002c039800b001e01dc0158361004a01ec1af842b00360e342e1407b99e2026a012c00f004a10ac6208c45072d0096005800f06be01dc012805f8b7a0e3400d4025801603fc00c8cf10bfa003c03b836106be001c69f85e7052a189c064835502ce017c012842b071a13546ab81bf0d2501de03d835d003d003e005800f0d1e01da03fc6f104421e643678464802f168427d8d9f011e007c29d818f002d01de003800b001e13ec2fe876f1956357c14c401b89de264c272842d0341003e005800f003634fc2f585ed0bfa01dc108824a80ef0d9c039c059003d006e005801b088e08b403c401b800e002c4ad80ff19e217f400d83770c020844625887d0c52355c2d5807300eb00f46cb407380be05042dd81be8037059c00d40618a6e0f6a02fc6ad0b81003e005800f007f03fc0a7400f801603fc03d801f06ae109c007807908921b6c034814a801f002c03d801f06ae059c26a8007001634fc2f380ff19e201ec00f835706c600642138341001e00c40c18d2b0db61faa018c03d027e04dc0bb84db0959006e22384ab01d5002e0058d2101f6006c6d1800700c2001c0058da3007e006c69080fb00620d542fe874d054a33542aa805f00ae0ffa02fc09100be1e9a018c007001600c400d84f31b4617f406a4031807e006c0058d2101f600ac6d182a50e9a001c0188073164a055a039c4ed08c2137c287842d00c32dbc16d40318016346c152801b000e00c409e8069025e01d42528b0b09ae143430f4031800e1d340058da31a4203ec00d80311a3600ac073803f00e613b426f849f0292214c06b806105b501d6592875280e700fc0058d2101f6001c3a68da3003600c468d802b01ce123c58c403f8036002c6d1874d000e051c16d40319a42346c01580e7054a17f42f7853b05b5006e00d800b1b46348407d82a5000e17f401f835d19aa00c430d807319c201fc30840738016312400d803f0062186c15285fd1a4203ec66a835d185e1d346708611071612ac5cf82e28063006c01f800b054a17f469080fb19aa17fc1af835d070630bc0f58c491b46001c26584d300ee335c03f84af09d2137c27e87d30b56004c12380310d9615e4352403180e601d44cb804d04c2305433d86a3006101d62be858300ea274c3ff89e680ef132c2698610809f0c9c427403f807e006c03b85fd009e13a4663404f8016348407d82a5009e1184243867480ef006c01f800b1a3631242fe813d02c203aa027cb250a5500fe0058c4906ee006c68d874d1a4203ec014802b1b4617f401f82b900d201e4225841b083e13a40ca403f827a190c2908b630a3608542d5401b8016348407d8c491b46001c2fe801b007e185c2f285e30c0e18141bb829105b634c403b83d90d6500fe003800b1892006c6d1874d0132348407d82a50bfa00fc0278d2f19aa184424984a10712024c04e80a7150e0ddc5a481a51385029e35c89e28127052414884c304a1013e0058c4906ee346c049813d013a2a1c027409d8016346c0978069027a006c01f8d2101f600a46178da3054a1d3400385fd0626184405982da8127002c69080fb003631241bb80071b460a4416d82b90a760ddc26a845d07aa1124321403f985e348407d8da3000e00fc383835d00ff103c16d403f8b6a0b6a00dc00b1b461d3469080fb005200ac68d8c49054a001c2fe801b007e01fc1b08d2f19aa181c1cb8d53015a02dc16d83af0c4e085203fc44701d604f4223837700f3247c027c64918020e945fe403f8322006e0058c491a36348407d82a50bfa006c3028caf06ee111c66a813d0c8500c62e985451419006e0058d210d3230bc6248377088e13544e284ab0061002e00581fd00360b5c00581fd0c6a369c00d8c4101c9006e005803f0cf2002c143800b03fa1af4003834106ee003c00d832f132e06446d382a703fa1d3415a8547178209741148c7704b62d045ef803b03a607d433386690cda18cc434857f178e11f4563401b801600fc6d382a70e9a168c248801a807f002c6d3803f0e9a0a9c0dc403f801607f435e8da7054e18d400383410e9a00fc197809312da) (ReplayFast.packedGroup 6 0x19c62281910af2046c004803f00ce3114161860f024a304410d833b01ce12bc4f1800b127a017c011406780ce1dec0c84067801200fc08d800b0be61fb462089c513c618e437786b70d620dbc49680238c72008a01fc11b001600fc014877b050e21ea02ac1f300a100fe2b5811b007e1dec50b8125043616c420a88091322019c36380e4807f01541b7803e80ab00a41438009005200fc3bd800b023601c404c800b0ad60152038c9c51246008c49f403f80121dec01f4069927e0c8c4d4405f86de277a02dcc2707d21012014c77b005101562f98683013a014603f85d30baa1aec2a2403f8236278a014c5790236287a011c5f304420adc03f40098012008c0768023050e115400480230052133c0388241007e19d421f8b08807f04840dd4029899e002c01f802908aa34dc06a8244805335fc2678069025e00a416f403f8016133c2788bad08f2115c06a869f06f500a603984130a0e0cf2011c009004616cc0c884cf08e2032402d4023801201e4396810501f219cc6bf84cf0bf6115406087c500e50026014828f004600240148b37032203e4082860d04361fb40288673007d0026014828f0052008c59b81910c1a086c3f682af067613ac0998159001100fe19d80b4805300a414380a50046015407c8077004600a402a810501f219cc01f808900bd00fe30685fb055600fc237405f8436028c275808d0262024c16f405580520a1c014805509ee017a02ac0a502360214011800b07ce183410d82af005217ec2f984551a46099c1b48089124602a437886cf00aa07ac0758245061a026a044c4eb0bf6168c31440298112290c01440898046022401440a5966e0642044cb370322183410d82af00ed02162688cae80a30324063838d0a2500a659b8051023600a4306821b055e17ec00584eb0d4e0914033824b0e5d01460118085032203e4044821b09d60142042c191004613ac042409b80ce09da044c4c703350216306821b055e030c028c60d0bf611543cf85ab0a6a17bc1558533184e0592004c4550011008e011828500a1017e2fd8c2080a32c6c0118051050e0642028cc4b08aa02ec08081b31a4613e42fd821b068618a416f813504e605fa011c051004613e42fd80850c51014601180bf051a360c22a8a508047046c0118051166e04040f5800b10f617cc13380890d4e038c1b484190c721834052809a80a3008c080820700a2149459b85fb08aa0224077827700be0642011cb370236002c48481070202348c2688c4b08aa02ec005811b004624fc14f898a8047040469184d11896115405d8639001613e449f844f0a5e008c50b40eb821a0912051c5ed1822365434d40518202019c1ba805080bf04041338375040e149407780a3042e312c075845509f2017c2f1810b04ae07a2077c11f01dd043609b82de8217064c49c8d110b6e054437e861e80bf0404133837508aa081c62584f90bf6017c2f7853f042e024c17041078202035413340db9822039a00dc0db099e072c58f85c900361b02071c91d01c502e606c80b9087e0a5a062c28d0172071c27a828f0796141c2ef85e91922031421d841b0b8e01d42ce8c1704a6076412240fb8226038600582b081930ab4064408981c20222076c5fb030d01de2fd845500ee03b43e284010a2503b62fd845500ee049c15582768163103c61380b081d70404103860d043605cc6cc82af0a72042a011c4f90202086c12280750045016e279860d099e016c37a8b2f043a11c2072cc4d01ca0912074c21b099604944c88d8f182204a41a140e783a212a41c780b881cb019c29240778bf6115416a84010a260f8a02fc0e10bf6168427d807707a21154529829500be0022071c1d90411038607185e901c1021608080bf07f6115404240e387a21fd2070c4fb07a2064c0b7815509c6098a06bc5f303e6305206acb5d11e1032610b8c4c8167046c30a811b000e197c059828f0e5100fe0fb803e815313ac054405b88ae016a062c7390785030636e84550c8d02363608d230b920d5c04640b588aa13ac05a86f8817f13e45a740bd8396049405e84cb18b6052203ac13d00e902f60e584cb024a051205ac0ed0011021e043857e8167001c00585848163167c0e440af935e020447c408f841e193a008c011039d01ee0058ba680c320ec1908894806312d445e88b9096222ca005c5fd006201ec69082a50016183410d88010dd2333407181f906b602d425f8cd500c101ee018800700160a8c10d88011b2a1c9203cc5b3032100c600580310dd601ec0058031011e0a8c3048131191d00c603c8030814f17cc376409d93d6276425889f6800305742b68000813730ac2a28d690a5e283a04cc60d04361a12049c74b18a2138203bc0770e4d023e374800a80f7333400540798236002a03bc5e91b3901ce1c086c0809f03a447780e9009d01c62788d370da21b8a02fc153042500fe29c8218805b0c4418b8344804b10745cf402388e61b0c2f28cde803f35bc2b985d08027265c36b85710c5d003e009800f00e1006e1f6838080272fb456383ab17e1003e1db839d1591002e005800f07e2004c1528d3f0015005e5b982cd1761004e005800f002618b400f4013802e004c007800b0bfa006c26484610fa6008c0168635058216ac2f383cd0c32264c012851d0ee900b607f800a804701dc6a989928037)) (q (ReplayFast.packedGroup 6 0x90426a856103220174009404f81320114312862300b6306c61386cd0ae600ac5ca840f04a901361d6807d0c4a17ec311839f074a01345398a3100130ddc64f876300860022026c3a9073e0e0c03e80450c4a17742ed85f90bf617f40118a2b14ae29d412084d5027a148c2b08a5f149205fc52a854d02c6212a011c0d9013217742fd862306ee1d8c1f6825304aa1654026806500ae00bc2ac8022802301f402286250bba176c2fc85fb0c46013c1bb8c9f00b601441d6876300fe004412080430ac201642c38191065e100c50b85cd0f6101fe514825f144d013e03e80450c4a188c027807f00b60e7c028407f8bf217ec03cc0b3132d014652c825f14d5013e52b825f14d1013605b80ad0bba188c032807e808b023402f828f0bf217f4022857d0b06013a022c5f90bf602044f1808d00be0a142fc828f0132020c2fe836f009a33942bc84bd008a027c194805080bf17e403785fd0e56231c440805f000201e42ee836f0c9e023c3dd84b911a221e401f85310652029a04cc001011a17846a48d8d0869025e395803f14b5024e51383b914ad02362fc85fd00cd02262fc85fd11bd021606c829881071894265848c80f317e403c8190810317e4506407f8ca6165203cc5f901fa01e203dc72b007d01e62fc85fd004d014e1df8a7280830104029401d8a6a007203bc8cb07d501c646c806f80e2001c037402d86821bfc016406f80de0bbc2c089a080e301bc03882f300ee310449f407780e215d449d400d985e003467e40739a7a3162038c2eb00df00042c0896280db07cc0284069851e00c2020c00100da01a402082f705f61d5c005871a80db0104178806980d2001c00080410afa1e0c176876080d3010400080690ee61d6c179800b0e4101a6020800105da1dca020c06900da1dac005873500820bbc3dc406d80d2010417487b880d300043c9404180823514418404180de01b441885f90c36001c034892f188a13443ef89cd0082218c3a884ed0e061efc2068c4302f901a600385f900e201a43a8871480e30104431879f09da1dac3ed861b095e01bc03680f3081a196435b846b1a8231141b587bc80d3001c0204027806215ac33f402192ce0bac467400d9ad601ec00640158256009c01080150e65019e000822a808b011449e405f800221fa02ccc9f02bd012e0578081124d006e00d8bf3075a2b32022c57d126100a60008306800703fc02f8059009601a45f48bcb00062b3c09c812f17720b245c08885106a06ac07b888b008a056401480d3192901165d487670dca09ac5f14003809601a45f480f100be016400181a9025a33741648b8117522214281883518da0d34618869d0c6e195c2bf81688007018c02f8059009601a45f48bcb056a2ee400180450c2618fc0a48ce90ecd0116034804b17d2017c15a805917962ee40018b430afe18dc346804505920bfa022cbe900be2d0c674876700ce020c693825d192a1982001cc7d008a2f0c12e8003046d01a662d8059080d019e02f863f12da1d9a025c05f19fa30bc68d804b049e003202fc6ff06820bd4617802d8eee00b202cc05917321eba02cccaf044900b6152802c809f00042a8403f83de00fc0f681f111b500fe46381ed120100c600082e6805302ac14d401b877e0e94564401181a21e8a000c77b0002046c50640098b0e100a000c0090036000466681fb04021ba402f80f70021000600d80fb0036314c01480310bfa000402f860d007e07ac0c68711009e346c1d180e1060a040c39781db09b2092a027c77b0236013c2f9863900b2242431086511315017e000877b07d50166306877b023602c450e403f999a006a018c007003701643bd811b127e00043bd831500361dec0008142803700c40e5877b0002006c38580b90eb2193c28381c4803700c400080bd02361dec018803f003601c44f140318ef6000408d80310b022202018c77b00020c5401881c1163e017a018c77b00020c543bd80010286000402f877b023601e401887f30c1a0faa018c001066e0b0c3bd8067023600043bd81f11a8e091c2f9856900e601dc01886210af61a04130890680cf1c7c1eb840f07d5017e3bd80010c9e0a24000877b0c9e01a408d80010ef618e42c0887900ce2262018c84100be22cc01888b901e611da03ccbcd162501de2eb89fb13e2278c43984b1057501ce155860d0a6a1be2034c3eb0c1a232c60b868480cf2344124832901ad017e195831d10822ccc44c4055896222d2028c5f300a1008e0de83508013046c06f400180b2002c08d80230b6600040048285007f072c58f805e8013046c00580230b6601a4000c03f051e046c0048023007e01e402a828f0001015610d833b0c1a049426580da8003183410d82af0676072c58f85b305a202b4000843b09e614a421686c48003072c142800b06ee265c02a81590abe025c00086b50d3e044202ac285018900fe02a8287007d015601185b30012002c08d828b00a900fe01f8079004501564f1836f00aa24fa01fc03f004603a42d980090236278c033807186de01562f9862b00aa2422033c5b3001624fa01fc2870046046c2d981b6804700fc01180670dd6182403882ab066e243458f4071850a002c0844067886e002c08d87ed1882017c144800b0cca0c743fe405f80be236c18f891880bf0ca418e88e68047008c147803e8047) (q (ReplayFast.packedGroup 6 0xa445f4017802e002c00481a900320b3452e800d003f12bc00e8148801b00440d48029001601bc0398007001a00740a080f101fe007c45b89cd00c211da00fc00b114206ac421401980de224200bc00b00de22440088023003201cc003800900520b241668017027e2ac409d81cd001a0b1416082650bda0aa400f84e7121e309c5e383a108e9008e0088019001601bc03980090052008c00b8011001600a403780730046001c0e6873b0e4611fc45684bd116d008e444888b0962221a00cc00b01fe256c00c84af019d0066005806f112200a4004806f01fe006406e8d3f055217b40ad82b505920b3400b813f156200b40b68175004500b63ca80f51661006600c8b688057002c5cc4027800e009a014cd450021009e00683408047139427084250e76137200fcce9047e050200ec00b0501002600680070002002c0044019859a0062006c2a5057e001c000802300190066037800100162242008c01f0af201bc00e8019051e0042012c9ed0ad6255a001c00b0005008e005802c80230044033401f81662832008c0b30021007605988d8803302cc50f4013926a002c4644011801601c2002c00504e900260378be8800b189431185fd008a0264008800500be002400c842b165a32dc0098a2b00961b342e68b9500b6091413786d88027017c00c8013007a0a1400285cd0bf217f401485790cfd004e02f84ab00320114002842b196e35bc61383830012004431285f90bf6188c2fe83fd003a301452d8543132e004c2a7401d808a001400c80d1095610ac65b8009013218942fc85fb07760ec453a8a5f14ae135409e813f026e14a45248a4d0982033453640198012009c02f400980be00140088009013201142fd85fd0fca090411e8a2d009e289c1d283a906ee327c5188a3307ba0fdc032802f0a4628840c08511144a00ec28f803902b61ed451140138002002402285db0f760a3c00e832f011100162fc800507d600142fd80191b0a0904009804f00021d8c0d14019800a01142fc86230032007c0c84019800a00242fc81910f621eec50b857d11f9001600880450bba176c2fc86230bfa15744118c270b2a004c002864f065e1eec101803f144d0016068806b00320012009c6230bba01146138595002218942fc85fb048208f451a8a27065e004c02d8377132e28aa009c32f002201146138a2f0bf201243c78a2b1452150c2c68a04802300442fe8023050a17e40334011802201143118c270c4a004c02d804907fa306c03e80230bfa1b6401a40138bf60ddc0088063002600941df804b14e5004e2fd83c1004601140088c27001217e431185fd0f760a3c00f840f00260cbc43d88f911f6248c1874023802201142ee85db0046036460d8573083a00ac018844b0b9a1574000821e8063004402280230bf2309c2fd8b83078200dc26a84230c9d008e0228011184e18943118023009a016a011c023001217e432787bb1039008e2fc80230f76193a011c5fb0bf20f741bb85fd0406008c03e807b1015004e00485f90e2623d2008c06f002217ec1bb83dd00120efc1d68a7907ee021c520401180c6013a004c0450bba176c2fd85fd04ba002436c820309561b5411e8b2f072a013a004c25d008a002400880130062010c60d8b83003200d45108a27145601142fc85fb0bfa150c1da8a3309aa33fc2a78a0c806b01140218c1b00322e0c1148035077217ec02285f9078200dc26a85230a36036451f8a5514ee024467f818902b602141a48c86806f0ee453a4035806e00d452b40438062010c24b804f809e2d64516404f873e0eb4515404394820eb451040318bba176c2fc8241007a15840c885f90bfa0a3c2e687b1006100f612080d9013201142ee85db0c46306c613841d0ae600ac2ae85cd00ae00bc3b68cc10ab2094a009c0110012097402286250c46004c0218051048200f40278a630bba176c2fc85fd14f215842a68069032101460218009002609740288a31075a29e2021c0090022004c12e80430f16014606580450c4a188c613804907fa025432d801918ca01142fc85fb1226135416e4043808a1894311803d0086013e613804d80920ff2021c241004f17742ed85f90bfa15840c8828f004d004e02286250bf6188c52283b1147e0ddc02d840314820d5c1d3837d00862882008c00904ba00440094023808a18942fd8623004629141d383b3148228fc02d8376804717e42fe80970bf217f41d383b3077a008c03d8a588047032c02286250bf217ec3118c2700920ff453a80950cb6135400c8c651225004e2fc85fd0c9e004c03b832f007e28f452d8cc50115004612e80450bba176c2fc85fd0022008c32780770b9a0cbc411855d007e2e0c3f08092804717e41f540118bf20fac06c82970b9a01142ee85db1046157461381df1ad9002612e85f900fa0044004802301b2013c14b85cd10460faa011c25d00220024009c0450bba176c2fc864f07d61bec12a877f04fd0026008807d04ba011431285fb0c460134009800900b60ddc011804b00a628aa025c3b9076228c2011c5fb0c4a0114311807d04ba004402680130012016c1bb8c270bf201e412e86250bf217ec2fe8a7314e20eec1f08a7500ea04f4059886700962922004c6250bf6188c53c83b1077e29bc0048a2c802701142ee85db0bf217ec027802314de0ee41da8a2d14f6) (ReplayFast.packedGroup 4 0x8800116d6002a000c011000e0004174806f0006310449d856b002500060008003122e00446208005000215bc4b34005802200040048c41000a0092004c001001225ac14384b3000e0c8c000896311c20dbc03640078022310400389a10ad6001c4d2400b800e000c000817a800f001c2b7800d0e81001e003800d0f2d001e1478009058e01bc0068007004215ac464400980de00044484007800e000c49a4007800e0a3c001806f1105001e00880030ad615e46208936800b31140084003800200446228027001a000c6ab806f001200a400e8015000e02dc0cb8397001e04c41628017022e1afc2d28a4f0016011c1fc80050141005e006801d0012001c05b83970035002e004800b1042210a00ac01100e6000c00a8c9f02550056008800d0a1200740398009002a0ddc2d2801b002201cc1bb83f31a2900560068509003a00240148117003500366208010800f0054001c02b0012005c5258003001a000c0d4801e8007004400c800b0012001c039801716ea000c68d8b5516e601bc4508891113622ec45a82cf096211445c0813f152e00cc01185170909008e18d850109fe0d340cc86a104f21b2428c80408007004400c801700122dcc005806f00e6001c09d800300aa22ea00cc06f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19739 : (runProg 6 (evenMask 217) (s19739,get4 s19739 0) p19739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h94 h100 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s19739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4683 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,(R Z5855 u114 114),Z907,Z907⟩,⟨Z1973,Z7808,Z1973,Z1973⟩,(R u57 Z3021 57)⟩,⟨⟨Z267,Z5086,Z267,Z267⟩,⟨(R u7 Z1148 7),Z6714,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2207,Z3534⟩,⟨⟨(R u76 Z479 76),(R Z5301 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6896,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,Z2408,Z4086⟩,⟨⟨Z705,Z5579,Z705,Z705⟩,⟨(R (R Z1764 u100 100) u114 114),Z7261,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u52 (R u36 Z2682 36) 52),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u87 87),Z5954,(R Z966 u87 87),(R Z966 u87 87)⟩,(R u71 Z2013 71),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u7 Z309 7),(R (R Z5126 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),Z6760,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2235,Z3618⟩,⟨⟨(R u76 Z525 76),Z5349,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1510 62),Z6934,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2491,Z4139⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1822 36),Z7335,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 Z2806 126),(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4919,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1002 88),Z6074,(R u88 Z1002 88),(R u88 Z1002 88)⟩,Z2070,Z3384⟩,⟨⟨(R u7 Z339 7),(R Z5178 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6823,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u36 Z2256 36),Z3756⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5418,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1601 u87 87) u127 127),Z7001,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,(R u52 Z2563 52),Z4227⟩,⟨⟨(R u76 Z796 76),Z5750,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z7531,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R (R Z2876 u87 87) u127 127),Z4528⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4985 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u24 24) u54 54),Z6422,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,(R u121 (R u109 Z2126 109) 121),Z3470⟩,⟨⟨(R u1 Z398 1),(R (R Z5221 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u92 92),Z6866,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R u109 Z2344 109) u125 125),Z3854⟩,⟨⟨Z657,(R Z5497 u114 114),Z657,Z657⟩,⟨(R u65 Z1701 65),Z7067,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2663 u116 116),(R Z4291 u114 114)⟩,⟨⟨(R u65 Z851 65),(R (R Z5787 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,Z7653,Z1928,Z1928⟩,(R u121 Z2953 121),(R Z4598 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u114 114),(R Z5860 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1977,Z7829,Z1977,Z1977⟩,(R u121 Z3048 121)⟩,⟨⟨Z287,Z5093,Z287,Z287⟩,⟨(R u88 Z1223 88),Z6723,(R u88 Z1223 88),(R u88 Z1223 88)⟩,Z2217,Z3582⟩,⟨⟨Z483,(R (R Z5312 u63 63) u127 127),Z483,Z483⟩,⟨Z1469,Z6901,Z1469,Z1469⟩,(R u109 Z2431 109),Z4102⟩,⟨⟨(R u7 Z714 7),Z5584,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1802,Z7267,Z1802,Z1802⟩,(R u52 (R u36 Z2686 36) 52),Z4352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5982,Z970,Z970⟩,(R u71 Z2021 71),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z319 71),Z5144,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),Z6780,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2239,Z3663⟩,⟨⟨Z538,Z5380,Z538,Z538⟩,⟨(R u62 Z1518 62),Z6940,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2504 u128 128),Z4172⟩,⟨⟨Z758,(R (R Z5652 u63 63) u127 127),Z758,Z758⟩,⟨(R u52 (R u36 Z1826 36) 52),Z7366,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R u126 Z2818 126),Z4414⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4931 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,Z6138,Z1032,Z1032⟩,(R Z2078 u100 100),Z3413⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1346 28),Z6849,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2274,Z3762⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5440,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1606,Z7012,Z1606,Z1606⟩,(R u52 Z2619 52),Z4239⟩,⟨⟨(R u76 Z801 76),(R Z5768 u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1897 u45 45),Z7598,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R (R (R Z2902 u24 24) u54 54) u64 64),Z4548⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5042 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u88 Z1103 88),Z6462,(R u88 Z1103 88),(R u88 Z1103 88)⟩,(R Z2159 u46 46),Z3489⟩,⟨⟨(R u65 Z424 65),(R (R Z5234 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1395 28),Z6874,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u126 (R u109 Z2377 109) 126),Z3873⟩,⟨⟨(R Z678 u46 46),Z5506,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1712,Z7098,Z1712,Z1712⟩,(R u52 Z2668 52),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z859,Z5807,Z859,Z859⟩,⟨(R (R Z1949 u46 46) u54 54),Z7672,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2961 121),(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4702,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R (R Z5865 u63 63) u127 127),Z941,Z941⟩,(R u7 Z1990 7),(R Z3069 u127 127)⟩,⟨⟨Z294,(R (R Z5101 u63 63) u127 127),Z294,Z294⟩,⟨(R u88 Z1227 88),Z6748,(R u88 Z1227 88),(R u88 Z1227 88)⟩,Z2222,Z3596⟩,⟨⟨Z491,Z5322,Z491,Z491⟩,⟨(R (R Z1495 u94 94) u125 125),Z6912,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2454,Z4116⟩,⟨⟨(R u7 Z723 7),Z5615,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u100 100),Z7278,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2748,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4731 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z978 28),Z6010,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u36 Z2035 36),Z3351⟩,⟨⟨(R u71 Z326 71),(R Z5151 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z6809,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2243,Z3677⟩,⟨⟨(R u76 Z576 76),(R Z5405 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1554,Z6962,Z1554,Z1554⟩,(R u57 Z2512 57),Z4184⟩,⟨⟨(R Z783 u12 12),(R Z5732 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z7414,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2848,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,Z4947,Z87,Z87⟩,⟨Z1067,Z6247,Z1067,Z1067⟩,(R u57 Z2086 57),Z3428⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z5188,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1358,Z6856,Z1358,Z1358⟩,(R u76 Z2284 76),Z3782⟩,⟨⟨(R u109 Z629 109),(R Z5467 u114 114),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7037,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2651,Z4248⟩,⟨⟨(R u1 Z814 1),(R Z5775 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u109 Z1905 109),Z7608,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2925 u116 116) u128 128),(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5054,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1115 88),Z6606,(R u88 Z1115 88),(R u88 Z1115 88)⟩,Z2183,Z3503⟩,⟨⟨Z440,(R Z5262 u114 114),Z440,Z440⟩,⟨(R u28 Z1401 28),Z6886,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u126 Z2386 126),Z3877⟩,⟨⟨Z689,(R Z5536 u114 114),Z689,Z689⟩,⟨Z1729,Z7190,Z1729,Z1729⟩,(R u52 (R u36 Z2674 36) 52),Z4318⟩,⟨⟨Z879,(R (R Z5816 u63 63) u127 127),Z879,Z879⟩,⟨Z1960,Z7772,Z1960,Z1960⟩,(R u62 (R u57 Z2966 57) 62),Z4659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4708 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,Z5869,Z947,Z947⟩,(R u7 Z1997 7),(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z298,Z5113,Z298,Z298⟩,⟨(R u88 (R Z1232 u87 87) 88),Z6756,(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,Z2226,Z3613⟩,⟨⟨(R Z517 u12 12),Z5338,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1499 u125 125),Z6924,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z4123⟩,⟨⟨(R u71 Z739 71),(R Z5638 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1817,Z7299,Z1817,Z1817⟩,(R Z2769 u125 125),Z4372⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4908,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 (R u28 Z985 28) 52),Z6030,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,(R u36 Z2047 36),Z3357⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5163,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1305,Z6815,Z1305,Z1305⟩,Z2248,Z3712⟩,⟨⟨(R u76 Z583 76),Z5410,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1582,Z6976,Z1582,Z1582⟩,(R u121 Z2548 121),Z4196⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z7457,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,Z2857,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,Z6374,Z1074,Z1074⟩,(R u121 Z2119 121),Z3454⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R Z5192 u63 63) u127 127),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1384,Z6862,Z1384,Z1384⟩,(R u109 Z2328 109),Z3823⟩,⟨⟨Z646,(R Z5488 u114 114),Z646,Z646⟩,⟨(R u65 Z1694 65),Z7056,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2659,Z4256⟩,⟨⟨(R u65 Z843 65),Z5781,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u109 Z1914 109),Z7617,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u57 Z2945 57),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5071,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z6634,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2188,Z3527⟩,⟨⟨(R u76 Z470 76),Z5275,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1409 28),Z6892,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u126 Z2393 126),Z4055⟩,⟨⟨(R Z701 u94 94),(R Z5566 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1760 u100 100),Z7223,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u52 (R u36 Z2678 36) 52),Z4332⟩,⟨⟨Z892,Z5850,Z892,Z892⟩,⟨Z1965,Z7793,Z1965,Z1965⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4670 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4686 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z912 u114 114),(R (R (R Z5856 u63 63) u114 114) u127 127),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1974,Z7819,Z1974,Z1974⟩,(R u57 Z3032 57)⟩,⟨⟨Z268,(R (R Z5087 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1149 7),Z6715,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2210,Z3566⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z6897,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,(R Z2423 u45 45),Z4095⟩,⟨⟨(R u7 Z707 7),(R (R Z5580 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z7262,Z1765,Z1765⟩,(R u52 (R u36 Z2683 36) 52),(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4719 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z5958,Z967,Z967⟩,(R u71 Z2016 71),(R u126 Z3204 126)⟩,⟨⟨(R u7 Z316 7),Z5138,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1265 121),Z6764,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2236,Z3620⟩,⟨⟨(R u76 Z526 76),Z5350,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1513 62),Z6937,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2498,Z4164⟩,⟨⟨(R u71 Z748 71),Z5645,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1823 36),Z7336,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u126 Z2807 126),Z4404⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4920 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1008 88),Z6079,(R u88 Z1008 88),(R u88 Z1008 88)⟩,Z2071,Z3385⟩,⟨⟨(R u7 Z341 7),(R Z5179 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1339 u94 94),Z6824,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u36 Z2259 36),Z3757⟩,⟨⟨(R u76 Z594 76),(R Z5425 u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1603 u87 87) u127 127),Z7005,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,(R u52 Z2576 52),(R Z4231 u114 114)⟩,⟨⟨(R u76 Z797 76),(R (R Z5752 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1871,Z7535,Z1871,Z1871⟩,(R (R Z2877 u87 87) u127 127),Z4536⟩⟩,⟨⟨⟨Z141,Z4988,Z141,Z141⟩,⟨(R (R Z1100 u24 24) u54 54),Z6430,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,(R u121 (R u109 Z2128 109) 121),Z3471⟩,⟨⟨(R u65 Z415 65),Z5222,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1390 u92 92),Z6868,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R u109 Z2345 109) u125 125),Z3861⟩,⟨⟨Z663,(R (R (R Z5498 u63 63) u114 114) u127 127),Z663,Z663⟩,⟨(R u65 Z1703 65),Z7070,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2664 u116 116),Z4296⟩,⟨⟨(R u65 Z853 65),(R (R Z5788 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z7656,Z1931,Z1931⟩,(R u121 Z2955 121),(R Z4599 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z916 u114 114),(R (R (R Z5861 u63 63) u114 114) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,(R u7 Z1981 7),(R u121 Z3058 121)⟩,⟨⟨Z288,Z5095,Z288,Z288⟩,⟨(R u88 Z1224 88),Z6725,(R u88 Z1224 88),(R u88 Z1224 88)⟩,Z2219,Z3583⟩,⟨⟨Z484,Z5314,Z484,Z484⟩,⟨Z1472,Z6905,Z1472,Z1472⟩,Z2434,Z4107⟩,⟨⟨(R u7 Z716 7),(R (R Z5586 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1803,Z7273,Z1803,Z1803⟩,Z2719,Z4360⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4726 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z972 28),Z5998,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2022 71),Z3326⟩,⟨⟨(R u71 Z320 71),Z5146,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),Z6787,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2240,Z3671⟩,⟨⟨Z545,(R (R Z5381 u63 63) u127 127),Z545,Z545⟩,⟨(R u62 Z1519 62),Z6941,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2505 u128 128),Z4176⟩,⟨⟨Z774,Z5712,Z774,Z774⟩,⟨(R u36 Z1827 36),Z7384,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2821 u114 114),Z4416⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4932,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z6199,Z1044,Z1044⟩,(R Z2079 u100 100),Z3422⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z5184,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u28 Z1347 28),Z6850,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u76 Z2275 76),Z3763⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5441,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1612 28),Z7017,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u52 Z2620 52),Z4243⟩,⟨⟨(R u76 Z803 76),Z5772,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u109 Z1899 109),Z7601,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u88 Z2908 88),Z4554⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5044 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u88 Z1105 88),Z6466,(R u88 Z1105 88),(R u88 Z1105 88)⟩,(R Z2162 u46 46),Z3495⟩,⟨⟨(R u65 Z427 65),(R Z5241 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1396 28),Z6877,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u126 (R u109 Z2380 109) 126),Z3874⟩,⟨⟨Z679,(R (R Z5507 u63 63) u127 127),Z679,Z679⟩,⟨(R u36 Z1723 36),Z7112,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u52 (R u36 Z2669 36) 52),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z864,Z5809,Z864,Z864⟩,⟨(R (R Z1950 u46 46) u54 54),Z7675,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2962 121),(R (R Z4620 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4704,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,Z5866,Z942,Z942⟩,(R u7 Z1992 7),Z3071⟩,⟨⟨Z295,Z5102,Z295,Z295⟩,⟨(R u88 Z1228 88),Z6749,(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2223,Z3609⟩,⟨⟨Z493,Z5324,Z493,Z493⟩,⟨(R (R Z1496 u94 94) u125 125),Z6919,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2463,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z5616 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1814 u100 100),Z7294,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2755,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4732 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 (R u28 Z979 28) 52),Z6014,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,(R u36 Z2041 36),Z3352⟩,⟨⟨(R u71 Z327 71),Z5155,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z6811,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u36 Z2244 36),Z3679⟩,⟨⟨(R u76 Z577 76),(R Z5406 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1578 u63 63),Z6965,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u57 Z2518 57),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u76 Z785 76),Z5736,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1831 36),Z7416,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2850 u63 63),Z4455⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u87 87),Z6271,(R Z1070 u87 87),(R Z1070 u87 87)⟩,(R u121 Z2112 121),Z3430⟩,⟨⟨(R u71 Z367 71),(R (R Z5189 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1378,Z6857,Z1378,Z1378⟩,(R u76 Z2287 76),Z3801⟩,⟨⟨(R u109 Z632 109),Z5471,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1659,Z7041,Z1659,Z1659⟩,Z2655,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5776 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u109 Z1908 109),Z7612,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u57 Z2942 57),Z4575⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5056 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 Z1118 88),Z6610,(R u88 Z1118 88),(R u88 Z1118 88)⟩,Z2185,Z3505⟩,⟨⟨Z459,Z5263,Z459,Z459⟩,⟨(R u28 Z1403 28),Z6887,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u126 Z2388 126),Z3878⟩,⟨⟨Z691,Z5540,Z691,Z691⟩,⟨Z1743,Z7193,Z1743,Z1743⟩,(R u52 Z2675 52),Z4319⟩,⟨⟨Z882,(R (R (R Z5842 u63 63) u114 114) u127 127),Z882,Z882⟩,⟨Z1961,Z7777,Z1961,Z1961⟩,(R u62 (R u57 Z2970 57) 62),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4711,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R (R Z5870 u63 63) u127 127),Z952,Z952⟩,(R u71 Z2007 71),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,⟨⟨(R u7 Z302 7),(R (R Z5114 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u88 (R Z1233 u87 87) 88),Z6757,(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,Z2230,Z3614⟩,⟨⟨(R Z518 u12 12),(R (R Z5339 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1504 62),Z6925,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2485,Z4131⟩,⟨⟨(R u71 Z740 71),(R Z5639 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1819 36),Z7301,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2770 u125 125),Z4383⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4914,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 (R u28 Z990 28) 52),Z6031,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,Z2058,Z3373⟩,⟨⟨Z334,(R (R Z5164 u63 63) u127 127),Z334,Z334⟩,⟨Z1313,Z6817,Z1313,Z1313⟩,(R u36 Z2250 36),Z3713⟩,⟨⟨(R u76 Z585 76),(R (R Z5411 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1585,Z6977,Z1585,Z1585⟩,(R u121 Z2550 121),Z4199⟩,⟨⟨(R u76 Z791 76),Z5744,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z7506,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,Z2863,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u87 87),Z6382,(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u121 (R u109 Z2121 109) 121),Z3455⟩,⟨⟨Z387,Z5206,Z387,Z387⟩,⟨Z1385,Z6863,Z1385,Z1385⟩,(R u109 Z2336 109),Z3824⟩,⟨⟨Z652,Z5492,Z652,Z652⟩,⟨(R u65 Z1695 65),Z7059,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2660 u116 116),Z4263⟩,⟨⟨(R u65 Z845 65),(R (R Z5782 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1920,Z7622,Z1920,Z1920⟩,(R u121 Z2949 121),(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5073,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z6638,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2189,Z3530⟩,⟨⟨Z472,Z5283,Z472,Z472⟩,⟨(R u28 Z1412 28),Z6893,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u126 Z2394 126),Z4064⟩,⟨⟨(R Z702 u94 94),Z5570,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7224,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u52 Z2679 52),Z4334⟩,⟨⟨Z895,(R (R Z5852 u63 63) u127 127),Z895,Z895⟩,⟨Z1969,Z7798,Z1969,Z1969⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4672 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4688 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u114 114),(R Z5858 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1975,Z7822,Z1975,Z1975⟩,(R u121 Z3046 121)⟩,⟨⟨Z269,Z5089,Z269,Z269⟩,⟨(R u88 Z1219 88),Z6718,(R u88 Z1219 88),(R u88 Z1219 88)⟩,Z2212,Z3570⟩,⟨⟨(R u76 Z481 76),Z5305,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1447,Z6898,Z1447,Z1447⟩,(R u109 Z2428 109),(R Z4098 u114 114)⟩,⟨⟨(R u7 Z710 7),Z5582,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1773 36),Z7265,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u52 Z2684 52),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4720 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u87 87),Z5970,(R Z968 u87 87),(R Z968 u87 87)⟩,(R u71 Z2018 71),(R u126 Z3205 126)⟩,⟨⟨(R u7 Z317 7),Z5139,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),Z6766,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2237,Z3649⟩,⟨⟨(R u76 Z529 76),(R (R Z5351 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1515 62),Z6938,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2501 u128 128),(R Z4167 u114 114)⟩,⟨⟨(R u71 Z749 71),(R (R Z5646 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z7337,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u126 Z2812 126),Z4407⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4923,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6082,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2076,Z3386⟩,⟨⟨(R u7 Z343 7),(R Z5180 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6825,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2269,Z3758⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5437 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1604 u87 87) u127 127),Z7008,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R Z2585 u54 54),(R Z4232 u114 114)⟩,⟨⟨Z799,Z5754,Z799,Z799⟩,⟨(R Z1893 u45 45),Z7571,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2878,Z4539⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4989,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1101 u54 54),Z6446,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2145,Z3472⟩,⟨⟨(R u65 Z418 65),(R Z5229 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1391 u92 92),Z6869,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R u109 Z2346 109) u125 125),Z3866⟩,⟨⟨(R Z676 u46 46),Z5501,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1704 65),Z7073,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2665,Z4304⟩,⟨⟨(R u65 Z854 65),Z5800,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z7660,Z1937,Z1937⟩,(R u121 Z2956 121),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R (R Z5862 u63 63) u114 114) u127 127),Z938,Z938⟩,(R u7 Z1984 7),(R u121 Z3059 121)⟩,⟨⟨Z291,(R Z5096 u114 114),Z291,Z291⟩,⟨(R u88 Z1225 88),Z6726,(R u88 Z1225 88),(R u88 Z1225 88)⟩,Z2220,Z3585⟩,⟨⟨Z485,Z5317,Z485,Z485⟩,⟨Z1485,Z6909,Z1485,Z1485⟩,(R u109 Z2438 109),Z4111⟩,⟨⟨(R u7 Z719 7),Z5610,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1805,Z7274,Z1805,Z1805⟩,Z2735,Z4362⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4728 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,Z6002,Z973,Z973⟩,(R u71 Z2023 71),Z3331⟩,⟨⟨(R u71 Z322 71),Z5148,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z6793,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2241,Z3674⟩,⟨⟨(R u76 Z573 76),Z5388,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 Z1520 62),Z6947,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2506 u128 128),Z4180⟩,⟨⟨(R Z779 u12 12),Z5714,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z7394,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2825,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4934,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,Z6202,Z1054,Z1054⟩,(R Z2081 u100 100),Z3425⟩,⟨⟨(R u71 Z364 71),Z5185,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1349 28),Z6851,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u76 Z2278 76),Z3778⟩,⟨⟨Z599,(R (R Z5442 u63 63) u127 127),Z599,Z599⟩,⟨(R (R Z1630 u24 24) u64 64),Z7021,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u52 Z2623 52),Z4244⟩,⟨⟨Z808,(R (R Z5773 u63 63) u127 127),Z808,Z808⟩,⟨(R u109 Z1902 109),Z7602,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u88 Z2914 88),Z4563⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1106 88),Z6570,(R u88 Z1106 88),(R u88 Z1106 88)⟩,Z2173,Z3498⟩,⟨⟨(R u65 Z430 65),Z5244,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1398 28),Z6884,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 (R u109 Z2382 109) 126),Z3875⟩,⟨⟨Z680,(R (R Z5508 u63 63) u127 127),Z680,Z680⟩,⟨(R u36 Z1724 36),Z7114,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u52 Z2671 52),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨Z875,(R (R Z5810 u63 63) u127 127),Z875,Z875⟩,⟨Z1951,Z7769,Z1951,Z1951⟩,(R u121 Z2963 121),(R Z4651 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4706 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5867 u63 63) u127 127),Z943,Z943⟩,(R u7 Z1995 7),(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨Z296,Z5108,Z296,Z296⟩,⟨(R u88 (R Z1229 u87 87) 88),Z6751,(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,Z2224,Z3610⟩,⟨⟨(R Z514 u12 12),Z5325,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6920,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2475 u46 46) u64 64),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u71 Z733 71),(R Z5619 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u100 100),Z7295,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2766 u125 125),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4906,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z980 52),Z6026,(R u52 Z980 52),(R u52 Z980 52)⟩,(R u36 Z2042 36),Z3353⟩,⟨⟨(R u71 Z329 71),(R (R Z5156 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1288,Z6812,Z1288,Z1288⟩,Z2245,Z3707⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1579 u63 63),Z6974,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2544 121),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z787,(R Z5738 u114 114),Z787,Z787⟩,⟨(R u52 (R u36 Z1832 36) 52),Z7428,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,Z2852,Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4952,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u87 87),Z6318,(R Z1072 u87 87),(R Z1072 u87 87)⟩,(R u121 (R u109 Z2115 109) 121),Z3443⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z5190,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1379,Z6858,Z1379,Z1379⟩,(R Z2289 u100 100),Z3808⟩,⟨⟨(R u109 Z635 109),(R (R Z5472 u63 63) u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1689 65),Z7044,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2656,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5777 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1909,Z7614,Z1909,Z1909⟩,(R u57 Z2943 57),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5067 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z6614,Z1121,Z1121⟩,Z2186,Z3506⟩,⟨⟨(R Z461 u12 12),Z5266,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1405 28),Z6888,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R u126 Z2390 126),Z3879⟩,⟨⟨Z693,(R Z5545 u114 114),Z693,Z693⟩,⟨Z1756,Z7218,Z1756,Z1756⟩,(R u52 (R u36 Z2676 36) 52),Z4320⟩,⟨⟨Z885,Z5844,Z885,Z885⟩,⟨Z1962,Z7778,Z1962,Z1962⟩,(R u62 (R u57 Z2971 57) 62),Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R (R Z5871 u63 63) u127 127),Z958,Z958⟩,(R u71 Z2010 71),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z306 7),(R Z5121 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,Z6758,Z1235,Z1235⟩,Z2232,Z3615⟩,⟨⟨Z519,(R Z5346 u114 114),Z519,Z519⟩,⟨(R u62 Z1507 62),Z6926,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2487,Z4132⟩,⟨⟨(R u71 Z742 71),(R Z5640 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1820 36),Z7306,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2771 u125 125),(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4916,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z997 88),Z6046,(R u88 Z997 88),(R u88 Z997 88)⟩,Z2059,Z3375⟩,⟨⟨(R u7 Z335 7),Z5176,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,Z6821,Z1322,Z1322⟩,(R u36 Z2253 36),Z3715⟩,⟨⟨(R u76 Z587 76),Z5415,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1591,Z6978,Z1591,Z1591⟩,(R u121 Z2551 121),Z4211⟩,⟨⟨Z794,Z5745,Z794,Z794⟩,⟨(R u36 Z1836 36),Z7507,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R Z2873 u87 87) u127 127),Z4519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4973 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z6415,Z1076,Z1076⟩,(R u121 Z2123 121),Z3456⟩,⟨⟨(R u1 Z389 1),(R (R Z5207 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,Z6864,Z1386,Z1386⟩,(R u109 Z2339 109),Z3827⟩,⟨⟨Z653,(R Z5494 u114 114),Z653,Z653⟩,⟨(R u65 Z1698 65),Z7060,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2661 u116 116),Z4264⟩,⟨⟨(R u65 Z847 65),Z5784,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z7623,Z1924,Z1924⟩,(R u121 Z2951 121),(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5075,Z247,Z247⟩,⟨(R u7 Z1145 7),Z6650,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2194,Z3531⟩,⟨⟨Z476,(R Z5298 u114 114),Z476,Z476⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6894,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,Z2401,Z4082⟩,⟨⟨(R Z703 u94 94),(R Z5575 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7234,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u52 (R u36 Z2680 36) 52),Z4342⟩,⟨⟨Z901,(R Z5853 u114 114),Z901,Z901⟩,⟨Z1971,Z7799,Z1971,Z1971⟩,(R u126 (R u121 Z2998 121) 126),(R Z4679 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z914 u114 114),(R (R (R Z5859 u63 63) u114 114) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1976,Z7823,Z1976,Z1976⟩,(R u121 Z3047 121)⟩,⟨⟨Z270,Z5092,Z270,Z270⟩,⟨(R u88 Z1221 88),Z6719,(R u88 Z1221 88),(R u88 Z1221 88)⟩,Z2213,Z3581⟩,⟨⟨(R u76 Z482 76),Z5310,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1461,Z6900,Z1461,Z1461⟩,(R u109 Z2429 109),(R Z4100 u114 114)⟩,⟨⟨(R u7 Z713 7),(R (R Z5583 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z7266,Z1791,Z1791⟩,(R u52 (R u36 Z2685 36) 52),Z4350⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u87 87),Z5974,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u71 Z2019 71),(R u126 Z3207 126)⟩,⟨⟨(R u71 Z318 71),(R Z5142 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),Z6773,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2238,Z3651⟩,⟨⟨Z531,Z5371,Z531,Z531⟩,⟨(R u62 Z1516 62),Z6939,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2503 u128 128),(R Z4168 u114 114)⟩,⟨⟨(R u71 Z751 71),Z5650,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1825 36),Z7338,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 Z2813 126),Z4412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4924,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z6087,Z1023,Z1023⟩,(R Z2077 u100 100),Z3388⟩,⟨⟨(R u71 Z361 71),(R Z5181 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z6848,Z1341,Z1341⟩,(R u76 Z2272 76),Z3759⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5438,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1605 u87 87) u127 127),Z7011,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,Z2613,Z4236⟩,⟨⟨Z800,Z5759,Z800,Z800⟩,⟨Z1894,Z7597,Z1894,Z1894⟩,(R u52 Z2884 52),Z4543⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5010,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1102 u24 24) u54 54),Z6457,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,(R Z2157 u46 46),Z3488⟩,⟨⟨(R u65 Z422 65),Z5233,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1392 u92 92),Z6873,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R u109 Z2347 109) u125 125),Z3868⟩,⟨⟨(R Z677 u46 46),(R (R Z5502 u63 63) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1706,Z7074,Z1706,Z1706⟩,(R u52 Z2667 52),Z4308⟩,⟨⟨(R u65 Z856 65),(R Z5804 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7669,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2957 121),Z4607⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4700,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,Z5864,Z940,Z940⟩,(R u7 Z1986 7),(R u121 Z3060 121)⟩,⟨⟨Z293,Z5100,Z293,Z293⟩,⟨(R u88 Z1226 88),Z6735,(R u88 Z1226 88),(R u88 Z1226 88)⟩,Z2221,Z3589⟩,⟨⟨Z486,(R Z5321 u114 114),Z486,Z486⟩,⟨Z1487,Z6911,Z1487,Z1487⟩,(R Z2452 u127 127),Z4114⟩,⟨⟨(R u7 Z722 7),(R Z5611 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,Z7275,Z1808,Z1808⟩,(R Z2744 u54 54),Z4364⟩⟩,⟨⟨⟨Z35,(R (R Z4730 u63 63) u127 127),Z35,Z35⟩,⟨(R u52 Z974 52),Z6006,(R u52 Z974 52),(R u52 Z974 52)⟩,Z2030,Z3341⟩,⟨⟨(R u71 Z324 71),Z5150,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z6806,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2242,Z3675⟩,⟨⟨(R u76 Z574 76),(R (R Z5402 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,Z6953,Z1553,Z1553⟩,(R u57 Z2509 57),Z4182⟩,⟨⟨(R Z780 u12 12),Z5715,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1829 36),Z7399,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2826,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4935,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1058,Z6245,Z1058,Z1058⟩,(R Z2082 u100 100),Z3427⟩,⟨⟨(R u71 Z365 71),(R (R Z5186 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1350 28),Z6852,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u76 Z2281 76),Z3780⟩,⟨⟨Z620,Z5466,Z620,Z620⟩,⟨(R u88 Z1640 88),Z7026,(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2632,Z4246⟩,⟨⟨Z811,(R Z5774 u114 114),Z811,Z811⟩,⟨Z1903,Z7605,Z1903,Z1903⟩,(R u88 Z2920 88),Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5049,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 Z1114 88),Z6602,(R u88 Z1114 88),(R u88 Z1114 88)⟩,Z2175,Z3501⟩,⟨⟨Z436,Z5245,Z436,Z436⟩,⟨(R u28 Z1399 28),Z6885,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u126 (R u109 Z2384 109) 126),Z3876⟩,⟨⟨Z683,(R Z5515 u114 114),Z683,Z683⟩,⟨(R u36 Z1726 36),Z7173,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u52 (R u36 Z2672 36) 52),Z4316⟩,⟨⟨Z877,Z5812,Z877,Z877⟩,⟨Z1952,Z7771,Z1952,Z1952⟩,(R (R u121 Z2964 121) u125 125),(R Z4652 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4707 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,(R (R Z5868 u63 63) u127 127),Z945,Z945⟩,(R u7 Z1996 7),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,⟨⟨Z297,(R Z5109 u114 114),Z297,Z297⟩,⟨(R u88 (R Z1231 u87 87) 88),Z6755,(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,Z2225,Z3611⟩,⟨⟨(R Z515 u12 12),(R (R Z5326 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6923,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u71 Z736 71),Z5636,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1816 u100 100),Z7298,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R Z2767 u125 125),Z4371⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4907,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z984 28),Z6029,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2044,Z3355⟩,⟨⟨(R u71 Z331 71),Z5158,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1302 28),Z6814,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u36 Z2247 36),Z3710⟩,⟨⟨(R u76 Z581 76),Z5409,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1580,Z6975,Z1580,Z1580⟩,(R u121 Z2547 121),(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z788,(R Z5740 u114 114),Z788,Z788⟩,⟨(R u36 Z1833 36),Z7453,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2854,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4953,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u87 87),Z6370,(R Z1073 u87 87),(R Z1073 u87 87)⟩,(R u121 Z2117 121),Z3452⟩,⟨⟨(R u71 Z369 71),(R (R Z5191 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1381,Z6859,Z1381,Z1381⟩,(R u109 Z2325 109),Z3809⟩,⟨⟨(R u109 Z641 109),(R Z5475 u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1692 65),Z7055,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,Z4255⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u109 Z1911 109),Z7615,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u57 Z2944 57),Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5069,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),Z6618,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2187,Z3517⟩,⟨⟨(R u76 Z469 76),(R Z5271 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1407 28),Z6889,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u126 Z2391 126),Z3881⟩,⟨⟨(R Z699 u94 94),Z5549,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7220,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u52 Z2677 52),Z4330⟩,⟨⟨Z891,Z5845,Z891,Z891⟩,⟨Z1963,Z7787,Z1963,Z1963⟩,(R u62 (R u57 Z2972 57) 62),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4714,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u87 87),(R (R Z5872 u63 63) u127 127),(R Z964 u87 87),(R Z964 u87 87)⟩,(R u71 Z2012 71),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z308 7),Z5125,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),Z6759,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2234,Z3616⟩,⟨⟨(R u76 Z522 76),Z5347,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1509 62),Z6931,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2489,Z4136⟩,⟨⟨(R u71 Z745 71),(R Z5641 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z7308,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u126 Z2800 126),(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4917,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,Z6070,Z999,Z999⟩,Z2064,Z3382⟩,⟨⟨(R u7 Z336 7),(R (R Z5177 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6822,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2254,Z3716⟩,⟨⟨(R u76 Z590 76),(R (R Z5417 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1600 u87 87),Z6979,(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R Z2556 u114 114),Z4215⟩,⟨⟨(R u76 Z795 76),Z5748,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z7509,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R (R Z2875 u87 87) u127 127),Z4527⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4977,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z6418,Z1082,Z1082⟩,(R u121 Z2125 121),Z3458⟩,⟨⟨(R u1 Z392 1),Z5220,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u92 92),Z6865,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R u109 Z2342 109) u125 125),Z3830⟩,⟨⟨Z654,(R Z5496 u114 114),Z654,Z654⟩,⟨(R u65 Z1700 65),Z7062,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2662 u116 116),Z4288⟩,⟨⟨(R u65 Z849 65),Z5786,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z7652,Z1925,Z1925⟩,(R u121 Z2952 121),Z4595⟩⟩,⟨⟨⟨Z263,Z5078,Z263,Z263⟩,⟨(R u7 Z1146 7),Z6713,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2196,Z3533⟩,⟨⟨(R u76 Z478 76),(R Z5300 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6895,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,Z2406,Z4083⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5576 u63 63) u114 114) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1763 u114 114),Z7258,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u52 Z2681 52),Z4344⟩,⟨⟨Z904,(R Z5854 u114 114),Z904,Z904⟩,⟨Z1972,Z7804,Z1972,Z1972⟩,Z3018,(R Z4680 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19739 ok19739)
