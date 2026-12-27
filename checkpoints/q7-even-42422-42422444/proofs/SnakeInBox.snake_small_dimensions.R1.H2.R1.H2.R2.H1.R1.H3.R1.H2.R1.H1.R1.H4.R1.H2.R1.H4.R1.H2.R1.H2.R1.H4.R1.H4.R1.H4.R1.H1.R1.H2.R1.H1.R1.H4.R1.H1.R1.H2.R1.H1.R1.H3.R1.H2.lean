import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s22242 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301640244) (lf 90117) (lf 90117)) (node (lf 127555161366694) (lf 720657306655916052) (lf 127555161366694) (lf 127555161366694)) (lf 999917878962077846) (lf 3473751)) (node (node (lf 385041) (lf 123159530176596) (lf 385041) (lf 385041)) (node (lf 132503030833321) (lf 122060286967844) (lf 132503030833321) (lf 132503030833321)) (lf 6778806339) (lf 125353654517812)) (node (node (lf 116558702772373) (lf 8412724220483030745172) (lf 116558702772373) (lf 116558702772373)) (lf 1630403) (lf 132507192058031) (lf 9150539907251877609496)) (node (node (lf 2080595991) (lf 1044942874816839688) (lf 2080595991) (lf 2080595991)) (lf 7449731147) (lf 3260687) (lf 125355600674856))) (node (node (node (lf 1597579) (lf 1080980466318344244) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 7674566193072293806102) (lf 129205167055019) (lf 129205167055019)) (lf 6376087579) (lf 3359083)) (node (node (lf 1695879) (lf 128657491050586) (lf 1695879) (lf 1695879)) (node (lf 4228309031) (lf 972874287944171562) (lf 4228309031) (lf 4228309031)) (lf 13208400242012121219110) (lf 15033171979)) (node (node (lf 1677910037) (lf 8855446079352376918102) (lf 1677910037) (lf 1677910037)) (lf 963883583311200390) (lf 132507192074417) (lf 112160655638556)) (node (node (lf 123156108116112) (lf 6272559594774731063308) (lf 123156108116112) (lf 123156108116112)) (lf 5436465229) (lf 3293473) (lf 8412724196293774934056))) (node (node (node (lf 1237127) (lf 117659958689846) (lf 1237127) (lf 1237127)) (node (lf 11611226252) (lf 765696601867190298) (lf 11611226252) (lf 11611226252)) (lf 696349) (lf 3506547)) (node (node (lf 14026940557) (lf 136355146301546) (lf 14026940557) (lf 14026940557)) (node (lf 3557105689) (lf 972886384317087812) (lf 3557105689) (lf 3557105689)) (lf 132506789404841) (lf 1008922874092453972)) (node (node (lf 720660063086346376) (lf 9150666050922397696102) (lf 720660063086346376) (lf 720660063086346376)) (lf 113813212455107) (lf 974903) (lf 8265096193911231774748)) (node (node (lf 88859811084653856798556166) (lf 7305604284502109274124) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1761493) (lf 3244337) (lf 116559775957036))) (node (node (node (lf 1155211) (lf 123157785346106) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 118758396182564) (lf 16040468655) (lf 16040468655)) (lf 1843297) (lf 3506559)) (node (node (lf 1237139) (lf 8486511192379956658252) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 127557845958726) (lf 1564735) (lf 1564735)) (lf 1630361895557480490) (lf 94568200896536)) (node (node (lf 1286173) (lf 747672307484622856) (lf 1286173) (lf 1286173)) (lf 5167947789) (lf 3187075) (lf 94569274638376)) (node (node (lf 1384489) (lf 7453340366678639755276) (lf 1384489) (lf 1384489)) (lf 1761367) (lf 3162439) (lf 8043744281021662281772)))) (node (node (node (node (lf 155659) (lf 16643981364) (lf 155659) (lf 155659)) (node (lf 58827026571307) (lf 972865490374623252) (lf 58827026571307) (lf 58827026571307)) (lf 136903762043033) (lf 3342687)) (node (node (lf 385031) (lf 131955623329876) (lf 385031) (lf 385031)) (node (lf 8855234388183685070992) (lf 972874287675736102) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 55531981545509) (lf 954863185621057590)) (node (node (lf 84022336846697872777953286) (lf 9150593983432754987092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6778691653) (lf 1080995317913796782) (lf 8264898035527627112476)) (node (node (lf 6375596055) (lf 1044946173351772168) (lf 6375596055) (lf 6375596055)) (lf 14027448523) (lf 3162391) (lf 136350717116456))) (node (node (node (lf 873787397950750854) (lf 1008926169741606964) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 8633913991695816810634) (lf 972874286601994262) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14967070875) (lf 3539307)) (node (node (lf 1140957193) (lf 126458870415456) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 972881984928333872) (lf 105015642742935) (lf 105015642742935)) (lf 131407277777063) (lf 15435874315)) (node (node (lf 2214797333) (lf 9150666042126304673878) (lf 2214797333) (lf 2214797333)) (lf 8486466157489704943750) (lf 16175145137) (lf 123155772080156)) (node (node (lf 2885984291) (lf 7305577262904345001996) (lf 2885984291) (lf 2885984291)) (lf 7584096337) (lf 3211559) (lf 8634112146776456478760))) (node (node (node (lf 2751668233) (lf 126456051843126) (lf 2751668233) (lf 2751668233)) (node (lf 3288719399) (lf 8781559990880253329434) (lf 3288719399) (lf 3288719399)) (lf 6510338139) (lf 3424633)) (node (node (lf 11879587985) (lf 8265096220299510841420) (lf 11879587985) (lf 11879587985)) (node (lf 1405152774043533336) (lf 972891881875308612) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 136904835899561) (lf 1008926172627337306)) (node (node (lf 972865490711134344) (lf 5903588682303826657288) (lf 972865490711134344) (lf 972865490711134344)) (lf 129206375243971) (lf 25233924214) (lf 9150539909450900865052)) (node (node (lf 96218610196643) (lf 8781343810401557757964) (lf 96218610196643) (lf 96218610196643)) (lf 1794263) (lf 3178809) (lf 125355869110316))) (node (node (node (lf 1155085) (lf 9150620990736868098106) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 882802288551657508) (lf 12819226791) (lf 12819226791)) (lf 15101321433) (lf 1008889888475185176)) (node (node (lf 29139004497941) (lf 8634103159368411021388) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911309487) (lf 1044949476315889738) (lf 105015911309487) (lf 105015911309487)) (lf 130857655943338) (lf 8264961083723387158552)) (node (node (lf 18143888187405) (lf 118756382900232) (lf 18143888187405) (lf 18143888187405)) (lf 114362968260804) (lf 3318163) (lf 9150359772062875484200)) (node (node (lf 3288670247) (lf 8191264172823892541452) (lf 3288670247) (lf 3288670247)) (lf 1540295949585793046) (lf 3293511) (lf 9150620983040286703660)))) (node (node (node (node (lf 548883) (lf 1035940071326974004) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 972874286467776532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 136904298930329) (lf 3424613)) (node (node (lf 81605370723245044590002182) (lf 125358687682646) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 972885282792177702) (lf 3691421747) (lf 3691421747)) (lf 195719848296484) (lf 13690830859)) (node (node (lf 100615582834835) (lf 9150621005030519259220) (lf 100615582834835) (lf 100615582834835)) (lf 125908377247941) (lf 1076488969238724782) (lf 819740897712701468)) (node (node (lf 10625756950164884652056) (lf 999917873659625480) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 13893198023) (lf 3293463) (lf 7896161319033439420456))) (node (node (node (lf 1409392645) (lf 1080987063388209204) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 8191246163922941165590) (lf 26941055131685) (lf 26941055131685)) (lf 794715) (lf 3375473)) (node (node (lf 3288473609) (lf 126459138850916) (lf 3288473609) (lf 3288473609)) (node (lf 12282282134) (lf 8781587024572645507120) (lf 12282282134) (lf 12282282134)) (lf 130857454854310) (lf 16644104312)) (node (node (lf 84122774184073) (lf 8634112177562782056544) (lf 84122774184073) (lf 84122774184073)) (lf 5436383241) (lf 811059) (lf 131951865233436)) (node (node (lf 29140078370853) (lf 8191020978444014092300) (lf 29140078370853) (lf 29140078370853)) (lf 123709085556881) (lf 3326247) (lf 11543150636))) (node (node (node (lf 83572548509830) (lf 7822338321638029361206) (lf 83572548509830) (lf 83572548509830)) (node (lf 4228243499) (lf 972874287273082912) (lf 4228243499) (lf 4228243499)) (lf 123710025195735) (lf 3187075)) (node (node (lf 1204243) (lf 8855392030659290234956) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629418) (lf 999917877686157380) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1117020816129425576) (lf 1117024658312331376)) (node (node (lf 85232590831888008332066826) (lf 7674521149379438624776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8043708269824413548682) (lf 210014640652382) (lf 8412724189696705167388)) (node (node (lf 127005338443943) (lf 7305631306099873546252) (lf 127005338443943) (lf 127005338443943)) (lf 1794195) (lf 3391803) (lf 136350985551916))) (node (node (node (lf 95118293082253) (lf 119860458373196) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695672361) (lf 999895880608120868) (lf 62125695672361) (lf 62125695672361)) (lf 15101321377) (lf 11275395112)) (node (node (lf 46732801122309) (lf 8265105231896812109908) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819284142) (lf 1071975472529522768) (lf 12819284142) (lf 12819284142)) (lf 7584211051) (lf 117657945423896)) (node (node (lf 87971467575444) (lf 7674593206973476683784) (lf 87971467575444) (lf 87971467575444)) (lf 114362968211596) (lf 3260681) (lf 100066832859176)) (node (node (lf 26940786647049) (lf 5903633724897170210836) (lf 26940786647049) (lf 26940786647049)) (lf 14564384919) (lf 3490121) (lf 12482723892)))) (node (node (node (node (lf 1335431) (lf 1008922871206674484) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 999917874464931860) (lf 102815948431523) (lf 102815948431523)) (lf 1117015867454570648) (lf 3359079)) (node (node (lf 1695889) (lf 136353804124246) (lf 1695889) (lf 1695889)) (node (lf 3557187605) (lf 999917875672891430) (lf 3557187605) (lf 3557187605)) (lf 15571132612) (lf 14362001419)) (node (node (lf 963870386017198214) (lf 8412697199984778100822) (lf 963870386017198214) (lf 963870386017198214)) (lf 125358554316997) (lf 202317723713584) (lf 1008892084880834588)) (node (node (lf 123705863938201) (lf 5682263784414951669772) (lf 123705863938201) (lf 123705863938201)) (lf 16040714439) (lf 3326235) (lf 8855392010868080934952))) (node (node (node (lf 188423) (lf 1117024657037197364) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 7010483408616565243930) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 794709) (lf 3482023)) (node (node (lf 5436219409) (lf 128658296356966) (lf 5436219409) (lf 5436219409)) (node (lf 8120623157) (lf 972886383914434622) (lf 8120623157) (lf 8120623157)) (lf 132506789404901) (lf 1008918476045942860)) (node (node (lf 119307280507017) (lf 8634112179761805312100) (lf 119307280507017) (lf 119307280507017)) (lf 1663051) (lf 8121147479) (lf 8412634117704157593628)) (node (node (lf 88253503491431971867082756) (lf 693631310845132812) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1008921229322190992) (lf 3391789) (lf 100067101294636))) (node (node (node (lf 106507) (lf 9150548930943806783542) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1044943975939096608) (lf 7449600047) (lf 7449600047)) (lf 123160269373654) (lf 3383707)) (node (node (lf 10134659219) (lf 8265123241897275113548) (lf 10134659219) (lf 10134659219)) (node (lf 12752216234) (lf 972891882009526342) (lf 12752216234) (lf 12752216234)) (lf 61030076604459) (lf 8412417942723020161048)) (node (node (lf 837755303000948874) (lf 1044919785072312328) (lf 837755303000948874) (lf 837755303000948874)) (lf 8634058124478159274122) (lf 2040049) (lf 8855473069064303984668)) (node (node (lf 6715398561535624495238) (lf 972868788372684812) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 186922681532436) (lf 3244351) (lf 7896161321232462676012))) (node (node (node (lf 774704907479523466) (lf 131955086458956) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11216124826914795094032) (lf 118760543928356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 15101206689) (lf 11543863340)) (node (node (lf 117108525703317) (lf 8265123246295321624660) (lf 117108525703317) (lf 117108525703317)) (lf 13356277955) (lf 110620845065368920025317422) (lf 126454038577176)) (node (node (lf 2214846491) (lf 8191147077034557440008) (lf 2214846491) (lf 2214846491)) (lf 6376005711) (lf 3260685) (lf 116559507521576)) (node (node (lf 128104984289447) (lf 7010456383720266088468) (lf 128104984289447) (lf 128104984289447)) (lf 14967038151) (lf 3391829) (lf 14227767348))))) (node (node (node (node (node (lf 155653) (lf 15435874356) (lf 155653) (lf 155653)) (node (lf 1044931881915957384) (lf 7010483405318030360596) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 123709622509781) (lf 3490135)) (node (node (lf 647185) (lf 125358553464916) (lf 647185) (lf 647185)) (node (lf 132503030833297) (lf 15571025956) (lf 132503030833297) (lf 132503030833297)) (lf 6778806307) (lf 136348770959412)) (node (node (lf 1237015) (lf 8486511196778003169364) (lf 1237015) (lf 1237015)) (lf 1663171) (lf 131407411994831) (lf 92369446043676)) (node (node (lf 4228112411) (lf 972886380290555912) (lf 4228112411) (lf 4228112411)) (lf 6375989319) (lf 3293455) (lf 126455112319016))) (node (node (node (lf 1335443) (lf 1117009263874179124) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 972865490508840982) (lf 129205167022243) (lf 129205167022243)) (lf 6107521051) (lf 3391851)) (node (node (lf 1695919) (lf 131956025983066) (lf 1695919) (lf 1695919)) (node (lf 4228309015) (lf 972881984525680682) (lf 4228309015) (lf 4228309015)) (lf 13208400238163494748198) (lf 15033524320)) (node (node (lf 18143619768329) (lf 9150593984532266614870) (lf 18143619768329) (lf 18143619768329)) (lf 1035941177349128326) (lf 16175194321) (lf 116558702215196)) (node (node (lf 123156108083344) (lf 6493920523659648335884) (lf 123156108083344) (lf 123156108083344)) (lf 62128917192783) (lf 3195173) (lf 8634085125178692206632))) (node (node (node (lf 1368199) (lf 119858981978166) (lf 1368199) (lf 1368199)) (node (lf 11812577420) (lf 792718200034066458) (lf 11812577420) (lf 11812577420)) (lf 630813) (lf 3252619)) (node (node (lf 10805715081) (lf 136355548954736) (lf 10805715081) (lf 10805715081)) (node (lf 8120606761) (lf 8191246189211708604484) (lf 8120606761) (lf 8120606761)) (lf 136904835915945) (lf 1117009265149542484)) (node (node (lf 7969714099905612644488) (lf 9150666053121420951658) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 120410416455883) (lf 7986798679) (lf 8412670146501176623132)) (node (node (lf 88859811120682653817520134) (lf 7453178237092054122508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1794261) (lf 3309873) (lf 117659287601196))) (node (node (node (lf 1269899) (lf 125356808634426) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 127554489204772) (lf 11745452199) (lf 11745452199)) (lf 6510338081) (lf 3539327)) (node (node (lf 1269907) (lf 8634085144969901506636) (lf 1269907) (lf 1269907)) (node (lf 4228341815) (lf 1071975471858434118) (lf 4228341815) (lf 4228341815)) (lf 131407411765419) (lf 10200973336)) (node (node (lf 18143888236565) (lf 792708304429416456) (lf 18143888236565) (lf 18143888236565)) (lf 114912724082885) (lf 3227907) (lf 7822194198753371848744)) (node (node (lf 26940786663461) (lf 972885281047347212) (lf 26940786663461) (lf 26940786663461)) (lf 52232641372183) (lf 3211591) (lf 8634040091381441675308)))) (node (node (node (node (lf 286731) (lf 954875276826345524) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 118757188206612) (lf 58827831877675) (lf 58827831877675)) (lf 136904298930389) (lf 3514795)) (node (node (lf 385055) (lf 136353669906516) (lf 385055) (lf 385055)) (node (lf 1080961229026328720) (lf 1044931881713664038) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 195719848542276) (lf 1008906381149601846)) (node (node (lf 84023517438318590189256710) (lf 8486529211176512684116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 55531042086981) (lf 8855513644349823500462) (lf 94568469331996)) (node (node (lf 6375858207) (lf 972891877848776712) (lf 6375858207) (lf 6375858207)) (lf 14027448519) (lf 3211543) (lf 7822338313941447966760))) (node (node (node (lf 872488965) (lf 1026943867054456884) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 972881983183503382) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 122610245001371) (lf 3162479)) (node (node (lf 2214731789) (lf 128657893703776) (lf 2214731789) (lf 2214731789)) (node (lf 104465886920854) (lf 972885283463266352) (lf 104465886920854) (lf 104465886920854)) (lf 128108608413863) (lf 15436177510)) (node (node (lf 1677893641) (lf 8412724223781565628506) (lf 1677893641) (lf 1677893641)) (lf 5436399685) (lf 132506789224625) (lf 125354795368476)) (node (node (lf 2886000675) (lf 7453151215494289850380) (lf 2886000675) (lf 2886000675)) (lf 123709085573325) (lf 3227943) (lf 8855473075661373751336))) (node (node (node (lf 79790579942186610048679940) (lf 128655075131446) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228259887) (lf 1044949473094664218) (lf 4228259887) (lf 4228259887)) (lf 6510338135) (lf 3449251)) (node (node (lf 14027071633) (lf 8412670172889455689804) (lf 14027071633) (lf 14027071633)) (node (lf 1405189058061467672) (lf 8191291225207982391364) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 136905372803241) (lf 1117012563684425818)) (node (node (lf 972865490711117960) (lf 5682263782215928414216) (lf 972865490711117960) (lf 972865490711117960)) (lf 129207314784459) (lf 16712016089) (lf 9150548916650155622428)) (node (node (lf 100616656707747) (lf 720652908609404940) (lf 100616656707747) (lf 100616656707747)) (lf 1761475) (lf 3227961) (lf 126455380754476))) (node (node (node (lf 80999653353768227677749252) (lf 9150666026733141884986) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 909823886718533668) (lf 16040452263) (lf 16040452263)) (lf 123710025179297) (lf 1080947482513244184)) (node (node (lf 46731190542357) (lf 9150639015030982262860) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015844192430) (lf 8781650089261079969866) (lf 105015844192430) (lf 105015844192430)) (lf 15772237994) (lf 102264782405656)) (node (node (lf 88521223397517) (lf 999873890375467016) (lf 88521223397517) (lf 88521223397517)) (lf 936861435992506508) (lf 3482023) (lf 819747494782468136)) (node (node (lf 26940786663433) (lf 8781559983183671934988) (lf 26940786663433) (lf 26940786663433)) (lf 12618104422856248573974) (lf 3342663) (lf 9150638997438796218412)))) (node (node (node (node (lf 548899) (lf 1080976068271767604) (lf 548899) (lf 548899)) (node (lf 96218878664867) (lf 972885281584218132) (lf 96218878664867) (lf 96218878664867)) (lf 1117015867454570708) (lf 3457381)) (node (node (lf 1187979) (lf 126458199326806) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 972886382303821862) (lf 3959857203) (lf 3959857203)) (lf 15571132612) (lf 13691347020)) (node (node (lf 118209782161559) (lf 8855491114249139077204) (lf 118209782161559) (lf 118209782161559)) (lf 116561924366530) (lf 1974385) (lf 10469408796)) (node (node (lf 10625756950164884619280) (lf 127557845450760) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14966972619) (lf 3195163) (lf 8043735271623384268840))) (node (node (node (lf 2483134469) (lf 1117015860944044084) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1044943975268007958) (lf 26941055131661) (lf 26941055131661)) (lf 745557) (lf 3408241)) (node (node (lf 5435957257) (lf 128658162139236) (lf 5435957257) (lf 5435957257)) (node (lf 104465886920854) (lf 999917876343980080) (lf 104465886920854) (lf 104465886920854)) (lf 127558852591782) (lf 16643981323)) (node (node (lf 119307280507029) (lf 8855473106447699329120) (lf 119307280507029) (lf 119307280507029)) (lf 180325276237892) (lf 203417570787378) (lf 136349911810076)) (node (node (lf 55528357437477) (lf 1044916486805815308) (lf 55528357437477) (lf 55528357437477)) (lf 132505178579089) (lf 3162411) (lf 981879282806980652))) (node (node (node (lf 92368641532038) (lf 8043699250522946633782) (lf 92368641532038) (lf 92368641532038)) (node (lf 7449468971) (lf 972881983854592032) (lf 7449468971) (lf 7449468971)) (lf 123710025195727) (lf 3219847)) (node (node (lf 1543675923) (lf 9150539935839179931724) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629402) (lf 127557845942340) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1117024664621465768) (lf 6715317487938654404632)) (node (node (lf 85232590957989897410068490) (lf 972859992011096072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 8634004080183119200394) (lf 210014640652350) (lf 8486511165991677591580)) (node (node (lf 127005875314855) (lf 972865489837752332) (lf 127005875314855) (lf 127005875314855)) (lf 981902380739608722) (lf 3473723) (lf 7822338316140471222316))) (node (node (node (lf 112710479126669) (lf 123158993305676) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215841098488869093392) (lf 127555160375332) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15101272273) (lf 11274616843)) (node (node (lf 83418980732527781374738436) (lf 8486466160781729382484) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015844192430) (lf 1044957173300052048) (lf 105015844192430) (lf 105015844192430)) (lf 7584211047) (lf 119856968712216)) (node (node (lf 87971467575436) (lf 972868788104249352) (lf 87971467575436) (lf 87971467575436)) (lf 1695823) (lf 3293449) (lf 8412535045109425029160)) (node (node (lf 2751766537) (lf 7010438369321756573716) (lf 2751766537) (lf 2751766537)) (lf 122610110881991) (lf 3195211) (lf 954865381221548084)))) (node (node (node (node (lf 1597575) (lf 1026937269984591924) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 127557845549076) (lf 129204227498147) (lf 129204227498147)) (lf 1117015867454554264) (lf 3408231)) (node (node (lf 1433739) (lf 123159932829786) (lf 1433739) (lf 1433739)) (node (lf 3557072917) (lf 127557845696550) (lf 3557072917) (lf 3557072917)) (lf 1892455) (lf 14362435670)) (node (node (lf 963870385950048390) (lf 8634058128869695373398) (lf 963870385950048390) (lf 963870385950048390)) (lf 1630279) (lf 202317723467824) (lf 1116978477548339228)) (node (node (lf 123705863938193) (lf 5903624713299868942348) (lf 123705863938193) (lf 123705863938193)) (lf 16040845519) (lf 3178785) (lf 9150539916047970631720))) (node (node (node (lf 319495) (lf 9150422830154240180278) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 7231844337501482516506) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 794701) (lf 3359091)) (node (node (lf 9731940489) (lf 131956831289446) (lf 9731940489) (lf 9731940489)) (node (lf 3691323417) (lf 972891881472655422) (lf 3691323417) (lf 3691323417)) (lf 136904835916005) (lf 963886877550231636)) (node (node (lf 88520954912905) (lf 8855473108646722584676) (lf 88520954912905) (lf 88520954912905)) (lf 99740291179273090748661770) (lf 8121147447) (lf 8855355975473992138780)) (node (node (lf 88255274378863047984037892) (lf 6272586616372495335436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1080978823360118928) (lf 3522861) (lf 8412535047308448284716))) (node (node (node (lf 221195) (lf 112162668904506) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 8781541979780278698016) (lf 11879702699) (lf 11879702699)) (lf 123160269373646) (lf 3408255)) (node (node (lf 10403094675) (lf 8486484170782192386124) (lf 10403094675) (lf 10403094675)) (node (lf 12752216218) (lf 8191291226307494019142) (lf 12752216218) (lf 12752216218)) (lf 1630363545429098570) (lf 8486204919017992585240)) (node (node (lf 981870491076804746) (lf 7674566185375712411656) (lf 981870491076804746) (lf 981870491076804746)) (lf 1679437) (lf 2040033) (lf 9150638988642703196188)) (node (node (lf 8486285992611741450374) (lf 7453250294686092181516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14564368581) (lf 3309887) (lf 8265096202707324796972))) (node (node (node (lf 918828891648401546) (lf 136353133035596) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318524526761) (lf 127556636950564) (lf 97318524526761) (lf 97318524526761)) (lf 1013431976446263456) (lf 1105972)) (node (node (lf 85772108734610) (lf 8412697198885266473044) (lf 85772108734610) (lf 85772108734610)) (lf 13624713411) (lf 132507192090855) (lf 128653061865496)) (node (node (lf 2214846487) (lf 972881982243979272) (lf 2214846487) (lf 2214846487)) (lf 7449747535) (lf 3162383) (lf 117659019165736)) (node (node (lf 128104447402121) (lf 7231817312605183361044) (lf 128104447402121) (lf 128104447402121)) (lf 14967038103) (lf 3490133) (lf 14362001460))))) (node (node (node (node (node (lf 286725) (lf 15704342580) (lf 286725) (lf 286725)) (node (lf 127554691580040) (lf 7231844334202947633172) (lf 127554691580040) (lf 127554691580040)) (lf 136903762043093) (lf 3162463)) (node (node (lf 253963) (lf 126458065109076) (lf 253963) (lf 253963)) (node (lf 132503030800529) (lf 130856380121124) (lf 132503030800529) (lf 132503030800529)) (lf 7181492323) (lf 12214919222)) (node (node (lf 30238650343447) (lf 8634085149367948017748) (lf 30238650343447) (lf 30238650343447)) (lf 1613893) (lf 131407411994799) (lf 7822176177757792567324)) (node (node (lf 6375596059) (lf 8191246156226359771144) (lf 6375596059) (lf 6375596059)) (lf 7449731143) (lf 3326223) (lf 128654135607336))) (node (node (node (lf 1597587) (lf 981902372551442484) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 972868789043773462) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 52232909840411) (lf 3441003)) (node (node (lf 927837190414745734) (lf 136354072559706) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3691307031) (lf 972891880130478122) (lf 3691307031) (lf 3691307031)) (lf 13208400242012120989734) (lf 15301959780)) (node (node (lf 2214797335) (lf 9150621006130030886998) (lf 2214797335) (lf 2214797335)) (lf 1035945575395639430) (lf 132507191877809) (lf 117658213859356)) (node (node (lf 1335331) (lf 7010429357724455305228) (lf 1335331) (lf 1335331)) (lf 6510223437) (lf 3227941) (lf 8855446054063609479208))) (node (node (node (lf 1630343) (lf 123157516910646) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 972874286870429722) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 3375481)) (node (node (lf 11879456905) (lf 7896161338824648720460) (lf 11879456905) (lf 11879456905)) (node (lf 8120606745) (lf 1044943978355015748) (lf 8120606745) (lf 8120606745)) (lf 136905372803301) (lf 1008923973335646294)) (node (node (lf 972865490711134356) (lf 5460866824533992112136) (lf 972865490711134356) (lf 972865490711134356)) (lf 129206509478091) (lf 7986667575) (lf 8486457122796149047324)) (node (node (lf 88859811120685952419553286) (lf 972862191302819852) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1745091) (lf 3391797) (lf 119858310889516))) (node (node (node (lf 1400971) (lf 126456320278586) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 909820588183601188) (lf 12819226795) (lf 12819226795)) (lf 53332689952801) (lf 10201653272)) (node (node (lf 1220629) (lf 8855446073854818779212) (lf 1220629) (lf 1220629)) (node (lf 4228341791) (lf 1044957172628963398) (lf 4228341791) (lf 4228341791)) (lf 15973834954) (lf 1116976278525083672)) (node (node (lf 18143888236557) (lf 882780298319003656) (lf 18143888236557) (lf 18143888236557)) (lf 112713566560397) (lf 3252619) (lf 8264916056523206393896)) (node (node (lf 2751782949) (lf 1044942875085275148) (lf 2751782949) (lf 2751782949)) (lf 1540295950055694406) (lf 3227975) (lf 8412724198492798189612)))) (node (node (node (node (lf 548875) (lf 981896874993221684) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 972868788909555732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 123709622493337) (lf 3375461)) (node (node (lf 647199) (lf 119861129461846) (lf 647199) (lf 647199)) (node (lf 1080961229026295952) (lf 972881984257245222) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 195719848542244) (lf 12482723851)) (node (node (lf 84023517546408279848181766) (lf 8634112170965712289876) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 125907840311491) (lf 1080995317913600174) (lf 7822194192156302082076)) (node (node (lf 1318945) (lf 8191291192222633558024) (lf 1318945) (lf 1318945)) (lf 14966989007) (lf 3227927) (lf 8265060171711282511912))) (node (node (node (lf 2483101701) (lf 1035951066443415604) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 1044939577221431318) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14698504347) (lf 3285391)) (node (node (lf 3288473613) (lf 131956428636256) (lf 3288473613) (lf 3288473613)) (node (lf 12752183462) (lf 972886382974910512) (lf 12752183462) (lf 12752183462)) (lf 131407143297191) (lf 16107044871)) (node (node (lf 2214797321) (lf 9150593986731289870426) (lf 2214797321) (lf 2214797321)) (lf 4765294601) (lf 1085498367650955440) (lf 126454307012636)) (node (node (lf 11476983971) (lf 7674512144379207122956) (lf 11476983971) (lf 11476983971)) (lf 132505178595533) (lf 3260711) (lf 8855491090059883266088))) (node (node (node (lf 92919001391241) (lf 131953610063926) (lf 92919001391241) (lf 92919001391241)) (node (lf 7449485359) (lf 8781650062872800903194) (lf 7449485359) (lf 7449485359)) (lf 6376087639) (lf 3473785)) (node (node (lf 14027202705) (lf 8486457149184428113996) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 1044949475913236548) (lf 1531963) (lf 1531963)) (lf 1117024664621465828) (lf 1117015862219309152)) (node (node (lf 1269787) (lf 5903624711100845686792) (lf 1269787) (lf 1269787)) (lf 129207314800843) (lf 16712007896) (lf 8412697168098940895260)) (node (node (lf 127004935774371) (lf 7010483400919983849484) (lf 127004935774371) (lf 127004935774371)) (lf 1761427) (lf 3309881) (lf 128654404042796))) (node (node (node (lf 81000833945388945089052676) (lf 116561923440716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 936845484885409828) (lf 16040583343) (lf 16040583343)) (lf 15101321425) (lf 10469212171)) (node (node (lf 46732801155093) (lf 9150666036628746534988) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819316918) (lf 999917878491463760) (lf 12819316918) (lf 12819316918)) (lf 1957999) (lf 112160387203096)) (node (node (lf 86322065875085) (lf 127552475922440) (lf 86322065875085) (lf 86322065875085)) (lf 114362968260748) (lf 3178761) (lf 11274715176)) (node (node (lf 2751782921) (lf 127557845483532) (lf 2751782921) (lf 2751782921)) (lf 14967054551) (lf 3424585) (lf 12214255668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963886874261880884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 972886381095862292) (lf 102816082665643) (lf 102816082665643)) (lf 1008925627905638552) (lf 3506533)) (node (node (lf 1187975) (lf 128657222615126) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 8191246172719034187814) (lf 3959873587) (lf 3959873587)) (lf 1900773) (lf 14228217940)) (node (node (lf 819738705199775878) (lf 9150639019429028773972) (lf 819738705199775878) (lf 819738705199775878)) (lf 125358017388738) (lf 62129856716849) (lf 954848888547082268)) (node (node (lf 10625756950164750401552) (lf 1044957168468213768) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 16040714443) (lf 3244315) (lf 8265096200508301541416))) (node (node (node (lf 4630814725) (lf 1117018059967332404) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 972891878788300822) (lf 24741897609229) (lf 24741897609229)) (lf 745549) (lf 3441009)) (node (node (lf 3288604689) (lf 131956697071716) (lf 3288604689) (lf 3288604689)) (node (lf 3691421737) (lf 1071975470382039088) (lf 3691421737) (lf 3691421737)) (lf 1071984270166769830) (lf 16644137080)) (node (node (lf 88520954929289) (lf 8855491120846208843872) (lf 88520954929289) (lf 88520954929289)) (lf 180324605132808) (lf 991351) (lf 7822338307344378200092)) (node (node (lf 55528894308389) (lf 8781316788803793485836) (lf 55528894308389) (lf 55528894308389)) (lf 132506252353681) (lf 3195179) (lf 1008900880973856812))) (node (node (node (lf 92369178402950) (lf 8265060179407863906358) (lf 92369178402950) (lf 92369178402950)) (node (lf 4228243495) (lf 972885282389524512) (lf 4228243495) (lf 4228243495)) (lf 123710025162959) (lf 3416479)) (node (node (lf 1812111379) (lf 8043744298613848326220) (lf 1812111379) (lf 1812111379)) (node (lf 1414162721943142426) (lf 1071975471724216388) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1117024664621449384) (lf 85772107743256)) (node (node (lf 102814874558611) (lf 1044917586049024008) (lf 102814874558611) (lf 102814874558611)) (lf 8634058124478226456714) (lf 210014640521278) (lf 8855446047466539712540)) (node (node (lf 100617059360931) (lf 909804095509135372) (lf 100617059360931) (lf 100617059360931)) (lf 1744981) (lf 3522875) (lf 8265060173910305767468))) (node (node (node (lf 112711552868493) (lf 125358016593996) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 118760006991908) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 123709622460577) (lf 11275427880)) (node (node (lf 86321931657363) (lf 8634040113371674230868) (lf 86321931657363) (lf 86321931657363)) (node (lf 1597507) (lf 127558248759390) (lf 1597507) (lf 1597507)) (lf 7449960551) (lf 123155503644696)) (node (node (lf 86321998758028) (lf 1044926382142177288) (lf 86321998758028) (lf 86321998758028)) (lf 5436465227) (lf 3178765) (lf 102265856147496)) (node (node (lf 3288670217) (lf 972859992816402452) (lf 3288670217) (lf 3288670217)) (lf 122610110881943) (lf 3244363) (lf 1008908577555300404)))) (node (node (node (node (lf 1204363) (lf 1035944469373550644) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 1071975468502990868) (lf 129205167038635) (lf 129205167038635)) (lf 1794139) (lf 3424615)) (node (node (lf 1695883) (lf 125358956118106) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 1071975469710950438) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 61029808136231) (lf 14630469643)) (node (node (lf 1253401) (lf 8412724221582542372950) (lf 1253401) (lf 1253401)) (lf 6912925767) (lf 16175194345) (lf 100066027552796)) (node (node (lf 123705863905425) (lf 666609713080860684) (lf 123705863905425) (lf 123705863905425)) (lf 8781650092566125297862) (lf 3244321) (lf 8265123222106065813544))) (node (node (node (lf 581639) (lf 112162400469046) (lf 581639) (lf 581639)) (node (lf 11812577450) (lf 7305631313796454940698) (lf 11812577450) (lf 11812577450)) (lf 794653) (lf 3391859)) (node (node (lf 10805715085) (lf 136354877866086) (lf 10805715085) (lf 10805715085)) (node (lf 8120623145) (lf 999917877283504190) (lf 8120623145) (lf 8120623145)) (lf 128108608659625) (lf 963886877818667092)) (node (node (lf 119307280490633) (lf 8855491123045232099428) (lf 119307280490633) (lf 119307280490633)) (lf 99740291233317385855918090) (lf 974951) (lf 9150503880653881835548)) (node (node (lf 1368103) (lf 7010456379322219577356) (lf 1368103) (lf 1368103)) (lf 1080987069898670224) (lf 3178801) (lf 102266124582956))) (node (node (node (lf 352267) (lf 116560715481146) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 792724797103849508) (lf 11879702695) (lf 11879702695)) (lf 123160269340878) (lf 3441023)) (node (node (lf 1220755) (lf 9150566957436944203852) (lf 1220755) (lf 1220755)) (node (lf 104466155389082) (lf 1044949476047454278) (lf 104466155389082) (lf 104466155389082)) (lf 1630363545429098538) (lf 9150287705672744402968)) (node (node (lf 981886983818403978) (lf 972865489569316872) (lf 981886983818403978) (lf 981886983818403978)) (lf 44535388921925) (lf 1974497) (lf 9150666010240467468316)) (node (node (lf 8486322024707362447494) (lf 972870987395973132) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14295802005) (lf 3350935) (lf 8486457131592242069548))) (node (node (node (lf 918828892453707914) (lf 117661971955796) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132503030849709) (lf 1071965570347876388) (lf 132503030849709) (lf 132503030849709)) (lf 6913040483) (lf 425995)) (node (node (lf 116558434312338) (lf 8486484175180238897236) (lf 116558434312338) (lf 116558434312338)) (lf 1614019) (lf 132507192090831) (lf 131951596797976)) (node (node (lf 4228128799) (lf 972885280778911752) (lf 4228128799) (lf 4228128799)) (lf 5302214727) (lf 3211535) (lf 119858042454056)) (node (node (lf 128104984289417) (lf 7305604288900155785236) (lf 128104984289417) (lf 128104984289417)) (lf 14430036119) (lf 3359063) (lf 14630469684))))) (node (node (node (node (node (lf 548869) (lf 16107044916) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 7305631310497920057364) (lf 1400875) (lf 1400875)) (lf 123709622509721) (lf 3318163)) (node (node (lf 385035) (lf 128657088397396) (lf 385035) (lf 385035)) (node (lf 1080961229026328744) (lf 127558247759908) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1876069) (lf 12214255627)) (node (node (lf 47830836387863) (lf 8855446078252865290324) (lf 47830836387863) (lf 47830836387863)) (lf 6778626117) (lf 1080995317913796814) (lf 8043537106642709839900)) (node (node (lf 4228112407) (lf 1044943974328483848) (lf 4228112407) (lf 4228112407)) (lf 7449862223) (lf 3227925) (lf 131952670539816))) (node (node (node (lf 1597603) (lf 1008923970718318644) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 1044926383081701398) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14967070923) (lf 3457387)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 127557845729322) (lf 34638307581975) (lf 34638307581975)) (lf 131407277777095) (lf 15436144742)) (node (node (lf 1677910025) (lf 9150639020528540401750) (lf 1677910025) (lf 1677910025)) (lf 1035945575865442438) (lf 16175145169) (lf 119857237147676)) (node (node (lf 2617548835) (lf 7231790286609372577804) (lf 2617548835) (lf 2617548835)) (lf 7583965261) (lf 3162407) (lf 9150593959243499175976))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1044942876024799258) (lf 3288719403) (lf 3288719403)) (lf 53332690034775) (lf 3408249)) (node (node (lf 14026940553) (lf 8043735291414593568844) (lf 14026940553) (lf 14026940553)) (node (lf 8120508441) (lf 1044946177378304068) (lf 8120508441) (lf 8120508441)) (lf 132506789388457) (lf 1117010364661170262)) (node (node (lf 972861642219094152) (lf 5682227753418909384712) (lf 972861642219094152) (lf 972861642219094152)) (lf 120410282221763) (lf 2039929) (lf 8634031075386093895708)) (node (node (lf 88859811120685952352403462) (lf 8191048000041778364428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1745043) (lf 3473717) (lf 123156845821996))) (node (node (node (lf 1663115) (lf 136351925076026) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 118758664650788) (lf 16040452267) (lf 16040452267)) (lf 123710025179345) (lf 10201686040)) (node (node (lf 46732801122323) (lf 9150593979034708475980) (lf 46732801122323) (lf 46732801122323)) (node (lf 11732412989545260630046) (lf 8781650087062056714310) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15973834922) (lf 100065759117336)) (node (node (lf 15944730714125) (lf 936823494652755976) (lf 15944730714125) (lf 15944730714125)) (lf 114912724033677) (lf 3293443) (lf 8633850937998068514856)) (node (node (lf 22542605918217) (lf 972886380558991372) (lf 22542605918217) (lf 22542605918217)) (lf 1540295950055694358) (lf 3260743) (lf 8634112148975479734316)))) (node (node (node (node (lf 286739) (lf 1008918473160097844) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 8781397857995132813332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 136903762026649) (lf 3391845)) (node (node (lf 647215) (lf 123159664394326) (lf 647215) (lf 647215)) (node (lf 1080961228892078224) (lf 1044939578295173158) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1603336999258325028) (lf 1116994971498381370)) (node (node (lf 84023517546408279781031942) (lf 8855473099850629562452) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 125908377182403) (lf 1080995317645164718) (lf 9150359765465805717532)) (node (node (lf 10625473221738958618640) (lf 1044949471886704648) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16040730831) (lf 3277079) (lf 8855355982071061905448))) (node (node (node (lf 4630585349) (lf 1053965465221333044) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 972886381230080022) (lf 1417261) (lf 1417261)) (lf 122060489179290) (lf 3342703)) (node (node (lf 2214731785) (lf 136354475212896) (lf 2214731785) (lf 2214731785)) (node (lf 12752183446) (lf 972891880533131312) (lf 12752183446) (lf 12752183446)) (lf 130857454854342) (lf 16643981319)) (node (node (lf 88520954929301) (lf 9150639022727563657306) (lf 88520954929301) (lf 88520954929301)) (lf 5436399625) (lf 974947) (lf 128653330300956)) (node (node (lf 11409866915) (lf 972858892767887372) (lf 11409866915) (lf 11409866915)) (lf 132506252353741) (lf 3309863) (lf 819749693805723692))) (node (node (node (lf 756688309946753158) (lf 136351656640566) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3154468903) (lf 118757993512992) (lf 3154468903) (lf 3154468903)) (lf 105784551419033653416149022) (lf 3506553)) (node (node (lf 7674638256168252833928) (lf 8634031101774372962380) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638576050203) (lf 8781587035567761784900) (lf 34638576050203) (lf 34638576050203)) (lf 1080992019110461608) (lf 1117019160754192486)) (node (node (lf 50031738740763) (lf 972858892499451912) (lf 50031738740763) (lf 50031738740763)) (lf 129207314768067) (lf 7449862207) (lf 9150566931048665137180)) (node (node (lf 100617059377319) (lf 7231844329804901122060) (lf 100617059377319) (lf 100617059377319)) (lf 1794243) (lf 3359035) (lf 131952938975276))) (node (node (node (lf 81000834017446539126980612) (lf 117661435084876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 118759067353124) (lf 1450033) (lf 1450033)) (lf 123710025113761) (lf 92368305291304)) (node (node (lf 46732801187861) (lf 8043744303011894837332) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819316910) (lf 127557846040656) (lf 12819316910) (lf 12819316910)) (lf 62129856929895) (lf 116558433779736)) (node (node (lf 720662262378037388) (lf 6494001586253917896712) (lf 720662262378037388) (lf 720662262378037388)) (lf 112713499443340) (lf 3227913) (lf 1008898681950601256)) (node (node (lf 3288670245) (lf 1071975467966119948) (lf 3288670245) (lf 3288670245)) (lf 14564384967) (lf 3457353) (lf 1026920777309929524)))) (node (node (node (node (lf 1204359) (lf 981901273039798324) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 972891878654083092) (lf 129204361732267) (lf 129204361732267)) (lf 1117012018962530456) (lf 3539301)) (node (node (lf 1433745) (lf 131955757547606) (lf 1433745) (lf 1433745)) (node (lf 3557187621) (lf 972891879862042662) (lf 3557187621) (lf 3557187621)) (lf 1876164) (lf 14362402902)) (node (node (lf 963853893275631750) (lf 9150666041026793046100) (lf 963853893275631750) (lf 963853893275631750)) (lf 125358554259650) (lf 202317723713616) (lf 981870486713958428)) (node (node (lf 88521223381137) (lf 5534689831825006821388) (lf 88521223381137) (lf 88521223381137)) (lf 14966972615) (lf 3293467) (lf 8486457129393218813992))) (node (node (node (lf 73735) (lf 1080990361923141684) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 720660605190799386) (lf 26941055082509) (lf 26941055082509)) (lf 745501) (lf 3457393)) (node (node (lf 5436088337) (lf 136354743648356) (lf 5436088337) (lf 5436088337)) (node (lf 3691421721) (lf 972885284402790462) (lf 3691421721) (lf 3691421721)) (lf 130857387475110) (lf 981896878281670732)) (node (node (lf 119307817394327) (lf 9150666047623862812768) (lf 119307817394327) (lf 119307817394327)) (lf 180325276221448) (lf 8121147495) (lf 8265060165114212745244)) (node (node (lf 55528894341157) (lf 972859992279531532) (lf 55528894341157) (lf 55528894341157)) (lf 1080987069898670284) (lf 3309867) (lf 1080958476085526572))) (node (node (node (lf 1138699) (lf 8265096208204882935862) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 972886381901168672) (lf 7449468967) (lf 7449468967)) (lf 1008928926708973774) (lf 3359103)) (node (node (lf 1812127763) (lf 9150548943038434689100) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 1044957172494745668) (lf 105015911211163) (lf 105015911211163)) (lf 1925227) (lf 7895909108658213191704)) (node (node (lf 120409073885339) (lf 5903651732698609958920) (lf 120409073885339) (lf 120409073885339)) (lf 8634058123378647646346) (lf 210014103650366) (lf 9150593952646429409308)) (node (node (lf 127005875298467) (lf 118756651335692) (lf 127005875298467) (lf 127005875298467)) (lf 5704818709) (lf 3162431) (lf 9150503889449974857772))) (node (node (node (lf 112711552966797) (lf 126457528238156) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 127556100014116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15101272225) (lf 1026913083346157608)) (node (node (lf 117108525670547) (lf 9150548947436481200212) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033746499) (lf 130857454731374) (lf 5033746499) (lf 5033746499)) (lf 61030076833839) (lf 125354526933016)) (node (node (lf 87971467526284) (lf 972874285662470152) (lf 87971467526284) (lf 87971467526284)) (lf 5436465223) (lf 3244301) (lf 112161460944936)) (node (node (lf 97318121824393) (lf 693635708891643924) (lf 97318121824393) (lf 97318121824393)) (lf 119311441649815) (lf 3342667) (lf 13690830900)))) (node (node (node (node (lf 1335435) (lf 1053958868151468084) (lf 1335435) (lf 1335435)) (node (lf 102816082649251) (lf 7010483406417541988374) (lf 102816082649251) (lf 102816082649251)) (lf 6376087627) (lf 3457383)) (node (node (lf 1433735) (lf 126458467762266) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 1044957170481479718) (lf 1499191) (lf 1499191)) (lf 13208400242012121219142) (lf 15033491552)) (node (node (lf 18143619768341) (lf 8486511197877514797142) (lf 18143619768341) (lf 18143619768341)) (lf 98531217821735768159698950) (lf 132507192074449) (lf 102265050841116)) (node (node (lf 123156108116120) (lf 6124985642184786214924) (lf 123156108116120) (lf 123156108116120)) (lf 1712209) (lf 3277089) (lf 9150566937645734903848))) (node (node (node (lf 1122439) (lf 116560447045686) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 972865490777276442) (lf 96768634470540) (lf 96768634470540)) (lf 696397) (lf 3473779)) (node (node (lf 11879456909) (lf 131957099724906) (lf 11879456909) (lf 11879456909)) (node (lf 8120623129) (lf 1071975471321563198) (lf 8120623129) (lf 8120623129)) (lf 136905372803303) (lf 1008922873824018516)) (node (node (lf 119307817394313) (lf 9150639029324633423974) (lf 119307817394313) (lf 119307817394313)) (lf 99740291233317385788735498) (lf 974935) (lf 7896161312436369653788)) (node (node (lf 88858040197222780681601030) (lf 7231817308207136849932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1080987069898653840) (lf 3211569) (lf 112161729380396))) (node (node (node (lf 614411) (lf 117660227125306) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 936839987327189028) (lf 12819243183) (lf 12819243183)) (lf 122610177982670) (lf 3473791)) (node (node (lf 10403111059) (lf 8412724216084984234060) (lf 10403111059) (lf 10403111059)) (node (lf 12550750362) (lf 999917877820375110) (lf 12550750362) (lf 12550750362)) (lf 1630363545428901930) (lf 92369177608216)) (node (node (lf 981886983751221386) (lf 1044923083607244808) (lf 981886983751221386) (lf 981886983751221386)) (lf 44535388921869) (lf 16644964576) (lf 6715389554328785485864)) (node (node (lf 8486322024707295297670) (lf 972874285930905612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 118761551593620) (lf 3547567) (lf 8855392013067104190508))) (node (node (node (lf 253969) (lf 119860995244116) (lf 253969) (lf 253969)) (node (lf 97318390276241) (lf 118761215098916) (lf 97318390276241) (lf 97318390276241)) (lf 7181475939) (lf 1138740)) (node (node (lf 116558702747794) (lf 9150566961834990714964) (lf 116558702747794) (lf 116558702747794)) (lf 13624729795) (lf 132507192090799) (lf 136349643374616)) (node (node (lf 6375612447) (lf 8191237149027105013768) (lf 6375612447) (lf 6375612447)) (lf 6375989323) (lf 3244303) (lf 123156577386536)) (node (node (lf 96768366002312) (lf 972862191839690772) (lf 96768366002312) (lf 96768366002312)) (lf 122609976533143) (lf 3424599) (lf 15033172020))))))
set_option maxRecDepth 524288 in
private def p22242 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d4107460384da0bba299c6030a652d8e05d80528af305e42bc859f031d1966060836700f5195617c8316826b017411881a90269194e0258b6d16ed194613682f08c972e445af4135848e04d2321c03b16c5190601d8b6a8c7f02bc5da420d80ba083231cc24b04f118be01e8b928b1b0dfc2c6462d82f62efa315c045176d189e0bd8ba88b2305ec2c8461d80b22eaa025c037009506fe01d81be80df0164037420f80ba083a0a8c05b02a1054e02d815280d70164035433b80be0cea18fc03d063d070e01d81c2838f00ec0e341c1807607020e2c03b0389043e01c810e821700e4085410d80720432084c03902110cf602f833c80db0164036421180ba084219fc05f067d1846325861c8bff192c2ff45ed8c9617b2305c64b0c2116e632a85b88ac7190c2b145cb8c86172a2d2c6430b49161e32185868af719442bd45df8ca218aa2eac5df0ba916ee2ef85ba8c07182c30145fb8c1617ea2f8c60b0be1188631c86268c3f18e430f45ef8c7217ba309c6390c25159e32c85668c33196431046098cb218622eec5dd0c5d181e2ee86088b9b181c2e6459f8c5a167a2d1c6530b4514ce32085328c7718fc29945678c7614ca00ac5670029158e2b18014978f0b3c0c1825105cd2d7e01d8b5e96ef035c01c8b7697370e2c5cd4b2f80862cba59ec06516792cfe0328b3e961f01145874b1d81962c721a8c06706a101f6030807c80f7018403d41d9808607621a9c06706a50d5e033835683bf010c0ef41db8086076a0eec04303b908b6032822c844b0194112422780ca089a114c06504512c260328b08845701941154323808a0c8a08cc0410231046e020811a822f010408b4aff80c62bfa0adc06302b505660318158864b01141924327808a0c9a190c04506412c9617f8b2495f7010c57d4bc581762dd208ac04102292dc6020812f16e12f0e0cc855e8b6702d413941358b66083a028c041026a030c0284bc188ea0ef2194c045065117660f585d8974f116c1e4845c8bb7181c2ed45d981622e9a2b9c2a50ae516ae2d586430bb11f8622587e08bef17742fb4bbf81a6047c0844bbd818a014e01f8052961701945854581872e12da048c58101212eee0668bb9871a02925dbc1fd00a5178e2c985e29737010c5cd4b9f973e064a5dac037025a07b40258005037d2dae5b5809096bf093c5af4bb3819a2ec22f9c6530be52ec6032825b01490d56033835496f30a0c05247ad81222de4085435980ce0d623d5c7ab09ea1eb25d7c04304ba02925d6c09905192eae015806e8b0b16140484ba9806e048c085457b8af602425b1cb6303812e9e09385728c7b195431e8532970314ac1464b6f806e079c016804a8b5f15bc2e04591824602bc0f582490ae700dc2b986070b5e06fc007800516dd15ce01b85730b222e025b5cb6b038916de30385b6974b01041fa81168bd717742f5457d8afa02425d1c56f0aed0836167820c9743097c17745d18caa17425cfcb7b0b392e7613482ee973712ac1934b2f84ba0762324c64b0c91160e2c180908cc3180c30586608bf319542fc45b38b662cbc1394b9983a60ab25cbc53f08961552169c29505c60b4a32bc6590cae2d2a5cac38f01492e4e0d5849d038d2e4632185aa971f16742b7c6430add2e3601c809116f2043a2e7c5bd04f116fe32c85ce8b6b0bec1b842758b6a16fc13a4b8b96b609d25c4cb010c192da62998b690c192e1e32985b496d72dac2d54b8380762e0a03cc06100f115fe2bf80908bcb190c2f24b858b5e181c2f44b83835607022c6c2f707c60c7a2b2c12716b1158601c80b103ea049c048857b0afe15842b2856d0b1a2e060258003021109de13b80908b7f194c2df4b7f80ce0e240524b7d96f202422e1c5c301212dee321858c96f316345b5c6430afd170e2c08b29021109de2c182770ad315a42e145898ca216225acc04b01222d642b645a796d6169a5bbc18102112dd601f805096e719442d3404f807e013a2c9c6530b25178632885e082bb018c0ae4b7181b204522c7c58f0c5a16b25b7c10900962db62c48b6b8ca215b25b4c6590c752d860328b609647019c5914b678ad216ba5b2c65b0c4719543114b638b5e02442b4858296c30994114415f80c6057a5afc1ab037d057e06f815e96bb09cc5adc0910b7a2d66328857a80ab00fc02a46378cbe14642b5c56b0c6d2d5e29a855316072c0c2a44b5580c6057a5a9c39708bd2d4608982b0969f01cc1b84b4d8a6e15225a5c5350aa9171632a85c487cb150c18e83e49693028c22e4b47832e2d1607c817096870c7457145fd8cb217f25a0c073033605ca59fc26504492cf6131822696770c441b44b3986960da259bc5510a2e0efe32b86590c610ede1db8099077d2cd601283129667019c1c882ff06b12cc606c80fa965f19442de4b2d8132116a2ebc6510bad2cae2f38b298c5a163a593c09d014200a2592c04507220c82591c39306b12c8606e83d2963f030c01f813f00a118163288604963b11bc58dc38d07792c4603382fb16212c661c58b17808a0be41914b15807e031c0294b13871a116a588c36307120d42587c38b06412c361fd83ed02892c2e1338228961306b41124b078c8e183e32a860e960b0374071817096071914580c6590cad2bfe071815a95fb0f141e3802895f706b413181de95f30e94199c31d0665) (q (ReplayFast.packedGroup 6 0x3ce12485d881570e7c05540d581aa03ca037c03300dd06160c28c88988f03346234c4b84be312a5f7c18717dd0836128820c8c7302d431c462f84a618ba2c6c03d0b1901b609f8c98806300c4036462d807218b2315c0c50c551876054861c9613098c5844ca7994e01ea658c30306a532be11380a306a532b60ab842e9957055c16f4ca980b6017416a4ca7812e0264113802706a532961cd826701492ed61cb8bb498b706d42464bd184ba077251fc11917a2052a4e2c1a703ca06fa4a7c9c518b628fa345c68b12a604844a74a21819a032423d40ab865e02aa4f2c0c5051901ae4c98a2115c100ae4f28981005601aa5a9c3f916a5328e2488c710a3110a607184289943069c12a81be960714d45818550993f0be45874c9d894e2f7259ec1ad167901ae054806b0095326e071842d16a93266061804e992704b4057804a984b0e4c215845a8a130d2427245078a0e028c2844b83843a08f2572c47d184e13cc61245a5929e049c4fa4577893a324a0ddc5770b4a06ea562c32b1319193e0d3864e952b119c52cc41d08ad28f6215815a8f5b05ec05a87ac938b05a40b189c481572b141988adc80db05a4055806c81e700c40b380f28b0f161c2ca4a33854e1642037c23700dd28c6279849e94430cbc57749f18356190a4e8c24f1705169e0f385a68c9f078c64b45f182ae0b6a2f3c5e70bca2ca42bf800902150cde19b85f10c9d270624b84d492bf11f42454957933605ec4cb495592aa28f40b389d092ab05a40b189c0929b1624084494b8a6a15424a4c34b09c9251e153825516f91b1603b83708d131a244a6894502ca252a344c6891292059c4ab468982d2058c4a3466b836e1242334c6c50a961a243348095023a068c4af866b024a010401f895492bf0114020832f1466048c52c466b807e257a334c6890cd61b14050855908ba1024334466b808a00fc572832f132919a633483a90cd51b163448045007e1a9c4c8832f15bd1aee17082b28d131a243538559014202541de8aec8d4f02845d3468b825a04ac09389f0821f071c2c7810e8d131a2408e80a1012a15640d183bd0d151a262a58665081e256c34486c50142102422e840f14421a9c18e86ba8d8b011402184b28d771b1421c86ba94430114021804114620a9454a495b80860104158495182ae05c2338c6650ce20b0433d468b808200fc3458951024a256a345c12d024e2882344c68b08721a22299c5430a660f9264bc2490c8515ce0938572992b069c649c257038132465938322991f140c2574c8d8132025c2884c8b86ca0bec1a8415181aa059c0a8442988522d52644c42502a5035e0c080d7021d321e04a8093190b0bec014412f825e045a0a6c14d067210ba641c1170565320602181db003e029263fc3c5062931f61848c7b88fe122a63cc307091531de1a5836e983313c423f8c1909b531d603b823e98e709bc28c4c718c1618d2637c06100ca0902636c06700c20db2635c3a70a2d31a60338063085d1736226844b0d9100562e6801498cf2c042a94c5d80ce019427546818a6a15222e3c6130b8d19de5008165133919be33781b1036e19da337c66f03661a02521c06700c20ebc1b64a4188fe123251cc06100ca018c4dc8a410466290a4fcc02b0095174e31085d2939b27e462e8a0302ce27324fcc9f9147131961de836c98c70184031819902e53186030806302e5317e030806302e927e64fc8169137931760b181651349316e0b389d298b3098c0d681da98af11ac22e4c5587020bdc24e831e98a70f241ac4c5180be0dfc2bd4c4f85ae0562626c53d0aa5312e06480a498930e641934c478a560e2c1dd46578cae1912622caf7153612745704c3f808230fa247c47f091d0d7e61d80a500c60b7a1aec35f06ba269a621c519188315ac3264c3f808a100261ec0cb017a26b2507c249049a283a035cba300d530ee0328265014930e606980d713311eb601c87ac986f026404b850c986b091c0d48231041d30ce06f811a98630fcc617c397064d306e1c88c1a96fb05ec5be810c967f0b5c59f4c2d89ba0a3e170820705b10a1e1478097050d30ae03b81769853156c3ff4a2585462892613c47d091930962508c238c1218325e7cbcf0a3130862788552983f09941784c1d8736143a60dc2ff064530662458c178c16189260ac0770485304e060807a98230d9417d8312981f01dc0ab8174981b0c4424b4c0b82260aba604c21d05bd301e27884de980b09941774c0380be017426f4b7984fa2de2600c19b01492ffe10e82d885ab0a4c16a46498c9218925fec38d076a02925fdc47f09c12fe613282d705e517a601d85e90bca2d9c2bf800b03812fde02f83810af52fd630f863a8b6b0d542da8358965700e41f1858d1656043a5f9c5890ae92fc62c185db05cd2fbe151810897bf03145ef4bed822a046c1fa814a97d7038c0ac4275846206a413a4be9854e2f1a5f3c25f05152f9617e831297c70e2c1914be1871e143a5efc1fd00a5169e0d38b6f0b4e06fa5eec39906452e060668b8097b7144c27c4bd985be0bba5ebc4eb0a192f5627e80a497a703145ba4bd181b2046a5e7c56b0c752f3617e831697970e6c5c94bc985f20c825dfc38d08b90bae14f82ea976f0e2c1dc4bb585f20fcc1904bab804e0c525d4c3e3021d2e4e136850e96d7145413c4275848e) (ReplayFast.packedGroup 6 0x149c24c470d8726116a1aacd8b07862ccc56583390e1a0f046068355072a33a4218843b11aa33e446d470d80362b2c6c5870d078610ec2188c0d10a624b2386c3c30abe1c3417082e919d610c45998ce90672189444f4d8b9596006c1e183390abe0f0444d8d6d111e0c442268ce71aa222a26c4c3111a63103c6984d8789e2136c29785529b0b0b845cc4d8388123606261854c9aff35ec4554d7d879232ac1a38343167a32246674acb91562b2c6bdc439110d35e6655881b091d353618e8a3095b70ea429e84f308962cda565c3c31a99184e61386130c9a2d324c6c54b0925006e2ae801a8fbb2b2c56d832d1319006e00d87dd1a9934c607c83de8037156400d49198892246268cc1b7036a1d9267cc44b1aa1006e2ae801a925b24b421a843111cd24b6496843b11b914c6298829c8037006c3ee8cf88e1b1c3416c4cbf85e20b6a1abc44d0892248a00dc7dd00360c0c1ab401b8fba006c0118cbf043235046944cbf8fba006c698802706b20e540518b33197e200c25b8d6b167a355265fc339197d006e1b087dd003634626bbc2df05b609941134d7385720b143734d318aba1f746988d6d9ad221cc21a889a9ad310c46afc43b10e134c66b683610fba35a46b9855d0036019c69882c31aee10c46af877c9aef019c3bf8d5f850231d410c8afc9a63157423f8d5f086234c43e24d758c2619342a44d738aba35ba6b6c55d0fba35b41b04d71913a10c44534d6f8e4e10c43944d6d867235b4218889d1a5632fc44f4d6d981a229a6b5c1d7096d35a63ee855d1acd2476226891c9acf10dc21e889a9acb35644574d63843209026b0c47f1a61357e23f87c71a6306dc698848c9abb0b1437b4d5b839a06ba15fc2bf0fd9356621e8732989b0ba416c47dd87860d8239cc7dd087610f439c4b43968621cc2218728968710ec21e87208fbb237c22187508c4b13d43128b6518991f663ee8b430fb134fe10a8c7486c334fc1b0855d1aaf21fc21888809aab0bc416c4d538502090a65fccbf0c4935463128b651a95353e0db81b50ec1214e15c88529a9b228421888aa9a7f157469f4d4b89ea14f42a84d498872226a6a0c077048134fe1b08d3d887234e6219889a99f322bc664c431114932be219843910512366219843f0872236260bc64f133d1afe326861f093d0d861b086bf182e32bc40d8722995f15746574cb1890a13d46694caf982e10f444047d388821f4a40dc3d10686206a653c439115d305e2ae844106c20f441a186bf0fa6206e0ab8cab05b6099411380190e8e30ea3e9c4390e511d1e039817319f205d239ac2c10dc11c3659e82ac8c5313d4416436186c218a46558d408c5332ac69e4625890a13d426d43618d7e0ce41038d3919921f4c40d848f06c21d1a247ccaf194e2cf465843618e1a1cd43a181b717f61894314860b0b76123c1b0823a8fa705842218d3f0fa6202c465847f17f606dc60b4cc98d7e329c6578b3d1a7a32c66588157079205cc051817505b604bc664481b9a72081c19c880b103e206c23f8bfb0c4a182c63c4d47833203f2657c023004a32ba69cccf3164f0c4c24b46bf8d7e0b7c0ab855d164e303e6a48880964f10e42208d388d7f2c9c1a18c0f1a8e1afc6a4c43d0e451afe6a38b270aba08641a383d100ce1afc0144d47888210e45938343181e34e23a0cd471a921cd421d87409a9310f422188c89a8f10fc21c84410e6d2c9e5938d459a7a35026a1c7490886234a6a0c86d08861c8a69fc8cf08861d1a69ec43f08821c8269dc88b1a07340c3fc4d398aba1ca269bc2c30efd32f665e88049a6b13d44014d33891634c658386809a5f0a0411e4d2d857a1db23bbc2c30eed34ae25c8494964f055c16f83d10606086459383529a53056c16f4d27937a27242a789c69a4b0c0c0718b2706b1348e1e183589a430e241de4d1f855604e40ff4d1d899a01aa68dc2c50de934660338afc996732cc5ab4ae789ea2b9a687c92f1286249c687893e9a2f0d641c483709233112c48c4d158cf6344e35882b90d0934462ad88089a1f13cc5734d0d8a8e157a685c2c30ef934262ac88089a0f008c5aa4d05858a1bba681c2b9107d340616286fc99ff0b143794cf78572210a37dc2c50df5006e00d8cf699fb0f2c0144cfb81ca30aa30cc6190c6133e60cb80fc99ef02841ac4cf583ca1282678c39504ce33c2679c2fb092d33c6116802706b133be2798b5699db032c1de4ceb872a1432674c4bb095d339e25d849299cb188c671c6330a2d2b9e2268ae699bf14f427985509227337c4894ce1819a0a32573c31d15cd337e279890c99bb1e1c15a884c99b713c427a8932921f13c427a890e996713c4659491192222d0c47b4cd9915e22a427a8b5699af03bc07686d499ab124c2938370998328fc0a44c0f80ee08540ab8c0f079205cc06e812f19820b6c61d80431991334e18e849e99a313c45814ccf864212da666c10307cd332e2788b5699930ac41784cc78c42197c2a94cc180ea3302662c4f31899330e137824299830a0c1214b7d80722df265fc6491699305e60b848c997b23041618784997714a424a4cb9845a096c1214cb7916e211e15c8846996b06b4131822c968713d45a14a179412285c2328a18996713d441b4c998572212a644c2670a1928c629e8a308ae707b42b94b2b81722daa2ecc1891655))) (q (ReplayFast.packedGroup 6 0x155c1a184ed09ea10bc2c0881c9af304bc65f81570f2d33de5758808825f10c467b812f1abf0f0c4524cf799ee352e09788ae99ef10e467b4b6589e2285c5b284dc99ef04bc4454cbf99ee1ff2643c2310c2d319e05c8515049a2e2a318cc8706e10d862a48b07148104be1b0816b025e229a2ffcc670c6104be0978361115504be65f812f06c20f042ff4cbf86c204bc2ac8cbe9a73008c6af4cbf8f8e226c44787ff115a06dc29f844d09e234b42a8412f87920f0c0ab8361025e0f442ac8d9705b60b7c6bb82e1040e2cf41328747197e36641a18cad088a0e6c1cb8d6b19b6155a696cb891481155e30b8b650aad331e204854c97f71564451436197f60d8421883c1084d2fee5fd8acb82d62b2a5fdc36117f610c43e24bfb86c215642118bfb08622284663865b0c1e1ff40db8a40998f2234450853f09e215423f0c4490fc12b2e1b08aca97f710c445144238892108a565c431113923ce6638616905f13d43e5461788fe13722ddc1b7047616ec520436186c20f24097c15707a20b7c59e8c25091e11743cb809900f60ac4097817286c30f240b583c3079e0c5c1b0882f08b90d860ab83c305b60b8416f820702d610bc19c83611afa2b2c47981570c2e10ba479c4390c4a242a30bc4390672221c5fd86210cbe2e5c31288f2891f055c247842e8b7716ec30b4d13887210c447d4c6588721f02616cc710a35307e0db8c26961b009c6c94ab18132117248fc2710ef12446138877c91cb09c428c481b86720c141b443558c62145a0b5c16b0ffe05ac1aa87d988721fe22ffcd39110105ae0b58494884f10e443f416b82d6247c488816b91ca05ac2ff83551562109c40d479785be307c16d442782ae11142a584c50976141c264835505be0b6c1e48427040e0b84617845d071a0db403484390fb2243c2ab865b0b72188c11d84dd036212143cb4ab18bfe0d5421c8b0c923f055c1aa8c6491cb17fc1aa8d7a8c6f182431845ff8bfe05ac45585590c6e1252463c55911591f5621f88e48c6f0d540b584c90976141c66d891f118e344c222843f0faa23944708d870c6e352a48fc3b7050e1f6c46489071b0e0e9c55845ff82d635e41aa88ab185a34e440d8445092a34e448f85590bfe132466e8d2d1b0e1f1a696c5591a59361e138877e923f156466d865d897612522ffc2df05b612541e48207167a0b8425d82b119b6040c2ab865b0cba188c2ff84dd0a5e12141f3891e9af3055c69c8c2c9a5b132425d854b050e141c55a4c2d86aa2202603c6330c62188c58085510aae14bc616428f8c6618c43118b01180e0a3c6c3480b887610e44054a1789e215042a8416b82d60d5450b815718c9344e0ab8d79085d23666c58c411699231e46c88c6995f10c43fe4c659aee2c9e0138b26984b05c40ba80bd00f523e60138312918f23e421d8431118d23e6464843511f12c36218887e942f05ac488c8d906aa21fc429c43510d920ce25e84948c5334b43f6416b892a18a41e4855f098e18a40b58355079a0b7c4198b3d16a2149c65787f8906703f459d416b82d61252293c3ed0837213c15a878887db0b0c15c877082d718a42af8527098e106c612836d02da05ac5b183fb07da2c3434586e30dfe203616186de8837157c2638629092e149c1aa836106da12e428e830d16c605ac0b68063083630fc0a58d8f101a0ff43458833167a0b6417086e318ca285c14d8a4f1502119453f48338d16052c15888530dc5203661f81550802203408a441b88360fc40a0480d80e6018c1ce882503aa3662314c355101a206c0ab845d05be12542af84c705b60e5c1cd8b3d096e0b842228628905f0e341a183689037206c6564629922218a432b84391045195e32b86808c5320bc4198629160524462098c650872221c4888cd985861de2632ccd91155209e030806701260274632482580e630441b3839d0149203624a8355101a104c1868d130abe11641b084b90a4e1474263832506da209c5b188251b37264456f832f15d9366600c81af043e02926cac17118660512689cd9906aa20346898d949b33256c6cb8355101a0c346c78023061a0f4a6cac30d164236526cbc063003e35da6cac30d18be363c6c9c02307a52d1e0658b4e90a71a2c6b986fe901b157c1aa836110a60da21aac3c306aa125c188880d0ffd2b9e07c8b4700f605d2414c48509de1372412c44b08922092406c43b08622032413c4591052209c4168ae7105d364604981a318c1363e0148d5f82aa35da6a8ca531576119455e4d179a2e0adc16087709a2f1b9c15a86de95d735cc575884e967705c40ba80bd03452bae15b86fe949b345c1b74a4986de03041de498d908a0adc37a435587860d524a5c2fb06a51086278894a86ab10841aa8d6d16262cea210c98d084230346af498d8862108249bc4bb0a99248e0e984bd096123562798b368847112c4464421913610841888d6c884322ac6c788d506aa35b459d836f018229241cf893709e210840b683c1131a108c29f892294930e3c1de442387820d5c59b442188462bac2108a488847107c2118a4c926f24dc1e08ce71242141c66d8933089a35442118a4d02da26364c683de9b1f23546864d8d89e2191c32286231602301c20f894a9b1713cc28b48d586aa23546b64cf9915e0ae44224ce9896612c446dc399064123561888b3b10a7) (q (ReplayFast.packedGroup 6 0x45255ac2650459083e26c820e924b14fc49246a78d4e30fa406c11316a21d9e157826903b50b1e643880d0dc60b1c3b64671868e0da204ac497156a0c3c18880950aba19c4097807b01320f0c1a887668ce3125404a8ab516c60184294823d04320f6c57e80410ce203e40a34ab5812a15746b9812f18221d9e69b84e4812b34ac04a409f994e222a04ac55d013e08bc04a8c1106ca01ec04c8d38812b025420d44239b321dc204ac09f045e0184551831100f6025404b876907820f0c21184eb15fa008c5aa8ae7190e203469a876688471f9c1e18c5904520aac272810309da108c5ec8d5d1131108e2118b0295471f9c53a8439111529d621c87e2905f1fec412c2c30ef51f8e66c87f88f9b2aa453a823115451efe07082b08ed3025c177409f892a14a424a8cbb060a027c6088365078215743f387690d021f423b4c64d0bde1f2c3df8af90f85027e6c98d9f197620bc606830d0aba14743f3841b0cb22d8c3b4809f064a104c6cd844b0f85027e030809f079a00a40d781d50f9a0bbc15747cd80c20ff44124769883611143f184130f9a2c0c5428ab503de1da23f1c3fb055e2e74158409f8086027c3f1482f9976018403d809517ca0f0c57e802316aa1ec43e88ae710191f3641787cc9b27367c65d8b3d1b25367e28e84e49b3b0e341dc4d9985c61dd26cbc39b174d32ee65d823d18b2364e6c6841a9b1f219c171884e9b1b30141564d7b887621ea6b9c07717c934d669a88049ac3108c3f3c7e70ffd34e61e18c8a87cb11341f24d378a3a125268ec07706d9343e0cc847a99e70e9c1994c8790121e2416086fe980f2174171883e97b3229422488ae978b345c3b648598a6a2162591c099034529360cb80a491d721ec450c43f111505be0d1816e901b0b14406481585861e1a3f3cd37115d1f8e02082ef05551d9e5818629902a1ff22abc7ed05c61fc220dc3ed08350b7610e84e70aae055c16e826d17b1155e2da85568837106c40445b5843a35022abc21d09ce13ac1ca8cf306a10fb61f68628880713c459b43678ab6222a1a0c47b02db0db42da834116450066097855d02da00641b3855708060f0c47583c107be0c1434086470c8a183c63d848b092219ac3f188a108fa06d43f3876703a60f9a475c01902da100c475801901f2100c37d816c91d703e41628d610dc1155e201836702da00640978d73078203e40cc8d0f186605c2201c16d003220141e0855686cf0064097840d080605b447583670df524be0e581ae91d70064097840302da20142abc3c30ffa155c40ac44d0ff516066b982be86cf0f0c16285810dfa1bc464386e082db04bc2ae80190782107c0b680190786301a0b6c019125e0f0c6cb841f11d604bc0b680f903320f7c0bb86b1078a0d9c0398d8f08f6117c5a9839b014635ac14584cd00d6014c0e5820082db107c69c88eb102a05b40bb8bc5022e1a2c37f416d803224bc1e18d1d02da293268ecd3905be2cf45a5c117056129361e283dd149920560978019083e24bc69c8d9711d6066c08b83c5102a0ac43588b7505d2363c0b581d7064a3472497c01911d6107c1e0892f169630cc67b8d0f81f205125a5cd7b02e124be097819919ed23ae097855d11d5249629e892491d704bc4758019081a100c69c82d9167a045c1558d8c91db025c17848eb803204bc205840308e611a41e18d8d125e23ac45284350fae235c64388ec925f0ba4097840b07861ac46cb82e108060f6c57e836906722ccc6758d6b1a1e2d2c45248eb925e10d44754d2d9a5a30826c6c019025e102c2068cf69afb06dc0da87689af703e467b4d1385f20c9264cc47f09b50f9e29f83e6980f21ec21a88a4969718943f48925190e25022abccd1100d123e12f82f0851f326440240198032157409740198032155c2c08433110e0a3c3e04019825e155c0ab82db05c20b7c1038d1300d235ec6bb821f0032365c34086470c8a17e45808b4b088a32b42478343180205c40728c069af71fe444385bb0f81160645088a309e22d5c34082e10c8e160416c4c4389e2310c340428f90fe2224147853509e21a041b0851904623632669c4ef19a5338e3078ce29af3352c4454d478612328a689cd39025e05cc6a381748aaf344c20f888b1a9604bc2ae88c102ae0b7c10382db05c2222c24784450aae13c421f88ec9a27107c6894d5d8a7e19842a84d139116344c6a5c4331149344e0ab82db05be09946324c0786120f6242cc53f0a82216220fc55b025d0a3e2788c07083e0a3a643c4f10a7e11342a88c070cb634b428c8623190d180630f86009907026422f4c659b2e04bc0ab8d7716820064052834308a632b2565cacb086610d44694acb91fe10fc46e416b87620eac052412f82d604bc453812f1595211e1e48d12903f35744004747908e2002097c12f115604bc3e3881f1ac21d1a40fc12f1a95205669c82d9167a320a35dc1cd09650f9e2fe8b01089a0f9c2aa81030d751d1e09787fe8cc319841f34581840e188c30b42bf857e1b8a213c103055504be218812e86bf092c05c8b5c825f04bc1e0812f0792109a097c58107861f141af81b70b020f0c097853506c222822c0c35f025e319429a81b708720d84443435f86be0f0c3fe435f9af21ff40ab82db05d2055c16f8b3d040e35dc00c82db05c234e421c880b103e20543a3844b06be) (ReplayFast.packedGroup 6 0x143a70dc38f1bdd38664d48b25135537e66e1899c979700f41ba805f016e325c4d789b117be268c6e38ca10afe15ec5c8859b0b7a2f2c70b83a904f236d60f7899c994305ec0bc8997133204e41fa8db4982f0aa44cf4bcb86ea017c4ce8c17179626a260bcc31093612ac60b4bcb933a0dd402f85bd00aa371c0f081fb1bf2267c4da8ca10c9e09e44d2849b0a262f2a64bc05f13662f7c4d18dc71c22266c05b8377007a05fc23285830af62d9c2cd8c971c2e02645ba4dc7848a091c124824d1342267c4da81ad03f6371a64bce11133611940bf805f13662f7c4d180b706ee166c2de8e1700aa07840fd8df9133a267c4da81a71942092464b8279134a126c2898b929c2f04740c94e159c2230f2709c11b132d2ee61c18bb9136138461978e0f928a2c7e58f89ae9bf337e4706c32f1289382e0fb80529c13087400d4df3824a2dda4f8c05d13e136660bf817b136237cc4cb40df825a36642cf8573031e265c0b08ddf05422694704805d00b626844cc80df189d38262bd86430ada00146494e0780ba017c4d089ab071230ea6efc1c50c822dcc0008dde9c0b078c4ce4e038b822caa4a5c36312952ee61be8377135626b40338bb89c030d8c4d34dff88562cca0c1c18b030626c421589989bfb129c4d940f381e6265a6fdc1f1133937e6126851503c202e40fd899f133a127464a8b910b8209e208ccdf902320fd44d74df99bea25146fbc139135d37d619789af135a37ce1fa8df1871a37be233845c9bdb07944ce4deb8a9e26926f4c3f7135d379e1ff8de58a9e26c26f1c07102ed25f66f1897d065e2b226f1c32b065a262a376c6ed0fee0b1443d47bd8f720b8c3de495d92ba049c5114d75908a0b8c43040d381a6170a69cc1130825298e27d84b0946f298c0f98974940310e421e870493ef1db46a7878093030cbc1958980929f009c18b4165929e0592364c3111ae51ade36486b908621ada364c43508761b22333c667058a19fa4e5c09d1a712556146823e8cef19dc4fb4167939628dc0b38a008f5f25543d74d6f8ab214322f1c58d0bc606126b3c5391a31316e3898c5b0e0534666ba8c7a8eaf1d2421c8756983310f421c874297470dc41b6830506723062415cd671add209610c82d88fcb12dc59284e48c3b2e8c30e47b5904a22623b7c76f105606cc3da47a19a321f940d887a096d32da42454de1834e09240e04ddf8ada012a6eec1df03fd1c6e3a480ed0e352d6e05c8b5a9bb709fc121462184de18826ecc3f31649375e15887bf0782045a6eac21905bd374e1e68028985b30b42484c7d869632b2330c39b072613922d7cdc303e216ba2aac53f0cc21552545c40d07bd28ee6ba8c7c94130b8c14a82d0940f0e6c6e84a0589e614f459b43af875e0da24ffc4fb09c927f643282e3109127ee1c58326939f273c0f281ef1515273e53981e914c526fe0e982008fdf1fbc0b38163139d1fbe4df816914751ebe3d789a882cb26bc4ff816514111eee4fd816514091ebe503816513f906ee0dd87ef03621eea0ddc1b503661eba019c033046e06ec0374dc3805a370a6e8c26d0a19373e092812d12a537360f58d989b97008c07d4dc985ae2faa6e3c4a903b5371620e815a8b5f16bc1394dc383e2012a6e0c0e10235252e1c4894a9b7f017402d89ba96b709345ad8b2a8eb305a43ac41359346267409a89a0973f05ec5cf810896bb0174123823116b936f6063804e9b770ad43ff4db9835a098c0ec4db784ba0a326dac0df022d36ce06181a29b630e4417f83288027003400986429b5f09ac0ee4dad907a0ae43fb4dab822605226d4c4f119c629026d3c3a7060e31c628b8c71091536966ba849097eb2fd424f435f86f2062c1af4d9f8c3e197a6cec3a71b15339657d82008c4318846cf44db99ca136a110c221042a04ba5f9c4ab162d2ee6063803f17712ea6032826301491ac627282288d3f06245d4462d80622fcc3164697818e119c6ce468589c63222332c665056e1a12334c6690cf6010c02082b905621a12334c6970d621a7c22586689b470cb45664da189da2d5a6cfc617040e08f2572c53d15c92cae1268b2a81e70a940794cf180ee0dba056c4e319e101be056806e928f00ec4a345c38072170a2f3c0390bcd32861508ca0970b127462a8b85038936662d685711b27012c00281c09af7139c58484b69aa701dc6a94d7380c2019c1b74d5d858a200a0b7c061012605ba69ccba718d134de2188cbe9a6b04441584d03813e340c21c8aea9a170c442494d07878635b267cc1d319d133de05d807a90a7214c438843f10fd025604a8cd9898e1252575ccf90ffd0afe67b8aeb057d249629a892499ab317c07c8d909977025c0d14c878052055416d4aa38482090c13e822c812b2a8c04a8c8706223352643c55d190e35ec3f34c87990e15743f34c8788761dda551c55d15451dde3bb87f6990b342c3fe4c3f94ea1f9a429c43310a53046188837097b313ec2734a6b82ae05ca532c76903452756031806505bd239e47389090876234a473c439087e239a119c9d514d608cc5324ad195a22ada550cd070449299e0338c84846b277455089df046a29ba4eeca67046208dc4ee4a6793ae08cc5334b9d8f8210e43e34b0387922efc2174af9861a124a568cad10a9e2b522d2c25b04c2139a095c5a5025604844a94ae781be)))) (q (q (ReplayFast.packedGroup 6 0xe641cd8395135a26a44d889ab044f0cbc5c54089810e091400b801d00460294044822d1342091c4d18a0f0a160a140ed4089804a0b34043824501a203841e880e3079a265c1ac89991356144424d84ad1352178c22f89b0810f091400b801d0046267c12b8249049e26d44d189a1010e02241138b790a190226043808913620f341e8845e8113267c12789a104ae26d427189ab09ae09544d2808905ae266416682491346007404380171896266c34b89ad011e022c068802508ca10940c285990bee181c19f844f05ee0f8446d89a88113267c12a89a5049e30144d04087933e09544d2824505de095c4da839513560e644d482f7073626c400b8697135a093c4d08255134a022404380d1059a0b5c4cc81850b2a26740d38563005a2e2e64b89448d2f095c4da838f17650fbe34b83ef135d1a5e013832481af095c1f1849d01ad18ae4cd817b17de04244d2829f11d9173e0c3856f007202cc12889a10ada00242bd82550496267c4d185cf128a18ac7268c588c5712b458b45cf83ee283c62c45b38662269c17e832f135226cc4d784ab07de0c92290c2611729083e129820e87272c7c4cd8bcb13560e4c03385b3134603145d78521133e12744da45b39b6a2c7c4cd8ca1133a371c289849b163e266c5e589ab06ee02cc01e803f0b9e16cc4d08c8d136a12744cf81fb18b1173e1c9806706ee02cc01e80a50b9e267c24e89b504ce2d744d045cf975209ac4d089b500ba08c46334577816e26a458f899b071a031c4d78ca108ce0ef44d9852b133a268c0f78b1f133614ac4d180b50a3e26d41268385133a144c063803d007e15dc4cf8ba9134216ce02e8231171515de29589a30a3e26d4126899d018e2c7c4cd81a7016a00fc2bb85ad1722167c2e085b304f226847188c3b08c226940be8192816f02dc17c82ff13661a5c1bac62b13460bfc4d5805f135a0dd44d78dc7163e266c05a8c311942129c25589b5133e145401d857b03d2173a34bc9af06de1a5a05bc3971c660c82059c0b3016e383a728c38313520e1c1bf89b513560bfc64e45258a4a0ef2727c0b50162383e707899a8b67091c11885b29c9b07e44d94b098162092c2d782e7045e08c44d082cd1611392e25581da9c93049c4a24e478ca638f6016899c9c1738f4705899c9c8b2f7c4d14e43825a266a720c385070e0e044d489b11bb226aa71fc2a3134938f60c689449c530f34190432987320ca26f8c253136a091c4d18a0f1c512c5e19789a88c0b2c5c70d41c39c162c7c4cd812502f638f44cf81c30b5a2ca408683e107c637c20e1c1a70aee27140e189b5048a09241c786051345382e0f281ef133e268c0628e0a837f0a8c0d381e504aa06fc2d68b91165215fc00481089be337c44d84e3d88562c5271dc2a3132d15f6237845c885707ec4d943b58146153c4d883b508b9043e13189a100ba09744d1826b136a00e412280a301720dec28a85850afa17742c984f909b2153c4d589b108be1074215899918720b3c0a9400f936a153c71a400b830e00e4153800b0afe2e345c8800f038d002e004800b021d38e602e8e378c9e26722c7c24504ba097c4cf89a503560a9c06bc1c70b1e035a71ac9b11c670fcc4d74e318a2614541de89ac9c5705ec0be81e7932e0aa44d241a98352093c0f381c09c53029c06289450192266c714899f024605ec0168099012e38bc4d48e2b03b6077c0f0829f009615b42c4810d07c20c9a717c0c5128a0334716c32f135938ae0138099064538a60bd824f0ae5389e08e81231c4b04544cb4e23848e08c42d74e13871226b46fac9b303f638326f9c3e107c6384a60bc589171e0a7c1548997024e04325c7cafb141f12a44d946a98ae6267a31fc00f0381181624d850f0a4226ca2efc03f018a02922b8c29f055237cc4cb4463865e26b41dac467135d05e608e80a7136226bc09b899b02fe0cbc0bc89ad08c203344d1899d03262e3c6e14179876a26bc09b899b16e637bc01b80a7065a0cbc18e89a7135a26cc06689a302f207d44d5863f06c626941db8e210ce6130435443b5936237bc01b80a7076a0cbc4d68c3d019a266c23189a302fe26ac02f8c511c42092460b89a4876b26c43028461033a266c0bf844f083a06744cd817f006e029c04c832d065e269c4d680cd16220ed44d189ab00be31440bc8e21049a126c4d28b931369118e2ef8def01320cb419789a7135a26cc17d80cd06c60edc28f89a306a6144c4da84d70a9e09344d284f9055212744cf418d83e626720bcc18d008e052c04c817913520fdc70c4179831a011c06789a303ea052c01b805f023a029c1be82f71c3e15b42b885e116e6167c18f83e11c42269431f8c33133237d40bc89b108c6064a31fc29f055218fc4cf8a0f038938860be824b0af5387e4d1811d014e37e2646c4e31919094602e82510afd387626b81349bdf37bc4d74df786ee0dd41bd89a9135626d46fe8db09bdf37dc4a28373022637bc4d6837713522f265e48e1b8662269a6f7c373022638644d483831bde26c270cc301064118fe154899f0226010408e81370272386c4cd8945136218fc1c1837f1c3118fe4d8817f03da02bc1c78bb3053e18fc70e89aa9767092412789a31766268231fc05f02fe02bc01d8c510b0615b45b3863e9c3b0e3c136829f00ce029406689a30492377c24d89b30a3e) (q (ReplayFast.packedGroup 6 0x4e44cb817b0ce6160a128cb911c0508b60bf899a83cf06240c581e683ef26cc0fc83ef1c95071e61889ae81bf388c4d04041838e268c4d9851f071e0e7c0208c3d018e266c4a281f7133e26bc06f8249025a393c14f82278b4e267206fc9a3133625144cf8227132e09240fa80371c9e005c08a8bed023626c42048e5102fe037c24d81ff09a5089e152859083ef025c0fb4041808226ba0fbc4a90a1d010628f838f077a268c727846708ea26c44cd8e5102fe089c4cf803b03d207dc24d8041045a09b413389a513420a843258250845b142c62e80a4808300fc02080f381e62512113c9a31c9e010c13584a919022ea428581e11c3907de727803b049207a471c80df134225140328267007e02920e3c9b30a3e0e3c06683bd08e626ba0d3c2a91bd5061600b83e10303045c09b89ae82a72d544cc410f819a1482041c9450106023404781530302043c1308bba8303005c00f802100ce26ac4d9837d1352129c648415380861aa2087c99b128a268c06b8373021e267c0c0846717fa054c287418186e62e9a0a9c4a91435043e041808d011e15ca06bc26b04da267c51989a481a338b44a24017802e0d72044c49d1c0a004a040c1890ae5004e2f48013063d005e00b80d7136a043c4cf80e1132e0604040801d04c2061404485df0ae62512044c0d7136a08b44d4839507360e3c4d589b1044e26b200bc0e1132e043c4cf82a513460224087899f045a26a40708997002e0074068837306ee2ee40528c3d128a16444cd40d19346393c06b89b501c2265c0c0805b045a26a404080d1171a0f841f189b1135e0e6c234845c8113393c06b89b5021e267c0708997030208b44d480d1014609b413389a513420a9c16783290112054c1c1841d13620f3422f40d7821e267c07089970302016c11689a9070a035c0fb89a281af071c051822d1352043c4cf849d01c2265c0c080d104b6097c4d089a50356163c16782a701ae0f8431781a7136226bc2d480b30b2626b454a8152838f08b44d4810f133e12740708997038e0a9413b41c781c2265c087899f054a069e11689a9070a03844cb81810102016c01c858316ce043c4cf849d038e069c4ce4277845a26a4070899701a2005c00e80a7016602944d6838d071226c42ec89aa821f008c08782771c9e268c12e828484ef09dc0708997067e098c13489a1134a0a8c044433f80b603844cb8181010200e4087827701222ca411689a901a2008c0ef81db053e37d45c6869f135a0f844d883d1135e0e34233845684ef08b44d48017003a0dcc1c28383136a26c413580a507a20f34641410f845a26a400b801d0046043c1348277067e268c1da81d9053e0f441e6846b06e60e0c0528c83136111ae07089970302016c04080d10b8615840928e0e876b0cfc4d1810f04d209dc07089970302016c11689a90072020450789b508560e144a2857b133a15b40938dc2867f008c19f8e4d165d0cfe02d80e1132e0604040810f04d209dc01c822d13520cfc4d6837701222ca4068829f0ae2170c34f899b023a26c44d780c908d6068a19fc10f04d208b400b801d019a148425781f9170109de24d822d135203844cb80d1002e007401180a70166393c0c280a5135a268c257838d071207e459789b113560a7c2ec410f81c2008c4d9810f1c9e09da087c9b301c2008c0878277934607e41578b2e821f03844cb849b134a26cc25489b5067e08b44d483850302020402d80d1171a0f8408789af07c626c4011808913420ed41668225196a08bc330822d13520e1407089970302016c01c808104ee145422e846713590ed6070899700b60604040803917e10226070899700b6060404080390111043e0c0810f076a26b2116c22d01c2265c22784f70ac712ac4d94511934a30ec4d044f7804a0c8c116829f01c2265c01180a303be113e152899e845b08b41cb89b101c2265c1b98189071626b405980d101020e444d5805f0b86047404c8b751c910d760718998867f038471d43298b2e176c5f441f79c9e127471b41c39c2a266a0c2c017003a029c05980a5071e26b2044c5830bb62f1a043ce3d16b1020612281f7136a008c0438081141e077a040c1f7136a021c507829f03ee26d40c289a90112135c043808f010209140128017003a008c0ed81e11c9a268c123824b1342269427182a91356265c57e80e305ee26641948945163e07ec4cd899d092a15c42c589af0be6070c18b833b06ba26b2194c1271c8d07de04484ed03ee1392142ce4d03b507de12c89a5048a0bc412689a304b2269427681851352021c040824500460a7c154899707a2038c4cc81f7095e0a145ef8944850b0cb44d38b111c5907de0ed81e103ee26744a2802d024e194a0c2c18513560e44116c0251c51061604480870672139401284ad079a0ca2044c087048a008c04489b5049a268c0c28e4d03b106160438089136a094c4d08cb504b2269416b8999059a034414f82a9132e0f4411689a916a62ccc4d889ab030a16545bd8b770ae2049c707422d804a021c04489b504a6268465a83d1049a268c59e8245045a26ac1ac8e090132384c146422d803a005c0438089136a094c4d08cb504b2269416b82a9079a0f440118afd132e0a7c4cc824d134609140688339045a26c45dd836d135a0cac59a89a6845b10941f185d909ee246a044c089071e) (ReplayFast.packedGroup 6 0xdcc00389a9008a00fc00889451c8226d405789b106f20dfc4d689ab16fe306c06b85011782266a057ce41136a001c4d483f31bfa3122044c0071352005c14280071352005c6f78de90235001e00b8007011a02bc04483e1022e37bc08d4007802e26bc0798007053e02cc4cb811b022a0fd409b822d136102ce0038043089d020614f8017023a0414712400781e606fc4d68011128a00fc021899f049207ac0598041136a0cb44d381c50b6217740038081170a26ac1c4894b0652135c5ed4081823a005c1f081070101001e021899f037e26b40598011128a00fc0f58249038a2dcc2b685b10bd603cc72789af002e012c0038d99063e266c1f08135132e06244d8838d18ad04d609b811681e7010c4cf81bf135a02cc01f8249002225140f58e4f002e02bc04483e10236045c14f811d1bbd02ce24e80d0811302241be8383135602cc4d84089837e26b401f8043133e0924727808901a301044da40b3837e26b41c68011128a0cb42318e01077102be01f8043133e00440794081822e265a021c011128a02044d68b17010226b402180a3002225144d98bf31c3502064d9804304c6268413589b5007e02044d484ab183626ac26c80ae8103010c13189a100ba09a44d2826b136a091401f8e4f0022251401b8385010202cc4d5894b1622135c0c18583133a16dc61a40b38086098c4d0826b136a136401f80af9c9e09bc6da8134810300441ae89448087010c01f8011128a02044d68b7f135602cc4d481f5015d02ce04089ad00860e2c0528021136612ac5f140af810226b4021803f015e26c41c68ba9134201044da84d901660e34008894508c60ef2059c9a11c9e144c13a899c815f02044d6803f002e01044d789b5015e079c0bf81891336265c09b8114815f093417b837d00be393c0088945006e005c2bf85e5015e163418f8997034e37ca057c24d1c9e017c0088945006e16142fb8bf70b7a15b44ce8dc31c860286126847504f2144c27783b706b60cea040c9b304a200fc7278011128a00dc00b84ab038e26744d8802d03e20de404089b507de09340ef829f03ce26bc60d89ab00be158419f8b58810312ac1cc8276807f268c4d980a1007e267c12e84ab03ed00fe008894503da267405789ad1346028402280810022251401f856d16e606a464a89a1136a0e645d8403f80222514059801716de0474093803f135d02be4d180a1008a02044d98011128a0104295838b136a2ec41de89a104a602bc4cf81ab01a207840e0899d16e600b42b68c93032711e44cd40d1936602841c580af133e01145d889a1035614ac02089b501020a34143825f045e269406885a9170e083c10689ab133226d42738dff1bc903460088193128902be0fc825d09563202050c9b301a214ac050899f03f236da050c9b301a214ac05089a90022251405789ab06520d7619689a686530d8c1dd40af81a226cc29580a10022251419480af13360ef423a89ae8653017c0688041136a095c4d48385136614ac05080810022251400b8ded077a26bc23184751362266c0bf864100260a7c6f940d193520044068419383da27420c2cdb9048102864d480810142028c19489b28143028c050809d136600444a281e103f226744cf802d032626d464a85b116e617ac2b68c9313360cbc4d68bbb071226c44d5858d18aa06144cb419380220d744a24081802225140c9899f010226a41bac49d136a0d760208e2c810326cc24d8081135a311c58c8c1b06dd020600889450326267c24d80b306ba0e5c1cc89b1136a095c19889a705f20c944d783f70102265a1aec011128a126c302433f823a00fe01f8996865314a414642cf9c4e266a13bc045014a00841914193893626cc0fc825d18b2064c4d6852b04820a220c9c49b032609464d481bf802238320c9c25d03ed042e08e8114802300444d940b796b626d201fc3f7022d004658f899b04ee265c01c817b007e26b4059801103c207f40fd89a3133e26740928dc7054a27142d68b9116ce2ca42cf85c10212064c13c80090746160a008c03f135a02cc58f899b04ee265c0bd8039177a268c6e380b7136a00444d484a7193a306c1ba89ab00aa26c462884650b36385a008cb1f133609dc4cb8125007e26b458f899b179626ac13b8997002e00441f189b10216016c4cc81771479042e008803f135a02cc1bb8277132e00e458f899b02f62ef44d18dc70af6166c1f189b107c202dc4da8bcb13560e5402a8e1708c21172008cb1f133609dc4cb803f135a02cc5de89a31b8e0ddc0bd85e702161eb45be8011053e0c7c029849b012e0774227410b977a268c6e38277132e00fc4d68377163e266c0bd80b30bce26bc05b89b5179626ac1ca805d001200344d0810b063e099c2718b7b0936142c2ce839300aa26c42328e16816f02dc4d781bf135102de01f89ad06f62ef44d18dc701662c7c4cd8277132e05ec01c8125016e26c423281930b42166c2b4857b1656017400481e913422e7c4cf829f1b7106fe01f8251135900fe7228041136a09dc4cb8b1f1336031c092857713620e1c4ce817b007200fc7278dc7162a07ec4cf82a5138a06fc5c889a51c0e15fa0c9ce4f03250a166f4811684ef005c4d7813907e2045a128c31b17be268c6da89a904ee267c24e899d04a2325213bcb1f133609341bb803d016610ac595856900aa))) (q (ReplayFast.packedGroup 6 0x265c0078e3f0012267c7058007132e00444a280031336048c0008005014e005c4ce802d1be2012c4d0856d035a16240068c390c55003e00880030002001400789a3019e0934068400f8012267c0008007132e001400789a11be22672007c00f134a00244cf8e0b000e265c00889450006266c0918005014e005c0d6800d1c8e2662007c005019a26b47058007132e00444a280031336048c000808f0116029c12c8e3d136a012c2b685cf129900366278de3167d00260018001002e095412789a5134200244cc8177189d00260038997054a00147058011128a000c4cd8123014e391a001c005187a00444a280c913462c5c000824b134a091c4d0824d136a09244cf808b000e265c00280a7013200444a284ad064e049c1f08df9182e15b2000c007132e00140538011128a0004046803f0006004c61e40038002004401b8005019e00244d5899b001a26a40038997128a01044cf80030ada16245b98b2518360f8424d863f0c4d0026003899700220e041bf80088007266c020899f000e265c0088945024600dc00280cf134600bc000800d1352029c025800f0006269c58c8c9f09360f846e68b290c4d01064ce8007132e00444a28123006e268c00280a701be00bc000800d1352158c57d403f806e36d44d14037800202340038997000a029c0088945019a26b4009c0130d5100be000829f005e267c01b8379136200344d48e331bed00de0038997000a00444a289ad187a03344cd8591134500be14f800d135202340038997000a029c0088945133a004c4d68c3d019a266c4d181231b8615b42c4810d07c22e6c4d94013801a26a41bc837b136226d425681c6801b001c4cb800500220ddc1c28383135a30f4004c9b5010626c2000c011128a06340038997002225140938013001a000400280a70022251401b80868003001c4cb8005014e025c008894500ba016c0428001001226844cc804b05ae15b42c482eb0211004e0028007132e05ec4cd8c3d031226c400889450662269c70889a9176a26ba006c007132e00140538011128a269400689a30192266c0918013133e0a9c1134013801a268c0088945000a03342d989ac801b00444a28dfb0022251471e8007132e26940c38011128a00dc00280a7001a1592007c011128a00bc007400d801a2672007c005014e00444a280170662012c61e82ce801b26940088945000e265c0938011128a00240038997030e001405382a302122db46e1400b837a0aaa003c005001603344d68007002225144d783f7162d002e003800f1346002c4cf800707c2010c1248011128a07ac0028383001a05fc0e1400d800a029c008894506ea004a005c9a3000a029c0088945007e26a4005856d1bf204b40e1400b807e26a44d1800d002e045415489a50496001c1f080410936002c021c3fb136101060088945002e04540fa82a9134a092c00280a7006e26744d78ba513620e0c0f38b5d18a226844d5854f191a26d201fc3fd000d0036003800f023a268c00280a700222514006856d1bf100360038113023a268c1f08119136200341268247136a2e3c4d0400d802225144d18005014e002c24d8afb01be2672005c3830bc200140538011128a00dc18f832f001a30f4116857a800f00140538011128a005c08d8117023a001c4d4800b134600fc4cf82a9134a37e42b685d702f2267408e829f000a02640088945161238ac4cd819d08b900fe00389a9002225141ba800b13460924008894503d6005c08d8117053e00140e28b730ada387a005c007135238bc0024007800a026470c4005802e001c4d4800b000a0e5c4d8817f0312266c4cb803f0301001601f8005135a001c4d480111792251201fc00b000e26a401f8997031238d201fc007001f37a44d4400b800a26b400889451c36001c4d482f90016268403280071352011401f8c3b014a0c844d28267001d00fe0088945006e00fc7278043133e092400389a9072226ac0f58397136231442de8005135a0e645b589b4801700144d68089000e26a401f8043133e0924008894503d6393c01b805d13e2126c19889a705f22f7405b40058082001c4d4838b008a00444a2803f0086267c0f58e4f000a02bc61d89a10142126c58c89a7005e002c2fa856f1722012c0408b5e8017001c4d4838b0142126c19182f513f6002c4d589b5008a00140578c3b13421364044833b06b62edc05989b102fe064a059c3ff08de255a050c00b135626d400389a90716011400280af1876268426c8043133e06ac044803f049200444a281eb002e27442d485b1170e17cc2ee821109f20b3428983bb06b60cf420e814f02a5001600589ab00be001c4d4838b0112011401f8043133e0924008894503d6393c05089f1000a1442050c03f0086267c1248e4f001626ac02f8011128a00dc04485850bee26d45fb85bd000e26a41c581eb09362c6419189fb134e0bd44d7802f07ee2d644cb81230142266a002c089007e010c4cf8249002225140f58e4f006e005c3218641000a0a7c1538b590216265a057c9a50716061c0c5817d132e26c44cd83ff0af9002e00389a91836126c4da80af134a001c4d48b25011200fc7278043133e09241f0800b1bce265a057c00713520bfc1c58089008a00fc021899f1c9e30ec4d08b0f1836126c71c89af07ee37644cb8189136102264d78089132e) (q (ReplayFast.packedGroup 6 0x31a41ba45b787ba16da1f7c05b07dd020e04184e68ca702d471045af816216ba13dc5eb117906562a1819483a3074413d81fe8c9701d46ed464995922aac28a8ad48c8709ec100464187ae221a31fc8ad0c5f10e4444462b90fa110439245918b221e5421d878a8c4f20b421c881c8c43204421f881c8c2f08640d746078bee147a302c605087211043a94605920610f43a245ff88560b7a06cc14b01b205222fbc2191ab517d61c7850c8b2f24642cb45f3914e165621c88828b1316242ca88de8bd7212415c88028bd3202c40c843f101d179e2f38855087e215a2f3c43b087221422f2c6f50bc710e437745e190ea110c39545839832160c48045d98bb228043ca45df8502339469745dd8a6a154a2edc445073e343a2ecc44108721c222ebc2b90e25174e15c88008b9f10ec3fb45c799ee05da0edcc5903b5137e298817684f309e438a843d1031053610580df029a137a2cdc59b11c210fc48145c38b86241c21d88d08b8710e43ea45b781ba03f2098c1310561076e0ed825d047916ce3d284390f3116c668287f887670ecc1d680a48b5b02640d045a79aba1be22d0c431087223f22cdc4390876233203ec07d019d16661408b828b2f24744954595887e2402274c6b109d1164e58a81488b2310e421f878c8b1f2f341b4458d8502080213cc44104f106360cc818c8b171104219874c81ef03dc0144589887610e44654587822200a22c2c7bf1695160e60c84410ea115fe03b817282eb15b403b817489ff13c427f415f833205c40af81448afb140c28280a48aef06640bb817116c6057c0a145738a06323c1c884e48ae309ec13f80a482eb0f0c1e38b5502e915b663f83de83830704362456996ea07fa2b2c23d0482158e05f828c8ac308145e9820088ab2b9c59d4009801211521aec00906b90ee600483b8811b0024046404580120112087c009021d14ce0048c868a630024526452b8012299a0b5c00902d514a60048bb08a4b002461d452180123002052c009014900a600480288a3f002457e4511964a12da280cbeb085d13fe2b586210a3113e656b8ac7084a291a27bc5a5017e0a2a26ec3171671136663e834b001e3724217439780120e5a1bac009195608641cb415d85ae0572141c00906ea087408784e882cf002403b8241182a09f4141817502ce0eb468e83450686136400d8aa289b3008c26bc21916a912b6064825b0519122e0eb84b088eb15246208c6a832b1214669419188fa34ca03fc19500fe0642237cb0712bd0d4620e835088c711f418e848b184628c2004c4630cf6256c332855b0cd21024004446b83ea2a22234c1e912c5119e15182a1144d0cfe19f8a8e88c7256c68a43b5876a28aa22ac397089f088c16f442b87862bfa055c0ab131e368c56e40ab815626044c343ff8186014a1fbc7a10edd058e0b1867682cf018c052416382ce05a40b189b887eb2b4c570832b15dd0fce45188ad088e225a1f8cc8308f50fbe02c805f13850f8656c851515590ee61e58dd2876b2af41f18ab8872f0f441e7802887273384051832887170a1409143898ab61ca41c484390e450e262ad8387878620aa1c2c04d033a033a1c1c8c307031bf4162880686ff2bec0ff437d863a1eba1bcc21b09cd0dd610e823e86cb336c49a435d80ca32921a3cb4d0c9220a20ecc053012e076219fc2a514590cf66a18441087e1cf219dc34d08a610ba194c0cd07790c7e03c836c85ff11f463c42f7843624ba17ac21b035d0bae70c84b685ab111c29942cf856a20fa166ccff0ff90aa61778c0a853b085c2744025804a03fa142c50509c903ae38f82e30e3902a605489f881d30a1438d80eb01d2208a142c7010dba03bc372427988721c6213bc7d3181d09d638986d5058a1cca131c787100e0b0437e425989921252129cdad10f5094640086f705821e02127c81f116d093606381fe848b0b8c5cb41358a7a04d200cc4870031053e066814e845b04c45984227872a1a12108c0591b7d083e33386b4841b10b469241f7964a327c1b64151997e229206ac1510b0e03520f8c039030e160a0f3c2fb06ca0c520e3c2d7012e2d5455080db1bc501064be8041158107160888140838713b449141c184de06fe1cf851a835313cc08c41a7999a0aba0c9c1d7035d063607c814a83132c941b44183864a2b82020c04115b1060624685c7020d05fe403884d0572230a0bcc179128213d44a1417989e213cc49f4153868e0c341b7414f871e149209ac48509ea1282096c47d19be367c518412789e2338c63d412389d61394133850e823317fc28b403f89e600fa086c0c90345042e6dc81dd04d20b62084c223035d041e149829c820b0b8460540f3836e183c2e285310919037e10582d481af0c146b340d181d203b439140b7895236ba059c027092a0c5a057cb8918f502862788616811f082c414408d81ba33f2045c45508f60e2c2004089863a1afc5a6408789ba174c168408583a62d42041c4eb04820e546454081946e07b40f2896c8097009c112822b04ce1422022c4ff17a9010e18e84a4808325f41988982807f11f463840379b9e2572017c3051a3100b6182833919e1005e273823d09da31ca009c0f51855004610e84ea801f0d2c275400d8eae110421e890880131a9c33440078dce0b8c37540058a0e143c1ca84ea80070d9403d4001800e) (ReplayFast.packedGroup 6 0x22203dc07b1a56091c41987770a8e0b1c2e985650fa6204c38c88510aee1b82409c07b10661ddc42987d390660f0c21f87e28aef03e420685768e33187438c42478aca01ec40982610cfe091c3b2851e848f159403d881304c2151c69587770cfe0f0c340864d0ad61f4c65e824710451f4e3e9851e9027159403d82610fef1f8c21f87768567026461b82ea84c334ac25e82b303a6248c10280c504c101ee03d87f7092d01ee2a38817107e1594374809500f51bee37d88048fef20fc1828547102e02541e086810c9a15ac2f785a70a8e1bb43fb881319e63402428c5471ad21f9a41fcbe5092d20b6634839683b710fc376407b83320f041e180f9081a0f1c0bb806100f6147c5a2872516aa072c30b41d583aa076a411c879086a228a3fbc7f70ff5206e13a84430dd9205e6a283c30dc120563c182c3100519fe33f82c30ce91fde40387f719e6200a409c89711263674437481183960422407c815100d202e16187b08fdf03fc0a547198326147a0a0c14b1a72050230ec2190a3d0ace25e89be84572d8459e822b04522c2c0518d6b05660ff417543fb87f60aba2f5c2230a3d140638c8547083600bc4198cd9092e159418885eb0fde0e6e1a589490022048c1cd85008107087404140a98c3a02a22b2c5470836336441985648bd712542a385eb097a106a2f5c4950bd6131c1f647f58236051a3f9c053018605122f5c02f0bd61fbc2b2831f86962524091828b071e0c7a3f7c5471a7610cc0a845eb981a15962a386810c9a15ac2f5817f1b3a36b20eacc5903aa15923eacbc302ed1f4e0eb81088ecb075c6c681928e2f2c9438b47638eca10e43b1474f8f12230c13887d08e7b1f4c3a784350e791f4e221843711b91afe35f843708821e4a3ddc16b06d919a61d386688e9b072c0e7874c8e6f0ea41d3873680031fbc3dd80008f7f04cc02043d385fa0f4a022c04509cd1eb601083171ae5128623e84a08f4b0e6c09147a18a2e162e1cf858a8f33218421c885c8f1f081c007478d83820c144af42f589da2522101c47f16c9073646b843f11ed04a60e682f4824b07341014121824204a409289f28243280c0908a1e8f1720f4171885a8ea334841b7437d81d61dbc1be89fc893f028c178448d88fa127c611848c86cb143c21c836519b61d42287c90f12250d2626184ae8097012c1a4428b812e0264287426184c20a2a3b7c84105c6217a3a4c04d033a0522382c0eb0882301a332c70511fe10dc3a4453b8a761992133c4eb04ce13923adcabb0eaf25ec1978ab88ea72adc4bd832d15711d4627989308e9b089400241a98a7a06a21a4c34909d51d16183830911911d0e3a181f303da297a3a1c96703ca25c2393c42513111c9626984948e471c8c1d283a90f1d1c8e3d28721874e1e3238fc07307791c6e5698aef0662264a38bc4fb1af50a26049809b0511001600284e68e2b2c9425384e48b8325fc562898484cf099c112456f92d229fc1978a7888d711ac0f481ed12ed11ae235897284e709cc15282a1145509ce5128a8c84931d6c2208914816302c412482730b8215bc5c88d928e1307d40f981ed14b91c1e27881188e0b1104219874e8e03028c17943f186122da203dc07b18260fc2370c70110e210dc39046dd8dba1c5c21987148dbb110421b88168d7f1c1c21987048ccb1c8c21b887e8b17183c3118c7b103632622b6c0f90ad916062c588fb086e1d0a29bc5370a72224a06bc5390cc900be017884b01ae16042a386dc81af035c354802f0a8e106c42085390a9219342ae861f02fe065441985ea8b03160435480d70d7e00bc2a38c0d0e3a110c12946bf87821afa06bc7470a8e035c1e086dd9a7610cc1e48cbe81af1aa401785810a8e210429c86e101ae1b7438e40d7881a0f0407c884101ae0f7a358cc0d1a051aa62a38d030cef1aa457545db8cee10fc21c88e28ba70194030809301362552147c4451a1d00be017828e8a7711042e9402f805e14ec15c871308820f043fc453b8e1200bc29d85810a8e1ac4203817f0bb615220cbc1971bc51c662a380948e131574358c7090d61176e3228b010c9a15ac2788a170bb6145a384c3c1005d1c0622184350e4d1bae375886d08762202375c439087e21ca374c0950abd1b9e24b830d00511ade1e186b6868f081c1a346e58fe610e43fa45d388661c9a2d7c09301360a2a017c02f07d9091e2788c6a8463091c11885ae805f00bc2e988330a76151c15c817f0bd61fec2778665890a02222e9c55d0cc900be29d8547005e174c370ca3b1a7500be15c802f0e261b761e18437197d1a9e23f8b688ccb00bc2a382b915d610f4389402f85721604353853b0a8e106c01785d30aba1524326861f0cc900be2a38a3b1a7603e4206802f07bd15b60cc8c2b081a15b235fc19901f210346ca46a78d4e1ac6358854715d51ac62a384391a751a9e2a386a715d51aa61e18d368d4f0ae41e18cae8ccb20cc3324671861a19c234fc3a90dd112664e08498895b30542568d408d2f0e94409424199720902068ccd701a21bba342c6c50a56347233dcd4f13ee06cc3d841c183823052210c845087220fa1afc4f11886332c210835f0a2d19de467843b12090b1637082c50f6119ce21e86f48cd30ea446f46178c2e147a332c7fb10060654403466188fa3532180c30106490636206818c86eb))))) (q (q (q (ReplayFast.packedGroup 6 0xac01285471a1a152432385f901ea04f43f18a3b061232f41ec84411b4a0a6c09f8712827b0f1467481d70a3d03d62a38487038e10fc3f1856d102d02a621d81c680eb00ac01281d30b1a00ac0e98b510056074c01284871a1a01d42b680a909662c9432a8cf0815300ac686807518c6121c2b681d3004a12c425983990d0215c4437864680eb3434015881700ea00941e28cf8805707042ae802b0ace07040158113080e1d2401280a90332318c0458511014902a601583c9078214ea015c1c10aba14dc0e08487015200ac40a856d0fc61524184846e805707040548c630332058408e8025045e121c0f0856d030601dc61580f50d02191c326860f0c3e15ac2cc8511091214ac09e8337005514ae6318ad3066f02cc29587ba8307070405484870ada217c34086470c1e257c2bb40a98a6e070401280a9105e1524323860f102a11f418e8c5b026211043f14131881a0f140c140a98a6e070408e8025045e121c0f0881706b604c403080670f5a35cc1b6840d060a0e7c4f6854901520cda098c8170a6e04c434086470c9a183c30f856b0b32180c244c4890612221438c88888c0734644af853b073622e22ccc6130a5b0c242484131804a070420683c5064a147c0e582f704020814283826f02620c142968d67188a22e2296c89518f6183c319889709e21462098c13107bd07062a381c1078214b461f456783aa2d42296c52d1a1a354c0e083c10dd514b60e0852d078209e2296cc6f0382044c01288171a1a0a045a882af039e0ecc1708da10a5914460e78642838331bc2a381c10fce069e4178537034d07062b381c10502305428880250a8e121c209831910be2b4a2c7cc270aef21dc21f88848383159c28881c10dd5159e13b85119a1a0a0401285059042080223ac43f038d00960128475090e15742a384d488eb009428283c108e9141601285038a8e20bc3f38539034f152422586450cae17f417081a688eb151c61f42798bb20b0c13c41d185c20ab20c8c2ad0c0612da012c0250aba121c2a384cd004a0644042820f0702074429a83c10b6228ec34086fb0c9a0f242b5853b002e214c2728217075614820e8c547010a1bb421f81bf878216c2012c1bf004a204c0a0c4390b6100960df81d10a8e121c686828118de11d40fd81cf0c9630542818599076606840a08025062e006c1b4450388ea06440e782a888eb2d440c841d18dd606fe1e081918322163c6a981d10a0611d40c8858f0702305413786811886193437d856b037e1392281c4750aba07442a3858f08ea0644340864d0ad6191c1078487099a0e040e987a10df61f9428285030a42217223ac58f0322151c438419183a2151c37681d1060e11d426081910b4d11d62a381d1060e121c266838103a60e9c29a812708ea15dc37d41d18ace163c6a984870a8e159c2c787d50f5a21c442d8077099a074c1c28c1503a21c4428887ba90e3354c2af485b83fa30523eac07701f2059c3ea45678b1e121c2b381d310b615b434086470c1e17e442f849118f621bc13f881d10e121be0e985f90c1e21bc0ff804d103a217c63d8871900a0a6c1ec888690df124442fc309060e21b242dc5470ace13042af419781f2065a2b3c547090e13342ae86eb0b1e121c2a384cd18de0a042ae83790ace20860e5851e8acf03e429b85671a320c140ff83df02720ac22b3c6810ace19121bcc51d06f2147a40ecc5d0afa1f922c7c5470b1e09d441081d31bae11042d847a189e21e82313c54704ea10f4409458f8c4e208440e881700eb14ec03a83cf03a61e345cc40758a76121c3d6807502d60d0c2c743858fca1414281807582d602942b88075070920862a38487099a157440ec2770c4f189c26081d3078a181c0328067013602745eb8cce8c0f0f140e98b990f1a181c177478d814609b466746278a8e121c266855d070d159e2fe8b010a6e22ac44a88b9172e112c18e82e1084e0faa0e0c5370a92191c326860f0ad6159c313881d12be10e418281c11061159e323860f0c8a1e3421c88a908fa309c14b85668f1b19342b586470c1e22143c68888903b20843c6881c8c27184c44245318046072c5a5422197b213ec4ff885b04420d1429844e598ba34741a284e510a701dc615885302e52176630851f04363502272c5210ae2085c63a435d86da1394275807306b90e2e1a5845306da01cc1c580a48f4b1c145c985328c631e94272413f80ee12b46a08c15185605cc10b821b19c2036c146863106d904f609e813f1855216e42d87048b1713c461087070b16196a274c0a3068a215c274485b82aa03d40b84857868a0e3c1b4485381b603f2388c10f19d63472382c50909ce088c01446dd9292365c63e45d7869625242be81228013055c004453390a614ca291c5d7197e148c15c84370e25148e2eb8523197d1afe36e82c30d7d175e1e185471a7600bc382881700221a0432384410bae1c443dc41e983d22b92382c3c3005e205c382871c8e23183c22087110cd621561eb80f28e3b0bd45ab4523886e1c7214ec523053a0eca429c22305b100461a5801090a30e7c6d4483f83962d42411c43f1105204e68d87fe8fa71fec15c88408e33362c1958a308c1711f4305861119ea309a2bbc4ed0fc90c6e18d84b68777031c1dd44df98be137a2b2c0a30715071e3bb887a82bb071c0ae40898a72) (q (ReplayFast.packedGroup 6 0xea456d873f11de01dc6788c77067223d428784da88c718142d083a900ee33c463b8339121a143c23f84da884f043c184803511110de60878309006a043c1008379084e206448187db11e20c740db854309e61232213c379075f221456d887c870f31dc274871f16710de6184888884030b240e982010abd053e0e9814e821f00d41a0810e853301dc102c127073e2e8a087c2c90abe043c1028299087222a41b0c463111d0a66164855f021e081421c8921126620c42a1847d12be0a645b44341879206e217cc43911510a6630a82990bf60f62102c1d30403360c0a7c4c3029d07de59281f706dd053e10084b119d212cc0a782f90311043e01a8205021d0c6e41f83b885f71b1468e82fb062d043e4448881021e2212102c55f098636040e98204859300d442f82c8860f0ea45644205856204e410242c9859200d418d85c30b360c1c01f431b89860edc24383190b862b34183c3a9074e21ca164c035004a239a03cc309060e1d1456d88c4806b00d42ae8035004a01e4206851f05ee20fc243855b0c0e141c0bc84cd15ed01e601280350782109c2ad848700f20f0c2ad84270e790aae1d48da88427084c17742818a3e072c30b82b2806b00d41c341bf881e360201ac2ab090e00d43ea817581f2103c28f8175043224ba01ac487006a0aac243855f05021414140823d06f2187407c8175196a07fc60281be8567072c6c681ae8557147c0e581af055a3014408801884cf0ea450241bf82720aaa087c3a9007d00d66988bab0a3d00960128667006900960128035037e099c34a867900c201946318817148631742d78235080e1a6c29c8309021d099e030840d0cf201946318817148616bc11a41bf806a1a8c0df822b88721a520dfc03502830f0c66a882a8143151c13a8441037d00d601a8547014203ce13a8441086e03cc2d840a1806a05042d880a1031b10cc1e482cc82830f04050c141006a0acc2d88433059a151c21f86ed004a0b1429a86810c8e06341158623004a0b143f882670df6043c23f820b060a13840508339075e0e02133c547004a0b1c1a5853104cd063642a818c8567009401a82c50282151c16386810c8e191458082b30aba0f0c1c0862919be195c6c285a68567183c2a382c7036e309c1e385a703a62d2a115c0190be20b8438e4141806a204c0a08035102610c4079c3c3059900d6079803507920f043f184331909073e40587608117044c20387490332022c05281cf16a103ce01a83c101e506e669e8d5681e7009434086470c1e17e404280f281131de42208702806b022401a882f004a1f8c29c85490c8e183c253852c831b1524323860f0bf208aa01ac089004a00d429b85490c8e183c2fc80f381e606e440140f381e60c241154035806a02240e986810c8e17e429a82b30ff228ec1848433088220141ec87fd0e2603940cc818c8567009434086470bf2183c11583090a6a1a043228b01004a1f040db8361110e1f9427681d10bb908ae2378490831b1f941e7895111b6064201ac089006a06320dcc7f90612257a0c6c0250a6e1524323818d03571f643ff418d8c1e03cc184866b173904c636e801881e7221460f87c0806b151c20981e103a634342608a9b14c61a04323860f0a8e104c012829f04ee00641158aa703562d7c2d485a3006a14d45ce8799021e03cc1058640806b2014372820b148231ec01a81b8821f1524323860f1a3219ac4024089811215740c64089821e20bc0448547090e13541c3813d02620c7440a410f804a02240878547090e063403cc51f039601442668201040a01345f382ac80a3103428f81cb078a2e641e1878d02d6072c158831b05662f9c03c81ff00a20d020c6c3870113043c0128547090e0f140c6855d011220bc29c84a706c232f4110881509a20c9418e8a7a8443088438b89fe811306342ae811d004a0a7c0f0845f0a6e1524323860f0112309c45483c304af10c444f40898a6e1524326861f0912200c3fd82c908fa0c7404485c90946095c5b989c4891306dc3e5847d0786122222fc3c5098233e20c6c0f9004a117c2818199031a2d8c0bb4503890e151c26a84a709ef0f0c22c8d61150d129e243867a891306dc14b87cb0f861f1c16a87c488bf0094686842781f210340cc818d0786147c1ef804d02be05dc0018019044613aa18dc19304ca2044177410f884e35142138025021e217c29b85490c8e183c2fc858f12be11bc310410f884e217c24383190fee009437586810c8e193430785f90bde124463d846f100a074c18d82050982074c0ff8199021e2e641588be7013202fc0bb81730266055c22f8a208637074c023804d066a15f418d410f83a6066410281ff17420aac3f284f702ee129c08787be88df06dc14d83d90f81109e6838025102e0cde0cc80f90b8e063217fc21b105906f60298daa80eb0ab415781d70b0d00ae0de8426804b00942a3802b058e060c03a854700560b1c01281830056151c2d38813169a191c30782ff0dda19342b582c7066e01dc2378d53070111be1d48cc30a350cde01586268307074c2b040758aba00ac2d3847d07022d34323864d0c1e187c2b5871912bd00ae012848700ea19fc0158183080e0f043f1830915a60c5c01383b883831fcc0a3418380ea151c3f3802b01eb0f0453a402b8056157403a8502805701d441785390cfe) (ReplayFast.packedGroup 6 0x10e43cd404f89aa29ca016c009058e00762ac8127005a0074049804f0012156c2e989cb00c9024e04d89d50551019604e8457090e008418b809300a60a2409b810f0266173418486bc809f00b42ad8140803b156c0938009005a024c0278061003a018c03280fd034605bc12b816303e61a22032c127005a02740048487078607342ac845b0136024c033806100ca174c131828d051e19bc51c8271046610945384127805a002433a402d8ab600b2024c7f905821bba016c559005a012400482c9040a220421f827710e601dc4568881027e0b544028ba306120e7c09342d5836a0b544554205801217642d9859100ee1e5409f8309040a1e8a164c3c305f201240048487059220aa17cc02d00120a1216ac851174500b62ac802c839b0b543be402d887210ec0248009039a222413b83a910da222409f888708fe13c4093802d09b507360048049039a10f4243838905930f04155c0f90555073621c843100120b2416a83c303990b563fe82c10de50b263be83c30ef10aae20785590a9a133c1e183df078e0f1428f81d717560ab43c682ef0c3a34a40cb828d18e907a629e84f30c1618d428c81ef03d107363ec82c10bc5060e3bc84390efd04c62ac84ce8093073402485590012060c09885910ec616cc15587951b0e10cc6a3879d09da13c44a487a2855710c421c83c90f2504c609882aa8307060c3bf82ab910206e45ce88ad061210fc1388ca310e613b427889491155060e1648131887210ec0dc8277173a22244368271055604c41d4888703060e1a164c2870ec610e42d98791123e0ea42258a6d177e29c2024c3c1001215641e181cd00921164143877f115a1f1c447889b04e2113453840498092103c0048559078607342188459050e29bc54083f312221f82024c55900910a3e39a87b080570b8401540498012073414782c904c60a141d480490bc90b2614284390ef10a3e0e6828f0012098c14283a9059201261318287058201243d8827114da36f44b142c988620f0c379428f80120a1421883c30ef9092612482858efe1ffc16086f48493092421e82578daa0b043894249887a1c0a0e6c009094d06ce3a883b683070c146164137890e0fdc0d981ef03e606d43d9844912f104ce53881f512d5043e53481f512c9040e081870908d22582081c1ef03ca07cc4b7401588322bd2004c0150012039e2ad803587820d02004c0150ab6039c00a8559001200d417c810f0872040a087c4391159040e184836081cf00542ad8009002a00d42ac8103078615640878133113622b4073888e826710c44468adb1145043e12b88a882072214444887d15b6220201ac4c3030500560128035111600540128298802b00542ae80250206230c01a88bd11162264184866110120a1430d41038012074c2c24035878200d2057c4f1015e154a01ac015006a157401288bd1132230c1e188a501cf113418e812c806b00240e98dd6802b009404f8025115e10c46af4009802a156c00480250d6900560048093013a00542ac83bd00ce01840108487006a0c5c1b5822b0d8210fc35c4035801200542ac88270d6d00560128009002a039c00480250d9e1b1c366868313aa11f4347829305aa1b2c1e1803481cf1b341e0803588721b0a00ac09d0136019c010806503a600542ac8d8309860c845eb84b4802b074c00a8b510982074c0108ce8802b074c5a886d10d9a02740498021090e0ef421886cb07861b0c18b841306120c1a004c10f0ab600540048035004a222c6bc8441087e1ccc43d819900ee29aa004c10f0aba002400a810f006a00942ad888b087e110443d8d790e66066400c83cf02ae2c1419d87a48013043c2ae801500122e6417482e103a634d408780850ab600d401280e70bee1104081838502d61a143ae82490e9614fc2c54103872e2b2a073c91711ee14fc07383850b162452073c8d315960cf41d381570e0e302448a4009821e15740128035021e156c04281d3002a2e6444582b105d23444004816b0866229408180090882039c09b870f036e1d2c22082e1026614fc2aa8d2d088a1364124413780320e2c68741338eba0a3c2aa40e7826e04cc4a8873280132b2c19e800900310056087855d002a0734012810f0ab6039c14cc3c91a95039e44c83090a7e039c40482850532186c330886885330a4c5b4847d1179039e41c886b01ce2502100c47d16d10736087855b006a080200ac10f0aba0094087855b1012009401a810f002a0d9c184855b010a0b2422083791252073449382990e950de6184853f10ce0a4c35388c08593009401a810f002a0d9c0e9810f010a156c01a802505920e140e642c9810a074c3f284ed06120a1432d853f03a2154a142c60f0bf21244078c29b07b1039e23e829316d10056087855b004a2024012810f0ab600d408e81e1053e039c44580150792156c0458664802b219c492829306122da4240848308fa00543f440e7804a043c2ad80851132009401a810f0ab6222c4338293004a00d4087855b0a7e04740f08487053e0c243538b69087e10cc2408483002a1f143f587d706960f3c142816b09b90056335860d0c2a16fc2fd8ca907b203c407382cb0d5e0052087c10f0ab20b240128ca6853b0a7468e42c9806a043c2ac8201804a222a087c31b0402043c164803506f2109c1848881060a118c23e8431087a))) (q (ReplayFast.packedGroup 6 0x19c401481cb1a3d04ce3e588b9199604cc17085f110c9058621988a3113e00ac446410783b60cda079c8170096002c0878c0d00a21a04326861f088214ec18f873101cb1cb431581950e5d01464448885005621f2025c043009e002445a8051009621d419b88228097002c00488910a72152432280e5001222444418433005622c40e9889d00962e6417082e90e3a3192025c89d112214e42a4864d0ad61f24025880110c604cc459404b8fca012c2768517073e137444e402b8a72152432285fd0c9a187c18e8cef09e60fa401584a481cb00241e1851f03960f9c44e405180121cac028844310e90146004872b00a2037e220888280a3002c00488910086151c027840d00a20f1445884cd064a0c7457040438016010c1e0818d0b61010e021800b0a8e002440f80950016151c06f86ed0d0219342b583810012207c2a382c71b3a31ac0e185a681bf010c0058009103e151c04a800b0a8e002440f82c701be16c420b810f01ca10cc16640e580160b141c085470d021914580864d0ad6187c3238623009e010c16381e1053e169c2798cef19be362c28c82e1088a062c1cf826f0be2039423d86fb03361d342b440df80160024606881e8087002c2a380f28017013c005855b0085002e06f800b009e05842ad8107066e22840e341078016013c0b0855b020e037c04a872503220eac1d888c303b6222c44c839f086622942eb8cbd0a7e1c1c17085f10eca0e5a0c8c04f02c2156c0058899020e037c0ed888b012a1c94461853f0e9e10cc4528671072e075c67482ad0f1a07a41778c6512921c5463e84a9032107a6222838b197a13c428c83bf0aa1076e07c8311151505860058161009d06a63bd87fb05821bc20b3cb5103ae0ee206fc167020e34ac005804f0ab61ccc06f800b009e041c2ad87330932060e18880d482cf002c02781070ab61ccc2ae80df0e66134c68580d482c3156c1634127907e1b9a005c04f0ab6010c005407f8dda0f04450404387820a64445400b824e041c13080430016013c2ad88c30ab622f42ad88990ab623ac2ad846102ce066409e8161023a078414f888b05960c742e584f30b3a10cc03f88a514b603b428341679116110439940ed8696003c3188565195a0acc1124043808634440274043809e156c00588991186222c45e84f30866229420b831d03b604f402180ed0dfd04f66d889fb02cd010e5718a150a0e0d2c09185b710ad002e027855d020e0984027855b020e002c606833710f6110c399400b809e156c45e8107118613cc44c853f181a21ec21a83a71b3a22940d4863505c218441e88043022e002a093c55d009d041e004804f01eb156c45b40e9882e03a408081790a0e2872072c135105203942d58b5e81cb023c414820905cd013e07280f5009e1f9a07ac04f020e03944568009114e025413b804f001203944538107115a02542638d0b16850396072818301ea04f2072c0e519b2049a072c0e50305069e219889c830704f4093818303d234ac0d341e9830604f400481b58f020b0c4004183824e013c0c1809504ee060c09e8c0d048d060e0048595024e117c0048595078604f429a85490c8a17f400488b111220f9444e41679a260da209ec04f02ce04f404a8d6483030ecc1b6416f81fe07020b3c107009e230a0b1c32715bd050625e8cf8827b013c09bc009116d04ce34086470c46174466884f1088a0532093c04f0abd043e25e8af919f1041e02785130abd013e08388c7020e013c2ac862e809f041c016804f081e15641e183c107e611643c388070f9e06c45404107805a002408788a70cba049c44081830ffe22a45ce8277037209c40d8853d09e6239431986350b7217142f686110472081c65583c910c2223c083831d00860f5c0f68334824f0024453804f078620ac6c48d6c821f043c016804f024e10e4289828703062e743fc8271036204cc2048a6e826719741d74127809e0f0c4158d891ad1043e0048431113a0f0c2f940e587820024423409b91aa242a032c3c100930124142404f805a0a140278049887201243bc404f805a0a1421883c3039900b612c80090be600241e18d70804b0024453843d0e5500761a786311059002600e80250d6a009400e880900ca1574032802d0136002400e8025090e013c2b6888b08ea0094004801d005a026c2438065009e15b444588c300ee10cc45283c9027e1ed465e853f08fe13fc5d1863b073e0a5c6d4409b80ca15740128009003a1ccc24388c309aa026c06ac4411115026e00e8025013607a406a88bc81bf110c0e340d5878204f2027cd7d090e0a1c3a7804e8137002400e80250f11019600e802510120354004801d0fce026c012810f01be32f40728065024e1ed41e48cc880cb183452081b5086201941e1879e824f00740128b01172e0b842f88cc881cb002400e87e7004a32f423f878910ce06d40c0843b01ca059c0e340df821e002400e87e701aa026c012843b0862071c452834b0539035600e802510120074087802501aa049c09740d58012007401687e7004a1f446be811d026632f421c843101aa1ed41e0809e81ab290430685bf160211fc5cb88670416060406f82e501aa16ea099c01d004a049e04f809b0012007401687e7021e00946be8487078210ec0e3822109a213da087c025001200746ac87e6813700742af40658f4e) (q (ReplayFast.packedGroup 6 0x46012801102ce010a008c00d0aba0074006855b001200b424a800d0ab600740218049010611d4006855b003a010c02780511382002400680250ab60074016800b061a004403a8cbd05c2332c0c1873280ff08640c9404f803a00342ad80430092020c21f81c7009e2704004800d004a156c00e802d0092020c21f81c700cb0c3403a87690eca0e5c5908053038a00a2027c025001a06742ad801d00860024016805308ee11e402781890081013e3b2807e8093002c28f81d7032618746c64043801200342ad801d005a1574392402d836a22da012c01d058e156c006c025001a1ba400e8043005a15342048064808700b401285590016007425d8043010a2032021c02d07820074024402d804a12540218025005a12e42af4043804a1974016c02d092a0092016c025001a0074044802d003a013c0058025001a156424b81d51a6a010c12f828d05de065c558837507a5010e60a823d04ca0bbc10c804317c9013e012800d003a013c044c09509a5013e2ac800b003a0754156402d804a0074163802d19ce24dc1ed8414805b00741638559001607542c24025805a003400e800b001206d44538251116e0aac2ca400d803a013c2ac80250019010e1878042804b00940278559003a1f9c60680a8810b125425d8088809f002c027808b03ae02140c9408b809e002c00e808983aa06bc042c2ad0432084a027c3b9009d020e3f1888a80ff0c34014811101ba0702027c01d004a013c03f89370a3e003203fc51f004a013c32e841280a3203c461404f8a3e1d0400e8025009e014424b403b80761f72028c30d0085013e00e8248801b09e4006404b8e6e1d52021c02902221d9c69a403b8b820cbc1988ac2803b00ec66c8009003a0f0444183c9034d00ee00e800b00760144025804f1066022c03d83810b4e010c6a083470df5013e041804b8076014400e855b01160e0c01d801d0ab601fc00e803b0ab6002c027883300a2012c2798043182a3504460826f040e146430c882880a30074028831b0141020e00e8009103e22d404288b1020a33ba028c01d0636020c028803a8107013c00e803b0ab60f0404183cd024d020e06a8274809f026c01d404385ee0ee201dc55f04b20074016c3c1001217ca015c64b0365007600e855d003a3364015801d0ab2002c004881f114e10e421d843d110621d43ea872a8057007466c801d0ab204da00ec1e1001608bc0278833003a14dc02185490c8e193432286230c3e15ac580802d0056225444984ef026a300c01d835e805b002c016804f1066022400e807b181a2224220816101061cc2015c02d001602240278833003a14dc03d8c0d0a92193430f804300562214220816101ca020e0cc8077002605cc0a9802902ae0aca021c02d0016013c00e807b181a022441982f7092e0c340148013073614ea00ec0890ab6013c419801d1132156c0bc85070ab622f424b89251a260c7453e880911820a5c2428bf4803b010c01680890ab6002c027883305ee125c0418acb003a0c4a041c30d0052004c1cd86648027066400940118022020a044c55f04b2013e044804f0012220c21f887481130224016800b009e15b400485e08113013c0048589001222d4027800b005a03441db81970112002444888a70cd2023c0e9881d001214fc2258403087623a2068c009009e1ce2047c891099a22c418e8add185e0f0c579844711390226027802d081e00241e183b7116a11642cb866915d9013e047800b009e01dc0fb855b0112074c25b84ed013636145ab409b801203d2047c0090086037c3954089801222d44588891001200ac45b404f801222d4005804f10e200244488009114e002c027802d02ea053c225853f00120ea421c809a809f00242c180438502002a016c02d0016010c419855b009e01ec02583830dda226449284f3074e145c59b8635088a113430888a51962230417b882c80a3156c40d404f805a010c2ad800b1066012c1c1804f027a305413784f3181a105c028850715c60c7444c8c430df50146272847910a5013e01680430ab6002c6068101082e20cc025838309e6013c07485070df6035c50e80d10ff5013e419839b0cca0b3421985b08097169c45e4043805a00242ad824e805b00b42af400b8012013c00585470086012c203811300a206d403d8167181a0f34392809502dd0146027804b008620fc089840700a20664046814480a3205c027804b00860f041e48009079a049c04585808097013c2ae800b0096073c407882f0a72010c02785490c9a15ac0288777074e10fc28d87e304e20cdc221870280a3002c0258009036a010c0278089020e20bc3f1880f0a72151c2a48645160219342b586470c4617440e78009036a00ac40a8433190a014465e84f119a23084472844505c21db40a685f10ee9014602884948113002c025880f105e14e42a38549039e00240da8c0d0d7e022427684f1129232f2044c64d0ad62394044405192921c7425481d08097013c2ae804b0016091c005804f0086012c07981070d02043c028816101da04cc402864d0c3e191c311853719660b842f8808f112e32c441b408f8fe2200c04787b08267002c025810f008603cc027810700a2058407686810c8a2c04326856b0c3e14dc0998897117632c445f4133833204cc66f8cef09e6236422282e10a320e7c1e8847b04de) (ReplayFast.packedGroup 6 0xbc42a789bc80bf04cc02f82d718ea0024247405f904a05540a6818f02661a142ac805706c6063460a405780ae017c02c805d06da276c1f782830432085406f85f513c227ac589854f13d1063e1e18012829b1a8403b810e82671a84087c43b0d21041600980090a8e19da080c10f0ab206440a68101056e201c099810f0326200421c87f9075215040c788031b02130c20287fb089604120c9c83310062b6c13387fb08920f243fe4191829a040415b85ce831f13cc01d8354829b040415b8c29021d040608e818f021e041c0808009029a130c424418f821e156c0048845023a04040878133099600244268adb006a2102099c009023a04ca0a8c09b02a220d20c6c0cd036506266ea802883072094097417f87922bfa035c06b1a261c6a08bc2a1022d05d64a9899107c6260a068c0d1000905be16c865109cd005e00b83de82cf0024167407982fa01e20b0c0091789011662e804482bb00246d64153801226320a8c009196d053e0048cdc829b002468b41418012149a09fc6b7002504de0048150816307ac05841358efe00246dd8844815309f405441339a2e2f1415d87ec820b041459b880509da15cc1a48509064104c627986610c6e145a095c00904a504a62ae8012824f1314042411783761dac3af81b70ee5044e11e821900510446004884e821f0474027410d81ae00244c680d70ffd040606b800902022112083c0090fd9040602780d700260404218843b001220f44218841089614fc2ac884d0752041459b82f5109504161d48402820310142a640f5885a2bfa079c54701db00240bf40e982621342072c0e50f5502de47680528107020c13482f08107106c05b80831b7203a404184231b720b62074c7cd047a1d82041c41b016e03a404140b784ba15642b18185050d020e07680b701ea24dc5b18243010502de6dc8a83016e2a1407980f583ba025c02940f394de2a0c25f8b630486277458a8a7f0a2a1f3a076c97703de25a2074c04703ea07cc5378bd104ba2a0c2558b810add039627984f10f51037e16b8ab481bb18e432985bc81b7138c585409f883a0d6203cc0b5031d005e06e80fa8027004c00b80db053e00bc2ac809e802709dc009822f002e04bc3cc863f01b60a5413b8013045e005c0978d7f00f2021a00bc6eb002608bc13b80df002e06e206fc1b901b61bac06a879881b700242104087841613c416880870baa14bc3318c2081ab252427680d48027036c21c80130141036e009802b80122baa009c0131739005e36e812e802706e42ac8277002e1bac0158559037209dc375801700ee018c09f8d41182a0904009825b0a52009c6708317169d00ae0ab84ad0afd005e01580170b8501e61718798805700ac13b401784ee005c015c07700f200ac0318bcc80f3018c17d401781b6005c28383650012176c2f385e90b360edc2a08291090a0f242cd82590b120c6403c8da7159e0ea41f888c881b7130c41980170012037c06d8cb5096212cc1cc8c8881b709dc1ba820704ee111406d85db0b12170c10185e681b7055c06d40df9ab6272c1cb4017801209644e580df088a039400784e70b86179c27685410aa2197c2b5801681cb086c1cb40df81be04a441640df81be039417f823c81cb272c13b826f04fe03941a589490bae0e3c68e40e58b12170c2f385e90b36150414884f308fa2f3a06fc44501be0d2c31840df8b12170c2f385e90b361504148847d19be18f432d40db982a192c29483431606347206ac54105c6154c32d85d10f1e2822031cd4101aa30ac2bf80db00c6037c60a825b01aa15fc0318495181a014403b83c9085a2f7c68e87bb19c2132442984130012330206fc497061a135c01440d581aa096424a84c50959035600480d503321ac206ac0d501af156c02740d5821a3052068c5a5047902ae10c8223003102a610a823e8147087400240a1801234ea04dc0090e8d025600487d31131024e0e48d54811f119c19f406d883a116201dc4f30a822c043048cc505421282008c00911d900360068009081e0f1c1e08d8107fe1fd2006c08f0126130c25f83c1078600341ef840b00da2c8c0088457007607340d484470509024e1e283c10642156c591400d8782023c26183db07fe002468b800d0dc5023e2a6855b16460f141e083db19d23864257826b1ade2c8c70c84af033e13ec676800b0155022e2ac8084811300241f640858012106a041c4a713ee20040d887c880eb10041e48b2c80cb03e40274061825e08a2028c5590129013e00482be8093002413d40438dba00b61a58c7d08da0d72012c833001e25241a5839b042e2f8468e402181f206640bb401d81f22a2a009c0a3175900465918cec801b04ac0708116801736cc0bb400980220024049800a8013002c006855b00260024352802102820044006801d0016156c35a806700c214dc34d86950a9219342f7843f0d2631b41b7839f060a0ccc355401d8016002435283c30d92318c37040138cfe1ad2006c00d001608ac351400d8016003436486b700150046005820f0ab636444e5882a801b002c00486a48017002c0068025003a00440cc8013080e0f240898dab037a164c5b180c51a1e05cc11f815d07f5004e00680250ab600740058011001200b40218049010611d40cc8077002605cc02782dd02ae0f4c586820d19e1013e0cc8065092d)))) (q (q (ReplayFast.packedGroup 6 0x88c069816f189a011428e8073020e0052033c9d50a3d0126038855f0032275409785eb17b1006e0098019025e043c09f801a805300a411184e709d60e541a8401b8126022422780f71849000e04989d500ce022c024855d0032000c03b82db05be35dc2928b41140e006459e820705c205542ae809505d6006a04ac03f164d000e04580490032022416f8d7706a6087c0558b410a4205440b98003092d012600c815700ee0ce40ad8391072a0b6c3cb80f11aee0b846b586250091022e00c812f00cf0224227809500510066033801900e3003c079401b81e2054402481410a7a23ca00cc01b0126157c00c82da8037157c00d810e80cf019c03184350255019e04589d50126019c2af815708e205cc03880a5042a0b7a033c09300ee02540338303031101de04981368037156400c8bff0036275403b80a90301059e4ca872712b10586476849f0779057e20e8b54826f10bc09b415d869604da0adc34d026d055e229813682ab114409b409382ae04da03fc1ad012501a603f806881070024041402f85fa00ba0a6c1e31bc1024e0e580928297040437e40d398ba1c1205ac337009d026e05a809b086e00fa05ac0d30882026a042c293052202d200cc0191a5e0212087c41d021d0066132800905e1003e00780188283003c0bc4127801e363a088c00f06ad043e007892c820b003c43340f3801e2022078c00f118103be007884e81ab003c3e840b5801e20ea04dc00f0e6502561e88136811b043c0884079816a01e203dc3c9026d003e004800e80870d1427e83ad073900fe1e1813680330064027803f0ada028201fc01907aa00fc057847305f500fe00c807b0282013c6318199007e15fc2da807702ae010c1d5816b0ae234fa021c16d1a1d00fe2ae80ed116e04ac185803f02560f5418c83a7159100fe03d8019028222dc095830b0aba03b4004804f073e00fc02485f707aa010c1dd8319093e0e341c78ad08087318c0cc814b011a3302016c433087e04dc06a812a803301ec02788b70086103400c80a1087e10cc095802d026d010e00480430332318c0b88145186600640b780ab167e049a021c0f90142025409b843f0032010c095409581f2019203dc009009e22dc2ae80ed00f6026c05082ed1b1e0252057c43f0255026e1e1814c812b0f5445b8309156e10cc18b8089879e04da03dc0091b1e103420380a110b210fc184812b015e10cc427813710ce03544604069843206bc49781d4805f0f7418b40258f6e03bc3ef40218da61b5c36c86db05221514100401d812a156c447801d086204da00ec88f08720f0c069400f803a1404017801d00f60074606801d0d52022400787ed0a8e028422084330e2604dc01680d50fe1003e0798105073e14d42a486470bf200942dc82b90f7200842a3834b001e2ce41b68207060a01a411d80f101410096012809a820b14d42a4864d0ad6145c27689490043008409b409b826e151c032c4330141007600e83c30136041400e8523005e151c0698309009e066421f86810c8e183c2fc815d00861c742ab866b0f7a33ec1ec401d826e0074010c43301a5007604d85230a8e019404d81050a4600bc2a3804f081a00840cc801d18c615b40f3865902e213ac28f847b044610a209cc047084504de09b81390a9612540aa4139826e05542a684c90271055609b81550ab6226c1d48bfa82ab056c0aa88a282b7056c08086f282b722740ad889f027204dc0df855b1a92034a0adc13102b622341e080d282b70c2401f41558ab204da0a6c0f902bd04e6023877c8267008c111844f001e056a093c3cb0a65043e27a810e822324e4278893a821f13cc49e408f811e1ffa083c0f909bd038e0398b4702e5036606c87ee81c3011c0b040df808e1b7a045c00901be022c41985de81bf131c09340dd8822004a069c0a10103156c009407982fa092c03c859f0101015e02b80dc816f015c06940ad80ae07c2051c0570c9d024602b89468103015c048405d80ae15ea023c1e1010a017405182bb0dc6020420780470012078404140818146017415e88090ab60202047c3a90d2d011e02381e1001202dc051805d015a201c15e8809008e00242ad87ff0752127c47683bd0e85011e0f080470109020605181aa808f011c040805d0a9609ca040c1e1014602043ff80e1001210e43fc83c1023502062ad8084808f017402382a103ca02b40f089cf010229dc12f89e4808f023c0238a36811f017415d80a303c200244ba86e3010a331c2ad87fb0ffe112c54f80d1011e04e454d40d1893e1172056c05d01460af4684405d80ba156c0f0808480bb0174082811080bb017408340a38146017605680d108620172068c0ad08720f0c0b340ad83c2156c09a40a383c2050202fca810536286202ec00910860ad43fe405b8a0e2e4c13680a30e01016610e80d080af19f402b800905721a1a02bc05700b210f433640598d66156c35040578d66156c02b8059025e1a8402d869d0086043a02dc4310d410166004805b0d1a1a8434382d30baa198c21882450d3a0f2434c4057831e015c0a6805907de038c5aa405980ae053402c8c9b0421016602b818f015a301464d805d029a016c02c8d2680bb063c02b814d0e1a10a41f74057831e0534099855900ae1c340a6818f0266156402b805b00b2017402f89bb138e085411389c90012) (q (ReplayFast.packedGroup 6 0x92c0c38a5500ba23e42ba835b00de293a00ac00505c2003c00b8015023a00b200ac001018a02ec011800d018e0014013800f05c2005c00180ff0056007c19580a700320c5c03380930029007e51789e7142a2ab401c811f02d201e439883a30e51005e013801f0119005600a89f5136e28bc00b8a28802b00e40108a89141a276400a8a92804305f412a82a70042279c50a862d074202da010c2a704aa05f41bb80ad012202dc5b3831d1416053450840199592284c5608aab14aa278c00bc03d002b0ddc0b4807880232ae455d832b156d00160028001018e0224007800b808e02ca002c001018e0224007800301760034013802300ce013418b80fd00160dc40ac81650009000e01f80010006004400a80f900aa026c24a40158022000405d80c7000630440078dcb009a0224047804700a2053a008c0010176031c0018c11001a003c0bb842b02ca0224002c04b074a0ea439d40038132009c00080c700062eac05d836d013e003400783c114b2031404b802b002205dc1218133002a139c00284a9035d00563b480f5004e026419080010176003401181ad01b612dc15684cf02360df402683b50242273436b401187ba000a003c10102961b8c1d481528007026400080c7001a003c1e08a590176008c1ef837100061da40af8173002e08b402682af0029000e06280bb0486007c0038029000617fc11681ad0561000602780010022088c00c8097000900460278021002200044128063005e003400780648043004400c800100c60f04006802300d2330408d806b01f6005c01f868b060a1b8c21b802080d72094001406980560064267802f039607fa032c12f181a0edc03e4063809e000400c80630056133c017807f03fd018e24b801f004600ac04d802f000200640068099004e23e403183b106c6044c091812f00c1018e01588f901360034031806181b20382017c0010132009c00c8323019a02fc020802f129e019c0278d63050d00be0278001005e0a1c03488ed104900be0668099004e00641918041017e00ac000809b03f22eac0848d2306d9001e04b80230f2e35546e2822300c100060158009001e0034017809b015200041e08cc10046046c04b82f30132009c00c832308ba00dc00380b48003026401380190646253c0208001001e01941db40018132009c00c83230082030404b82f30ea60034011815901fe0004075402f81320034007802f00d6117400a406b80d602640138019064600bc020800f004600341e0807511f2045406c8063809e018c0398287019d00be00780190132008c0138323001a030401783c100ea045406c817302be01ea017c023001a046c017406b81d2006600c80cb01a6075c02780bd00d635aa069c01903ae0ab2065c01903ae0ab400c81d7004e0264667804f017b02646e881090ed101ae1fe82b08033009c04c80190642003401583fd014a00be01b814901bd006601580a1014a003400c894f005e0f046e0814301c1006602080cd0182090c02080c1019a00ac05288ed0ea6006421187bd08d636e411a4019814a013c04b8019096e36e46aa40198132025c25481090a1900360068027003232740154019804e0264006832107820c8c027806b017a032c06180c9003212ac050894f001e0dc404481030e4500660138099001a0c841e0832300d6032c06180230962122c6dc849507f223b416c84e7129e01ec0af8c5300310036015800f001a013c03580090186032c064809703ba040c04480b38f0e0ea409a400d8196030c02080bd0142253c017800c80d7032c0618027013202cc1e083210082034c035809b062a02a405e828b06da002406180c901320dfc01384e71a4502ce06580c3019202640138067129e010419180a50249019603380d5129e0ef403280e3016601fc64d40678136019a06ac0d5001e0eda06ac3ab0025034e05286ba816b0ed400e40b3877a0ca41264003883e000a006c00d000502be49b80028157360400140a98996000a052c4c30005028625d8002813713240014095881e000a049c00300a6025c0ec81dd0976253a046c5330305022600180870112103c06e40898006013c0238009011236043b887870106150454b82a102322aec38384ed11da127c3c2852509cd02260048045078201dc00e8ad9063a21240468a9701122bba046c3c100120a946e08a3481130224004810115f607ec0fc8aa5131629fc1188aae8117039c0014089809e011c00487830ee21e1c04184f3152e2bc415086511575021e06b810d0862021601f801281030234184850e80ef0f04180400180021ebc196868880e314f429f889280cf02cc249406594920eda00cc16709f20cc400c405187521c82027c55900050126023800f0efd01160408002808705fc3cb402d820219cc36a401585da0052015c54d0005003e2ad8003801e000c6068003025610d401f400f813603cc007802b000610c401f40038136002400180a1025203cc0428105024e010c07680ef01aa021c01680f0808703cc0578063001e04a42af401b8862057200cca4b15e6109457440158272354409a40038006019400a801900a2157c05a801500a2157c0ed804e802b01c400a801a8053008c0138028802b00540508433000500561e080710abe000c00c812f00da012409e804300e2000c088806d0abe006409780670046) (ReplayFast.packedGroup 5 0x1e007804f015622ec0018089115a00d44fd801d177e0062001c08b0012000400280ab009e000c0078007001a22b400d8015003a11340424015825a229a006c00700e20e7c1d4801d063a112c008800d109a22d415082a308fa128c30083ea8023127c0688162801b00446178d50800702ac027800f0006006c003c8bb075222a2001c1e1009e02ac0028009060a00040078d1314ae000c0038cc117be2b82001c00315c6003456f84651152229c456884512be00ec306400d96923072001caad073e0dec1f088ad0d5a119402b8adf01a22ae2000c00f0026000c05580770782000404e8009093e007c28f803f001e00742d6806d063a0ed400b89fc800702ac03b8001009e002424f8ab90006022458e838f15be153c5714003805602ac03b80090002007c24f8ab902020f041b98003001e2c8c07c8147007e07f40fd806d0019000e00785ac8003003c055804500ee0f040048001009e33b422e808900062b7c00a803e8007007c03b83c1065e006c00e800302ea04ec01f844d00bd007e1e08dc080370c7400e4019863a112c56f40038ffe0ea441b40018012013c001800f19da022465d819f01560f0400081df00322dc422a4001804e0c8c0004019804209cc080869f0295000e022800f0012006c65d801901560c9c027801f000603240618ddc803f299422e803f16ea1d6c6cd844d0edd006e00d800f0012007c010c8ed0345007e4ea851f002e0b6410f85208037003c0cf4019809e003c6764015889a0072006c27315be2a4c5178aad142a062c12a80b9016d001604d802a800300340008005129e019c00a810b093e14940d740158002019c029800f002e0684030400d800a253c000806700a60224176804708461d5a002c00100820fd4029806703f60224002810905da00440078d75074a1e2c00d8368800b01041fa808903f602a40fe8507000a192456a8ac11522127445d40058a0e0cac0408ae28003013c0048001018e02240068001017600140018019003e00540068001017600140018019003e009c0158099064602940a28054803f008c08d817700850066011800f01fe23b400b4015802a0004063801911da004200cc0150032008c0008005004e003c0158003017603140538099012e069418b88f9090e019c050835b00aa024c08e8109035e142c10c812f01fe009401089e7003e29e2012ca111552277c0b4803117f215e4522402186ee00844f789d713b226dc24e817b0145008600f8a8514c2282c24e85150eb1007e11b80330f8e078c38583a9004a283200cc00d11da294a00ac0150006000405d80c5001a029c52b8a511446274c01e832b06ee))) (q (ReplayFast.packedGroup 3 0x4211849f0132003c0458001003a04d4005844b01122c6c55e40038002013c0078003001e013c24d8007045e022c0008101003a0124005844b01122c545df8991153202c455940078002001c0048db9047a09740278562800f00240008184800b003c02780010015000e1c9800b01110006004808b0006022400080ab009e00740078161177e0014454884908962bd455e810105421be454c81fb198100160018089009e003c00e80ab13f6001c18e84f3002a00340024015800e007418e84f3009e000c044800f015627ec0008a3f001b031c1de838f15c5001600e80070006000400280ab198200dc37c81310ded) (q (ReplayFast.packedGroup 2 0xc0458001009e02bc004800f026a058400e844b177e020c55e8a99022e2a02002c0050111000e004804f0002000c005800701160074023878709e60c9c18e8ae300b6141c55c80590845002e0238782800f00040238003000e127c005804f17fe141c072804700022afc54e800d85421dc2005c04f008e) (ReplayFast.packedGroup 1 0xf0026000404a808680030014001808b00120004007801d00160c7402389fb026a112c0418011157200345494003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22242 : (runProg 6 (evenMask 217) (s22242,get4 s22242 0) p22242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h63 h64 h66 h79 h82 h94 h96 h100 h105 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u41 := (R u105 Z2083 105)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u105 Z2952 105) 121)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u125 := (R u121 (R u105 Z2959 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have u90 := (R (R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94) u122 122)
  have good : Claims4 f s22242 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z7068 u82 82),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R Z2240 u123 123),Z3721⟩,⟨⟨(R u7 Z305 7),(R (R Z5610 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1221,(R (R Z7561 u44 44) u82 82),Z1221,Z1221⟩,(R u57 Z2515 57),(R Z4292 u90 90)⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z5768,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,(R u105 (R u65 Z1700 65) 105),Z2858,Z4866⟩,⟨⟨(R u7 Z716 7),(R Z6861 u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1993 7),Z3386,(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5379 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1064,Z7197,Z1064,Z1064⟩,(R u46 Z2299 46),Z3801⟩,⟨⟨(R u71 Z329 71),(R (R Z5628 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1346 28),(R Z7639 u44 44),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2635 u52 52),(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R u28 Z549 28),Z5799,(R u28 Z549 28),(R u28 Z549 28)⟩,(R Z1813 u100 100),Z2911,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z6889,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,(R u36 Z2031 36),Z3473,Z5172⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5434 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z7308 u82 82),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,(R u62 (R u46 Z2367 46) 62),Z3840⟩,⟨⟨(R u71 Z364 71),(R (R Z5648 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1408 28),(R Z7799 u44 44),(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2699,Z4564⟩,⟨⟨(R Z593 u92 92),Z5866,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1898,(R u63 (R u57 Z3031 57) 63),Z5014⟩,⟨⟨Z940,Z6925,Z940,Z940⟩,(R u121 (R u105 Z2112 105) 121),Z3547,(R (R Z5237 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5514 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z7497 u44 44) u82 82),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2454,Z3885⟩,⟨⟨(R u105 (R u65 Z428 65) 105),Z5733,(R u105 (R u65 Z428 65) 105),(R u105 (R u65 Z428 65) 105)⟩,⟨Z1553,(R (R Z7828 u44 44) u52 52),Z1553,Z1553⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4771 u32 32) u96 96)⟩,⟨⟨Z652,(R Z6793 u82 82),Z652,Z652⟩,(R u46 Z1942 46),Z3318,(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z970,Z7003,Z970,Z970⟩,Z2189,Z3642,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1027,(R Z7078 u44 44),Z1027,Z1027⟩,Z2278,Z3757⟩,⟨⟨(R u7 Z312 7),(R (R Z5614 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1231,(R Z7584 u44 44),Z1231,Z1231⟩,Z2570,Z4330⟩,⟨⟨Z514,Z5772,Z514,Z514⟩,(R u36 Z1726 36),(R Z2873 u127 127),Z4914⟩,⟨⟨(R u7 Z723 7),(R Z6872 u52 52),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2007 71),Z3422,(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z5390 u90 90),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1073,(R Z7244 u44 44),Z1073,Z1073⟩,(R u105 Z2334 105),Z3809⟩,⟨⟨(R u7 Z335 7),(R (R Z5633 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,(R Z7701 u44 44),Z1384,Z1384⟩,Z2646,(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R u28 Z558 28),Z5814,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1817,(R u128 Z2922 128),(R (R Z4984 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),Z6894,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u36 Z2047 36),Z3500,Z5183⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5438 u32 32) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u7 Z1135 7),Z7387,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u63 Z2404 63),Z3860⟩,⟨⟨(R u71 Z368 71),Z5710,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z7808 u44 44),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2707,Z4624⟩,⟨⟨(R Z597 u92 92),Z6716,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1903,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5019⟩,⟨⟨Z944,Z6931,Z944,Z944⟩,(R u121 (R u105 Z2121 105) 121),Z3581,(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z5579,Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z7514 u82 82),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u128 Z2486 128),Z4022⟩,⟨⟨Z452,Z5739,Z452,Z452⟩,⟨Z1590,(R Z7835 u52 52),Z1590,Z1590⟩,(R (R Z2769 u118 118) u125 125),Z4806⟩,⟨⟨Z663,(R (R Z6802 u44 44) u82 82),Z663,Z663⟩,(R (R Z1971 u110 110) u118 118),Z3326,Z5071⟩,⟨⟨(R u28 Z975 28),Z7024,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z2213 u41 41) u44 44),Z3649,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5368 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R Z7124 u44 44),Z1049,Z1049⟩,Z2287,Z3778⟩,⟨⟨(R u7 Z317 7),(R (R Z5619 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z7608 u44 44),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z522,Z5781,Z522,Z522⟩,Z1755,(R Z2877 u127 127),(R Z4937 u90 90)⟩,⟨⟨(R Z781 u32 32),(R Z6878 u44 44),(R Z781 u32 32),(R Z781 u32 32)⟩,(R u71 Z2016 71),Z3428,Z5148⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5400 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z7275,Z1077,Z1077⟩,(R u62 (R u46 Z2351 46) 62),Z3826⟩,⟨⟨(R u7 Z340 7),(R (R Z5638 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z7726,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,(R (R Z2661 u113 113) u123 123),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z574,Z5843,Z574,Z574⟩,(R u36 Z1831 36),(R u57 Z2946 57),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z875,Z6898,Z875,Z875⟩,Z2071,Z3506,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z5454,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u7 Z1143 7),(R Z7440 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2428,Z3866⟩,⟨⟨Z387,Z5714,Z387,Z387⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7812 u44 44),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2716 u100 100),Z4724⟩,⟨⟨Z621,Z6759,Z621,Z621⟩,Z1919,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5036⟩,⟨⟨Z950,Z6939,Z950,Z950⟩,(R u121 (R u105 Z2128 105) 121),Z3591,(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,(R (R Z5600 u32 32) u96 96),Z287,Z287⟩,⟨Z1195,(R Z7519 u82 82),Z1195,Z1195⟩,(R u128 Z2490 128),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z460,Z5754,Z460,Z460⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z7845 u44 44),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u63 Z2827 63),(R (R Z4829 u32 32) u96 96)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6813,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R Z1976 u110 110) u118 118),Z3355,(R (R Z5089 u32 32) u96 96)⟩,⟨⟨Z982,Z7038,Z982,Z982⟩,(R u105 Z2219 105),Z3658,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5375 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R Z7167 u44 44),Z1054,Z1054⟩,(R Z2293 u100 100),Z3784⟩,⟨⟨(R u71 Z322 71),(R (R Z5623 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1291 28),(R Z7627 u44 44),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R Z544 u79 79),Z5790,(R Z544 u79 79),(R Z544 u79 79)⟩,(R (R Z1764 u66 66) u100 100),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4945 u90 90)⟩,⟨⟨Z797,Z6885,Z797,Z797⟩,(R u71 Z2022 71),Z3449,Z5154⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5415 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7298,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u62 (R u46 Z2360 46) 62),Z3830⟩,⟨⟨(R u7 Z344 7),(R (R Z5643 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1398 28),(R Z7778 u44 44),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2693,Z4528⟩,⟨⟨Z581,Z5853,Z581,Z581⟩,Z1871,(R u57 Z3021 57),Z5006⟩,⟨⟨Z885,(R Z6918 u82 82),Z885,Z885⟩,(R Z2078 u100 100),Z3528,(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5479,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z7472 u52 52),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2450 u79 79) u127 127),Z3881⟩,⟨⟨(R u65 Z415 65),Z5725,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z7823 u44 44),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2735,Z4745⟩,⟨⟨(R Z646 u79 79),(R Z6777 u52 52),(R Z646 u79 79),(R Z646 u79 79)⟩,Z1923,(R u128 (R u126 Z3301 126) 128),Z5048⟩,⟨⟨Z964,(R Z6967 u44 44),Z964,Z964⟩,(R (R (R Z2160 u41 41) u44 44) u58 58),Z3609,Z5268⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z5605 u32 32) u96 96),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1207 u32 32),(R (R Z7548 u44 44) u82 82),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u128 Z2500 128),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z479,Z5761,Z479,Z479⟩,(R u65 Z1689 65),Z2848,(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R u7 Z707 7),Z6836,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1986 7),Z3376,(R (R Z5117 u32 32) u96 96)⟩,⟨⟨Z1003,Z7059,Z1003,Z1003⟩,(R u105 Z2226 105),Z3708,(R (R (R Z5342 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1019 u82 82),Z7073,(R Z1019 u82 82),(R Z1019 u82 82)⟩,Z2269,Z3722⟩,⟨⟨(R u7 Z306 7),(R (R Z5611 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1224,(R (R (R Z7562 u44 44) u52 52) u82 82),Z1224,Z1224⟩,(R u57 Z2516 57),(R Z4308 u90 90)⟩,⟨⟨Z493,Z5769,Z493,Z493⟩,(R u105 (R u65 Z1703 65) 105),Z2863,(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u7 Z719 7),(R Z6865 u44 44),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1995 7),Z3388,(R (R Z5122 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5380 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,(R Z7198 u44 44),Z1067,Z1067⟩,(R u46 Z2304 46),Z3803⟩,⟨⟨(R u71 Z332 71),(R (R Z5629 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1347 28),(R Z7656 u44 44),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2637 u52 52),(R (R Z4444 u32 32) u96 96)⟩,⟨⟨Z551,Z5800,Z551,Z551⟩,(R Z1814 u100 100),(R u128 Z2912 128),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6890,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z2038,Z3489,Z5174⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5435 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z7309 u82 82),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,(R u62 (R u46 Z2368 46) 62),Z3854⟩,⟨⟨(R u71 Z365 71),(R (R Z5650 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1409 28),Z7800,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2701,Z4584⟩,⟨⟨Z594,Z5869,Z594,Z594⟩,Z1899,(R u57 Z3032 57),Z5015⟩,⟨⟨Z941,Z6926,Z941,Z941⟩,(R u121 (R u105 Z2115 105) 121),Z3550,(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5515 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z7499 u52 52) u82 82),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u46 Z2458 46),Z3886⟩,⟨⟨(R u105 (R u65 Z431 65) 105),Z5734,(R u105 (R u65 Z431 65) 105),(R u105 (R u65 Z431 65) 105)⟩,⟨(R u63 Z1566 63),(R Z7829 u44 44),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2761,(R (R (R Z4786 u32 32) u90 90) u96 96)⟩,⟨⟨Z653,(R Z6795 u82 82),Z653,Z653⟩,Z1951,Z3321,Z5063⟩,⟨⟨Z971,(R Z7012 u44 44),Z971,Z971⟩,Z2207,Z3644,Z5281⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5363 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,(R (R Z7091 u44 44) u82 82),Z1032,Z1032⟩,Z2280,Z3763⟩,⟨⟨(R u7 Z314 7),(R (R Z5615 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u96 96),(R Z7586 u52 52),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4342⟩,⟨⟨Z515,Z5774,Z515,Z515⟩,Z1729,Z2874,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u7 Z725 7),(R Z6874 u44 44),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2010 71),Z3424,Z5138⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5397 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,(R Z7261 u44 44),Z1074,Z1074⟩,Z2336,Z3818⟩,⟨⟨(R u7 Z336 7),(R (R Z5634 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z7708 u44 44),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2649,(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u28 Z560 28),Z5817,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u36 Z1819 36),Z2923,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),Z6895,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2058,Z3501,Z5184⟩⟩,⟨⟨⟨Z162,(R (R Z5439 u32 32) u96 96),Z162,Z162⟩,⟨(R u7 Z1137 7),(R Z7390 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u63 Z2407 63),Z3861⟩,⟨⟨(R u71 Z369 71),Z5711,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u28 Z1419 28) u32 32),Z7809,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,Z2710,Z4644⟩,⟨⟨(R Z598 u92 92),Z6732,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1905,(R u128 Z3114 128),Z5027⟩,⟨⟨Z945,(R Z6932 u82 82),Z945,Z945⟩,(R u121 (R u105 Z2123 105) 121),Z3583,(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,Z5584,Z268,Z268⟩,⟨(R u71 Z1174 71),(R Z7516 u82 82),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2487,Z4038⟩,⟨⟨Z453,Z5748,Z453,Z453⟩,⟨(R (R Z1600 u79 79) u96 96),Z7841,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z4813 u32 32) u96 96)⟩,⟨⟨Z680,(R Z6803 u82 82),Z680,Z680⟩,(R Z1973 u118 118),Z3335,(R Z5073 u90 90)⟩,⟨⟨Z976,Z7026,Z976,Z976⟩,(R Z2214 u44 44),Z3651,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5370 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1050,(R Z7148 u44 44),Z1050,Z1050⟩,(R Z2289 u100 100),Z3780⟩,⟨⟨(R u71 Z318 71),(R (R Z5620 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z7614 u44 44),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z529,Z5783,Z529,Z529⟩,(R (R Z1760 u66 66) u100 100),Z2878,(R (R (R Z4939 u32 32) u90 90) u96 96)⟩,⟨⟨(R Z783 u32 32),(R (R Z6879 u44 44) u52 52),(R Z783 u32 32),(R Z783 u32 32)⟩,(R u71 Z2018 71),Z3443,Z5149⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5401 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z7276 u52 52),Z1079,Z1079⟩,(R u62 (R u46 Z2354 46) 62),Z3827⟩,⟨⟨(R u7 Z341 7),(R (R Z5639 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z7727 u44 44),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,(R (R Z2663 u113 113) u123 123),(R (R Z4463 u32 32) u96 96)⟩,⟨⟨Z576,Z5844,Z576,Z576⟩,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨Z877,(R Z6899 u52 52),Z877,Z877⟩,Z2072,Z3517,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z5456,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u7 Z1145 7),(R Z7457 u44 44),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2429,Z3868⟩,⟨⟨(R u1 Z389 1),Z5715,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7813 u44 44) u52 52),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2717 u100 100),Z4736⟩,⟨⟨Z625,(R Z6760 u44 44),Z625,Z625⟩,Z1920,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5037⟩,⟨⟨Z952,(R Z6942 u44 44),Z952,Z952⟩,(R u105 Z2131 105),Z3594,Z5258⟩⟩,⟨⟨⟨Z288,(R (R Z5601 u32 32) u96 96),Z288,Z288⟩,⟨(R Z1203 u32 32),(R (R Z7520 u52 52) u82 82),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u128 Z2497 128),(R (R Z4139 u32 32) u96 96)⟩,⟨⟨Z462,Z5756,Z462,Z462⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z7846 u52 52),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u63 Z2830 63),(R (R Z4830 u32 32) u96 96)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6814 u44 44),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1977,Z3357,Z5096⟩,⟨⟨(R u28 Z984 28),Z7044,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2220,Z3663,(R Z5330 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5376 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,(R (R Z7168 u44 44) u52 52),Z1056,Z1056⟩,(R Z2294 u100 100),Z3786⟩,⟨⟨(R u71 Z325 71),(R (R Z5625 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1302 28),(R (R Z7628 u44 44) u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2613,(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R Z545 u79 79),Z5792,(R Z545 u79 79),(R Z545 u79 79)⟩,Z1765,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4950 u90 90)⟩,⟨⟨Z799,Z6886,Z799,Z799⟩,(R u71 Z2023 71),Z3469,Z5155⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5429,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7299,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u62 (R u46 Z2362 46) 62),Z3833⟩,⟨⟨(R u71 Z361 71),(R (R Z5644 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1402 28),(R Z7787 u44 44),(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2694,Z4554⟩,⟨⟨Z583,Z5854,Z583,Z583⟩,Z1894,(R u57 Z3022 57),Z5009⟩,⟨⟨Z887,Z6920,Z887,Z887⟩,(R Z2079 u100 100),Z3534,Z5216⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5510 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z7473,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2451 u79 79) u127 127),Z3882⟩,⟨⟨(R u65 Z418 65),Z5727,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z7824,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R Z2740 u54 54) u61 61),Z4746⟩,⟨⟨(R Z647 u79 79),Z6788,(R Z647 u79 79),(R Z647 u79 79)⟩,Z1924,(R u128 (R u126 Z3302 126) 128),Z5052⟩,⟨⟨Z966,Z6976,Z966,Z966⟩,(R u105 Z2164 105),Z3611,Z5270⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z5606 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1209,(R (R Z7550 u52 52) u82 82),Z1209,Z1209⟩,(R Z2502 u110 110),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z5762,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,(R u65 Z1692 65),Z2852,(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z6852 u44 44),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1987 7),Z3382,(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z1006,Z7060,Z1006,Z1006⟩,(R u105 Z2228 105),Z3713,(R (R (R Z5343 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1020 u82 82) u92 92),Z7074,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,Z2271,Z3750⟩,⟨⟨(R u7 Z308 7),(R (R Z5612 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1227,(R (R Z7563 u44 44) u82 82),Z1227,Z1227⟩,(R u57 Z2518 57),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z499,Z5770,Z499,Z499⟩,Z1712,Z2864,Z4911⟩,⟨⟨(R u7 Z720 7),Z6866,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1996 7),Z3390,(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5382 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R Z7223 u44 44),Z1070,Z1070⟩,Z2310,Z3805⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5630 u32 32) u96 96),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u28 Z1349 28),(R Z7678 u44 44),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2638 u52 52),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨(R u28 Z552 28),Z5809,(R u28 Z552 28),(R u28 Z552 28)⟩,(R Z1815 u100 100),Z2914,(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z811,Z6892,Z811,Z811⟩,(R u36 Z2041 36),Z3491,Z5175⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5436 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z7349 u44 44),Z1129,Z1129⟩,Z2401,Z3858⟩,⟨⟨(R u71 Z366 71),Z5708,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1410 28),(R Z7801 u52 52),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2703,Z4594⟩,⟨⟨(R Z595 u92 92),Z6713,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1900,(R u57 Z3034 57),Z5016⟩,⟨⟨Z942,(R Z6928 u44 44),Z942,Z942⟩,(R u121 (R u105 Z2117 105) 121),Z3564,(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5516 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z7506 u82 82),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2463,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨Z440,Z5735,Z440,Z440⟩,⟨(R u63 Z1569 63),(R Z7830 u52 52),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z4797 u90 90)⟩,⟨⟨Z654,(R Z6798 u82 82),Z654,Z654⟩,Z1957,Z3322,Z5066⟩,⟨⟨(R u28 Z972 28),(R Z7014 u52 52),(R u28 Z972 28),(R u28 Z972 28)⟩,(R (R Z2210 u41 41) u44 44),Z3645,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5365 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R Z7103 u44 44),Z1044,Z1044⟩,Z2281,Z3775⟩,⟨⟨(R u7 Z315 7),(R (R Z5617 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1233 u96 96),(R Z7601 u44 44),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z518,Z5779,Z518,Z518⟩,Z1744,(R Z2875 u127 127),Z4927⟩,⟨⟨Z758,Z6875,Z758,Z758⟩,(R u71 Z2012 71),Z3425,Z5141⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5398 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,(R Z7263 u52 52),Z1075,Z1075⟩,(R u105 Z2339 105),Z3823⟩,⟨⟨(R u7 Z337 7),(R (R Z5635 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z7714 u44 44),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,Z2658,(R (R Z4457 u32 32) u96 96)⟩,⟨⟨(R u28 Z563 28),Z5821,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u36 Z1822 36),(R Z2927 u118 118),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),Z6896,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2059,Z3503,Z5187⟩⟩,⟨⟨⟨Z184,(R (R Z5440 u32 32) u96 96),Z184,Z184⟩,⟨(R u7 Z1139 7),Z7396,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u63 Z2413 63),Z3862⟩,⟨⟨(R u71 Z370 71),Z5712,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R Z7810 u52 52),Z1447,Z1447⟩,(R Z2713 u100 100),Z4668⟩,⟨⟨Z599,Z6733,Z599,Z599⟩,Z1911,(R (R (R Z3121 u92 92) u122 122) u123 123),Z5030⟩,⟨⟨Z947,Z6937,Z947,Z947⟩,(R u121 (R u105 Z2125 105) 121),Z3586,(R (R Z5243 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R (R Z5598 u32 32) u96 96),Z269,Z269⟩,⟨(R u71 Z1175 71),(R Z7517 u82 82),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u128 Z2488 128),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z456,Z5750,Z456,Z456⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z7843 u44 44),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,Z2825,(R (R Z4827 u32 32) u96 96)⟩,⟨⟨Z683,(R (R Z6804 u52 52) u82 82),Z683,Z683⟩,(R (R Z1974 u110 110) u118 118),Z3351,(R (R (R Z5075 u32 32) u90 90) u96 96)⟩,⟨⟨(R u28 Z978 28),(R (R Z7032 u44 44) u52 52),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u105 Z2216 105),Z3654,(R (R (R Z5314 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5373 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R Z7154 u44 44),Z1051,Z1051⟩,(R Z2290 u100 100),Z3782⟩,⟨⟨(R u71 Z319 71),(R (R Z5621 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z7615,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R (R Z2608 u82 82) u113 113) u118 118) u122 122),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R Z540 u79 79),Z5784,(R Z540 u79 79),(R Z540 u79 79)⟩,(R (R Z1761 u66 66) u100 100),Z2888,(R Z4942 u90 90)⟩,⟨⟨(R Z784 u32 32),(R Z6881 u52 52),(R Z784 u32 32),(R Z784 u32 32)⟩,(R u71 Z2019 71),Z3445,Z5150⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5406 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z7283 u44 44),Z1082,Z1082⟩,(R u62 (R u46 Z2356 46) 62),Z3828⟩,⟨⟨(R u7 Z342 7),(R (R Z5640 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1396 28),(R Z7729 u44 44),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R Z2664 u123 123),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z577,Z5847,Z577,Z577⟩,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u63 (R u57 Z3019 57) 63),Z5002⟩,⟨⟨Z879,Z6900,Z879,Z879⟩,Z2076,Z3519,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z5457,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u7 Z1146 7),(R Z7464 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2432,Z3875⟩,⟨⟨(R u1 Z392 1),Z5717,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7814 u44 44),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2718 u100 100),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z631,(R Z6762 u52 52),Z631,Z631⟩,Z1921,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5039⟩,⟨⟨Z954,(R Z6953 u82 82),Z954,Z954⟩,Z2136,Z3596,Z5261⟩⟩,⟨⟨⟨Z289,(R (R Z5602 u32 32) u96 96),Z289,Z289⟩,⟨Z1205,(R (R Z7535 u44 44) u82 82),Z1205,Z1205⟩,Z2498,(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z467,Z5757,Z467,Z467⟩,⟨Z1659,(R (R Z7849 u44 44) u52 52),Z1659,Z1659⟩,(R u63 Z2836 63),(R (R Z4831 u32 32) u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6816 u52 52),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u7 Z1981 7),Z3372,(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u28 Z987 28),(R Z7049 u44 44),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2222,Z3665,(R Z5333 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5377 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,(R Z7169 u44 44),Z1058,Z1058⟩,Z2295,Z3787⟩,⟨⟨(R u71 Z326 71),(R (R Z5626 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7629 u44 44),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2632,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z546,Z5796,Z546,Z546⟩,(R u36 Z1773 36),(R u128 Z2909 128),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z802,(R Z6887 u82 82),Z802,Z802⟩,Z2024,Z3471,Z5165⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5432 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z7300,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,(R u62 (R u46 Z2364 46) 62),Z3835⟩,⟨⟨(R u71 Z362 71),(R (R Z5645 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1403 28),(R Z7791 u44 44),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2696,Z4556⟩,⟨⟨Z587,Z5857,Z587,Z587⟩,Z1895,(R u63 (R u57 Z3029 57) 63),Z5010⟩,⟨⟨Z917,Z6923,Z917,Z917⟩,(R Z2081 u100 100),Z3545,(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5511 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z7490 u82 82),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2452 u79 79) u127 127),Z3883⟩,⟨⟨(R u105 (R u65 Z422 65) 105),Z5730,(R u105 (R u65 Z422 65) 105),(R u105 (R u65 Z422 65) 105)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7825 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2741 u54 54) u61 61),Z4749⟩,⟨⟨(R Z649 u79 79),(R Z6789 u44 44),(R Z649 u79 79),(R Z649 u79 79)⟩,Z1925,(R u128 (R u126 Z3304 126) 128),Z5054⟩,⟨⟨Z968,(R Z6978 u44 44),Z968,Z968⟩,(R u105 Z2171 105),Z3613,Z5272⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z5608 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1212,(R Z7551 u82 82),Z1212,Z1212⟩,(R u57 Z2509 57),(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z5763,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,(R u105 (R u65 Z1694 65) 105),Z2854,(R (R Z4835 u32 32) u96 96)⟩,⟨⟨(R u7 Z713 7),(R Z6859 u44 44),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1990 7),Z3384,(R (R Z5119 u32 32) u96 96)⟩,⟨⟨Z1015,Z7061,Z1015,Z1015⟩,(R u105 Z2230 105),Z3716,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z7075,Z1023,Z1023⟩,Z2275,Z3756⟩,⟨⟨(R u7 Z309 7),(R (R Z5613 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1230 u96 96),(R (R Z7564 u52 52) u82 82),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2560,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z500,Z5771,Z500,Z500⟩,(R u36 Z1724 36),(R Z2872 u127 127),Z4913⟩,⟨⟨(R u7 Z722 7),(R Z6867 u52 52),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1997 7),Z3415,(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5383 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,(R Z7225 u52 52),Z1072,Z1072⟩,(R u105 Z2332 105),Z3806⟩,⟨⟨Z334,(R (R Z5632 u32 32) u96 96),Z334,Z334⟩,⟨Z1358,(R (R Z7683 u44 44) u52 52),Z1358,Z1358⟩,Z2645,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u28 Z554 28),Z5812,(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1816 u100 100),(R u128 Z2921 128),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z6893,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z2042 36),Z3498,Z5176⟩⟩,⟨⟨⟨Z141,(R (R Z5437 u32 32) u96 96),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z7375 u52 52),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2402,Z3859⟩,⟨⟨(R u71 Z367 71),Z5709,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1414 28),(R Z7806 u52 52),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2705,Z4616⟩,⟨⟨(R Z596 u92 92),Z6715,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1902,Z3071,Z5017⟩,⟨⟨Z943,Z6929,Z943,Z943⟩,(R u121 (R u105 Z2119 105) 121),Z3568,(R (R Z5240 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5519 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z7508 u44 44) u82 82),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2485,(R (R Z4000 u32 32) u96 96)⟩,⟨⟨Z450,Z5736,Z450,Z450⟩,⟨(R Z1574 u32 32),Z7831,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨Z657,(R Z6801 u82 82),Z657,Z657⟩,Z1963,Z3325,Z5069⟩,⟨⟨Z973,(R Z7018 u44 44),Z973,Z973⟩,(R (R Z2212 u41 41) u44 44),Z3647,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5366 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z7106,Z1046,Z1046⟩,Z2284,Z3776⟩,⟨⟨(R u7 Z316 7),(R (R Z5618 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1234 u96 96),(R Z7603 u52 52),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R Z2585 u54 54) u58 58),Z4416⟩,⟨⟨Z519,Z5780,Z519,Z519⟩,Z1746,(R Z2876 u127 127),Z4935⟩,⟨⟨(R Z779 u32 32),(R Z6876 u52 52),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u71 Z2013 71),Z3427,Z5145⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5399 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z7274 u44 44),Z1076,Z1076⟩,(R (R Z2345 u110 110) u125 125),Z3825⟩,⟨⟨(R u7 Z339 7),(R (R Z5636 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z7723 u44 44),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,(R (R Z2660 u113 113) u123 123),(R (R Z4461 u32 32) u96 96)⟩,⟨⟨Z573,Z5833,Z573,Z573⟩,(R u36 Z1825 36),(R u57 Z2939 57),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R Z6897 u44 44),(R (R (R Z859 u82 82) u89 89) u113 113),(R (R (R Z859 u82 82) u89 89) u113 113)⟩,Z2070,Z3505,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z5441 u32 32) u96 96),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u7 Z1141 7),(R (R Z7407 u44 44) u82 82),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2423,Z3863⟩,⟨⟨Z386,Z5713,Z386,Z386⟩,⟨Z1461,Z7811,Z1461,Z1461⟩,(R Z2715 u100 100),Z4704⟩,⟨⟨Z615,(R Z6744 u44 44),Z615,Z615⟩,Z1914,(R u63 Z3231 63),Z5034⟩,⟨⟨Z948,Z6938,Z948,Z948⟩,(R u121 (R u105 Z2126 105) 121),Z3589,(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5599 u32 32) u96 96),Z270,Z270⟩,⟨Z1182,(R (R Z7518 u44 44) u82 82),Z1182,Z1182⟩,Z2489,(R Z4128 u90 90)⟩,⟨⟨Z459,Z5753,Z459,Z459⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z7844 u44 44) u52 52),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,Z2826,(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R Z699 u94 94),Z6807,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1975 u110 110) u118 118),Z3353,(R Z5081 u90 90)⟩,⟨⟨(R u28 Z981 28),(R Z7033 u44 44),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u105 Z2217 105),Z3656,(R Z5321 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5374 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R Z7163 u44 44),Z1053,Z1053⟩,(R Z2292 u100 100),Z3783⟩,⟨⟨(R u71 Z321 71),(R (R Z5622 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1290 28),(R Z7623 u44 44),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R (R (R Z2611 u82 82) u113 113) u118 118) u122 122),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R Z541 u79 79),Z5786,(R Z541 u79 79),(R Z541 u79 79)⟩,(R (R Z1762 u66 66) u100 100),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4944 u90 90)⟩,⟨⟨Z795,Z6884,Z795,Z795⟩,(R u71 Z2021 71),Z3447,Z5152⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5409 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z7293 u82 82),Z1088,Z1088⟩,(R u62 (R u46 Z2358 46) 62),Z3829⟩,⟨⟨(R u7 Z343 7),(R (R Z5641 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1397 28),(R Z7772 u44 44),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R (R Z2665 u113 113) u123 123),Z4524⟩,⟨⟨Z579,Z5850,Z579,Z579⟩,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z3020 57),Z5005⟩,⟨⟨Z882,(R Z6913 u44 44),Z882,Z882⟩,(R Z2077 u100 100),Z3524,(R Z5205 u90 90)⟩⟩,⟨⟨⟨Z194,Z5466,Z194,Z194⟩,⟨(R u7 Z1148 7),(R Z7470 u44 44),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2449 u79 79),Z3880⟩,⟨⟨(R u1 Z398 1),Z5723,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R Z7815 u52 52),Z1487,Z1487⟩,Z2719,Z4742⟩,⟨⟨Z635,Z6764,Z635,Z635⟩,Z1922,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5040⟩,⟨⟨Z958,(R (R Z6955 u44 44) u82 82),Z958,Z958⟩,(R u46 Z2154 46),Z3606,Z5266⟩⟩,⟨⟨⟨Z293,(R (R Z5603 u32 32) u96 96),Z293,Z293⟩,⟨(R Z1206 u32 32),(R (R Z7537 u52 52) u82 82),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u128 Z2499 128),Z4168⟩,⟨⟨Z473,Z5759,Z473,Z473⟩,⟨(R u1 Z1672 1),(R (R Z7851 u44 44) u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2838,(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z6835 u44 44),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u7 Z1984 7),Z3375,(R (R Z5116 u32 32) u96 96)⟩,⟨⟨Z1002,(R Z7054 u82 82),Z1002,Z1002⟩,Z2224,Z3670,(R (R (R Z5341 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5378 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1060,Z7193,Z1060,Z1060⟩,(R u46 Z2297 46),Z3789⟩,⟨⟨(R u71 Z328 71),(R (R Z5627 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z7630 u52 52),Z1341,Z1341⟩,(R Z2634 u52 52),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z547,Z5797,Z547,Z547⟩,Z1791,Z2910,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z6888,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,Z2030,Z3472,Z5170⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5433 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z7303 u44 44),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u62 (R u46 Z2365 46) 62),Z3839⟩,⟨⟨(R u71 Z363 71),(R (R Z5647 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1404 28),(R Z7793 u44 44),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2697,Z4562⟩,⟨⟨Z590,Z5864,Z590,Z590⟩,Z1897,(R u63 (R u57 Z3030 57) 63),Z5012⟩,⟨⟨Z938,Z6924,Z938,Z938⟩,(R Z2082 u100 100),Z3546,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5512 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z7496 u82 82),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2453 u79 79) u127 127),Z3884⟩,⟨⟨(R u65 Z424 65),Z5732,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z7827 u44 44),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4755 u32 32) u96 96)⟩,⟨⟨(R Z651 u79 79),(R Z6791 u52 52),(R Z651 u79 79),(R Z651 u79 79)⟩,Z1928,(R u128 (R (R Z3315 u96 96) u127 127) 128),Z5058⟩,⟨⟨Z969,(R Z6988 u44 44),Z969,Z969⟩,(R (R Z2188 u110 110) u122 122),Z3620,Z5274⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5609 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1220,(R (R Z7557 u44 44) u82 82),Z1220,Z1220⟩,(R u57 Z2512 57),(R (R (R Z4264 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z5766,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,(R u65 Z1698 65),Z2855,(R (R Z4836 u32 32) u96 96)⟩,⟨⟨(R u7 Z714 7),Z6860,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1992 7),Z3385,(R (R Z5120 u32 32) u96 96)⟩,⟨⟨(R (R Z1017 u82 82) u92 92),(R Z7064 u44 44),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,Z2233,Z3719,(R (R (R Z5345 u32 32) u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22242 ok22242)
