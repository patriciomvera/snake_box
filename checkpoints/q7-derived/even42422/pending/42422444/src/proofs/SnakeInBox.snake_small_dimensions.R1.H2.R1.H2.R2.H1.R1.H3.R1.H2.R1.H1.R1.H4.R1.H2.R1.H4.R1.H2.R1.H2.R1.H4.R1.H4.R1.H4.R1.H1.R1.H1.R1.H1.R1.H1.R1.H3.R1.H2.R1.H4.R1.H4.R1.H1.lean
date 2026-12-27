import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s42135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 6494019616045590200356) (lf 57349)) (node (lf 14966595743) (lf 1008911876090232843) (lf 14966595743) (lf 14966595743)) (node (lf 17114325167) (lf 9371954890327439704108) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 134702523744288) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187977) (lf 3211609) (lf 1187977) (lf 1187977)) (node (lf 125905692565637) (lf 1035953265466703883) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277897) (lf 1008908577555529786) (lf 13356277897) (lf 13356277897)) (node (lf 66527500738601) (lf 1103492972534120516) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 792721505079361672) (lf 9060122635) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 846771849111306380) (lf 9150449837458353291292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 1008926169741606998) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 8560145008904202862600) (lf 2007251) (lf 2007251))) (node (node (lf 972878685320429716) (lf 1008900880973791243) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16577405079) (lf 1008922871206674472) (lf 16577405079) (lf 16577405079)) (node (lf 990912328639266970) (lf 1103469879031496716) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140203706269886) (lf 7305631310497920057364) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597573) (lf 3391797) (lf 8191327236412815376420) (lf 1597573)) (node (lf 10805829789) (lf 981901276328181844) (lf 10805829789) (lf 10805829789)) (node (lf 106115288670369) (lf 105558888153140) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 1103489671851704356) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786663461) (lf 1144050653854679160) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256455500754599946) (lf 9150620990736868098106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973761226) (lf 999917872384557144) (lf 15973761226) (lf 15973761226))) (node (node (lf 1220629) (lf 954848888546885639) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 9371927859933582409756) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834291348) (lf 9150593986731289870426) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007253) (lf 6493920523659648335884) (lf 2007253) (lf 2007253))) (node (node (lf 120409073885339) (lf 116553870114827) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 1035951066443415592) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 1103503963892465676) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 8560289130689348747284) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 999903583229689918) (lf 4630585349)) (node (lf 8265006124671624773776) (lf 123154631229526) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624729795) (lf 125351037157428) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 1103503965637296166) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187979) (lf 3342703) (lf 1187979) (lf 1187979)) (node (lf 96218878664867) (lf 6862963500321660567580) (lf 96218878664867) (lf 96218878664867)) (node (lf 12249124504285802479628) (lf 8265123235300205346880) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2089199) (lf 6124985639985762959368) (lf 2089199) (lf 2089199))) (node (node (lf 954848892909928580) (lf 102263641554984) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751783085) (lf 1008900880973791272) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 9372063007504822370404) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583272) (lf 828747003226963980) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10478164982626875817996) (lf 136348770959412) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 846779546229620890) (lf 1144008871808237612) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202833862863) (lf 1103503964429336596) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 909828289865531414) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3178833) (lf 999910174259544138) (lf 1105927)) (node (lf 15235113123) (lf 1117012563415990362) (lf 15235113123) (lf 15235113123)) (node (lf 14295801989) (lf 1117019159478976564) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526567) (lf 134702926594110) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (node (lf 59926403915789) (lf 1116978477548339228) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714443) (lf 1144030862041071700) (lf 16040714443) (lf 16040714443)) (node (lf 1900720) (lf 7305649318299359805448) (lf 1900720) (lf 1900720))) (node (node (lf 14563942551) (lf 125353654517800) (lf 14563942551) (lf 14563942551)) (node (lf 1466515) (lf 954865381221548072) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357961290) (lf 1103478674856214536) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007229) (lf 101164465651724) (lf 2007229) (lf 2007229))) (node (node (lf 8117414155484147122316) (lf 1026922976333217803) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732417495893935505438) (lf 8265096202707324796972) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332555735073) (lf 1103509462121775126) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522845) (lf 999900282681540634) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548869) (lf 3391789) (lf 792723699739787300) (lf 548869)) (node (lf 12819095703) (lf 1035933476472012864) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 9150620983040286703660) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876195) (lf 1103492970118201376) (lf 1876195) (lf 1876195))) (node (node (lf 352267) (lf 3391835) (lf 352267) (lf 352267)) (node (lf 125355399856260) (lf 1117018059967332363) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638143173) (lf 8265123232001670463546) (lf 15638143173) (lf 15638143173)) (node (lf 1621361843598295080) (lf 1103512763743715396) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 3422724115) (lf 126452897726475) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 8412670146501176623132) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 1144034160575987798) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 8191246156226359771144) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1035922479140667403) (lf 1269787) (lf 1269787)) (node (lf 16577454231) (lf 1144030862041055272) (lf 16577454231) (lf 16577454231)) (node (lf 761947) (lf 1103475376589717516) (lf 761947) (lf 761947)) (node (lf 3227907) (lf 7969732111551181389844) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3522869) (lf 891813892429758502) (lf 1597575)) (node (lf 15100813471) (lf 1026937272333533268) (lf 15100813471) (lf 15100813471)) (node (lf 869299194036617376) (lf 1035933474257109044) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 107598678058756990325784612) (lf 1103500666968145956) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 774704907278172292) (lf 3457381) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 57727649128487) (lf 85765396955164) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982089117834) (lf 8043735284817523802176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130857051963562) (lf 1103509466953613406) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 46731190509573) (lf 1008892084880637959) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226791) (lf 9371954881531346681884) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470487) (lf 9371972930014716657754) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043492070650799079562) (lf 119855827861556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104751532957909034) (lf 1144039658134208552) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034775) (lf 1103469879568367636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 6272613643467817746454) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3457347) (lf 108863999836230) (lf 4630814725)) (node (lf 2886000675) (lf 126452897726550) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1008926169741606964) (lf 15235375299) (lf 15235375299)) (node (lf 65427854647335) (lf 1103489672254357546) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695889) (lf 3424627) (lf 1695889) (lf 1695889)) (node (lf 11745452195) (lf 8412490002516081475612) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 5903633718300100444168) (lf 16040911055) (lf 16040911055))) (node (node (lf 1252047977422446598) (lf 116557292929064) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12953460909) (lf 1144008871808172072) (lf 12953460909) (lf 12953460909)) (node (lf 15101272277) (lf 134700912828448) (lf 15101272277) (lf 15101272277)) (node (lf 1121531563521933528) (lf 8559982881516640485388) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 103914654638235) (lf 864793392096739386) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107357) (lf 8043618180232095678508) (lf 12685107357) (lf 12685107357)) (node (lf 1144037465621479630) (lf 1103469879702585366) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326231) (lf 7453367393773962166294) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3293521) (lf 581639) (lf 581639)) (node (lf 55528357404707) (lf 1144034161448697946) (lf 55528357404707) (lf 55528357404707)) (node (lf 1630279) (lf 864793388808405050) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 16443179088) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731785) (lf 3441021) (lf 2214731785) (lf 2214731785)) (node (lf 11068532857727317475340) (lf 837755298369716252) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510223439) (lf 9150566961834990714964) (lf 6510223439) (lf 6510223439)) (node (lf 974947) (lf 747672310303211528) (lf 974947) (lf 974947))) (node (node (lf 10805747849) (lf 136348502523944) (lf 10805747849) (lf 10805747849)) (node (lf 1387172460461703204) (lf 1026922976333217832) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825607806998102042) (lf 1103490769484300296) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 69826438225983) (lf 909804095912099852) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846487) (lf 1116994971229945914) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 981879282807259180) (lf 106115691405487) (lf 106115691405487)) (node (lf 12986944728738600452128) (lf 1103473178505953306) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277089) (lf 8191102054232423186464) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 891813892295540772) (lf 286739)) (node (lf 1318945) (lf 1116998270033264704) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 954865381221548084) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 1103509462792863776) (lf 15504007363) (lf 15504007363))) (node (node (lf 1400971) (lf 3539291) (lf 1400971) (lf 1400971)) (node (lf 10846892702916925472774) (lf 1144039659006836836) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127557845958852) (lf 9371927876426256826426) (lf 127557845958852) (lf 127557845958852)) (node (lf 1908967) (lf 1103509465343000646) (lf 1908967) (lf 1908967))) (node (node (lf 10134659219) (lf 774704906874748956) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 1008892084881113116) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 1144037459110920278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1108019663920054450) (lf 8560262102494514708488) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85231410240267290920763402) (lf 1116987274916986924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974287270038) (lf 126450683002920) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510321693) (lf 855760903269236748) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 7305766418486741418004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3473723) (lf 8191246172719034187814) (lf 1335443)) (node (lf 15100813469) (lf 1117009264881107028) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 981901273039798324) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 1103475378334548006) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647185) (lf 3178857) (lf 647185) (lf 647185)) (node (lf 57727112224777) (lf 85767678656540) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315480645) (lf 9150539929242110165056) (lf 7315480645) (lf 7315480645)) (node (lf 1957999) (lf 5903588682303826657288) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 1035913683047514123) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737416622121) (lf 9150620974244193681436) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151174) (lf 8486529217773582450784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114800375) (lf 8191020978444014092300) (lf 17114800375) (lf 17114800375))) (node (node (lf 1286173) (lf 123151745187851) (lf 1286173) (lf 1286173)) (node (lf 105016045559979) (lf 864785690750517292) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701903) (lf 1103478675661520916) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 7453223278585886048278) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 127555697705040) (lf 13221568645)) (node (lf 11208532131) (lf 136347495612427) (lf 11208532131) (lf 11208532131)) (node (lf 6778691653) (lf 1144034160575987764) (lf 6778691653) (lf 6778691653)) (node (lf 128108608643271) (lf 1103509463463952426) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302663) (lf 3375481) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 837755296490618908) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 9371972915721065496640) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 675614716265152520) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302679) (lf 9328836648) (lf 1302679) (lf 1302679)) (node (lf 1466419) (lf 5771788328) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 1103463281693196296) (lf 16711885013) (lf 16711885013)) (node (lf 1040507) (lf 7305631306099873546252) (lf 1040507) (lf 1040507))) (node (node (lf 88521223348365) (lf 102263641784378) (lf 88521223348365) (lf 88521223348365)) (node (lf 864795044787617948) (lf 7822284272944942678060) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1144037465621381278) (lf 134702523662358) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277083) (lf 909809593470238742) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 29139809902597) (lf 1035951068658057312) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027736546106338197510) (lf 954865381355978810) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 134705745166440) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 8486340029205837201436) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 828759097586614280) (lf 1007699) (lf 1007699))) (node (node (lf 14563844233) (lf 139646432772107) (lf 14563844233) (lf 14563844233)) (node (lf 12819308723) (lf 954868679756480552) (lf 12819308723) (lf 12819308723)) (node (lf 121510733373595) (lf 1103503963624030216) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544365527102) (lf 6125012668180596998164) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228112411) (lf 954868679756480519) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 1144008871808516140) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179297) (lf 1103489671180615706) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 999900283084193824) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 891802891542118436) (lf 1106053)) (node (lf 53330676293649) (lf 116557292945492) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389089) (lf 1026922976333217844) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 1103478676735262756) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144907794593103878) (lf 1117019160754192486) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127557845958792) (lf 9371954898024021098554) (lf 127557845958792) (lf 127557845958792)) (node (lf 16040878283) (lf 134704670638160) (lf 16040878283) (lf 16040878283))) (node (node (lf 14161207443) (lf 85765396856843) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 8265123215508996046876) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 1117019159478976598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958549) (lf 5903624713299868942348) (lf 958549) (lf 958549))) (node (node (lf 102815008792731) (lf 105562176487476) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581241) (lf 1026940568519524392) (lf 1581241) (lf 1581241)) (node (lf 15101305051) (lf 1103492968776024076) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 8191246162823429537812) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3309887) (lf 8781650069469870669862) (lf 1089541)) (node (lf 12953329809) (lf 1144030862041055243) (lf 12953329809) (lf 12953329809)) (node (lf 13356277955) (lf 1117009263874179124) (lf 13356277955) (lf 13356277955)) (node (lf 1099005867796758692) (lf 1103490771497566246) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 385055) (lf 3162479) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 1035913683047612444) (lf 1400875) (lf 1400875)) (node (lf 7315529741) (lf 1026926274868330560) (lf 7315529741) (lf 7315529741)) (node (lf 1648386740299874350) (lf 630578719991365640) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 117108525670547) (lf 1144000076319801372) (lf 117108525670547) (lf 117108525670547)) (node (lf 91880723694654925561987088) (lf 837764092583575592) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 9371981940512506298464) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 7453160222693544607756) (lf 2089207) (lf 2089207))) (node (node (lf 15944730714125) (lf 126452897726516) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 1008900880973856812) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 1103490770289606676) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 8191102048734865047574) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 8191264204709729747014) (lf 11074183301)) (node (lf 11476983971) (lf 1008926172627337306) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 1144037459110920244) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777063) (lf 134701986218032) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (node (lf 59926403964965) (lf 981870486713958428) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449731143) (lf 1008922871206690900) (lf 7449731143) (lf 7449731143)) (node (lf 1949928) (lf 828750301493461000) (lf 1949928) (lf 1949928))) (node (node (lf 12416376981) (lf 123151745089547) (lf 12416376981) (lf 12416376981)) (node (lf 3959840803) (lf 126450682724392) (lf 3959840803) (lf 3959840803)) (node (lf 2040025) (lf 720650715424620552) (lf 2040025) (lf 2040025)) (node (lf 958573) (lf 7305676342096147333132) (lf 958573) (lf 958573))) (node (node (lf 6936696433977169445004) (lf 981886982677020730) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823350956091) (lf 8412580083304722071596) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690051105) (lf 1103492969447112726) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391773) (lf 828750302701420570) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061023700435124228) (lf 3408215) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 55528894275589) (lf 1117015860944044043) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503843527) (lf 8486457139288823463994) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 134702925742142) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 864776896133988380) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 9371972926716181774420) (lf 5839151123) (lf 5839151123)) (node (lf 679987) (lf 972878683709308936) (lf 679987) (lf 679987))) (node (node (lf 14564139169) (lf 954857684640038923) (lf 14564139169) (lf 14564139169)) (node (lf 12819308695) (lf 1035933474257109032) (lf 12819308695) (lf 12819308695)) (node (lf 120410684874907) (lf 1103463281961631756) (lf 120410684874907) (lf 120410684874907)) (node (lf 140203773386943) (lf 693635711844433940) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858207) (lf 105562176667712) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 9150566939844758159404) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095008) (lf 1103500666297057306) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457321) (lf 8191246169420499304480) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 7010528450110397169700) (lf 90117)) (node (lf 10671579287) (lf 1026926274868150279) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 8486529189186280128556) (lf 17114325151) (lf 17114325151)) (node (lf 6778806307) (lf 1103486373048336416) (lf 6778806307) (lf 6778806307))) (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 94569074278532) (lf 1035953267949748324) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638143175) (lf 1026922976333447226) (lf 15638143175) (lf 15638143175)) (node (lf 1621361843598311524) (lf 134703328395332) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1204243) (lf 102263641554955) (lf 1204243) (lf 1204243)) (node (lf 846773498580074636) (lf 9371810766343270563868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 1026940568519524438) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 7453367386077380771848) (lf 2007219) (lf 2007219))) (node (node (lf 972878684649324680) (lf 1026915279751708679) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12013854871) (lf 1026937269984591912) (lf 12013854871) (lf 12013854871)) (node (lf 1810525) (lf 720652914447876108) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 720657309608706068) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138823) (lf 3424565) (lf 8560262117887677497380) (lf 1138823)) (node (lf 106113677910173) (lf 1008922871206674439) (lf 106113677910173) (lf 106113677910173)) (node (lf 869299194305118384) (lf 981890277923356724) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930162274341) (lf 1103490771363348516) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 702640716170477700) (lf 3375461) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 22542605918217) (lf 1144050653250650123) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198019) (lf 9371981919621785370682) (lf 13893198019) (lf 13893198019)) (node (lf 15973761194) (lf 1103503968992739416) (lf 15973761194) (lf 15973761194))) (node (node (lf 29139004465171) (lf 954848888546885643) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 8412724189696705167388) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 9371954915616207143002) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 828743704692031500) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 9060401204) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115755) (lf 1117015860944044072) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832803997) (lf 1103509461450686476) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 7010456384819777716246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 909834889216999492) (lf 1409392645)) (node (lf 1335331) (lf 125353386082390) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 126450683002932) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1103509463195516966) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 7822194192156302082076) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285399777292) (lf 8412697187890150195264) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1958095) (lf 7305577260705321746440) (lf 1958095) (lf 1958095))) (node (node (lf 1252017190627065862) (lf 102258474024971) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11879702701) (lf 1026915279751708712) (lf 11879702701) (lf 11879702701)) (node (lf 1549291054346977364) (lf 9372063008604333998182) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1693419988264583256) (lf 7010456379322219577356) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10478164980977407000588) (lf 139647037456436) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 855786745484361882) (lf 7084387488397454164012) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862815) (lf 1103509461987557396) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 972878684648833046) (lf 3227927) (lf 3227927)))) (node (node (node (lf 73735) (lf 3211601) (lf 8781695136252470034526) (lf 73735)) (node (lf 8338730055520019054755) (lf 1117012562409111563) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 1144040757645852724) (lf 15369543813) (lf 15369543813)) (node (lf 127008828350631) (lf 134703329247300) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 3375485) (lf 2214731789) (lf 2214731789)) (node (lf 11068262641749675245580) (lf 1144000075715215388) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 8265123246295321624660) (lf 14966972615) (lf 14966972615)) (node (lf 958547) (lf 7969732104954111623176) (lf 958547) (lf 958547))) (node (node (lf 12416376969) (lf 126452897726504) (lf 12416376969) (lf 12416376969)) (node (lf 12550824099) (lf 102260353220648) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961242) (lf 134702523547656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1810621) (lf 972878683977744396) (lf 1810621) (lf 1810621))) (node (node (lf 8117414157133615890572) (lf 1026922978950807610) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11732696719620923834398) (lf 8412670155297269645356) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332287299617) (lf 1103512760656707606) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 8191210137324945391642) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3440941) (lf 7969786163542802956324) (lf 155659)) (node (lf 14966579351) (lf 1035933474257109003) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 9371981911925203976236) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 134700912476192) (lf 15369789635) (lf 15369789635))) (node (node (lf 614411) (lf 3440987) (lf 614411) (lf 614411)) (node (lf 125355869642884) (lf 1117018061242564708) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564237449) (lf 8412697184591615311930) (lf 14564237449) (lf 14564237449)) (node (lf 15638257893) (lf 134703462613062) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812127763) (lf 136348502523915) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 9150539909450900865052) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076821) (lf 1026943867054456918) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859795) (lf 909801896888844296) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 1116987273641295879) (lf 50031738724379) (lf 50031738724379)) (node (lf 16577257623) (lf 119852807929896) (lf 16577257623) (lf 16577257623)) (node (lf 6241869853) (lf 134702523580428) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 7305658332095684329492) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3359035) (lf 101166210482214) (lf 1204363)) (node (lf 123708011454623) (lf 1026937269984591883) (lf 123708011454623) (lf 123708011454623)) (node (lf 869298094524989600) (lf 1116998268757737524) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 107598678076771388835266596) (lf 1103503965503078436) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 139275) (lf 3506533) (lf 139275) (lf 139275)) (node (lf 57727112241161) (lf 837755296490520604) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436432453) (lf 8265096213702441074752) (lf 5436432453) (lf 5436432453)) (node (lf 893029) (lf 1103512765488545886) (lf 893029) (lf 893029))) (node (node (lf 46732801187861) (lf 1026906483658555399) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 8486529180390187106332) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 9150621008329054142554) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800679) (lf 7453151215494289850380) (lf 8523800679) (lf 8523800679))) (node (node (lf 8043618172539944263818) (lf 119852807651339) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11585104751532957909018) (lf 1117019159478976552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 1103472078591655956) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 7305631311597431685142) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 972886383511928902) (lf 9463472261)) (node (lf 3422871587) (lf 126450683002891) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 1026940568519524404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 1103490771766001706) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302667) (lf 3506547) (lf 1302667) (lf 1302667)) (node (lf 12550791339) (lf 8486276978811053899804) (lf 12550791339) (lf 12550791339)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 17114718415) (lf 6124994647185017716744) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777031044682629126) (lf 116553870016523) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879686289) (lf 102258474123304) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930389) (lf 134701181263908) (lf 136904298930389) (lf 136904298930389)) (node (lf 1121531563521933496) (lf 6125039685380314759180) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506840682651) (lf 864793387331960843) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953559213) (lf 8412553061706957799468) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 1103472078725873686) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 882787995705966614) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122439) (lf 3342673) (lf 1122439) (lf 1122439)) (node (lf 55528894275619) (lf 1026943867054456839) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687883331) (lf 8043645209526441345082) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805189808295) (lf 134704671424600) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473609) (lf 3473789) (lf 3288473609) (lf 3288473609)) (node (lf 11068532859376786243596) (lf 8043618171436002656284) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510223377) (lf 9371927890719907987540) (lf 6510223377) (lf 6510223377)) (node (lf 974931) (lf 7969741112153366380552) (lf 974931) (lf 974931))) (node (node (lf 12416458901) (lf 136347495235595) (lf 12416458901) (lf 12416458901)) (node (lf 1387172460461703188) (lf 1035930175722176552) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610379350219) (lf 1103492968507588616) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902529118) (lf 8560199054298754662412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228128799) (lf 1116994970222805003) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 1026915279752052780) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738332016672) (lf 1103475377529241626) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195173) (lf 828755800662294560) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 909828290805055524) (lf 548883)) (node (lf 53330676293663) (lf 1144019867529101376) (lf 53330676293663) (lf 53330676293663)) (node (lf 175926222913568) (lf 102260353220660) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1103512761327796256) (lf 15504007331) (lf 15504007331))) (node (node (lf 1663115) (lf 3277151) (lf 1663115) (lf 1663115)) (node (lf 88859811084653856798556166) (lf 1117019159478976519) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118760544960648) (lf 8412724206189379584058) (lf 118760544960648) (lf 118760544960648)) (node (lf 16712016101) (lf 134703731048522) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403094675) (lf 774704900767711243) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 1026906483659030556) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 1035953265466703958) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 8781650052977196253192) (lf 2007157) (lf 2007157))) (node (node (lf 85232590831888008332066826) (lf 1144008872412823596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107986675349635222) (lf 136347495612456) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 761941) (lf 1103489670241091596) (lf 761941) (lf 761941)) (node (lf 3350935) (lf 7453367392674450538516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3506491) (lf 8191327237512327004198) (lf 1597587)) (node (lf 106113677893777) (lf 1117009263874179083) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 1008922871206674484) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867797004484) (lf 1103478676869480486) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 253963) (lf 3228009) (lf 253963) (lf 253963)) (node (lf 57727649128457) (lf 981870486713860124) (lf 57727649128457) (lf 57727649128457)) (node (lf 5033730061) (lf 9371900858127027437632) (lf 5033730061) (lf 5033730061)) (node (lf 69826438291535) (lf 828739306377019400) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981059645553156100) (lf 1116978478555529244) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35737416605737) (lf 9371981903129110954012) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 9150612004428334268512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 8559955859918876213260) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236565) (lf 123154631229492) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559963) (lf 954857684640104492) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 134702523645972) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244303) (lf 8191093041535610290198) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 999917876880851032) (lf 10000375941)) (node (lf 11476967587) (lf 136348770959446) (lf 11476967587) (lf 11476967587)) (node (lf 6778560517) (lf 1026943867054456884) (lf 6778560517) (lf 6778560517)) (node (lf 128108608643239) (lf 1103512761998884906) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 864776894657495068) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 9150620994035402981440) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 8191029983444245594120) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546515) (lf 119855827861544) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 119852807651368) (lf 3959857203) (lf 3959857203)) (node (lf 16711950553) (lf 1103464381204840456) (lf 16711950553) (lf 16711950553)) (node (lf 1007707) (lf 720652911562194956) (lf 1007707) (lf 1007707))) (node (node (lf 103914654638229) (lf 102260353220619) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 864785692227010604) (lf 1564735) (lf 1564735)) (node (lf 1144036915530023070) (lf 1103486372377247766) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293467) (lf 1044917583902015510) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 55528894308389) (lf 1035951066443415563) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504384708614) (lf 8043735281518988918842) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076843046387410583718) (lf 134706147819630) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 103915460059301) (lf 9150422815860589019164) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 9371954912317672259668) (lf 6107603027) (lf 6107603027)) (node (lf 1007667) (lf 855785093397463048) (lf 1007667) (lf 1007667))) (node (node (lf 14564139157) (lf 94561490010123) (lf 14564139157) (lf 14564139157)) (node (lf 12416606375) (lf 105558888153128) (lf 12416606375) (lf 12416606375)) (node (lf 122610245066955) (lf 1103509461182251016) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388959) (lf 828747003763834900) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375596059) (lf 954868683179196480) (lf 6375596059) (lf 6375596059)) (node (lf 17114341567) (lf 8265123224305089069100) (lf 17114341567) (lf 17114341567)) (node (lf 123709890961569) (lf 1103490770692259866) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260711) (lf 1044936279357980704) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 8191246171619522560036) (lf 1138821)) (node (lf 10625612834976808796176) (lf 116554004594699) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691323553) (lf 1116994970222805044) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139264549) (lf 134702523777060) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745419427) (lf 1144040758250029158) (lf 11745419427) (lf 11745419427)) (node (lf 127557845942408) (lf 8486529196882861523002) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040878251) (lf 134705073340496) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013756563) (lf 837755301658050588) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 8412697168098940895260) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406036) (lf 1144040757645852758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958517) (lf 6051198665889813790732) (lf 958517) (lf 958517))) (node (node (lf 120407194837147) (lf 105557411659787) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 1117012562409111592) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 134699570298892) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 8560181044298291658772) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3350935) (lf 999900284157935664) (lf 872488965)) (node (lf 15100813457) (lf 119855827861590) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 1144030862041055284) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1103492970520854566) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 3244399) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 1116978477548240924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315431437) (lf 1035933474257289280) (lf 7315431437) (lf 7315431437)) (node (lf 13503584176538181550126) (lf 5534689829625983565832) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14295474325) (lf 94560953106443) (lf 14295474325) (lf 14295474325)) (node (lf 11215841098488869093392) (lf 864785690750451752) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348821) (lf 9372063005305799114848) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 675616915288408076) (lf 2023655) (lf 2023655))) (node (node (lf 18143888187405) (lf 126450682724363) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221098) (lf 1026915279751774252) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025195727) (lf 1103492969312894996) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195157) (lf 765694405394120726) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 8191327255104513048646) (lf 13221666949)) (node (lf 12013854883) (lf 1026940568519524363) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 1035953265466703924) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288199) (lf 1103500667773452336) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 1008892084880834588) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1026937269984608340) (lf 7449862223) (lf 7449862223)) (node (lf 15973810352) (lf 720650712538939400) (lf 15973810352) (lf 15973810352))) (node (node (lf 14563860629) (lf 125351036780551) (lf 14563860629) (lf 14563860629)) (node (lf 3959840787) (lf 136347495333928) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 1103472077786349576) (lf 1794139) (lf 1794139)) (node (lf 893021) (lf 792710505600253964) (lf 893021) (lf 893021))) (node (node (lf 8117288054694580748428) (lf 1008908580172857402) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823350956079) (lf 9150449846254446313516) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690018385) (lf 134700241387542) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440925) (lf 7010483408616565243930) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188972292462395396) (lf 3424599) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 88253503491431971867082756) (lf 1144037459715145824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035941177349128326) (lf 9150539925943575281722) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 1103500668712976446) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715081) (lf 3539327) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580123812) (lf 8043645193033766928412) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698586323) (lf 9150621005030519259220) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 999900281473581064) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14564139145) (lf 981879282806915079) (lf 14564139145) (lf 14564139145)) (node (lf 16577454265) (lf 1116998268757737512) (lf 16577454265) (lf 16577454265)) (node (lf 999920078253867210) (lf 666609718919331852) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204243271902) (lf 6125039689778361270292) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10805829787) (lf 105558888153099) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 9371927868729675431980) (lf 12819325087) (lf 12819325087)) (node (lf 123709958062240) (lf 1103472079396962336) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162411) (lf 8191327234213792120864) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 828759099465662500) (lf 155653)) (node (lf 12819095707) (lf 1026926277217255488) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 9150611975841031946284) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913024067) (lf 1103489671583268896) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 3342681) (lf 106507) (lf 106507)) (node (lf 125355869642914) (lf 1117018059967332359) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564253833) (lf 1035930175722405946) (lf 14564253833) (lf 14564253833)) (node (lf 1621353597059760168) (lf 1103500669115629636) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1543675923) (lf 105562176487435) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 8043735265026314502172) (lf 1433647) (lf 1433647)) (node (lf 981901281160872082) (lf 1035947767908483158) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023651) (lf 882780299124572168) (lf 2023651) (lf 2023651))) (node (node (lf 972878685320429704) (lf 1026915279751708683) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12819161239) (lf 1035944469373550632) (lf 12819161239) (lf 12819161239)) (node (lf 6510321755) (lf 1103472078054785036) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 8191075026037589147668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3473717) (lf 828755801064947750) (lf 1204359)) (node (lf 123705863954589) (lf 1008922873824018516) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194305118368) (lf 1008911876090232884) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 107598678076773038304280644) (lf 1103492970386636836) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 774698310208405636) (lf 3391845) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 57727112241189) (lf 1144050654123114616) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698537163) (lf 9372062984415078187066) (lf 14698537163) (lf 14698537163)) (node (lf 15973564586) (lf 1103509466550960216) (lf 15973564586) (lf 15973564586))) (node (node (lf 46731190509587) (lf 85770967367708) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226795) (lf 8486511165991677591580) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 8486529214475047567450) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 7010429357724455305228) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073868947) (lf 5771788299) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576115739) (lf 1144037459110920232) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008927827197329564) (lf 1103464382010146836) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326217) (lf 8191048005539336503318) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 107764488208452) (lf 2483200005)) (node (lf 2617548835) (lf 125351037157387) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 136347495612468) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 1103512761730449446) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (node (lf 11611234467) (lf 8043555121041219354652) (lf 11611234467) (lf 11611234467)) (node (lf 12249124504285802430476) (lf 8486484164185122619456) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1958063) (lf 8191020976244990836744) (lf 1958063) (lf 1958063))) (node (node (lf 10256777031044682629126) (lf 105562176487464) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953460911) (lf 1035922479140667432) (lf 12953460911) (lf 12953460911)) (node (lf 1549304248486510676) (lf 134700107522068) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1693419988130267224) (lf 7305604284502109274124) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10478164982626875768844) (lf 139646432870411) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953559227) (lf 7822257251347178405932) (lf 12953559227) (lf 12953559227)) (node (lf 140202699612367) (lf 1103512760522489876) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 999900282413105174) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3244369) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 1144034161180262490) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1144050653250650164) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 134703463465030) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 11068532859376786292772) (lf 7084387479601361141788) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 8412697198885266473044) (lf 16040714439) (lf 16040714439)) (node (lf 958515) (lf 8191093033839028895752) (lf 958515) (lf 958515))) (node (node (lf 14563860617) (lf 126450682626059) (lf 14563860617) (lf 14563860617)) (node (lf 12550824083) (lf 981886979388424232) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 1103486371437723656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16376365244) (lf 999900281742016524) (lf 16376365244) (lf 16376365244))) (node (node (lf 1302559) (lf 1035930177937129530) (lf 1302559) (lf 1302559)) (node (lf 11732696719070832476190) (lf 9150539918246993887276) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12986944728738600517712) (lf 1103469879971020826) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211553) (lf 8191327230915257237530) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 8191147092427720228900) (lf 286731)) (node (lf 14966841503) (lf 1116998269764829248) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 9372062976718496792620) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 1103500666699710496) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155211) (lf 3473755) (lf 1155211) (lf 1155211)) (node (lf 1368103) (lf 1144039658738401380) (lf 1368103) (lf 1368103)) (node (lf 15637979273) (lf 8486484160886587736122) (lf 15637979273) (lf 15637979273)) (node (lf 15638257893) (lf 1103500669249847366) (lf 15638257893) (lf 15638257893))) (node (node (lf 5570224147) (lf 139647037456395) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 9371900838335818137628) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1035951066443415638) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 999873890375827464) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1116987274648551468) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096216887446) (lf 123151745466408) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510321749) (lf 101164466003980) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 8191102047635353419796) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3391803) (lf 999900283486847014) (lf 1335435)) (node (lf 10805813393) (lf 1035944471588290644) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 1144019866924613684) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304034852) (lf 1103509463061299236) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 253969) (lf 3539301) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 864776894657396764) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315529803) (lf 8412670166292385923136) (lf 7315529803) (lf 7315529803)) (node (lf 7315693613) (lf 5460866824533992112136) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801122309) (lf 1026906483658555403) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040583343) (lf 9150611967044938924060) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 9371981937213971415130) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 666609716033650700) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043618171440365453450) (lf 123151745187847) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104751532957843482) (lf 1144040757645852712) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701911) (lf 1103473178103300116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 8191075027137100775446) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 999907981276201030) (lf 10000343173)) (node (lf 6644097059) (lf 126453166162006) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 1035947767908483124) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 134701583564842) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433739) (lf 3539315) (lf 1433739) (lf 1433739)) (node (lf 12550758563) (lf 9150359765465805717532) (lf 12550758563) (lf 12550758563)) (node (lf 6376005711) (lf 8486529200181396406336) (lf 6376005711) (lf 6376005711)) (node (lf 17114718383) (lf 6272568599774962565128) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671546515) (lf 9060401192) (lf 10671546515) (lf 10671546515)) (node (lf 12953460881) (lf 105557411659816) (lf 12953460881) (lf 12953460881)) (node (lf 15101272277) (lf 16443179131) (lf 15101272277) (lf 15101272277)) (node (lf 1121531563521802424) (lf 828750301761896460) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 86322065875085) (lf 954865384644313146) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 9150422824656682041388) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621479582) (lf 1103473178237517846) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195163) (lf 891795194960723990) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3375445) (lf 1237127) (lf 1237127)) (node (lf 29140078370853) (lf 1026943869403299936) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 8412580091001303466042) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 118759604838488) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957257) (lf 3506557) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 8264979100320919928860) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513262256791076880) (lf 8412724220483030745172) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 974899) (lf 8191102041038283653128) (lf 974899) (lf 974899))) (node (node (lf 14563942549) (lf 136348770959400) (lf 14563942549) (lf 14563942549)) (node (lf 11363716796102272647188) (lf 1116994970222805032) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350171) (lf 134699301863432) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902529086) (lf 8191327223218675843084) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375612447) (lf 1144016568994218042) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117051) (lf 1035922479141011500) (lf 140200686117051) (lf 140200686117051)) (node (lf 12986944727638820388896) (lf 134702523695130) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162407) (lf 828759099197227040) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548899) (lf 3211569) (lf 972878685588357156) (lf 548899)) (node (lf 53328528777233) (lf 1144019866924613643) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421881) (lf 981886979388424244) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859779) (lf 1103473179177041956) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 10847144904496058220550) (lf 1117019160485757030) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127556637982856) (lf 8486511182484352008250) (lf 127556637982856) (lf 127556637982856)) (node (lf 1908965) (lf 1103509465611436106) (lf 1908965) (lf 1908965))) (node (node (lf 10403111059) (lf 85765396856839) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 1035913683047989276) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 1117018059967332438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 991349) (lf 5534689831825006821388) (lf 991349) (lf 991349))) (node (node (lf 85232590957989897410068490) (lf 102263641554996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974287171734) (lf 139646433148968) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6241820701) (lf 1103490769752735756) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 882786896194338836) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3522875) (lf 8560262118987189125158) (lf 1597603)) (node (lf 123705863938193) (lf 1117009265149542484) (lf 123705863938193) (lf 123705863938193)) (node (lf 5570617411) (lf 1026937269984591924) (lf 5570617411) (lf 5570617411)) (node (lf 1099005867797004452) (lf 134702523793446) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 385035) (lf 3309929) (lf 385035) (lf 385035)) (node (lf 10920940892388331929636) (lf 1008892084880736284) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7315529797) (lf 981890277923536960) (lf 7315529797) (lf 7315529797)) (node (lf 69826438291503) (lf 7231754255613330292744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537312403) (lf 1116978477548142603) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605713) (lf 9372062967922403770396) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215052822) (lf 9371972933313251541088) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2040055) (lf 8781316788803793485836) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236557) (lf 125353386082356) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399583387) (lf 94563771777068) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451415) (lf 1103486372243030036) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 828753600967917590) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 1044957171689521246) (lf 11074117765)) (node (lf 12013838499) (lf 139647037456470) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 1035951066443415604) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726957799) (lf 134702523875376) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695879) (lf 3424633) (lf 1695879) (lf 1695879)) (node (lf 59926672416811) (lf 954848888547082268) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 9372062987713613070400) (lf 7449731147) (lf 7449731147)) (node (lf 17114718415) (lf 5903651732698609958920) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805764245) (lf 119852807553035) (lf 10805764245) (lf 10805764245)) (node (lf 3557187619) (lf 123151745187880) (lf 3557187619) (lf 3557187619)) (node (lf 1843417) (lf 1103466580228128776) (lf 1843417) (lf 1843417)) (node (lf 1007675) (lf 828752500785184780) (lf 1007675) (lf 1007675))) (node (node (lf 103914654638221) (lf 981886982408585274) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244527) (lf 8043645201829859950636) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 1103489670912180246) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 8191327228716233981974) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740061023700435124228) (lf 3539285) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 55528894341157) (lf 1117015860944044039) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504854511622) (lf 8265096210403906191418) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870068535266164902) (lf 1103489673596534846) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 9371783744745506291740) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 8486529211176512684116) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 891813890416492552) (lf 811091) (lf 811091))) (node (node (lf 12416458889) (lf 837764092583575563) (lf 12416458889) (lf 12416458889)) (node (lf 12416606359) (lf 981890277923356712) (lf 12416606359) (lf 12416606359)) (node (lf 122610245066907) (lf 1103512759717183496) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310388927) (lf 7010456383720266088468) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112407) (lf 954868679756480523) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117039) (lf 8412697176895033917484) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709958095064) (lf 1103492969715548186) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 1071957877122252832) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 8191264186018032074788) (lf 1204357)) (node (lf 10625756950164884652048) (lf 116557561380948) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115557171377) (lf 1144016568389681204) (lf 106115557171377) (lf 106115557171377)) (node (lf 55531981545509) (lf 101166076616740) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503515811) (lf 1144040757645852683) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 9150611983537613340730) (lf 1663051) (lf 1663051)) (node (lf 16040681643) (lf 134705744511056) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161240211) (lf 837755296490422283) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 8486484144393913319452) (lf 11879702695) (lf 11879702695)) (node (lf 9002984002601856041108) (lf 1144050653250650198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053))) (node (node (lf 102814874558611) (lf 105562444922932) (lf 102814874558611) (lf 102814874558611)) (node (lf 2039993) (lf 1144034160575987752) (lf 2039993) (lf 2039993)) (node (lf 14832853149) (lf 1103500665357533196) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 909808493958610964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 8191327243009885143088) (lf 1409359877)) (node (lf 15101075617) (lf 119856096297046) (lf 15101075617) (lf 15101075617)) (node (lf 14161584323) (lf 119852807929908) (lf 14161584323) (lf 14161584323)) (node (lf 57731273482311) (lf 134701315129382) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 10994466657705893576714) (lf 1144000075715117084) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124504285802479684) (lf 1116998268757917760) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 13503584176538181550126) (lf 5682263782215928414216) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14295408773) (lf 9060122664) (lf 14295408773) (lf 14295408773)) (node (lf 11215908654132681342992) (lf 954857684640038952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 9150621013826612281444) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 6125012663782550487052) (lf 2039929) (lf 2039929))) (node (node (lf 85837127537679366701088780) (lf 136348502523956) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 855787295844221082) (lf 1035922479140732972) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862875) (lf 134700107169812) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 8191120063133374562326) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 8560289158177139441734) (lf 13221798021)) (node (lf 15235080355) (lf 1026940571136852058) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 1117018059967332404) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608413863) (lf 1103503966308384816) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842271574581133446) (lf 3539321) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 59926672416805) (lf 1026906483658752028) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 1035944469373567060) (lf 13893198023) (lf 13893198023)) (node (lf 1949872) (lf 8191075019440519381000) (lf 1949872) (lf 1949872))) (node (node (lf 10805764233) (lf 125353386082344) (lf 10805764233) (lf 10805764233)) (node (lf 1532083) (lf 139646432870440) (lf 1532083) (lf 1532083)) (node (lf 52233044189211) (lf 1103473177297993736) (lf 52233044189211) (lf 52233044189211)) (node (lf 1711434936395595868) (lf 882806691430170636) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 8117414157133615939732) (lf 1008908580441292858) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 69823350956063) (lf 954857684774584364) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018337) (lf 1103500666028621846) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473693) (lf 7305631313796454940698) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188972292932182022) (lf 3490135) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 88255274378863047984037892) (lf 1144037459110920203) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564253893) (lf 9371900854828492554298) (lf 14564253893) (lf 14564253893)) (node (lf 57731273498665) (lf 1103503967247908926) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456905) (lf 85770966892555) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 8265006121918684200988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 9371981933915436531796) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 7305766411889671651336) (lf 2023669) (lf 2023669))) (node (node (lf 828750302433935496) (lf 981879285827190828) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416508055) (lf 1144019866924613672) (lf 12416508055) (lf 12416508055)) (node (lf 999920078253867162) (lf 1103464381473275916) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204243271870) (lf 828750302298767380) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805829783) (lf 105562445103168) (lf 10805829783) (lf 10805829783)) (node (lf 17114325179) (lf 8412724198492798189612) (lf 17114325179) (lf 17114325179)) (node (lf 123709823844512) (lf 1103473178908606496) (lf 123709823844512) (lf 123709823844512)) (node (lf 3195179) (lf 828753601907441700) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 7010555471708161441828) (lf 286725)) (node (lf 14966579355) (lf 1026926274868150283) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 9371972904725949218860) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 1103490771094913056) (lf 15504023779) (lf 15504023779))) (node (node (lf 221195) (lf 3359067) (lf 221195) (lf 221195)) (node (lf 1026915284114751620) (lf 1117018060974129252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995657) (lf 1116994970223034426) (lf 15637995657) (lf 15637995657)) (node (lf 1621361843598311464) (lf 1103509465208782916) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 1812111379) (lf 9060401163) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 8265096193911231774748) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1117012562409111638) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 891787498379329544) (lf 2023635) (lf 2023635))) (node (node (lf 972878685320413320) (lf 1026915282369413164) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16577454247) (lf 1117009263874179112) (lf 16577454247) (lf 16577454247)) (node (lf 6241869909) (lf 1103473177566429196) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 828752501322055700) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3506485) (lf 828759099599880230) (lf 1335431)) (node (lf 12953329823) (lf 1008922871206674443) (lf 12953329823) (lf 12953329823)) (node (lf 869299194305052832) (lf 1026926274868150324) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 107598678076773038304280612) (lf 134701180911652) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 774704907479523466) (lf 3424613) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26940786663433) (lf 774704900767809564) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698504387) (lf 954868679890862144) (lf 14698504387) (lf 14698504387)) (node (lf 15168258218) (lf 1103512765085892696) (lf 15168258218) (lf 15168258218))) (node (node (lf 46732801122323) (lf 85771235803164) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 9150593952646429409308) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 9150612001129799385178) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 6862900449933387776138) (lf 9328836660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 1117018059967332392) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1103466581033435156) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 6125039690877872898070) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 1044942878038360132) (lf 4630683653)) (node (lf 2885984291) (lf 125353654517846) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 139646433148980) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 134702523826218) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (node (lf 12550774955) (lf 8264916049926136627228) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 9150566950839874437184) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 8559955857719852957704) (lf 17114718439) (lf 17114718439))) (node (node (lf 1252047976952643590) (lf 105557411561483) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 106114751766673) (lf 1116987273641295912) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248956297302) (lf 134700510175258) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775325369) (lf 693631313797922828) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521223397517) (lf 139647305891892) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107373) (lf 837764094462738476) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612319) (lf 1103466581167652886) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293463) (lf 8191210135125922136086) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3260753) (lf 319495) (lf 319495)) (node (lf 29139809902627) (lf 1144034160575987723) (lf 29139809902627) (lf 29139809902627)) (node (lf 1026937276495052932) (lf 7822284280641524072506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 134703731900490) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 11068532859376786292748) (lf 7822257242551085383708) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 8486484175180238897236) (lf 16040845519) (lf 16040845519)) (node (lf 1007735) (lf 828753600028393480) (lf 1007735) (lf 1007735))) (node (node (lf 14564139159) (lf 126453166161960) (lf 14564139159) (lf 14564139159)) (node (lf 29140480991253) (lf 1008908577555300392) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584816600607743361050) (lf 1103489669972656136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 1044936278015803404) (lf 2089087) (lf 2089087))) (node (node (lf 2214846491) (lf 1035930175722176523) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 9371900847131911159852) (lf 12953575611) (lf 12953575611)) (node (lf 12986944728738600517664) (lf 1103472078994309146) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 828753601639006240) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3506477) (lf 882806693040783396) (lf 548875)) (node (lf 8191210140627843104918) (lf 1116998268757737483) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047604256) (lf 864793387331960884) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892579) (lf 1103503965234642976) (lf 1892579) (lf 1892579))) (node (node (lf 1269899) (lf 3490139) (lf 1269899) (lf 1269899)) (node (lf 56628003282983) (lf 1144039658134208523) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638143113) (lf 9150566947541339553850) (lf 15638143113) (lf 15638143113)) (node (lf 16712016103) (lf 1103503967784779846) (lf 16712016103) (lf 16712016103))) (node (node (lf 3422773267) (lf 85770966990876) (lf 3422773267) (lf 3422773267)) (node (lf 3154468903) (lf 981870486714236956) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 1117015860944044118) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 1116987273641295883) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989974287270054) (lf 125351037157416) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 794717) (lf 1103486371706159116) (lf 794717) (lf 794717)) (node (lf 3318163) (lf 8191120062033862934548) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3440955) (lf 8191210143922015158310) (lf 1597579)) (node (lf 12953329821) (lf 1035944469373550603) (lf 12953329821) (lf 12953329821)) (node (lf 4765294659) (lf 116554004594740) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1103512761596231716) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385041) (lf 3457383) (lf 385041) (lf 385041)) (node (lf 57727649128485) (lf 954848888546983964) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436432397) (lf 8486457142587358347328) (lf 5436432397) (lf 5436432397)) (node (lf 892973) (lf 5682227753418909384712) (lf 892973) (lf 892973))) (node (node (lf 10182836931262867980292) (lf 1026906486276390940) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1450033) (lf 9371972895929856196636) (lf 1450033) (lf 1450033)) (node (lf 65427317907479) (lf 9372063002007264231514) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986798679) (lf 7969660049559096819724) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539877081226) (lf 123154362794036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11585104749883086422042) (lf 1144050653250650152) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001951) (lf 1103475377126588436) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162383) (lf 8560009908611962896406) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 111063023091786) (lf 11074084997)) (node (lf 3422904355) (lf 136348502523990) (lf 3422904355) (lf 3422904355)) (node (lf 6778560579) (lf 1117012562409111604) (lf 6778560579) (lf 6778560579)) (node (lf 131407277777123) (lf 1103500667370799146) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695883) (lf 3252619) (lf 1695883) (lf 1695883)) (node (lf 6862972516324592599178) (lf 9371720694350722990108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 9150611986836148224064) (lf 7449747535) (lf 7449747535)) (node (lf 17114718439) (lf 7305586267904576503816) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237139) (lf 5771689995) (lf 1237139) (lf 1237139)) (node (lf 864788446912544912) (lf 116553870114856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777877) (lf 1103458883646619656) (lf 1777877) (lf 1777877)) (node (lf 1121530463204868280) (lf 7010483400919983849484) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 103914386186389) (lf 954865381221548043) (lf 103914386186389) (lf 103914386186389)) (node (lf 12684992669) (lf 9371783753541599313964) (lf 12684992669) (lf 12684992669)) (node (lf 9371954918371161129118) (lf 1103475377260806166) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244315) (lf 8191246163922941165590) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 55528357437477) (lf 1026943867054456843) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664488512300269574) (lf 9150449853951027707962) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394278) (lf 134705074077790) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511147) (lf 8412553052910864777244) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 8486511196778003169364) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 8191120055436793167880) (lf 1007715) (lf 1007715))) (node (node (lf 12416360585) (lf 139647037456424) (lf 12416360585) (lf 12416360585)) (node (lf 1387172460461588500) (lf 1144016568389681192) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 121510733439179) (lf 1103500665089097736) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093884496544902398014) (lf 8191029990041315360788) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080595991) (lf 1144016568389681163) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 1116987273641639980) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212065) (lf 1103486372645683226) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 891813892027105312) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 999900283352629284) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 116554004594695) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 1008908577555300404) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 1103475378200330276) (lf 1859747) (lf 1859747))) (node (node (lf 3020136461) (lf 3375457) (lf 3020136461) (lf 3020136461)) (node (lf 10847144907794660253702) (lf 1117019159478976523) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1044953874094915720) (lf 9150593969139103825978) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 2040041) (lf 1103512764146368586) (lf 2040041) (lf 2040041))) (node (node (lf 12013723795) (lf 85770967089180) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 1116978477548617756) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 1144039658134208598) (lf 121510599237781) (lf 121510599237781)) (node (lf 958565) (lf 5682263784414951669772) (lf 958565) (lf 958565))) (node (node (lf 87421711769747) (lf 102258474123275) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107989973884518550) (lf 1008926169741606952) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 761885) (lf 891789700288266252) (lf 761885) (lf 761885)) (node (lf 3514795) (lf 8191237155624174780436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3277119) (lf 8560289140584953397286) (lf 7158066364012550996100)) (node (lf 123708011454621) (lf 1144030862645379156) (lf 123708011454621) (lf 123708011454621)) (node (lf 97322144410151951708749891) (lf 1035944469373550644) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099004218327990436) (lf 1103489671985922086) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385031) (lf 3342697) (lf 385031) (lf 385031)) (node (lf 10920940892388331929608) (lf 1026906483658653724) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436383245) (lf 1008911876090413120) (lf 5436383245) (lf 5436383245)) (node (lf 1648378493358686254) (lf 7453115184498247565320) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14295408787) (lf 1116978478823964700) (lf 14295408787) (lf 14295408787)) (node (lf 35737416572945) (lf 94561490010152) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511432038389123694614) (lf 9150621011627589025888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 7231799293808627335180) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129505521691) (lf 125351036878859) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911276699) (lf 981879282806980652) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451407) (lf 1103489670777962516) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 747680006884605974) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 909835981749305414) (lf 13221601413)) (node (lf 15235063971) (lf 139646433148939) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910645915652) (lf 1117015860944044084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777095) (lf 1103490772168654896) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 85767678754844) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 981901273039814740) (lf 6375989319) (lf 6375989319)) (node (lf 16040927409) (lf 6125039683181291503624) (lf 16040927409) (lf 16040927409))) (node (node (lf 10134659209) (lf 123154362794024) (lf 10134659209) (lf 10134659209)) (node (lf 3557187603) (lf 125351036878888) (lf 3557187603) (lf 3557187603)) (node (lf 16711950553) (lf 1103469878763061256) (lf 16711950553) (lf 16711950553)) (node (lf 1007725) (lf 7969732107153134878732) (lf 1007725) (lf 1007725))) (node (node (lf 121506840682637) (lf 981886979388424203) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244511) (lf 8265006130714777223212) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690051161) (lf 1103490770423824406) (lf 53332690051161) (lf 53332690051161)) (node (lf 3375389) (lf 6125039693076896153626) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188959098322862084) (lf 3359063) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 55528357404677) (lf 1117015861950873696) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768159698950) (lf 8412670162993851039802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 1103492972131467326) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511141) (lf 7822284264148849655836) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151171) (lf 9150611997831264501844) (lf 5839151171) (lf 5839151171)) (node (lf 811059) (lf 101164197216264) (lf 811059) (lf 811059))) (node (node (lf 14563942537) (lf 864785690750451723) (lf 14563942537) (lf 14563942537)) (node (lf 12819308711) (lf 1026926274868150312) (lf 12819308711) (lf 12819308711)) (node (lf 122610245001371) (lf 666609718516678668) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310257855) (lf 7305604288900155785236) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596055) (lf 954868683447631936) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117023) (lf 8486484153190006341676) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 134700509823002) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326247) (lf 8191210140623480274976) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 999889283538616356) (lf 1335429)) (node (lf 10625756967207516225552) (lf 981901273039798283) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115557105825) (lf 954868679756480564) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930430971941) (lf 1103486373316771876) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 95118293049477) (lf 3514795) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035923583015338118) (lf 1144050653250650119) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 9371972912422530613306) (lf 6107553867) (lf 6107553867)) (node (lf 15235375275) (lf 134706147213392) (lf 15235375275) (lf 15235375275))) (node (node (lf 7748434236364146507923) (lf 864776894657298443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 9150566931048665137180) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 8412724223781565628506) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007269) (lf 6272559594774731063308) (lf 2007269) (lf 2007269))) (node (node (lf 120407060603027) (lf 116557292929076) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 1026943867054456872) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 972854493581082636) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 8191327227616722354196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 104465953325118) (lf 2483101701)) (node (lf 123708011454609) (lf 123154362794070) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 123151745466420) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 1103500667102363686) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994520702000933650442) (lf 774704901304713244) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249052440094292082700) (lf 1144019866924793920) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1958119) (lf 5903624711100845686792) (lf 1958119) (lf 1958119))) (node (node (lf 117108525670533) (lf 3489988619) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681310224) (lf 981879282806915112) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769431) (lf 9371981942711529554020) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 6272586616372495335436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164982626875818004) (lf 136347495333899) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 855787295844155546) (lf 1116987273641361452) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195679) (lf 1103500665894404116) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 891813891356016662) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7231862348606289805445) (lf 3539277) (lf 8781650087062056714310) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 1035947767908483083) (lf 12013887651) (lf 12013887651)) (node (lf 15369674949) (lf 1144039658134208564) (lf 15369674949) (lf 15369674949)) (node (lf 131407143526599) (lf 1103509463866605616) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 59926672416781) (lf 1035913683047710748) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972619) (lf 1117009263874195540) (lf 14966972619) (lf 14966972619)) (node (lf 15973810352) (lf 828752500516749320) (lf 15973810352) (lf 15973810352))) (node (node (lf 12416458903) (lf 125351036780555) (lf 12416458903) (lf 12416458903)) (node (lf 1466531) (lf 864793387331960872) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 1103475376321282056) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007261) (lf 909828289194442764) (lf 2007261) (lf 2007261))) (node (node (lf 8117414157133615939724) (lf 1026922978682372154) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823216705567) (lf 8043735273822407524396) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332689952801) (lf 1103503964563554326) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 720660608143589402) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122437) (lf 3178841) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 1035953267681312868) (lf 125905692565667) (lf 125905692565667)) (node (lf 15637995717) (lf 981886979388653626) (lf 15637995717) (lf 15637995717)) (node (lf 66527500754985) (lf 1103490773510832196) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879587985) (lf 9060024331) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580123788) (lf 8412580074508629049372) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916691) (lf 9372062998708729348180) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8191210127429340741640) (lf 2007267) (lf 2007267))) (node (node (lf 972865490509791368) (lf 981879282806915083) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 16577405095) (lf 116554004594728) (lf 16577405095) (lf 16577405095)) (node (lf 999920078253801626) (lf 1103466580496564236) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140204243140798) (lf 7010483405318030360596) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12819112095) (lf 981890277923356683) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866543) (lf 9150593961442522431532) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859683) (lf 1103475377931894816) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7969741127546529169444) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p42135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188468551d58066119a8e9c27320f147460fe80dca39f00d423351cd84a20a228e5c14f023d472606280c90ba51ed63fe82be817f1ed405f51c78aaa17f28e2c22f08551e3603180bf00c61e328e1c2d106754706204821aa37f037407c80ff03c546f6426879aa377018c045878f235146e68b3821ea36f10cc2505127a24e02fa87fc30f21fd1ebe048831b01b901e603180bf0f5e237c3cd8079000e4672427c34b01b91ece05f87af0f66237c467879b109e01dc004846ea10f421c27651b580de0c7406e514980fa452410f51b383e2021c8d751a580c646928d8c4e70ba546be085814aa35b0e5c0af838e8f6f02fc3db91ab912a22fc35d47ffa2521ffa8d4c4c900c610cc23851a780c611c28d2c00900ed1ee63dc80bea347018c0a250858bbe42128d0d12910c9467e3d780bea33b0a2c14948c791ce231c37d519b8baa13b28ccc063054600fc03a51978692109a8cad129102d464e07482a706121fd28c8c063008201da8c7c409067d46362ef84eca2131da435d47f580c644bc44a87f5052200440039108a25f018c3d187c7225d449e8938296906f22f441b518b8f861f3a889c017017e444c3c34803912a200a42ac83b10a9462602a82f5230f094c14147b18f6202fa88ac3a7017e44540c85085817e13b484287aea30b0c8436c5183a2c6104a8c0c0f9069d45fe8a4821aa2fb0d2417f517b80c6038404c807722521eaa8bcc10b02850aee1d382baa2ef161427a85a90ac545d62d48d34a2e70c7c202517181120aea8b7d15b056a1fe446c515b8e2a456a8b6c333082545ae1ec840aa2d323d4416c8e71059459e3e187e6900322f440047ad900622543d6516581f20be41a740a1811a03e417c80a0a2c7235442051618e82457e3ae88d311ce23923fcc8c30ff143ee05f90fb00ed1e5e3cb8872a2bb42b42f3515b8e4a1d028acc8f51113239c44448d591ae23528abc7b7017d455643e889f11f121be473886ea1b71c6c1a9836a9057102c86d882a8edf1cb42d6876ea2a70d4c1b451518cf641e2478c8f311e2438a3ddc7bb11c21e723f6c0f50fd9451e38d8353228d453e03387b50fe602fc3598298a29b0af43fec0bf22261ff23fdc8df0ff5452e124864705311fc646787f0a2931f9c894c8cf0f3d052e03280bf2252052a8a3c36921960eaa8a2c8f31055450e38d836921c21d02052c08d014920563fe881506751ea647087a8a1fb43f419d507d8df61d7483e88c4a2831e643b7513f8e2a1e6487140a180aa028289ac08900ce092489a82bd0fde44f647087fca24f449c3f8512580ce44d23f6c08d009602823c9c04b009a07823c7c855017e1e4c3dc47858fda1fd43c2878f0f36214c892513b8f6602fa892d12500f144e6467884ea26f1fd444a8852a26b09241495133886614b423b5131821644aa897c075000a050a40ac8e1102944b689480bea2571e3405f47c3919e1f0a894c7c3224f233c3d9478d8f1a1ed219ec0bf0f6e0cf440dc78f1035449600484708f7f237c3df512380ca00fc074912180ea447e05f90fba1f61e6a88ec8bd0fa1446e1398d0a8f8b21343f1478d8f1a1f140a140a3811a028a882d1050fd944660f78142a22f237c3f647cd91c21f32426c8df109944563e6911391c21ec2888c41b0809443e3f1821c8357023c0d5510d818a0d3a885c7c5117a1fca884c14300ea441e3df910591be1e6a881c8e10f7544063c787f485171fd405f878f0f6d0a16142801f051543fe1248290a1fb02fc40990fb91be1eba5f8c72917e143e6836873ea1ef008401a8282a1eb1db43ccc8f10f32238e471875c835f023c0d750f389c6174a837c72520dd43c627185f4a1df036420250ed8d8e1df2865d0cb105543ae12d825d0e2143a62a8871d073e1d323cbc79711b5439e3908764a1cb062c0df50e38e4a433a860d0c110554386469882191ce20823cac8d50f2a210420550df865e102a86ac75d0bd2435447250bf8e3a42fa86ed097006d436e3cc883ca1b3156485d50d78bca21bc86ac8e71131434e10b840ca1a304ec0ee50cf8ea21dba411c823081a1e5442050cd91e2432e479881ea1930dac84cc75d2132208a3a1c7150e85232646486faa18f1f6c438c8d710e1221e44388f30fad431643690c391e6221a860c8f311a142fe3478748a17b03fc1a750bb8e3a1a5c3a4487791e621da85cc7db216f235c41150b5869a0d1406e50b3879a1d92858c325059d42be2f290ad91aa235c44d46338e3e18ca855c25504a60f02854c3ed0779173622085cca14f0f1c1e050a5818a03242e550a387961d92000c009000a0004265852708de0514850c851213f22f43e2465b8ca2196c388509d8e2e18b484dc75d114e426646b88e8a12f095412b8710a12b1b6437083212127139c06e4f6f9f3e3dbc2938f98a12308042e5508f8b5617a2846c0c301a209023a7c5530e9d422e38e874ea113035c1205087909a421646f88608b9b024c26e84a88b93173406c85c8a1071d7420588e511ce20fa840c3cf0ec941fe2b0875d110e41f647988e2a0f7096416750798e2a1d0431388d3114b239c452507785ca41d63ae880d118623aa839c5850ac541c638a87250ea219cc33b86790d6241be3a0876d20db2344835c8f311e141a608e81a8a0cf13f427f8036a0cb16143a985a909ea158239fc7150e7d) (q (ReplayFast.packedGroup 6 0x41a627181fb20d215d411a85ca91d3019429688e924f742840a247a780860194071809911ae1efc3d340998376026293cc71f051149de02080eb056601d293ac60f0d4149ce2d081e2a4e30104238926fa37a01da936c203022a069a834c57520d149ae31f86b6a4d315542fd47e581321f9410e526783ea050a8f3c63108ce12242cd851a8f5b0c3c12487aca0c31e6c03a50598c2e479a82bd059099a135c82b5059a0c2132c82c465f8cbe19943885265854643fa931c5a30ec9111639c877a888711142218710a22b022418891148f6b022418883a70f694986321807b220b44141494fb182be3ec292fc41f0ec93f060ae8fc0a4bb0c7c07f841b069d496e2798560a33f467c3e752598b520872470c03b11c1495e84f92558f4201da929c245233249468828290a49f1ffc03b524d80da082406e441d883a1d92925c0770f4a21ac2765249899e43ea923c00500ed491602980a4a4871b543bd510f8f7e443a920c6090c6548fe36086a4a47b10141e49226a4771614462523986420d3a91bc48f0301474603691d0a46b0384919c03b00ed48c6300862aa45f133c8a6522d807e01da910c0f900aa4882915c79b00f548a61d381f10321489e1ae83c0a44b0f3c18043eb87d60372911c6a704ae1824144522185f2029290fc20d21254876217846ea4371b0c06e47e58f521f9290cc5930eb9485e149801508e14856271847aa4270c2432086b6a1270cb484947ab8c121a9a097c099025e1ef43d5521186a60ea2907c8cb10b6130a906c5e30439482e32b847aa413442c14c5207a13e1e2a8c9c89f232548168a288e2a4071c743b251678bba149410e9167028948062968144a3ff42ac14151fd887211ea8fdc027050547e640d833ea3ef18ec23d51f5a25201f28f9c055014547c63c8881ea3df10bc23851ed83a2028a8f5c04b0145477e3009078a3b30cb48ddc4e501b946de1e681dca3671de42e851a7a13618aa8d1c0f70149467e8948076a33b44a403a51938f3601f28c7c05301511eb604c87ad057910fe3ae8845081910f621f843d0e21463603a81d7a20e44620eac1d503ae1d9240ac30705a6091c40a82bca2f7239444e85e4a29f12f442e88e4a29744043d1807c872b43fc3f9909f22310e361c687090729452614b9137a26e11c2884c4db2211451e0319148a283019c8ce512780ce449a89fc751228144d618b914ea26713448dd478580d21e12891c1e9224541ce18891de8577022415d506f899a4632479c30b231d23be04591b691db0c548d948eb80d2452a474c4d32265239e3a8913e91c302148bd48df8ea241ba46bc1e923b1233e0f491a2919b07a48c948c98996469a461c30f226923063aa91468e9f1c743a7407580c601d203dc06300f501de031807680fb018c03e45698ea615a22b2c7530ac915863a985608c531c5c314462b8e2e18aa0c8c08703210a460338290857b022415e4193810e064a0cac087032911ce034847288e301a42384099810a0262237c06908dd11de034847688eb01a423a429580ce0a5214cc06705310a4e0338292852f019c14b414580ca05120a3c065028d05260328148828701940a1436d8e360db21b5c71b06d50dbe38d836e8a2b1c6428a45138e32144a288c7190a210da638d8368857f022415f44a1811612823a0c7150e811dae3a8876a87531d541d445678ea6159a2b1c7530ac522fe3a99072875f1d541d743ad8eaa0eb21d5c75507551d1638a87448a1f1c64287476d8ea21db23b8c7510ee118b638b862c8c4b1c5c31246278e2e189a45ec8d7119121ee46b887a914f235c45348b991ce233242cc8e710b1202647388088fb3239c3ec4789919e1e22459c8cf11651ef646787bc913f237c8cf478391be1e0a423c8df117121164238844906b211c41a4829908e20a2408c84710211f8642387e0913b227c44e488f913e223a43ec89f10f921ce44f887290bb227c42e47df913e1f7a21bc8c3086d22be46188ae90b7230c42d48a9918622a23c8c8f30f2120ee41d88c0916f20ec45b488590762212435c83b10d5225644a88be916b225445a4893917a224a441c8bd11051fa645e87e88f0f23843c3484b91c2212a3f5c8e10fd51d76477875c91cb23b43ae48cd91ca1d72465c8eb0eb92316474875c8df7233437d484991961bea3c8c8c50df510de4248436802f1e4400b478b8f16005a3c4c789002d1e1e3c380168f071e0c00b517f81d2018c8bf50ff80ce43fa88cc10b00ca44628f4c1e723d1454e38d9152a2ef1d4c8bb476f8ea21dba858c091216112a604984a88153023405446358e3e18d214fc06f053d0b3e04882cea0f7024483d47498e3a1d2228dc7210a35029e04680a68c731c7c31c46378e3e18da290c7210a411476390851c8a331c8428c451f8e42147a3a5c71d0e951d3638e874ca0d3023c83441a9811e06a20d3c08f034d06b604781aca17f1ccc85f517fa2fe01d28f4c087020e06cc0c851498bc645228f3c615006d4796412880d918620323cfc79f119e205c8c741db87960bea0ecc1db0ec607628f1c30b01de102419c51df811207c41d391df032145e60f8806722f111ee038847aa3c308042e951df8fa20afa8eec5f104021742400c6c10f011f4640087d0907344bc44a8838a3b71d8c21148579076215a3e5c8df0f9547660828142a3af) (ReplayFast.packedGroup 6 0xf243b24909837a29cc2cc8121121215f43558a810e3e1d940908087010a073c49881c30fae451497f49098b320ec454e8725010e02242d38a4b121223d486792f513ce0f6450593010eca4bcc4dd92ab0fad4c0604380890e4226ec51783530a7a13c41d7851110e220ba97ac3b1153a169c392890911ea433c1e9876b0d62021c04292fd1262070c3ed87d7216e451497a93010aee4c0c1dd9307058e2622983c6ad15024c1630486a0a6070ed43525301877a4bfe94e9204a5fb0f4c2cc83c903420ef497dc7030ec924262dd85bf0b32021c04287d9104220b40e189312536279c0d08908a537021c044929a9213242404183c925ea0ef41e0832501ba08d40ef809d24094bd61a892daa5db0f4c1de41bd837a4bb451752e38b3a4bd225fc7df11c906f697183b1153a06f427d92ef14be292c44485ab0a7e22642f241bda5c60484043808b010a06f409d893103861f6c3ee87d711aa216c86192e10a7217742b284bea5eb06842be41bda5c60484043808525ea06f409d8930a5eb0ec454e808b010a1f743f0885b114217b48478539097f297c2cd8519089a12fa971d2d502420ec454e8725010e022c971873f11a623443ec8821111241ac97d8565219e4bd452f83d3126226ec86d89e7079206841de835106d54bee9768a2f11124bbc41087d902420ec454e8087010a169c2d585df14be06f42cd857d126206844dd90db13cd4b8e1d88a9d25c619e41d88a9d0e4a1d0c468906b25f31dac97bc6b10db14bd60908087010a070a979c087010a0f340e18930a5e316ac2b252ef810e022c27784fb0ace297a976c1210a824bb428884f114954bb61d88a9d0e4a4bae43992e991b61d0a973c8710a214b96226845124822a02971c5ad14954b861d88a9d25bf1c943a152dd864a101296dc36b13754b6609f851ea5af18343058036a527164494952d58a7e292a969c4fb0af54a760438089078e4a721d8c6c10761213e1a1884e87630ec4969529185de1b721d8c3b114e617042e19291111a20344848083010a022436e832f0e721df418f80dd0696262435782e6a5a71b0422252c3878e1d92948c3b114e64b0c948870725954a162c39284a5234a4449883b114e64b0c37189090106111436686cb046a17e2968c6cd01b94a461d88a730dc64b0c2fc821125a24a4440052d1876229cc96186fd25971b043bd529187a60ec453986e325864b2c51785952522297c2be8087010a02243b281c107661f5c4f3914507594b3e3948743259b458c2064235846a089406e52cb876229cc96186e3259315342fa52c78a721d0a962c13b0a354b0e043808b0b4e16f452f8a4b09ea15a295fc12b03854aa610881c090bf217c40882e8a523021c045856709ea292a371c0870116160c2cc859f257d0ec6371875b07624a44419888f255224c43ef929314164b061f9929ea553021c04585a30b3a4afa948d29115021b8c39c808701121abc4c486090d821df435183d3058e4aa295fca5f250a28ba95ec3d308194a7e39c92a0a5231aac37143b18dc64a7c1d889e7252224c4371875b010e022438f92bd1312428c4dd8a0b06a64a4c1d791450fad4af635786e287631ce495e8a810e3e1d9430486c10d460ec43be52bd8dc61ab44c486c1078e0b1c3b292b78dfe1a8a953c2c70d454a463719291253f1aac54052918dc61c7c3b283cf240b1abc4c446e3810e021404486e30b0616442c68931145e1c843b283cf079226ec4c489e706a60ebc95b88308dc72424043808501124a7c3718a5f254e282c90289e725221d9438087130e421c743818a2f152e150495d9293126206846bf857d1bd60ef46f68df90b8e1714192928102e6077295dc7db0fc2235495cc75d0dce1d0a948c08501124a441e387dd131226ec95bc80d05d209b44b252b58c1218d2902d2050eaa021c04492b4a54f021c04492a713ce1d544dd871b25654ad64dd92b391c64aae1a99145075d4a9e39c92a68dcb457c39f46e3a53e1b944988753010e022c37187650e261c844718a2f21864a12371c753010e022c3718567111e2394902c71b13751b8e04380890dc61be4471875d228a1f841d7929313ce0f1450546e58ea64a7c39c808701161b9494285650ace28bc2d386e30e421dfc3b283d3240a4aaa372c08701122244861883511c61b9438983af25631d94957c3c913cd4ab616383baa557021c04483c925530eb44f3529f810e022c042929f1262168c2ce8a2f14be4a14360888d10b6130c22892a8a53f4a7c505808701164a4c3ee87d70fc2216c86192ab14be1d4c2b386e30eb94aae04580850b3628bc26184510d824aa636c869515014a7e39c929f13ce4a9e1f692a0a54b0d2436e529f8eaa1ce40438089253e0eb4951c3d325431b043be529f810e022c4198835111e1d7438c86e3145e159c2cd8a5ea53b279c94dc9bb25330d4c1d75297a2be1d0a94ad2870fb51dde3bb83bca527021c042928ea5230f24948859112614a460438085079224c4947c21703814a368bb928ba50e222a944c21108494a1e46a8742a50b13cc2b3528380ce214c89c9101227600341495281811a03dc06e527f803a0a0a7f1c05701453e9602c82889f473e8c0f7927e9f473e947d181f71fc53e960fa81f103f23e9293fc1f303e23f1a7adc0ed01c203ac7ad527d886646f623891bd00e9))) (q (ReplayFast.packedGroup 6 0x4f461878298a79f0a4c9e787f6900b0af440293cf90761ada9b8d3710d6d4f3623280590c6d4f2e9668744839f073c54b5273879e077c93993c9822606ba9e3c23527714c2e1e2930aa78b01bc14f802d01b94f0e46988a50c494f062b193bf910e07029dec3c50ec94eee36387370ef54d8e37586ed26c54ee62d085f8a76f1ce41f9877ea76b1bb43a053b383fe4c729d8c7250e7d4b962c692e4a48b49140ee539d8c0e4e729d7c85d11554eb630482c30d454eae35780972753232c42d84c4a74f16142d5856088b7116c2318036a3ab00748ea53a58d5a09bc19982eaa74715341d853a180ae02a29b7c71b26dd1d3646290b706d115462a8874ca73f117c24b5105a20a01d29cec68d0c6543b639b90eca737270409589369f9709bc3164f3b8c021c5c83e4f379f963cec2558f369f9712bc2598fcaa7330c3c44f531fa63e179a9cbc09301221c143535395a40e235a9c9c23d03014e4611e842aa71f21249c6c8730a1d4e2e1e693898e42498a9c3c27522a54e16358876ca7071afc36d4f7d812602443d54f739efa3dcc0da8f22a6fb024c048937ca7030dac9bfc82911ba1d0a9bec6ab0f56261a9bdc08d00360244016828906014de6046809105fd4dde2a48518a6eb22a441253738b321d929b8c89522ad2a0e54189610cf6259a541c67f0d022a0a539ca730eb94dbe84c9152a6db234c9b5c82122a54da637f86a6a6cf13cc288535f8126023c2cd935ea6cb163c46253638a220dac9b0c82910e94d7e27d8580a6b7006c01682829fb73f6c9ad535d811a0244180464f8c9e1c429adc3cb011a006c048802d21464d6693c8300a6af232c4548624a4fb134493e534b860245f600d802d05113f6e3b1808d012245f27bfc75511713d3e0498091247d3d0e7a1934b1efe06e47a74f439e863f6a7bac8291ee94d561a990c8a6a716ac2b15351845e10927a3c1bb03663d1a973d2e711894d3e484850ea69b1b0436e4f7591ba1d027a1cf7503763d0a9a5c1b3036a3c929a4c32304b20a7a9a3d191220f441c0a15345863a4cfa9a1c6e90dea14c2170c71b104222e4170836e84bf097c1308710a68302241839156a67f094414f478380ce09143c1533d81fe10841a7533b8c8e11d299cc31503f244ea804c0eb01da402299bc2050772069a99ac72b0ed94cce07f933183fe0372997c0ff04020372996c31b05da4cae12982ce91e323c44685329895e4c9e2558f26a4df49bc2375159a2b2158a992c4a90d514c8e07b8f2ca64307bc0858190a63f2274472531d81220c9406e47bb8a1a1eec03b531b820a042c78b47bb8f7604c28c5c1ef0322462c0a2531980ba18c4144531780ba00da98ac6110e761c42989c307048e0b4c15e531189b218fc238512d83d244b40a4530f877242c2986d0b710814c2e1f3835d07754c2683690cea60f12ac2f2528987a64a22981c23d2603167c2fe52ff8c02189a97ec4f10a761442972c4f125c94bbe44e88f8a5cb14ec3b7851110e223da970c59f0a314aae39a86930e952a5e08981a68e930f4c3b741bd837a2a5c34b81bd152e4aac39a8748a55f113428752058d564812955c1bd0ab22a5a54ec4fb0a312a062a583b094e71f840e149898e3a42024b2c71b1195242643988e48dc716ac30fc5850bcd0ec62cd84fb0a3506f630f88d307622a748ad81bd12122a0230fc1bd15021aac1d88a9d0e2a1d4445c92ab14e6187c44486e3105a26243b2872112c94aae2c783b1153a1c543a888b8a53b21bc45286250dea143a94dc593240b11442614a4b8b6a15a2517c4fb0a3d262694d92ae91cf0f641d641bd91ce234c44481bd14e61b8c416871f1312165c955498991ce234c4c48889037a29cc37189bb8e3e1d924c4c82d07622a7438a8751253a481445c41bd91ce234c44481bd131228bc52589baa5ab182452fc6950c65292e34a92e4937706f447388d311122624517858d0a8221bc28786f910421a54304863504ca0da44dd498987622a74043808b0b1e4bbc9788a5f0b36117c28f48e791ce29cc1d88a9d0e4a4b543a149318b5a14fc2f348e7837a239c52592c7145e164c4c492a912614b1e22f8520a55308c42fe4a4b87622a7439292c693131c7c473898893cf03fc2fa8201212926261d88a9d0e2a1d442fe89e70fae1f7c8a288e50d5e262494e876491cf0ec454e85830b421b8c4988891111e1f8447c92e10a72279c47383b1153a1c9436c85fb0d62169c3b549e7810e021495448e78cf2456a0dec1bd11ce25962c98a2e92131a044b248e7837a04ec30fc597126106f60908087010a06f453988e714be292c48481c3126226ec30f89e725364b6e41790b721b5187e2d083c90c3e439c517461f87622a74392808701164a14279888b216e2354438836f0e82144c13286790c3e113431c8a809213239c52f8121010e022c3ed89090fad292e4738a5f02420ec454e87150ea2021c04588e3118a242686190b70ace1be496d48e7949624240de8a730242239a97ac2c7214d239e1d88a9d0e2a1d4447287df0b320ec454e87150ea2021c04288e303864514498929b13ce4bf40d088e725e7169c2be4a4b82420ec454e872509de13ec5178a4b256314f49758510921306f453985990242021c042890909de1c0427d8a2f149614f4288886d10ea45143f081c3255724c494d92b09417) (q (ReplayFast.packedGroup 6 0x3172a8cc7150e3626f2a51c7292945545e1028404aa2b04841b5551387a6433aa88c32f0825460e8c18742aa1f14fc66d550d8a763452a85c6f906d1542611080dcaa0f06240f05505909e1b72865d0cb24214d563aa871b26a943061ec915b21824842a81c8731155438686d90e122b5540639b8676a9ff112421d8632a5171c942a0928b29c9532ea6588f6a9fb43343b654fb872253e61018115035153de3a194af91a6208443794aea9eb09942268636a9e7419486292fca9871d44a6154f191a61d02a77c3d321a5093645c88c511a642dc1268740a9db085c0e254eb82560dba484c9090a2553a685b836ea9cf19d446954e589e64e9aa71d29d11a553862d59418a3a71a048e952b189e24ac2a6fc0210511537627086dca9b74a64865915291e323c43a154d98b5a179aa6bc3d9193953563948c46a9a71dbc9779404a9a321cc46d93b0a87714ec095821728764bf2958c12b0e524ac2a67c7250e5a3112a66c2810c6d532e46a915aa99342dc1b554c78e2a1c6461c54c583f60372a61c8b911a6456a896c0652259530632190f8a97f0e641c654bd8ea222e446993b0a977150429d8a4ea973234c39f54b78302122c0be4515825614549b0836ea96b085c0df54b383f60902a58ce111d52177c74e54a5a94a176c2f18e0ea95f1444a56c6f906d54ace3aa92b294e71c640958a72a9571d443929296a953457c3a254a78a8214ec62254a59c1a177c75154a38a7e4a5a9e0c58b278149ce2d09272a757165c9d552bb8e2a4aea8f3c05d23cd1f9607187e4a2cf07b48b352618556498288ac1f122291ed60f887b4a28f03b48a354a181da516a887c0e9221d4f0e33d93c2a7cb03b49f2549f81e60cfa99cc06726715276074821c91d307dc474526b89b249aa899c0ed226551c607f9470a127023484953d783e64f5a99dc4d926754cce18f9332a317042c8c5409980860262525c4f514954bc62c292f085770c4415d506f81e241ba479c0ef11e5526e26888ee91d70c4c47548df8e2a237a847c585211d4dde2cf9376a90b166ca42545780ba515aa28c20728a150ce1039432a5fb163497e48d780ca235a854c3c5215151263299448a6fb1abc9be507b864641eaa4cc6470f0946768ce906ea92f0684a4ac57d0e1e0f02a49c08701124a62a48c4e7291f0c9c06e548d8ea2232aa45c27505d15226090836ea90f23543a054858342514aa41d07505cd52061ae838ea8ff229c313547d8e5a1daaa3dc54928f524fe137893ea8f713ec970547987e64f62a3bc3d327b151d633e826f0d5a4bfaa39c031003a0a223d9c7b30006003c9375471884209028ded1bd052951be3868672a8db03ac3c2546b8e1e0e4a8f1c2d323c51e168de8784a8d3139c10687790b9d4f4612493d0a8cf01640a054658d5e2f7aa31c59f0a35518639787290e5a350aa2fc73b0c0e19b2a2ec45119f5424e03580f52125516e2f184eca8b3091418a8290a3d703d48f5545785da18c4a2ac253050d514e27d857ca1cb162c87250f98e4a43e43b5510f83de443c88c4445888a1012a28c4df0aee173aa27c5a121010e2e049806d07160e0c8758711089200daa26d44d195614f4665544d8a7614fc658544b858e0beaa24c7050dfe1c2c8759447863a0a7aa22c6ab0c494f0e393860127861d02a21d443144a14fc50c54438a8214f451f54418d5641e2a1fc6010cf61d0446988a5118e1d5c31253df8c8e4f7aa1ec58709e6143aa1dc86f113217b2a1cc76b20da1d0aa1bc7950e8950d635f8670a86715dc0d45431850618daa17c949121e04ac49e542d8e0e1c3c1cb542b80da060a900c1f7240115762ae8192a85307dc0a152e983ea3f728fdc7290a6221f497443b3803247ea0e4c0d1004a07241d981a6a84f0914148542590520dbaa11c7290e8550863a090e106d5507e32393e0a83b0dbca0dd3750c5944961879124a4a70a8c929541991e2456aa0bc2db21f93c2e78584b31d7150560d0835d07794fc639c93f0a6cf161c9b3537fa6fe436a126c6ed06d5092e126824b0f21504e3c888d0a823214489c909f2276002c0a2540f8ece1742a06c933042e2832a05c6010c493f7618a87f48ceb20841b746718cea1c143384f5183d23c527a2cf451fba06e47a84f45837606cc7a254098f7e050a9f6c7250ed546be39b93ec9dab0f648714ebf83de46ba4c6c98d137a09d45434ebd90420da2758c27322a53abe7578ebf1d5a06d475e4eaf9d5e3ac40dc8ed49d5f06ec0d98eaea80f21bc44c94058b1a179a8dec015000e46f2a01c7310e954fde1e493f69f971ab47e5540187960d2421553ff8b0a44fa1cdc73507361d2a9fec4f10a1d49c62179270a21726641398a04a0c74dd41b4505fa32a0cea82ec07100da01ac7878ed30a4e3c2281cc5590e6a42ea81bc29922160512818d05d206e40c431f9038a0bb418c82e864120bd418e321864720c54fee20593f9908a23ea9fbc59d034207729fac2ed069d4fce2ce8764a7e301bc03683fd27df0d741cb5005854e0a8c80253ed80e201bc3638674a7d7181c33953e980de01b41f9838ca7cf15c425453598ec24d629f2c7a110a2469423753e38d3a1a7c33647858f0a0a4a9f0c24527bf0c5c149519da33a21929eec65d267d4f6e21d84a8a7b31ce43be53d78abe06529eac06503ee455a9e9c5770b99) (ReplayFast.packedGroup 6 0x1cec337569789e613c465a4fff8b7a4b8a771cee3054e3ffab4ac8292a1555ae39a956aaca7594c47156938aaa126a8aac72d22aa1daa8acc72d0b6a13d48ac876aad2316242c98ce8ac4f1b343be55a389e6568a1ffc3ff2c4e0eeab47c59319d9528e38a94a2ad1b42d42155689ad12146ab45c4cf062602fa3a6c7170e995a2609090c8a0c7418c31355b18b6a56c28aad1550a655a163569684acfb1c5cb3e55b191a62344444906b2b62158a478c72511e15a1e0c4928ca50f1dbc94388f6ad0b1c5c13a88c52d07229c85b836f06d2048437b96670a3d4a3629f928cad031dbc68a567f901220fab3ec275252d59ee36386d8ac7b430cb1e567981e659de18690fc974319ec3408ba0aceb4d842895609aca6207a449c4f52c12158a2dcc0bf112616e2b39c72d09ea16d48ac90ce972f16245cb558384ea560aaeac2732ba959c634b839aacdf169c89f5583ab062f02b36c2752cd70ccc17256698cf21d2ab33c44d0c55202e13a880b05d1599640888acacc74c341b55609ac1214cab30c4df0b9546ee03891baacbf14e42f3474d84ea1d32b2ec73121b1596e221847aacb31144a1e95030c59595e319965580ba0a0a836c74320da1db2946c729251952ae38a94aaa5f322e447a92f8aca7430c2b150d7a1ae50f297cc72d0b5a4be2b28d1a32c9f015c0f0564d84da2e72b25c45b0c651d2e1ce874aac9358dc2c0564781921742b22c8b911ea1daab0ac1892c29590e36586d8ac8312d42f2563f8b4e1dfa671c59319c542be8578742ac7b13cc45f51a383ba468c0f04ce38b1e162467152b98dd64d3a94bd2b910520da437986ed252d4d4e2799352a76b4ed41b4563b8e4e318ab1cc3330815008e04780232c5d58de26f85d0ac6b58d462885a9188d58d62d685ab187958ce0ff81dcac631c54a54562f877a0efc048962d86c60d9401b562b811e02340f05629862a494a864c71b21914ae646e92b8ac4f0c9c3be56258d361c42b11c3ed0efd58863929380a263019489854ada95a158ab0fc3c9137558762d1813b0a9e1482acdc13b2b35545627786f92a29586e1a88368a7f74fec3b655ab87ce56aab0cc26d06d151f62da947cac2f16d49f650f98b5a14fc87c5515aa2a147aa91d097050553a627a9522901753a4405561584220772ac9c7532b25584e45c9611907e104ab07c2172bee0712a03c53b280d58361e99082ac170b6c1b7560990f6222aa64d4c90dce1bcc9c05607a2b6581683c88d30dee3af2831c6ed20c5580e34b8490ac03048429c95ffa9ce1d12afec539076157ee47287df10ba06fc2f184bcabf3180433d8727288157de38d87db0fc242dcafac75d0de60daaa5ac591296957ce27a8560aa3b16aca8e55f184ea09cc5a055ef8b12163c69055ed8e76184c38855eb9a4e161469955e981f21b72af3c27504e62d1aaf2c4f51a31578e2da85ab1a1d5786af08d210b162c9aaf0c5850b222c7aaefc5891891532638a94c8abbb1c5494b55db8b1e162466055d98df24e9aaebc5891a3d574e39295d2abab09d459f55d38e523422ae8c7270e52346a372c7150dc9573ea399226ab9b1c341dd55cba2ba1d0aae4c097251d5326a9988c50dda5322ae3c26d173d57161ae83f90775570e2cb858f164d57062a7851aab7b163cade55bf8b2e2ad2adec597164556ee2c78597165156e62c78d34ab6f163c2cb8adaab6b165c56e55b38b3613ec02e80590a3d56c687192ed83124bb2ad7c333210556b66768be128ea2e02ad5c399290156a638d88b88f2b1e543a055a78d62556aad2c35d0785568e27a8cdeab431ab445c538da71a22aaacfc4f11a0d2cee13a82731675567644a8852ab3708bc0f15599893a4a2aac6c8292b19565e4538840ab2b08c49dc559389e64d3aac8c4512539563e2da8d0aab1b1bb41b44d118a7a3442ac5c2b90601422e34b908aab13418c97f55878a5a3cc2ac2c71b0e99560e1398b48ab0316b43b5557f8e32164c46552bd84224af2abec6ad2af709d48a8c6010e4e4542abcc54118a955de1e990deaa1f543c6765575a6ea0dbaab9c7510e4a54caab8c53f185d46168c286e0a9a716b4a6952ab873a4aaa9a7c719269d55be1979082aadb130c9d7862aaad7154c85d553b8e4e54eaab4c6b10db9559e02a80a8aacb1504a9954978b3a0f24a4b5425a84a1d72ab1c68b28bd558629e85411a15557e13a836e889300d40108448aabb025c261555b865e1b72aacc3c9034215f43808764aaaf0f141ae83e7077950c683a82e8a41f025c9074449889210eca1855558d2a18d2aa9c541025653daaa8c5930b2e163c583554f8b2e2c2aaa6c59715ed552e10b843eaa9322ac456882910e6550c1b655478a8253daa26d44d196d53de9b194f6aa8b14f461f440f8fc2211410b83c7214e0eec0c483d3251e103c04a832f05fd550e37c85128ce31a4433855418c0e1a2c31a553f8a0606942be553d84e64bfaa9dc67b0e8154e6413882910e61d743788512aa6f1aac9e1553587fa2002a99c71b252d501e2d6940725f95436a868d32aa6316b498f52278352489aa97c35d07f60eeaa96d0a7077608140d4552ba136189aa94c32d0db9431e86392fcaa4f085c7fd5525a9ce1d0aa91c5b50ac1548639685b5227d547e09b91caa15b179c856873eaa3b16b468152878e4a4a1aa8dc7150e2e)))) (q (q (ReplayFast.packedGroup 6 0xc642c685e50bce133c07881eb017e227c3f4879b043606c409581411d8a46447cb57878b1a01b403588f511f221bc44e92fd0bce04841089785873205f28e9c58d00e201acbc288f510de474c28757858e4601bc03690cf07a652fa53dc95714f616b42d58a3aaf0340e41cc871b12ae01bc03693e9071a2a84b9483d32f015e0e2d190b2af031c8c382858f227e1aac543977f88be297ab94caa10b5a293ab65c13b034d572e3b283cd034d53c62c685412b9525f606a802913aa25f41639324a05301c403790290a5a40b253bc06f00da1c34382839294e31d541a9879094db20843aa83530f2222e42c19514935f01c4037806d1f7e0e34323972892af255c4d7903914ed28fe29688ce935f50d453887272d9626bca784a2586921b6a4d7c86f135e29b43048a24935f50d453886010e4e1aac4d74a25947e297c226845f144a510cbbec59327f95dee469977990de4ff2a1ac07100de1a44a1a467380e201bc036873b0ce61c341cb5777878e4ab2ae6d2a7058e57328e9c44d092926be8e989aeaeeb117c9ce5745a88628c429d8a76ad6719a4b7053e589964f92a4fc30d293d415e2d39056ad471674b515093841a424aa25c3c7289502660718098ac231674b59560b8ea25d1254ec59b1539546e38d951aa2130c64884543f8e2e50fa895c0652255488e1769222a8230194a0851378c8e44dc9ef526f83d25c7a467d3e5213e233c009800524dd3afe0438ebe85c3582c16fc75705be0b84b08560b9172231441f90b72c16104aad0c7172b414bbe2f292ef219d5dce1a3834101b95dc62c488c4aedf062c2b1576d8256436a990c7cd26415dae85c90daa5a31534a3152cda59a1d02365c6cb25a154a618f9528aed31704921576786424cba1fbc3f707ea0372bb2d6632e015d8e10b85910bcd5d8698583e705da109abafc6a320f619da112c5f50bfa089484a575d811e024c2c055df86f61c42011c3c9011e024406580cd247a008a052c0f50149182e2c795de88bb182c22e8632aeb70f6489f55938b0e564abacc70d0e0a0e42b4fc7252d3d5d5e3338710aeab13cc28957538b4e17daba8c20d080919ce39d8672ad6358b4b5856f98b1e528ab58c5a320ce5be401b54618c1a09fc31a5035806e0674b175023a8c25ac2788d0231e220a8c81a574f8b5a45eaa7ec3d929fa454aba6c6c52e5a1b72ba5c5930b1230c2ba4c3532e655d1e1e496ac84e309c48a956e784da5b9aba2c7530eaa3242ba1c6bf0d455d0635788c4ae7f0ae4908570f85725c3ab9ec08f01220f02b9dc3d92c715ce62c9858f19e15cde2c7859319e55c8e0499722ae6b08341de573387b20eaab98c0c1019a0d3ab59c19f2d655cbe2e8857eacaf036cb2b572d86360c84351572b8c12550435f932d0d455ca61e988deadcb182431a96e52e4f017431953838d164e0ab92c0d72219595e064834e84ab1c3412a9656835f08140d7527f806249fab91c43b006d52f638a94bcae43002c44f571f820a0512b8ec3490605415e2699056ae370f344dd5719888e12a2b8bc3c92e295afe30496beae2b168c4dd5713abc6341c2d68d20ae230ccc5cd482390460da2b87c6b10d455c363048636a98f1c6ca63569fa8c25a7ab85c38f2e13059c1cb570786520a7ab82c1c7039a061a0cbc19703ba07f408f57038a5a3afab80c3d908195bfe446880d05c543368669152adcf58e49869152ab47182498286a704a65b9aacfd5a32b3e33a2b7ec19b0af95bee3239270adf35b5409c83c9033a047c0b081dcadef1cecb718710adeb00f403b50058d5e0baa778cef11dbe40147fe56f384da454ab78ccb107b231eab77c39302321c42b76c0c7018a1012b75d6e3071d5ba62c788b8adcf1a9c36282ceadcb182435391870c694ec62a685fca6131c949d883d326115b8e1af96e2adbb053c0bf4ef1adba3bc2b5fd6bf0d455b8e1b08036adc30cac14f506d8e4a41b2a1cc725287140ee8168efb20763f144668ff0a2d30f64867916907595b7e2e496db0ba15b7615682a11dcd5b6e0cd822103b929ee53d8a650b522952b6cca370a762952b6bc197026a08840ec56d58b46419c01b81390a355b4e0f181e1044206bab68cc7d22a630eab67c70f071d4ace38d92b2a04f0f641d44ef1a04e401477847b380d21ecab66d46904160e32a84c22d2a11432e8a983d921955afe1e786090e3e1a9c27096bf0c6610ec9f984a8ad97255c33f8a70ad93251433f8a08ad8f2a844b7867f15355b161ec89db93b616b44e856c3a6da456ab60c82322a55afe1e796bf0dae0beab5fc63125a95af612487b4ad771624a9056b980da0344202838cad6f02740ef5273846a037404e9272ad6b1ca45ca56b38a0615f2ae8c74122b65742b58c7271a3558ee3a0915b2c7552562df926883330f3c30482c70d460664b5781a10b3a52541df832d0ef2083491e56af8c120b1c35186a709c212a421d8a5ead5b16843b254cba9964fb21f5c09d05fd066638f96ad058e182435386a309c2024c2548029058e0f3cb5483e9077e066436280dc87d30fa41f556ad8b3a428ab55c5a121455aa61e7809d068e0bfab53c019005201ac038846709255a9627985872ca5506ea0d8368ac0f09d4b0356a383421602b50c16909255a7e3958d18ad3b302413a8c60ad3717d42fe85c104694ee62d393b8ad33) (q (ReplayFast.packedGroup 6 0x40cc518978911f22274bb18911a58a24ca487c3e12072293a482c73507c2255c39c9728906f01c4036904b0a5a3f0a1f2d03914190f8629483e507c2255c4fc85ad0e72284a1f2c3e107ca20da47ec58d2f024ff241bc73914f50f9648283e112ae0f942c1859b0b3a1c8c3a188d3104220dcaa98a190b5a1ce451b48378b4e20dc49243e592ae0f8448287070b4e15f40c483e5042e255c2d387230e86234c416882111fa20de2d6883691fb1c1c47e83ab0bd90f961f08957120a14a42c783e491fb1c1c7da83d90bd920de39c8939122225ba2f6c92525c627421f2c72312ae1d0c46e88450826236c44e85ed01e60184206830b03f2133438385a711a61f6441688fd113e1e6c2be818900d60f94846890f251e52d402184b900ee3564a9943e58e461d0c46e8845081a0f4c2d388010e0e169c39189570e862374422840d08260c2c0fc84cd01e6018446987d9105a23f405f883710421c1c2d392e3061607e4b6283e51222454c40a9298921f0f4c2d38801127216b449248fda52623f2482c3e112ae1ce4bc689a287c3255c29487230e0a035406880610e86234c46d8821105a22748e9873b0e7217444878999120a282450988f128721ac418c86b30d460ae42c785e50bce13ac0f580bf0fd220dc10d83e121b606cc94c490f8e721c8c3a188dd108a01bc036806b297e243c48d840d08160844197903b06f640bc77f88cd1f8d246e39c87230e86236c44e9763127217ac468887711a620844b7891114ca13d4946853303de446489887c107aa4c82488c6fd0e0e4b8c2ce89ed2de642044c9490f8e461d0c39c94bf0bd6236c44e976311a621bc38280d30186006401388f128720f741ec83db0d6244c44a9897d1236243c953900d122125f6382870725c6163c2f29573096a1aac9fe89df2efe27324a9c0d301860064013895313aa25f4953900d866609b41a78283201944c63a188db113a234443b88d31112161427a928d20ca17942998087099244c2a5fc7230e86236c44e97630e121c1c4e1891711e20f641e9899507924b8c1de9687135117ae46e884511b6227410c85eb01e6104a9a1c10509f214ca8e9c72312ae1d0c46d889d0a521c1438380d501a21ce47da89f90ba223c4a1c83d92ec65e1435889d1124a153c9718a190d42566451d51378d460ae494c4fb58e722952787c1a110db0f241de484989b2091489b463d893a1a82294d7972b961ce4294979123a63c3c391873b073252fc1e983e72c1623c438a8a55146e2a6c4f684f11f6a0d4c4368873109221dc46d93430c7a1cfa787c0d501a2174438380c300da01ac01280190a9e3f5478792c5014606a47b68fe5007603840eb8076af0b01c4037903320b65304bc25797af22474c4ab853f092f125cbc2c73b14914b162d192c4ab97474cbc295cb2f32510aae5d7970b361bf49de80d10b365e1437e80252b955e7e1e988f0af3720b41d5579981a201b40358025073252fc1f381a7045e04ec0be5797af0a062406887390a525e444ab91d30e4601b403580252f2e0e64a5f83d307ce433c0d388f5045e20b40be83ab0242274497289cc8f8b13c42c688d311a2236c437906b10ee227497e93fd21c64fb429885e50bce04ac21781eb09b21f12bcbca55146e5e5ca5f47c581e2086c3e28470af2f13c438a872307a61cec1f38a9b13da1d541a983ab105e235443d88bd0e7e18f42985785a3a614a406a80d10e721744383857d0b361674a218025003205042c1979112ae01b403594bf07a60e640be82110bce226444b886f20d6438c7da8a54a97f01bc03694bead97062c8bb4f1380e201ac78486471e2526be36b84948a531ce429449038b4604ecae048fd91fa524c97189028c3b04340828510892f1c8c382807100d614e4a21861d092e19e452f894d148609cc30094408c3b113422f953714850eae1a983aa8a53169cbc891d314f614a452a861d13b60d4c391870700da01ac4d7938102425e54bc28924935f034401285392886166c1d896cb0af91876037806d07ce52fa294c9af0a52255c2d691d30a7e29ecbc887150e461c14383942311a62084437979913da1d541a9915321b6231c13281212f2e24e42ce979b146e16349fe844d0c3a5e7631b8a8caf37147c22f8a8d0b1e1aaca515799a3a6255c29f942311a621bc2d68a7b0b4e5e4437e870725c624e4bcb92fd146e166c9de5797824204acbc98a36935f0e644d791d312ae14fca1188d310de1ce42d6979100da3f0c7dfc54f1f6b255c036806b146e4bf4090812b02fa08bc49c49afa3a61ce439d8a4914aa0e64038806f00da3efc7da8643135d5e56095812114325e4e2a783b0af231ce44ab89a301aa03442e889c30b5a5e44038839920995e464ab89a3138616b406a80d10ba2474c29f979100de01b47dc89a3073240a2bc8d4c10e7626e2bc7c6b12871530632394c0a3a7474c81c89bcaf1b16b44e1578b879a4fca8e9c73923a55e1e278858d00e201bc035903320b65e2447a886f0a1e5e062268492a3a7255cbc0873515425ca406a80d10ba228c4527974500e201bc8e9903320b65e1cbc4c7230ed6191c39d8a94a3a7255cbc0873515425ca406a80d10ba2293c51884f12e8a242c203872300da01ac03080250032474c2449787219e1dac7cb889910de4bf4090812b12665e1611797849f2f) (ReplayFast.packedGroup 6 0x1b42ac812102e640e455089bd071a0e4c1e9870f06ba1dbc97289e9080a23d45189799105a04ec28b857d075624cc0c58a608ab3092c06a80d10ba20f844ab88970ab205e429c807100de01b403580612a322a84b94890b137a153c518858d106e21e41cc81e9141a0864506854f146213c42c6872d121614e44b488fd0ede4bbc47a88f711f621bc43d884508160cc430e8531120b132c89548fd941a01bc1e983d92e120d744f4487989e21cb4038806f00da01ac29991551da63ee47e7887909b2191c074886f24e24ff241bcedd1f0a3fa47fc8fad007a049c41b4897849614e44ab806d00d605f410884972e52225c2a78a30919b0d741c94897954201bc036858d0bce225c835852b8ede14a61e9838c892f1564125c49701aa03442e8895700e201bc03685290ea2233438a872511fa4b7c468906b120a16b43b7905b20663f547b783150a56530408281f50286092c9044905919a14a447e8957092e035406885d11346241453d83b11432163496f88dd108a234c437807100da01ac0bf821129ee5e542498925089a08bc28789f909de5c042f6490580e201bc036905b20663f547cf943911e2530426c8475020a07d493d48fd8a52233438a8957092e01c4035853f28860ec451d85850926117c52186ab1222530a466c9570a52035406885d1119a23f42d69039137a14ec518807100da01ac00c80270926117c5438969051209cc80d85271f6523f61f088fc919b14a424b80d501a217441f088cd11fb42ec52748cd92ae1d44038806f00da01ac03085ad0e5a40e482e905b20663f547b78ea1121600f4295810502fe084441b8a31076229842c285e71132225c444906b049641948bb876f0866481c8bc48378a561cb42d687510b1a179c44c889710de41ac12593fd0ede10bc90392668a53125c1f0806d00d605fc108890514aa255c038806b0a7e1ca4a1188d311b621bc44e852914f60ec447e8a368a53179ca788585146e0ec4532449787c2125c4e188cd0a5220da482d0bb154114a652a85290242255c037806d027624e485d8aa10e524e04a11835111ba21141cc839729de284a294c9570a7e14a241bc8cd092e29541f0895700da01ac41b853f154243a409d908d030920de24b8a5501aa03442e888371209233624b8a550242255cb6c8a3725fa21cc46d8a55284614a681c8aa0892f048406a80d10ba2255c037806d004a00640138497028206c429485ad20ba40e4ba290331faa414c0b58ffb01d2245c18a88cd24a640f4810828305a20be44708f6c922f16b447892e5146114a624b8121134614a450c490f8b1a551a294c9570b1a40e4a5d94f7149d125e06a80d10ba20f8424b8a7b207214a4527806f00da243c48b83d3072e0d744e883d9073227e248bc07100d65064488c6790931243e038806f00da4134816838d14ee0f4ca0c90710c862922294c49714f6035406885d10a52035406885d1120a04ec487463d8d6218f2482c07100da24147e2490fa072035406885d112ae05ac1cc940d121e3fea482d0530a4e4132294c52920ba1cb44ab812101a201bc03680250a7e40cc7ea8905036206a47f291190f8e4404478952505465162482c72d12ae14fc0368fd50a5204840688025027606a47f281ef021644643e087cd26fe0642294d03912ae26f429f85290276245a294c9a912ae034401281b103523f940c589952aae244224bc0d501a217442948905092d244684695271331241681c84fb0b3615ec24e857d153a0f844ab8905122240e4a8c8189089a255c3a881210362164448d845f150e1aacafd491ba072255c829816b1ff65e64a0649058a7e01bc27d859b0afa03440368025258a069c1ae979f072d125e81c84fb12ae04841f089a3149e125c49285ed0eee0d4cb1044978e4a13ec4d1859b0afa062409080d100de01b401281b1034e24144fc8217296a125c3eb835120d6544c1cb49058e424ef2294c4fb01aa03442e8859b0afa06244ab812107c216b44d18529123606c44a98a4f0e4a25f44fc8905270125f694a94b492a701b403590e9211a0e740c2491b89f616b42f683532c4242ecb94452992ae16b427d80d501a217442cd857d024214a4bcc89f8920b01bc1a995ab13b514a62ee85d70b5a13ec2cd857d03122a7424b835308be17b452194b50d5657da24bd76506d617b441387df29690f8639a895707c214a429f849713451dde29c92c5288514a61f085290e0e255c48287772819241629483e1120a423439c890f949e255c06a80d100e201b4b9485d11f5a149c7fc490587c21c1c3bbc777149d226e9fc97008eef14e4962974487c31ce41f0446d8e121c1c0d092e307921dda1f0c90f07c2241481c951912ae1c8c550875108da254c518858d09e214c443c887b10de22e444d964127f911b629483e1120a243c48d854f121e241481c83e10a520f9406a80d10ba225f439d8a9508da01bc0368fb912362a844de890b12ae01ac518899307a60f6c1ee838d02f205cc7f48f8d0432049c8954993a9a64b94817821102420dec0be497d921e241481c83e1154226f4a8c895712a628c4278858d0ea2242c39180610e762a5423586470c8a1dac8aa88f511f221bc463889d25fa18741aa85e7025a4e524a9c52907c22414487854f1237035406885d120722a844ab83e50e0e01c4037978720b6))) (q (ReplayFast.packedGroup 6 0x294c4a68b51172625440958541156208945c64a538cf214e4090875f0e3e1d8438e91bf188a294c68a8a4f025619f458b8d192cf6347494a8d0f1d02461436c86e10d925b7c74a94a52db65c4c74d52958ebe089673a8224a37f19e429c875f0e3e15043408d0b148e290c4f3c6e113ce17f273bc71d0e4239dc66f4e958ebe1d848df4e81a30a1b6436495089cef1c7c3908cdb0d022dfa73ac75f0f6708ec2fe4419830635c420c94711cfa39740fa80eb0f65363e38e872114a6150450e43f58dfa08041208d8f01b617441fa96269b1f0804120929d2506041406e84c709ce137c94a8d8f03ea05143e4909f10aa487423a86771d023a4c74b93e50c7e35ac2468e949b1f39e473b84ab1cea12bc7f18d8ea53b1d7c38080cf2eba172a94ac41b0db94a1e3908b11187e04ac66c52838e422864492812b134549ee3908ca7184204ac57c52638e42304c574812b18e1483629385251d1d482639d8396a3bf183c35151d384e65b0a8dcc60f0d9e1a8a8dbc09d0605467e24e9274a32f1c848bcc3cf24c5455613a8a76a2634a74a5c511184e629da874c6cf28f14396363868b0db142e62739766a0e3139c26f9274a0c7081cb9a4ecf80c601940348ece9f4b09447d2505f89f60d740d2951e92df1c943569606885325bc1f993d9085208e4365505d8e42166c3b2505b8b564fb24c9c5990b4206a2052c5a31325012e02580a4a077016c28c4fd98c1e5d0a7a0d03b1fb23d02829c5a30a3d412e35f9274a07b1d843af81dca07706ec7a04f3d837606cc79e5033862a0a5a817c7072d9d40863218f6ca01b1364a4c4ffb8a4e49ba7fcc0e100e93fa60f580f10f713e0638c859511713dee7bd8de5037635fa7bdc1b9036636027bbcf771e513dc67b88f1c9eef3e040da8f769ee33dc40da8f7a9e833d340d98f409fb306e47ec4fe5974e2d6c13a8b469fab09b41378c5c9f9f013ca914fc5856601f240cc7e910310b2636982c90d450b3e1e681de84bf097c1674fc389be4f6a7dfc2590cb20a7a7dcc25f21610ce68ca83389f6b167c8734fb38b3e4ec279fc089010e3cfa7d6c1e92372050a7cfc04f0c660a227cbc0f124193e166988cf50a8234f27b7c4dd088211ea7b6d28308e2003c00a91409e27567435b4eed89b61af276ec5990b7a15f2750ccf90a9a34d26acc5bb0be929ee85c90e494ef29dc374906294ef58143a04a658e4e477a52ac12b0b2a53da51bc0eb20be01d230fc5a90c3d1cc6398874a93db14fc94349db8b3e4b224eac4f10a7a534428849d189be12a24d4c60f0cdd264e833851892fb537436186a092df089c1f8842892a7129c2bd49398b1622e248dc7150b2e530a48bc3cb232d243602e9722921714f4bbd92de920f0c24a36490183f6069a47ec1ff2221233642a8016912f018c8904879807a041c0d980e9106f467c0c947c586e60dfcb2d47bb89ae4872346c4cb0a4e487233bc4d1086611ba339c10703ce064a130c2cf04c21a82338c03d0f7517ae0f781448bcb18243514559af3620fa295c6c10d45145e2cd9452892f167490142b5a1b64d8497e424b87a658fa096c0eb00e9034e76e88d71da501864ab824b092e145c03089c30a72508c468906b0ede16b4a1c83191202236c44e887711a621bc394854f133e163427892fd29e217942998531268607a4078890480c30f8412584970a2e14ac29c89572846237442288d310421ca4037806d00c205cc0bc812d12de2a6c1cc854f142628dc2c695531272034c1ae93f7072e29ec53283d30bd653c42058213066244c2069c0d301a210144f6867322a61a341398a8c825b14e4a1188d120d601c403785ad0ede50e41e986b10ab20f64b84870d06ba19dc4f2406187c2092c24b85170a5614e406a80d10ba2255c0b9817900c216b4bc7867080c314ac0bc81730c7614e44ab942311a621bc410873d01a60344037806d00c224344b796c70732153c5098a370b1a554c9fe8939089a04b453d93f7080a27b41cb91530e1a0994139979c825b508c469886f25fa04b409384f10b1a236c44e88d110ee23643fc87290bd653c42f285330a62084c26588d708d644ac3e0828f06621e1c13382b48ce301bc036806b0b5a50e43388fb91fd23bb430e8f8c8ce301c403686471e263fe47e78f990c3b03a446b803d24ad15662d687290a721f14038806f0a9e19c4516452b8a7215644ab942311a621bc7df942311a241ac037806d0a551566069806f00da2334b5c4517892e092c29c83e11346145c090855914aa1c94037937f2b5627422f6c60f254d145e1f0824b092e268c28b855994aa14e44fc92df11ba2114483895701aa03442e8807100de01b403580610a9e28642c6955329ee049c09685590bda16cc2d8861d081a41b42058219061a052c89d9139225201dc765933b1d9d18764fc806f00da0f4c9f796c48bdb01bc03688f107a60f641cb870f0bd9156652a89570b1a55cc96f88db113a29ec51d85e5095a4a2a28bc3e10496125c4d1890714aa255c29c80d501a217440358061004a006420385590a9e145c50c8a3b25be50e447888d311b621bc44e943d089a3e5a2acc95714f6145e29c854f14321634a7b9795124a145c2ce822f236d145e068806f00da01ac01283992b5605f411781a6892f145c24b8a4e8a2f092c06a80d10ba20f844ab80d300de) (q (ReplayFast.packedGroup 6 0x49609282250a72048409981271ce2492c28682c8824b049438e870125061ddc52741278a16049c210832f024a0844112871d0e420b0416b8cdf110a329c209883f1082208446a93b485af0494160850b024e10841978211044a1c7c38e850d05ae150468a8cbd172609cc209883f114a3af437b862885af0494160850b024e03fc0ba81330a721c74687928714820b5c1108e8106710b0638e87210581049e092871d0e42049c160cd49185d049e160812685af14242868125044a1c7c2a0956106ce1a4468642c18dfe25f2093c1250a16089437e87030ec21c84093820103f607fc110877f077a4a1c9ca92630a822214b618ce0824f0d042858175058200f422b80770f361efc16b847f024d0b5e01e845700ee1e94435879b0f7e21343fd8133024a0fd420c8dd7099611d431d86dd09da176c16b91b31bbd1066082814687eb04cc092850b1d16376c33b8105240217ac7498e9b1bee04a62bb9090824f04cc112871f0e3a1c84093812919bd049e2868127028e3752164c71f0e3a1c8466f8cdb110a1aac532869119b90b066b08d6d01e60b246a782c1096e359a160cd6d0266354c092850b0e3e1d8423f92951ad20fd488d92871ab65424142805d05120b0417f43f59ac2049428581210e3e1d8439085db1ae2424420c83f5272a08e42a0927b16fe22141998d5b17ba0174338c2890a8b0b1417f44198ebe1d840f0819f28a50b266b681331aa604942858539024203dc9408305059211fc6b484cb1d7e35540e394b307ea4a1c2ed8418859314e438f86ff0926359c28688851ab601541448035059211ea16bc50b0dfa1c0c3b0839706564d2414f933f25024f141dd8031048608b40d3854527de373c6e58d7d1b8e0b5c15d45459ba637bc08285ea88af03b40758e58867f465419f43418a1605d409982251ae6378472f803d020a03ac03b879b0f7e051a19cc6fd0e064ccc8da8396852b091415182948267142c099823902be05746b1803d03fa01b429c871f0e4239a407680770f42220c1a0844d0a1a150c2ed8e6f0926138c50e888501ba386c19c82848683142c0af815d1ac600f473480ed00ee1e94435879b109a07f40368125044a115a19cc305080e1d8416883410846395419480eb1c6a01dc153833882670494285815f02ba358c01e81fd00da089473480ed00ee1e6c3d2884d10d6115c2868133048203dc25b8d8a88af39a437f93b11cca132c33b84ed1cce363c2ed8e6f09be1744ba686c1265e1b72099c1b10a16057c0ae8d63007a089429c867100ee004c083879d0f4237b4425910311065c1422b81330a8a362c355915511c1269e67b8273170d249e59782731579049609285390a1608c49418225272a269c2868509025639dc1b3892729322c524d3c1250a1608c49ca82250e3e1c84094ccdb110a3fea092ca170a72142c118928304760894090871f0e3a1c846178c41188a269c56b850d02520494925817514a617549038d671baa051c84f87a100ee03b4741520788fe4ab49038dd71d16051c0769256a40f481c6ed8147213e1e8403b80e11fc6366a956cd691ada354c26581470f922154a9b8474a497060c731848d1ce1285e28582310baa08940af815d142e2b5c28681291ac64ec47328e69240f132c84ec0ed24953526a538c3e8d1b2d54629826f1771142e285868d0a721d7c38e94a70bfa30fa558d5f12b8e2ff2285c68d025608942858ab1272a39dc1398ffa8a170484346850b0a1a08943af871f0ec21c740f18095240e15045c98d1504e61aac956909d0bc63522903c75f0a72089438f92070bfa446e88d8b8ca40f537490352ad8d5613149d7862ca40f1c7c38e8d0b1a1e3fee3558a7694370be414248cd8dee0da2346c53902421a340bf8187044a285c38f87030ec21c74390837916fe337c66d88cd19c2474c4b78c71255a2f7250bc721185d23361bc929e8d1b089429c875f0d1a14344668a171ce2058c6f085fd1d3a49bc0f485e30f861f9c7cb81b1250d285e112868d0a1a233429c875f091a398c74185fd02c6178c6ea926f03d230fc3e1812b0fce3e5a466ce11091a3812346c68d110b1c7c3908b7f19b609cc617468da9ba089434688cd1c36058c6e5926f0f9222142a185e31c4d233611288cd1ce2058c6f0926f0f9222142a185e31d39233638f804f0512090c243848d119a058c7318e691cca178c2658543243a213443f48cd8e42285c50d8cd90bc63a0c7458ddb008e10bc08292071ff51a3638f8e011c2237ec0b1804f1b92382c1448065020a090c1298dff0112121c703848d1c0a011c346842f1199537629c94d38ebe17f2a68c71f0e4233b45c08273186552fe0d09556a97701748e78288a9331a4452954799e2611d28afd15f2a7551b63569154a87f0b1c98543678c021c9c3a0943f11a60d9c4528628a8b314e4a528e0b0bba178c74d54539a9e12bc6b584df2a121d843af81e10dfa1c0ca28857707fe5b4aa06cd7308fe359a9f7c1f52e3d4f963009356a76339c423f8e62a73703b48c853958e3a4e5273bc71f1cee310294ac02f25294e56622871d0e42337c0958b16a703139c3365321aa120374103903ca5df04843af87610e3a1c84b15939b14694a5638f87210036119a740c6d909ca126273bc12b1625294e3af89e692a342e436c42258cf214e43af871d1cee) (ReplayFast.packedGroup 6 0x51cc0248d6b004a00ac427956f0066007439087831c4e36ac6e5803d2b9601dc711879b0f7e480471584df08ce38942558e208f0701246b580250056213cab78783024f012401f84c700e6040c019801d00621c7c390834305a2572c03b879b0f3a1efc88b8467092a1b5c348829f1c6e378c6eb8dcd0c8e049a71bce7f1c7238dc90084ab1c82137c71d4e7f8fd600fc03187210546091413e8e891cfe1144227894b0f0d3a2690093df1d123aac25584df1d2d1e0e024803f020635ac1a180250056213cab780310696376cad2879b0f7e572c74592011d36550c26f86911d260a7c04584330f0638f2ae5c4e509061b62ad2d22d009155be07680e91c1605e47344d6b9ad60124039871f28e6040c714803f029e060c6ee932f0286427c3d0807701da3a62997c0b9015a07d49298e7b06ee38fa6b5c04906960d0c1a485390e3e51cc012802b0ebe0b446b585d50bfa17d499784e3098e55bc0af959d1b5636f401f909cab3b00f4092909d1d16149c6ed556f8a7201cc0a781829ad701cc6b5871f28e61c0c380956f023e057caccce1b250e36caab7d4b30362071c4708d791b0a4a1ea9981249ad714e4b6e40498e3e51cc012802b00621d7c1a180491ad61b5c2438691091e123414f956f109e131cacc884902ae057408a91c71c0240f47348e1b1cd636cc2f19533250d566638f947302061d7c0b7817502c6471cab98e991d1a37747538e3f1c1a191c18b80f103d206f48955573aae654cc6e585271c4554ce38e87212b3254cc29d853f187154ceacc871d2a665342accc71f0e3a5664a68853d1a6609cc5d155998e3e1c74390853b0a7e269aab9c71f024a0b046d58dbd1b52178c88d556f8e3e51cc37e87030e020534424816f2b320e5a424c71f1c36398c7398e6b1ba2399471a842f0a4e191c4248c4304e6344a6b5c34b0092009401583430db235ac36480dd029a55bc36c814d2ae61b24012802b0ebe1bf438187610e0219a4ace8a532b4a0e440b781752a86065caa595c71d3237746df8ea3294a14b494355c7a8b246fcad5c5270a46377aad2c0250056487c1bb93331cd651648df8dd11cca14b473751bf8e3a1c8466c8b8d237e343aacec14d0dfa1c0c380817b02e20e44accc205023d55ce0f2863b02063a746f081430f922154ab786691d22132c23a84710a4e10bc752848b1d0d55be37e87030e0248241c9820502de047aaa3c525024935ae1a18031053e012437e87031ad6053c0bd83929ad7551c6b5554b9bae3a346dc920d0249551e36c80332643139423d4d6b8e3e1c848ea849085af34643408b90809335b4390871f23aa0b5c0a78d5300ca1c7ca398d5b02060094015803106860b446b380491ad635cc36c8621217235c40fb81430f821fac25b8d4f05e2357c04482470f0e09f421782a51ad25acc6ae4d6b829e354c012802b00621bf43818691053e0e5c1c9933302f205ac2498d6f1aa2138c09285251ae10b5e1a582d7026a00cc00e871f0e42119c0518d67096e353a16bc71f06960074019802500561c841a182d708ce359c25584b71ad6353c26f932101450b5e6a88d5701e21d7c2fc8d7120de177c43288670f861fa40f68103043a06cc16b8ded1ac604546e881812402121473242d78e3e51cc38e814f11ae372c6a994d102f604ac16b8ddd2a6714f462b519d8e3e51cc8ce803f2a654676076871f28e60074168919d00ee1e743d287a910d6551c707809901463682aa3c033003a1c7c390906f0146119c6c084b71c0946760768dc31b5636a46e082b12339550e012802b0e061c0484a820b040e047a704c4af03763822a99c03d1b55549e9a493450601549637f82f10d45548e01a802126b1547e076922d23223882a89c3130d7126a635f89a89ffb052ca088ee7802611ba76fcee705560a9476f4ee79ffa0ac477354efa14e08141dd54e7845217eaa6ec2290bed095612a82848b9f173c95680dca99b046c0d35499969a2cec5bb546f8d5e0ba2a29d72d0d8a1b6a9f7c56b1f854ed6095954321914ec62d08231238d4ebe1e9956ea72f025c09581c492db3df44b6539589e214f4288496d81223f644b649d98ea61d544ec5225a4f61c346c74a598b12163c52c4a83811a0244912496d950625b2510c5930b122882956c0cf0196024c047972ea52b0c448955291811a00ac00d808f028205ac0ef527b878a5cf2937c3d921e9131604b84c4a4c7155424c524b8b22552a903c3532ec9465639a9668a2ab13d42b15111842e584a4b6cf7d12d943661ae973c9eef02440478f4b86ba429a7a2c1b91e953afe7a28f769d0344740ca496d9d0225b275ec70928dd3a069cb90d89cef3c6c3108f269cbf17442cc858092db2a2c048896d0cfa3f6454c4e598122023c1fe95a49b1f024c04886a69a9344e42384bdd8d0209cca73915a94cb1b04948852a948313bc37a966720a528761e382f1063e0f0410280dc94371d6c50bc68122212216442858b0b0e2b9a442caeb0b2a31ca425c84b19121644575484b8b16161457643658c1200cc1638365254e1eac85384e1034a12a23bbc4652999142e16383c72896142618080f9014510661ab812306d50fd69a494490d450d9e2c888b886831c7c50d42d7824a37749378e0c85931ab417596650c55089619686a28267114461c41279bb6375c6ea80ed24e1))))) (q (q (q (ReplayFast.packedGroup 6 0x49c6be91191afd1e0e3af817302b205ac6ce8d7d0bfa364c6c0415b81c2028c3b08265060201cc02482d111c212dc257815b06920d2c16888e10362038407680a3007e01dc25b879b0f7e1d84132830100c601243af87210f0620dc0a0817302b205ac02d85fd1c0a3a146ea8d93aa6607a40a4483781c203b425780a3007e01dc25b879b222e1d8413283011b6e36ec34e86d91b8a11fc3488db92a4e36b4151941e8f0706c404281bb03721e0c7048f7b28664cdc7078e03099a07e434e889f0632384a3c1c0910e3e1c840bc815f024e37c46fc8dc7024a54ccb538a530a4e11fc6f9412781224cdc0fd94b3024e06a20adc1b10e3e1c847318e670876119c163869d00b61b646d984890372061c4808dec81c31d84051826506020124390834b06920b440ad87831b32050402d8d9b01c22384919879b106e4cdc70581b51bed20de070808500c639e4705883703d606d46fb869d28663a7c74d831909b6227a3c1c16d02d605543c18d931b3306c44708d9a9b271c840a0801900b61d7c0ff931d0482366c2fa84df106d056e6de876101460994180804906960d24168815a8fff149c092415b8122366c47081b1037606e47058df7266e07ec0d494b31cd2049e3af86fd0e0605e40af83971ab246d2051c7ff0146056c1769523024e1c7c3908e9700e6364c2558d99256e1b5c27084951fb211ea093c7ff0146056c1769523024e01cc02486ff0e420d2c1a482d11d5612dc47081b128ce36dc35181b90dae37c4b4994b2906f3a2474147ff8146366c0ad803b05da1bfc1688fd90d464d1436b8e3d1d3a3934124830f05560af43ff8ff882b7389c0518d85007603841a480770f4a21ac16888e10362049c38f8721069612bc25b8e251c4210ec0ad84671c46016c2658dab09da06e42ea94b31bcd056e03880a31b0a00ec3b083010122049c23f847d0db238a485c8e2b099a176c84e40a3906e056c17c82f1024e0d2c1a180a3038e07446f38dab1c761b5c95b4e3b807a041c038808d0db2139403b928123a21e6c0f294091b95028e41b80711c76056c17c82f11c2e0224046812700c601243908343222a36ac01e80a3003e4adc27290b92d664a047158e1500ee0794266830f223d028e1a580a2906f056c09380730696549436b8837092944560298140906f0be4046871f0e42015c0cb8e2508ce3f8c01481b1038e074485c8de71b5638ac083803d0abe07cc41b419780ae1c7c39081969c770be4713415b85f203b4713412786860d2409380e901c237ec8b28d80824f056c38f872106860d240938e271d064594176805d2a46119a093c15b00921c8416881271c7644547028d9311c206c40dd94671b6d445617695231d571c7c3908e9780ba119a71dc7211bf638846c288e1036206ec6d5887980b60502093c15b0e3e1c8417c8e2100ae049c0cbc43b08cd049e0ad82f91c42015c1788e17011237ec03180490ebe1c7c390870106863894264819700ee001401e8dab028207340d88de70b024454089846703ce387c8e38439024e1f543dc81930626157c71794691c55049e71184c910aa21ac8d4906f294218ec7158e29053e51a42448126832f13243cd87a5109a21aca508e2908fa044c7118489235238b431d8643053e38520adc343069201040cb8e3b05f2389c03b87a502b612ac712415b85f2389c178804906862154435906f1c56137c0ad86ff10f21a8c36b8e2c82b7156c2bb815b1bcd21e625485cd006a10b47118fd9053e132c23886431c29056e0f3872100ee21e43cd87a11b561f2c3f48053028206c47cb81931c52042c0ad8dca9c770d241a18197008201243af87610e4238ec6cd8d8505da548c03b87a510d641bc6d092b709ce12ac6cc84a90ab615dc6bf81df03ce21e4a338d789c7701241688e3a9d270bb47ec4e8989663a4a71dce3b096e389a71dc72111c206c40dd9467096e36f20cbcdfb1c16459425b8d80828f369404c8d7c824f38b47178e231c2a0c5c155900c82271c7c390801f239d044638f87610696213c3d7808d2695012638f834b003a51cc02481970222044c093816b026a051c6e58de71bf64464074909f0f4248cc0518d84828f1c7c39091d50092049c0cb813502d6044c088801d06963a240a38df11c763752744c0e901c2028c6c041478e3a049c0cb817302d6044402481030ebe1c7c3908e89245a1e6c3d287bf10d617f4a9981471b923a5c6f082b10c422e0c5d38541173d3a5e36b8ddb1bc6133ca504e89824e065c0b98113022201246fc8ddd1c77075c9164127832e012400e834b024e03a40708e0123da362a093c197022201241a4834b0e3e51cc70d803f1c760094015884f1d1201cc0c281271cd13a2626381351cff09042ea909d1cd138ee06c819702221e0c1068e6f00920094015819702221c7ca398e1b022637b43c193331c0203a46e88103006648b43cd87a10f7e38ec90081b51cca362c23d82f11fb138ee0f7909f223a1fa40a2925903251e0e37e87030721065e024871f28e6040c38187010f0607940a6811f03f6065c6d58dcb1bf600f40a18d6b81d2495a0cbc049007e1e0c0a6804903ca35ac081956f032e01dc8838dda9c6f5acc32e86d8832f0d0c01887830e061c040a6811f040a1bf402481fb072e0a7c10387610ebe065c1a5869123391e0e0a781030e3e) (q (ReplayFast.packedGroup 6 0x388c0bd9093238e571c714410f8422043c6a98d5f1ada35a40f4830f01e2132c810410f8ebe05bc0bd9093238e552cab986431186393a086cd731ca2378474e8e9102de022418781e901e2132c0ad8dc281c30be4178821101461b5c07081c7021e04346ad41c78dfa1c0c1c9410f8422038417886d704f60be4051810f021b1234243810c821f08443af8d531abe35b40e3808901e2133c0b9912d0ffa35ba086c27b04221d7c8e3810d038e123cab9810e838f354c6af8d6d1aa207a404480f1099e056e082912a821f019c7278e8d1d32377404488eb099603c40f4828a821b05bc0b9849281c31b5c17c80a30ebe35d43488487091e12348e38ea7109205bcab940a38092028c07082f1021e04341bb837902b603a40e886d7038e494c13dc30f062e394a0e3c0e900c638c46e681c71c7a391404481e9213e5a2a0e8c15b01d2043c086837906ee038417880a3007e0124168922d0f361e743df91170fd6071c9298295062e0a8c31d824521fe09f472886430c42394c7258e4909ca47f20e3c7211b9a235c88c8dad1bd2073488a415b821e04341bb815b01c20bc4051803f1bfe37f415190ff222e48aa086c15b021e028c01f81d102ce05cc0868e031b5237240fa81050286427c3d081c71c220ac403d41c782b6043c0e88167021a37240b98da9020a380c0fa83390dae382cab78e13099e1f2a086c3390112043c0e88167014600fc03180e9021a374c0f58311038e1b5c6ed92491bc5071e19c810f03a2059c0868dd3062207ac07480a3048e022438186fd072e01bc070803f05a2378491682b10f361e7444b87fb0fd6131c15d827d0222371c31082071baa377c0cb84d31bb1043607480a30672091c04487030dfa043c0e88167072e01bc0b9803f0e260b440f487831a8a36d40e383111b4e1f446e1922d05621e6c3ce91230ff61efc3f584c722e2050c0a4827b04fa04441d1810d21b6186c103881f1b8214bc3c847d18112018c36b8dbd245e37123c1c0e9014600fc92b88d68673043c0e8816702e6056c07082f1014600fc6e78daf1bfe35ac46b41d182b6043c07082f1014601cc024872106721e0c0bf9115036207340e88deb1b9e393c6ff910f0bc639320e8c0e100e6043c0ad80a305e20ce43c1817f0e42012488a81cd05a2091c0e880e90fa107467018dc903a237923e8c0e100e6043c0ad80a305e20ce43c1817f0e42012488a81cd03621f446e98def1cf6443c2f18e788fa3028c12380e100e6056c0bf8721009244540e682d10fa237746fc81d183a244623e8c0a3048e0384039815b02fe1c840249115039a00fc16887d11b8e493c15d47d183d60384039815b02fe1c8402491150362028c3af87d1293a1f9c3e181490ffb17f4a9947d183d6028c01f85d52a66495c0a4478382b20df46d48daf1b6a36b4074831124a50ce60ad810f01c20bc405180730ebe04840bf837d067217f494343399c1a393c71f80e904430c3c929415b821e0384178808d014601243af86fd0e060d2c1a182d102d605e40af815b0baa08a411882210672429c3c18397236a131c2fa84e32b3a37749978e7b1d3204140768e4f0f97022494a47838baa1bf4390837711fa1e0ca17976926651e0e01f82b10546390c36b8e3d1c8a1786267909c86731d7c38187610e4224040d483bb1ab20ddc19c8071285e4a0c1518dcd1c72149c71f42218ebe1c0c3b08dbf1b5e36940e38da7120206a41dd8d5906ee0ce46d68071054636e4293894c838f091c88c87c10f8e44f488082bb0bc1056e087834902be05e40b580e105e2028c1a582d102b636fc6d78da52a66091c11081b1038e369c88c918b0f8e0e9c88085e19b6a0ddc9328dac844351c4a5981e503fe369c0a48db503a31f0489e82ba82b7043c1a4815f02f2038417880a306960b449438e4f1bba091c082932f02861f0489e815b28e252cc0ff8df9057639ea0adc2f11c9e1bfc381834305a2071c8538df9057639ec29588fc821f1c8402480e1021e049c178808d01460d2c1a1834905a2391c1238db302b606c40e38231044237b494381071cd605840c88e6105761f4491441919ba237b472386fd0e0648f41c98767223201bc8da87c70d96131c44a95131ce5056e08780e1011a028c01f834b06860d240ad91d103fa131c73f415b8e420124070810f024e0bc4723808d01460d2c1a48db31ba201cc0c182470112018c1688e692ade056c12094b303ca08040ff8ded1cde398426683110ffa0aea0adc0630be239bc266815b1cde07dc08280890f7e227cb8f920106220c3c18990291cca398473984e52665049e0e89114821f1d7c8e38e0101d2028c07082f11c8e091c08782b11ce21b5c739812702b71e6c916412786260b443fd82bc821f380407480a301c20bc47238247011a00fc1a5832f05a201d43cd879d0ff61f2c3f5827d04f6049c0d8815b024207346f682bb03ce45fc205883f1042436c1b5810f0321056e01f8e0101d201d43d2886b1a9a01cc38e87210e2605f40c3806d0a7240f4101815b1cc61884311845129a22e1c73485e12951056e2448e6920de425473741278dfe3f8c73186211ce21b5c35140e1814600fc13280490ec20d2c1a4830101c203b403b879b0f7e056c6c587831af2049c0bc81671b02235c6be41278f0635e43af8d9d024a54cc2fe823102be) (ReplayFast.packedGroup 6 0x22ec89c8471085a0054217864f1e4d1ae618684cb0d6d193e1098f33061a132c7e185770ae63c5c8f381f103de3c6c7928f15070a3c7432382a1279d05de2198f2b085e3c9c004800f085a084c799830d01e6132c03487b922ae21ac41d88030d6e1ae431d86471e3a05dc7988fc30ae6479c78d93130c374d2478f417781e613b418685db20de1da47978f191e4a05dc1948ead267e225c1568f1a84270c3407984cb00d2186c109949f05660aa47568f231e3a05d41bb8f191e4a07ac3279311001e1ee441d926a8c9f0c34327421384260acc1548ead1e463c740ba83771e3219562048f24842718fc18684cb042611c4327c853112a49aa109c30d0c7e132c10994788c43225435b4213861a18fc265821311761ada109c00f061a03cc30d833b0c7e132c0348d771af622cc34286870d5a49ac41d88470f722184276858f042616bc29f931e8c370c34409884724d514be0b18f2289a74b6c1d5448b8caa193a1d1c3cf013a078a1cad639261a586219cc13b152d0be628d92c5152d0b0636586dc85773d047b942a5a9ae333a14acc0d180215045f3427d9c4e388425b8d84839b0f1ca7741c79ac210246b2419199622c040958c2a82e31674b7e4147a6523e52089c1111f3a12cc7964111896e12ac79540a381464004185900281470c1c1889006809b03bc40a4001814600040268d57022605ac0bc815f1aa235bc6a981250a4e14946b48d7100e20442089c0a3009a358a088c20102210136026806b00021bf4381811302ea05ec0b18da91c1a37240e381250a4e14941cb8e071c1e083408841138002380408981771cd5044e0268db300023804035812502ba000470086fd0e0637441c885270a4a07fc7328e6f0223138c08840999c52372c71187ff1b550136000816f02d23802024c42f2621000610880a305a200040378099022635b46a980f103d201240be8d5106ee1e9c08288d71aca353c3e082f105f244f46af8d5b048e1f2c15d84c7099a355408882071ae1012605181130132354c6b6804d000201bc02486fd0e061d841a5834302e60e440b881912a4e0a7c0a38035098e11ea0c8c29d1c6d05c637e87030132028c089804d02e60e446a98d6d000201bc024834b1ad2132c0a3827d0001051e0f480f10e4202341789115039a357c0d88d550112042c88c912b0f860c4c3f38d75043a487c2ef8d7082270004089804d02f6026403786fd0e060d2c1c8817b04221d7c8e384850916123c36c8e1b028e39c40b88e690bbe39ba0b8c71f1ba239947318e6f0a5a475a0a3d21f041a4a72089c04f028d026602680a302ca038a026c2110ebe17f40b88099000201340ab8e6b00fe051cacc404d842205c404c800100921bf4381872106960d0c1a48181009a05040a38a8304fa0bc41c882110302073414a829f02260a9436c8487058208340c842c19ba239a47328e471bda39bc73980f109ae02241899702854b1b5c0708490852b1d7c2fe806f0d221b64334921f1cd651646e88e71241a46fa13ec7612a4e09ee34881d18d7e1b6204cc211013206120b8c0010422028c3af871f06fa05c46b7817f1f4a356c2fe8d6d2a66178c88d82c082e305bc000837d03a236fc108817083a305bc000837706fa084416881c71bba09ec73d88d705e20be43e08e4f1c5244f412383110579071e0b7837d02e31d7c2fe807f028e55cc086c10d01c3139407041478e3e4732070d6b30cd200d423d400181461bf438182d1000235740708e3f1c6a05bc0b183971b5a373409287a70a4e14946c38e391c82424c086c4870db103860bd8e348003028c00080e10132038e0b38d62813301b405181510222131c10882d11ade534c6b680f10bc613b46b1886302b21ea46a88099250e353c17c8d5a81c300040ab81631b660844000834902ca534c0b183431cd60b449438e1b22ca0bb46c58e4701c606ec02187ac80030b4407081c7000204340bd8dd10f4e05c40bd8db2821b05ec6c54001838e0434070804905a209f400081d1028e36546eb87a71b71051e078810f10ca218c3e187a9028e0a2e0f4852702910006390816f009a05040d88d8b1ba2399473481e90bc600043f2427d8dfa1c0c13d816f0725071e08680e101461bf438182d11aa635a46a7839303d2038c3d38d5102e635bc29381490f9221ac6b6810f8996516a086c0e10422028c3af86fd0e061d84390834b05a201c40e38397021e354c6a787a71aa24a440b98d6f0bfa35b42f1810d0cf212dca06410d9ade1b646b9921f021a35c2087c7030dfa03840e3839702de05ec168827b04221d7c3b081e30e3a1c842fe81d10bc6043c6be8da503760494583853d164d043e2f180f104221d7c2fe827d1af2043c24684b71b6d043e108875f0bfa01c41a582d10db2370c272896d0222487c102810e84fb01c438f834b05a24a1c3d381251b0a14948be8da1090e083484a427b9b3a37743d38dbe83a3366c6de87a71bb5043e108810f020a1e9c7bd91671b41043e6e18dc1021b14948df40e184221bf438180e1021a0e4c38186fd072e1b641a580a305f2043c03882f109ca044410281d11aa6357c6b98d55054a0e520e8c16f207a47aa087c071011a356c6e5848502de38a46d586d9024a149490f8e2a821b038438182f905e20844051875f0dfa0b44a9281c7072e043408782a51ab6))) (q (ReplayFast.packedGroup 6 0x20e675680e91e4a0794790830b08120acc8fc912e87c73ab40748f2503ca380c7028f17040e3cc43b4883907c63c8241ccead01d2381478b82071e62136c70181e501a2032c0318d7910720ac478d8f2304a2381c9a2837f06e63ca43318711023a10f47939191268e5c843cd48399e4a3cc43b484db0d6203a40f2912f112a442431d8781268a25c48918f1a87c703a420482b310720f8a704c0d70cd24cfa703c0e90a5a135c4678f2c9c0b380c7568db90216021c0f2878c9c073ab4057831306320c3478f8f251e4208241028f151e2e37fc78d803f056246326ffc3fb26593566038896d01ba4c741828329063e3c7c78e8f210492356414987f71076484a2d9c3170556131c27184dd0d763cc47968f2b01da1c4c2d984ec9bf315cc99248638f523ab205cc2591e3e094478d802d004e37e433480b910c63ca26fcc2591e3e094478d8035005a009c9908f290a5a149c7988f2f09ce487c3bc822123ba0402308c2591e3e094478d8035005a009c1898f350c22487c798852d1e5237ce33493208c230c4c79a83071e4202e4110407380e601a426580ed1be61e6c894884d222e37e46ff8f151c063c741bb93491e4a184478f4e038556190c8de4dff80e619e42348dfd82ce12626f9c0ed1f8a01f49168f2105563c6c78e825106fa37cc78a4df989963ab4076863b119211d4004801300ee1e6c3df8df91bee3c526fccead01da18ec464800900ee1e94435816702be3cbc0878f189bef149c0a18f2f03d205e478c4df381da0c744b6806f09960ddc1bf8373053e3c9431d81f524e23c9c6f98f1b245a1e6c42687bf1192004c0a14df383ea35e421e805d0506040c17687cb1e3d18460fa8d8080ff3c543f28f1901f60c74799896d00de0a7c31d873b00fe37cc0c094b7090a3c9c7968f29085e132c2388851213e44640a481431e2e14b40818f31006e081c30893811b3937ce18e829f02f63cbc3f28f191e5a0a2c71b8f28851703c4145810f10d61f226f8d3451aca3c6a6f7c4871e6537a621780f1099601a4432886b227211c431d93491e3e022418980fb0f71378e1848dd38dae3c826d0cda11e4135664b686430c823ca48ec8f34916b07d4032881d2276052c3f8801105312076005800d206d03ee0f48dd2817302243348f2900d2196479980df0192031406380c101723ab407d8d9d1e5a3c6479084cb060e0b4c15790fd067620744358d588173196479980df007e0ac403a879b0f4602e440d8f21060e0b4c19d40b99e5a02e426584cf1e5219a479a40b981fe3c6479680df0f7e213431d8089116a3ca446480131bc602e41888f25070a050c78a4de58baa087a6f1c0632246227c6e9cf1503d6373e1c28f24916b03fc78c8f2d007e212431d82650f361e8c3d29117116a21ac6e78f1d0cba3ccc1588685294239dc23e8f2e9b9f091c18782a3052508867968dcd01be03f475682211e3a031c6e98f291b9e0a7a6e9c0ff1e3203f475681e90112018c79680df01920314467852d245a3cc43cd87a52252227c4358d8106263c9479a8779233617426e7c035019211ea6e6c4c90996371e7958f6f1e512c1e0fb81ed1e2a3c640ae8b071d59371619782111b8302040804dbb899a42126dcc4cf1e5936d610687790d3a397c2e94da7812625b47958f331aaa3cb26d0c6d71e65367603580fd01b9366e78c8d6b00c601cc06f818706fa0de478e8f25062a07ac44f8003213936667988d990a46361c7974d999e6221346b580df08de003c0048f2300ee0df41bc91291e3a4ce47924d9583d60c2c44f4d8181120c4489d4d6b9ad6361c6c08d9382be3c8a6c3c1671e4535ae796816300da132c26484cf1e523cac79a809308823dbc6b5873b0cd201fcb754d81898e35e4756818706fa0e041ba8f1d1b020aac7968f330996133c7948f350cae596a6c0cead0162131c6bc818707020dd41bc8f251e5a132c794807d2cb61e6c31d9117206535d68a582909ad7024c26684cf1e623cd4040921e9acb0a8c6afcf2306fa3c7221ec43d262d35660f48f15021e05926aac48d2651353e36b8f349a9b0c141838309061a3c7c78e8fbf1e6905960b28f2e960f3c8407982ad007e01d43cd9117160e3c741849426960f3c8407982ad007e01d43d2886b0f46206c3cd884d160e18ec6008f3509ce13847988f2b0cee14b42918f151a8b05847974c019e420ab4079830d26920cec1698f1e960f131c07991a91e56138479a817782ee13b254bc25904a23cb426580690fca3c6454b83cb06012a5e12c825105fa00b407e91b51e5a0c7478f808900de0c041e390952c863cc4202906f1e4a21ac1888fe891d7139436c48c3899e3cd2431d21f2b0d21260768074908f03cc27648378c423c74079884710c222ec89c889509b201a427681770c764d2499f8f1f06524d0479281f51e2a10b61be8f2282ef136446491a908ea05dc79585af085a3cc2402c3131009200e1bb8f228fff446478b47fd80ce1ee48a08857002a12823f5c297224e445c00190608fcb05d479147d19e5a188618b864709b203cc3d38ead1e4605ec0ba8f2f1e32043c31088688f83191c26c91390fe211c400a93de8f5b3cbc3d4c17b1e451e9e0798317054e40323cecf19020207ac90f8f248f07000c00691048e27022c26480788d7301f4756464f8fea3c52216c4cb0d72) (q (ReplayFast.packedGroup 6 0xa2a1c2c21100e20cbc799896d070a0a2e3ce828a870b3ccc157896d04ca01c42408f271cee0e147928dc5243d0e16479881711661a14147c63b051d0a2e108832f1d5a0404156921f0caa451a104c4e5016a0c846ce896d1bdd07f6074807683cb07940fc81f703da3c9478a8f1909b207f407681611e5e148c2ed88ce83fb191c1c28f1c83cb03b426c80690626022405f889f0f72427c3cd885503fa07943238f1d268a3c6c01f80751be23c5429682039dce48020f2c0890626136403480ed0f72215444f879b03c907f603480ed0f72215444f879b0c7607968d288c8821b022416990fc8173504423740b59e5a02d41458f2909923cac22084cf1e6a1afc99040b59e5a07940fe8f19016a3c941048205041a3c5498d8f3101723cbc29281451aee1f2205cc7b710c502d679680ed021a1edc75680b503fa3c6405c8f1d00ce079418a820310723c52101c0b91e3a019c79680ed016a079418a913b0fe20a64008912a816b3cb4076828b1e5202e478e8087016a3c5c1018205040e3c547928f31116a14942428f2e8f6f3cb407687b7010e000c0058f170406081478a8f2524ae499a3dbc1fd1e323cb407680b91e3a23b479982ab0f6e3cc403e8da18f4a35de435906e91db02e478e88ed1e6a378c4768f351e5a03b408680b91e3a079403c82a71ba523b679680ed05163ca405c8f1d00ce079418b913b22521f168c885eb88fe3c9a0fecf2d01da02e478e81e503fa07ec0ff88ed1e2911ce79083c39a9e3cca076c0ed01e20f0a086c63b05163ca40868ead09023c9c1458f29051f3dbc089410d821a11ca0c0d3291e55043605c8f1d062a0a3c7928181021911ce31d828b1e5202e478e84731e5e35dc793847f1e660aac2f580030f8935de05c8f1d00ce07948c8879b0f7e227c043800b1e2e050c1018f1488e70a2c79480b91e3a0794241847d1e663c9c1558041112e022c2394b3980ee0024238428b9e5a0a2c78a82031e2e021c0f280b91e3a019c0fe8f1901e2082479283151073082c6dd8f3085173cb426580b91e3a079441c8f1901e20a2c2968f31041a081c476cf251e2e4c6c18a8e04919f421c23a428b9e5a20e478c84cb01e2233c756828b0f5920e679684cb01723c743f281fb040207fc7568f171e623c94076852d11d90a2e79684cb01723c74293828b1e321f940fd81ff1d5a3c5c79280ed11d91ffe2978eac8bd702e478e82ab0f6e3cc403e879b22521efc99c8f250412081478a8f170a4a4c6c2f547c581723c7403381e52242021c78b82030c9d1ede05c8f1d03ca082c1068f151fba3c923d4c69d1e5511ce7b78f2a87c703bc07583c39e321f94756410d841208143ff8f14817310b408680b884b7200c79241498cba0a7a05ccf15017205220c0d09f0f4201f2086c7a90219052678c81ff1e4a080479881fb1e2e052406b8181053e11cc31d8f3522321f1c44a910883033c640ff8f2503f63c5c0a480d901ae03440658d771af6096c12882591e363c7c1e183a7045254241138b6715562d7c2c881c50fc21f7c3ae884305b22ce4a8882fc81733ab40a480e903023cd4239825104b23c6c78f803f00ea1e6c3d187bf103602e479283e323c6368205cc1e5040a02e498d814483033ab407481e51b7206040018005007e44ac78d830d062620e47908dff1e3d06060a480e903ca060403a800b220d0606031814903ca03a48c691211e2e0c641028f24821b04343f281811e5e3c5478c81491e52149c3db8f310bba539c5c647b79e520dfc1b9837702921edc12c934908e618ec3078f350f8a19b23dbc2071e2e3c9478f83c3074e2d8a0a4c7b71e2a14bc0a447b78f6e05226b2c7c910aa11d23e2c48d1e4e1f9478c8f2d09b210bc0788e0308e23c944288205041a427c98d92011e611ede3f28f191e4605ec797810d1e520a2e1458f2c8293079406b8ead02924cfc9a48f1b1c123c7c6b28f3501120c4c78a8f2306ee1f147968f191b9a03b40fd931b225505267088f331d5a018c0f2863b0cb2197479a8f2909b2052478a82090406082c0fe8f251e2e3cc478c83190ed2021c07487b68293384479986591e6a197479484d902923cc410682010f8a3c620a4cf290a5a18ec0f281491c4b1f2442a8e069c233ab406b82b105663c6c7918f21267e0df41bb8f1507c63c64749933c88e7035c14f86592d663ca42398e109c2742840a444739e66054478a84730a5a3cc410682011e321ea41f1447381ae054478a829f0c7607940a487c9213e21543d087a91d5a01ec00484729c23035c14f96b31e5218ec0f28f2f02a23c5429381490f92215423a8e0b89963cb2704cf1b05620ab46d04e078a5a11d23e2c3e31e663ab40748f2501b235e441c8f1b055a3c8479186d71e6a380c794865d0f89380e0f2831909b2380c2968f31040e3c5c98d8e05810e44aa701d411225a022423bc00f1e3e11dc31d934890730f8c7998ead01d2035c12893dd267e3ca431d86591e6a136493893191e4d0f8e75680e907c63cd441c8e0305623c6c9a28e090c763ca47038f31040e3c5c88c87c9213e21543d08077001223247964e0387c63cd475680e903ca380c78d803f231a01d478b879b040e1efc79881490a5a14947948f2f0cd211f47b78f271e5612ac7964e0387c63cd475680e91c123ca4703807d1e621e6c10387bf0ffd) (ReplayFast.packedGroup 6 0x454331913a832b01e478a80af0206009401580b501ba367406f80ff1d5a3c640f481432256427c0019254823300ac01280b501ba01e478a80311af207dc0f481ef1e623c6478b90690236198414f41179b723cd4334829e822b1fc48fb93d080f3065403c8f3506423c841958f1d022a0cb479283e3015e3c8c0b18ead02be01f43cf8f18822b0a9c3ff40798da2065408a8f17010e046408b80af1af201e4790831b063a3c7c78e83a70fde0e2c31d91250a5e3ab41558f3309aa196c79444d59e3a019c26c86630f610e2e1d3819500f23c8418e8f1d00ce045478b86d1010e02bc26a87b10a5e3c8c75680e907150e9e08a8f17032a01e4790831f1e4a0c6c78f83a7063a3c7412480af0d7901e66af8079054e1f441548ead1bde3ca22f5c5eb1e6501e66dc806707c61b440ca81151e2e021c08c8117015e00cc8ab881b220219ac79280791d5a1f944798f1880f31b4403381151e2e021c057913b032a036c01980790f823ca203cc47b0c7601e2335c0db018e0c9478f824927be19ac79446d1832a036c06381151e2e046408b80af0066009401580ad017607cc0f381f11e623c64792921f0fca4ccc1948f351d5a3c8478e82a70cd64034794466b816a35e46ac8f330cb611ea2afcf2b0c763dba0cac19509433c941bc8f2289170aac03e4195885a3c7403381151e2e021c05781f1032a198c24584c709ca139c27087b91e523cc479588570abe23ba245c1950cc6045478b81f1085a3c740438119022e02bc01580b51af2128431d865f09163ca479986850da23c7c335869d1e623cac26b855f0ff91b460578249074e44943f786bda27a0afa342c0b505520aac7908d9d1d5919ae34d869d0d9e1c4472f87728943065433181151e2e10b478e80330cd612843688f2a894300cc0ca868526423ca433181151e2e021c05781f1085a3c740338117023219ac3dc88570866019c05a8d790942156c3b987110d361af23b9c7730ba51a160ca8663022a3c5c04380af03e210b478e8067006619ac3dc88571e621dd4795855f094210cc34247759e2e1b46033869d0d7b5af478f4685a6423ca2335d3211c163ca20cac1950cc703b479641959e6a065408a8f17010e02bc0f8842d1e3a019c26a9157112a198c798866b0c8e19047948f331ede3cac23f93271e5919ae3b480af1dd9198e26a8033242a3ca4791842d1e3a191c03381151e2e021c05781f1227644a489c816316723ab226ac4d909aa371a0cacf35085a3c7403381150cc61cdc6dc863b1e6a3c5c0f88087015e455c05f8895223a1fa435e87691e6241c40f88103004a00ac05a80dd0ba617442ad85d50476065478c83d9043d198e08c81171af2183c38846618cc619ac38840af8cc23cd43428f29015e02f408180b51af20d843ba863b0d9e1b440fe81190a063c542e98f311c4a48023bac0af060a00c414f4661863219847924685815e096c0578033063237cc79a4661900602ba1c4c8e91e2907f63309756815f3c741878f1f062a3c9405783b907120c5c79a80b503fa3cc43bc8db50a06174a0fecf1d061e3c7c18b8f350d3a3cac18a8f25015e0ee478b83a106123c8405a802b060a0e246ce8ead004a4ccc78c80bd0206157c9eb87cf0faa44a442b84a1001207f2057cf1d06123c8405a802b060a0e246ce8ead062a3c9401293331e320374796830f1e3e0c5c79a80bd015e00cc0188d7921620d1c96e83610ef21a143678f3102324c8478a8a3f1e510e2678e8f2d061e3c7c1848f21062a3c9418b8f35015e0c1408180b51af2139c79887750f3a23f420283611e32101c20b869b0bbe5bbc1c48fad1e291e7618b8f3509c23cac2728f290866139c798830f1e3e0c5479280bd02060e841dc8f170abe4f5c3ea885709411dd618b86d51e691a163ba96248cdf07e41bc8f248cab07dc0f68f151b263c6212ec03508f63dbc9908f2b1e6a195478e825904ba1aa232ac08b09c63cc4076824300ce0c5c32a8f330b663ab43f28f190ccb07b46dd45b38c820c5c15582930fee21ac41d85b28cab11fc994461b8d62090c31d86130e760a743378f1d090e0c5c14c8ead222e1e6c79680ed0f89004e0fa806501da1954332879b225221343df81430016004c2f08f3501c23ca426588c91b0218ec30d466581da01da32ac1f500ca03b40018009000a00fc0a18f1b0f921f0c9a288550c76232479486691e6a17862678319227510be79281f51e2a07ac1c5c15f1e3104b6153812c870b3ca41c286471e3a37a483743859e5210bc265828b88e244e4432906e84433c9c794842f099601a404980ed016a137c1458f35070a3c64110806b01fa36748da87af063e3c7478f8f250c8e07ac6a48d808443024c26f828b1e6a3ca479380b51af23ab424a85e10c76191c78e9345063a46d4a248f1b00be4d2414f8f1f006200d41108df907163c522f0c4cb01da49c21c2cf2909963c9c07680b50fca03fc75691b52df63c72145c4df016a0c846ce89ae821f03b4145810f1e510a2e145906f1e610a2e79385e30516121c1c28ead1e6a01042f0428b8882178c29c8d790936211c2678f350d32173414585731e364c8433290971f3d0e162f1821101da01c4197848708fe3ab40808f2723221e843f4811101261e7490f8655043d0a2e0388385090e11fc793828b0126044a145c211065e)))) (q (q (ReplayFast.packedGroup 6 0x19c79481651e663cb426580fd1e42037c06480c701f618ec4b687e51e321a14184825b044103ee0338f2902ca3ccc4b687e51e3203ec78e86430296031c06480df01fa1a147908f2d04420c24265825b82923d447b6414b80ce3ca40b28f3301f63c7432182591e6a25b43f28f1900d602d41048f210642052c79680dd1e56132c273843305163cc2104cf1d00ce0594799896d00d602d4154820901ba001c796420982ca3ccc15480671e52190c12c8f350fca3c64193832d1e3e3c9412d912481f7019c79482591e6a0594799896d0fca3c6403580b506564d24b70933f01f63c7c78d820901ba2a5c3f28f1904b23cd479684e71e62177c07684c70112019c794806909da36ec43383070fd23c8410f84072cad082604480671e5201a40b28f3301be03f47908f2d060e0b4c15784cb21f9019e04082591e6a082479084e502ca3ccc4b687e51e3201ac05a80dd060a0cac193832d1e3a3c7c79282a90492019c31d829304b71fc440b88f280cf1f9478c82591e6a0cb479281eb064e3c7c04482091e420594799832b1e3a0aa4033830507c63cb44798813113e132479584412641096635881650db1088618484cb0c86211c43291390fe2485a0b2c165090e3ca20b2c1651e4235342978f151e5a1f9478c80ed0f5a04a626581e90a4e04a40078ffc82cb369c11081651e69088679680b5029635547954165891a3c9c79687e51e32121c1c28d551e620884795414b89c20c846ce41498fca3c642f18164825b069c78b412983d2149c05c4111899647ba03dc7e51e32132c2738f310bbe211a003cf291e3a0c2403480ed098e188479a84e109ce3cac798808b086601ec7b69157113e44ec32191010f3644e4799846f0a463cbc003848f1d5901ee0f681f71e323c543f2807b1d5a044433b410d865e3cd42738f3100d203b4263825104b23c6c78f8307160e043208ecf2107c60a7c12882591e363c7c1578814823709740a4411989c6045e23d84390882060208acf2d02073c8c009c37d06ee3c540098f24815f0a9c1f191f4815b3c540fa864e80ff0cac32c93c480f7148c6a240799d5a03a478c8d931e2a0f8c790831d1e3a0aac1908f350c820c6c78f9125222e1e6c3f9909f015a050c002807a80eb00cc03a8f29022a3c5c03c84c709ae13440578f3080f301fc03c8f1880ff01fc33187e51d5a040c088c8550f4a01f2081c0751e52047479a81191e62044427381151e2e00cc33b80af82363caa03fc11d1e6a01fc78e81191e62009401580791e321f9485c8ead054e3c8203cc11d1e6a045c331811100f23c54057810303d2052a08ec11100fe3c7405780751e52191c789933a8223198c03a8f2900f23c542938f2f00fe3c7408c8f31022a3c5c081811103d207d478c8f250fca17c41c38ead02523cd4795864708663cb44648851213e37dc791411180f23c540578103023a044403c8f15015e040c89580751e5201fc78e86470d62046479881151e2e009401580b50112022c0de8f1f1e56137c2bb80dd23921a7ca80411180fe3c7408c8f31022a3c5c03a8f29016a036c088808901163c7c79583270aee3cd42e9869f0c8e54040de411180f2044478a407f82323cc403f83231e3e0224057831d1e420f8c03c8f1500ca0ca479281f50f72215c12d889f0fc6036c05a812d1e3210240fa8de50b95096e08a8f1700ea3ca42ad857729363caa096c07f06463c7c04480af063a3c841f180791e2a01941948f2503ea1ee442b80db02323cc408a8f1700ea3ca409685271e5e17c409490911e56156ca4d412d80fe0c7479083e300f23c541948f2503ea0c8c78f8089015e040c0a5407f9e5a198c03c8f15015e040c0968ead0fca3c640f4807f023b3cd408b912a80ff045478b811d00ea3ca403c8033003a009401580311af20a7cb7b86531e6601fc1098f20825b01e478a8663015e040c096878d03ea096a1c3c4e70ef24772094c4df025104b608c8f31022a3c5c019808b1e56137c08dc5770951046608c8f1d025a01e478a81f700ea3ca429681151e2e047408d80af020635e4331814b0112022c78f8f2b0d3e0e1c388412d9e4a01d4794810300f23c5490087c910aa1f0c08c8f1d03ee14b403280af0cc6052c6c08476823301d479481191e6a191c03c8f1503ee14b405781030cc620740a5411980f23c540fb80751e5214b405781030cc6052c08bc08901161ea478f411580f23c540f7808700ea3ca405781030cc624147964111820602bc895410f89564f4c79540b187723c7a03ac07509c63cc403c8f15098e07dc79680ed020602bc26e8f2b011644aa03ac119213e1e840878ead00ea3c740588f2107c646447e285ea816300c408a831d022d01d60878ead0232427c3d087c7220202bc09680751e4202c408a410f82321f2443587e50902121478c8f2d1e4e3cbc088810f1e42045410488c280eb02bc00382ab0f8a3cca003c00700e904b6153812d000f001c148411980f23c541d38f2509aa02b405d81f703d207bc08a8f311e323c5c79087e50236047475681191e3a0a9c79680af006602d46bc847b0c76197c14b8f350fee21ac41d84ed0d761754a0741198652046226ac0791e2a040c0a143a780f23c540819266871719a436f419585561faa08ac0791e2a01940578033032a0c7418f831b1e3a3c9478f81f50112) (q (ReplayFast.packedGroup 6 0x3b478f809100e6001c794807100ce002478e830900a23ab415383e300c602d4056913b01163cac26e80dd064e3cd4086863b0f0504360038f2900123c7423f81bd0c823cca076c07300ce002478e830900a23ab41f18063011244ec056c0511d5a019c00480af1e3901fe020884880e73cb40398f3100ce002478e830907c6014475682a71ad602b479280071e5201c426784c91e6a3cac049921e80e7133479640079e5a11a403380091e3a0c240288ead054e0f8c05a87a7000e132c79a80731e3e024419380dd00da3c5403f88ff00f501fe0fa8f25065a01d405a8d7903de07dc0f48f171e623c6404780dd03921d940e5856d035101ee031919280e7002478e824900a23ab403380091e3a0c2415383e31ae9002603380090656556a004cf2d00de019c19780b500123ccc4b680dd023a3ccc033832f00e60e2c79440738c760144756806707c6084c79a84e11e5646a442a87a51f89002603380511d5a01cc79484cb00f618ec32c8f35061a01fc00482ad1e3620dc35b400987c60144756884900720024020803f11923c9c78d88530c62094440d91c3050d01fe26580511d5a0f8c3cd87a5109a21ac0bb407b80e63ca4033832f00a23ab405a933f1e3600fc15688490f46206c600829f021a4f12039c65d0235019e0288ead1e4201ec7968f2100fe01c405a816500ce133c2648f351e560c8404980dc80cf3c840338f331a9e3c8403981491e3e0c3c79680ed00a23ab4031814b02923c7c1248f231e4201cc0338f33017610bc18f84170dae0d3c79a82d1100905960a48f1f061e01447568f231e5a03b4790807f00e6018c26384e309ca3cc479a814b0cde07dc78a414b81124dc20a4c0511d5a052479182a31e363cb40768f2100fe01c403180b50f5e052c27184dd09ca108420b8f311e563cd478c8f2501160c5c0f58dba82933cb40768f2100fe01c403980b51e4605943d78149098e138c26e84e51e363cc47958f35048a022c9f08317220207948a041659e463cb40768f2100fe01c403980671e6601447568063016a3c7c044830f224a1fc4880818102ca037426384e322ae3cc40f2c66f27aa3c520b2c09302ca259a0c0cf1f011203b40288ead00c60c8418f8f351e4a10bc2f041658ca2195c35441499e5a3c8403f807100ce3ccc05a87af28ae13740c0407f82923ca40338f3300a23ab405a8f2d03ca3cac03f8f1f012246d478e86d71e6a4ca418b816528ae0a8c78d407f9e5201cc0288ead1e5a079479591a910a6440403f93d11e3901fe15c81e50292019c79980b5289201fc35441fd9b021fc49e841e5829202d404991b51e3a3cb479480671e66014475686d71e6a0c5c0b282a31e3607941a483b3216907960288ead00ce3ccc36b8f351e5a0c5c0b282a31e3635e40a581e50eca0bdc2f2828483cb0144756831702ca0a8c78d814b1e3e079479884cb01da01cc9f792711e4d052e18d93f482933ca403980671e6605243b1814b0dae3cd479681fd1e3a1a44a9341fd85a2131c0288ead062e05941518f1b05da3c7c124880482cb014475680ed2019052e03380731e661b5c79a80511d5a3cb4b2b814b02063c720a5c0511d5a131c18b8f230842105c78c8f2503d644cc79584df1e6241bc3b491ab10d105266bc814b0292595a0a5c2d100ce01cc2638f331af21b5c79a876505de0bdc78f8f1b048e20120a4c41d1e4501ce0338f330dae3cd40398f1d0c8e3ca40338f3308fe0a3c793406780a23ab4033807a80e7014408a8eac80cf019c4b680b50c82190c79a8f29064246ea033c0511d5a019c0378f1d0556258c033873b00e201bc33c8ebd00da0e4c79480511d5a01cc796406792da01447568075016a35e403382ab05623c7478d8f23236a09441bf84c706e6198c21e8f27029249c479441499e4e1374089406780a23ab4033807b822a3c7203cd0eb053d019e0338f3512da014405a807b0f5e037478f8079224a445c3cd80fb80a21ae203dc31700a23ab426386630f0a3ca427184dd1e5a3cc479587130b6607cc0fc82491e2e3c9478f83b9265a091478d406792da014475680b506423cb406e80ed09ca13847948f2b235221543d2807b01f649f401f8f1b268a019c78e40fb80a23ab415582b11e3a4d1478d407b92da3cb40288ead09c23cac2728f29235221543d284e71e6203b40338f1d0cce01dc0288ead00ea35e40028041007e3c9c78d8251087a0e0c1c4406780a2122c7564051816a01ac0b28f3312da096479a80fb00a2019c79083210d920372033cf2d00a203ec31d80671e52096479a81651e6625b403580b50996082419580dd09c201ec795886508663522028c0fb04b23cd40b28f3312da01ac03a8d7901fa3c84796814b1e3a199c02882af1e363c8c027825106e600dc0fe843d088e0602028c14b1e3a03f47908f2d00ce3ca426587e51e32014478a8149108e21a440d88f31b9d01460a58f1d01fa3c8479680671e52132c06f80fb0c7601a43f28f1900d601d40f48221108e219443488612272206c238811108ea23cc00784331e4e3c9444f8f2b00a21844b91422181f6096479a8f2d01fa3c8406f80c90c76019c79481651e661f9478c80b51af617542ef8f3104420c2c8d98f24844307a426580690442213444f800f08e108860f484cb102622c419d86870d5e5be4a0884748297) (ReplayFast.packedGroup 6 0x1b3c93a4475879216740d091a288e71abc1b3444392a21b82220c089229910f693f946684c70b3413144398b4e145a217c5b52edd10b63008176882f13d425684b50ac243149fe43e38e324b9a158c2b10efd0f0e38a9160876709cc1d3414b87a6052a1d3c71b11961d74454882907110e2e3568275114a20841c4c8cd0c4d0e1e2ff86e9270a1a8a1c2c3d929564b7c47888dd0bb22114b804383a6da4b7a1c0c58d2ac9084e034821286ff053c1cb437589f65a0a1b9c53f28450cfe1ec876e865319c41424323a0b21a9a18dc70d06c20d7cb25430f86a6506a180c67b0e4e450a158c425084642e43be41ad834e06b4103857a855f3c142578f0285533cdc7e4429781ee029a149c5950a290a461cc9350851f1a5495a428d895612c48bd41dd83be014c0ee41e180b201540f0428b918a1bbc3124287878e0b1c1b281992a5909761e5905c84b71abc3558bf484b31abc5fc42498d4e091627093da845b5c4c69d412d84e604b41b742218d1e59ea109c04909b21e3a104c5c9041a43b20fec2c7078e0c020fcc27306a6450a0f7c71b210507966258b53176e51d462641d7a0963f642e693e283931afc2f6419586921b820c0c6c5243505de228944482cb1bbc83c414b85720ea208cc7291a02045e0a5859f0e42574c08c87290e461df41f98cb5022e0f4c3938d050dda30f41ca8be90eca183c532414b8e52335c61e95d302321ca4391877d07e632d408b83fd08020f4c3bd85c30b8228f451d86ed072a05945f4812b02950596ae981190e521c8c3be83f3196a0f4c376836b104220fcaad840a829749cc5874149879e0772096d3750c5104761398b9c82330464ae9411b847649a208cc7290e4e1b1c68241178e522e2a08ac3c5084904461039660821f1c1c3878390821b5b8435141038692108a07dd7690f660372039c06f00e503b6357920e817b1abc04b8597286102ee17191e506d102d622f851d0e16297a058c4f52b6101461e48050815f0b3422d9240815b1a44512407f8d022e3203dc53d00eb13c422885930a1d014697196a320c658da020c20d0ba100fe16386a680270f249c4400d8ea61c64b52400b8e1a1c141c74009899a07e444f4007865a4cc2002c3cd084d000e001800b1e39000e0288ead000a3c6400380df00123c6c8cc87a510d6000c18a8f25062e3cd479680bd019202d483784ed1e6217548d9400980060c5479283091e420c3c78f8007001a002478a80511d5a037c99683b91e2e075c03e400d8006001c06480c70182002c78e8309062e1a14239400b8006014475688031e4a0c2c08a8f20800b001c07f8f2100060c2c79283090015000e0018e0b1e5202ec0048f15000e037c06480c70182014475680051e3a3cb426784c91e6a3cac22087f50d0a482c79940059e5a382c79484cd099e3cc479a86690231000e00180050017200c78e4005800a002c78d824524a2004a005c005000e037c0068f210016101c19f8013800a00fa005c00d1e42001400180091e2a001c06380511d5a02d4009800b03de07dc0f48f171e623c64991803f0f36445c0208f290f4e3cd43bc840521fe02c2020c00700123c540f48f19264607dc79881ef1e2e001406480c3018201d4020810f1e4d010602e8439006e090c149863b23f900fe00380df01f5002e002800b000d004e0048f15000e037c0288ead01661fd2006c00500123c5400380df00a23ab407f8f1903d21fd2005c0df00a201ec756400580123c5400380df0192031c06080511d5a018c153868505463c847998f1b01fe3c640f4800d113e1e6c0058005225500360048f15000e03fc78c81e90019002e00380df00a201dc75640039e4a004c78e803f0016000c0048f1503ea001c06f80511d5a441c03b403f80123c540fa800701be031c0288ead00c6227c89d879b22723cb4020803f1e423c9c03f9277055a3ccc78d93dd267e3ca431d8110807f002478a81f500a23ab400380df0186030403a8d7900823c84791837306fe01cc78d803f055a225a039c2510879010602881031d59004e0048f151e4a07d400380df00a23ab40318fdd24a60aac1538f1b1e663c84006889f22561e6c923400d800e002478a80df00a23ab4044800b1e3e050ca2b909f1e4e1e848c840099abe004c79080091e5201d405a8d6b000e037c06480511d5a018c14682a7061201043238f35020208ec116815f00fa02bc3cd91171b320a442e8800d0ef21ce489d8f25290207c4096404180263c8418480511d5a0a9c0048f291ad6001c06f8784802712840048f291ad610b478e80130c8e190c1e14013800e037c0288ead062a494c78d80ff1e3207ac0319271032a3c9c799945703fa3c7a004cd871e5a35ac00380df019201447568d7900823cd40048f2101fe3c640c3801306f20e041ba8f1d1e4a596c18a81eb0c76195c0ca8f3280cf14fc2a08ca6808301040048f20808301447568f2f00ea001c06f80c9018603046bc80ff1e32061c2f1838106ea366cb2d84430f36186c01b803900ed00260288007065e364c0804007800e3ca4020800909c6195479840099e5a001c794806700123c7418480511d5a0a9c039879b222e0a5c31d811680e70144756806700123c7415383e300f9010603980071e52019c0048f1d0612014475682a707c602b47938041112e1e0c045855e815b))) (q (ReplayFast.packedGroup 6 0x2822709c76700d60184ab58a0d22b64b7c33c85391005384611996b69c171c3c6da8e09859a0f02703c05b2c9d381697d92f49c0701aca1549098d421a9c193825e8d771aec1b586f30df224226ffc5a30a4137e639c8ab0816b153c05a4df78c1a094431a48c786a620848a988c704ca17fc31a4ab187fa4a82346cab10d1906d66fb81b9036a3e0a6fbc00303663d4a6f9c18b256537c604794c49bdf58d466b8c489bd31d7c2fa4de58ec210aa3d1cd270b5634ca05cc1f70a5a384c3d1400f9ffa003c05c4d658e2215ce2b984df2e3105166b281449bc73fc47b281b51fc1374e6998d1519ee4b946a04dcf831659ca3e5c1050f95373638b871919ed369e2a4859f0a41364e833851e9b0f364c6c382511b4e094414f96e1009e0a0c9d682889b0f1a546c34dc7827a14726e2c4f5195136ee3888db58a0636d26dcc2310b4205226dac501006d369e02782890c0e3e7a154cf3705523ce425b8fd09b2712341288d931b37511cb7086de9b27123402784810d7e364a6ccc53d0a822e326c9c25128be0a22097c043025d1f2e0fa87ca9b0f013c8e64d7b8bfa08042fa4d79ad4217f22a8c39d0e6a15426bbc03f09c24a9a6bac055051135ae2c795be9abf11143c04d598ea21d546524d558d564aca6a7c617058a1a8a6a6c3c7058e0bfa6a4c71b0b2a04aca12411f8a06047a6a2c09129210ede10283b729992546300827312a1335e62c85b5187d3136ac78d349803185430b813c97174db439f4b39878a0eea583cb07157619ec55c4b078cfa1a045984a9789aa315a539cfd516d929b6ac18b5d14cb09bc1398bc0947f164caa74a3d988e14f461d4a3b89ce1b724f3d6e32bbd26be38586a0825f041c0dc812e835f07640f1859d035d259e0448307227523f604480851eb1205634a881528c2116a476c2c70bc912fea5a8591097d1f1635586af180918c683885ca88870f3c1e38af315c20f2c5808443165a18c4147826505e61f12423c7630aaa279a221c3cf162e18c4598872f08862c2c2c984f115c20f1c57983530eaa23b2318c3cf119218c4596954105ee4e0a318c3cf08862c2c2c986ab079e2c5c57083c715e61d5438d83cb16022cd4471872d07b241ac8a2876d0d6223f2221c3cf126624dc31889670ec61d842a493770bfa1484383870f0bea05a422184930d22211cb2d48fd878e0f3c57983cb16022b8447e8b3523be0f64b9f4967879e2b8455d844d0c6224cc49b83c715e61d8c2a4845f0bfa17d459684430d5609cc33c830e92a319f431449058312156247ec3cf15c20f1c47e8af291ff0d848e546318c620f3cbba8b2d164e2b841e38af306a60f2c5808b17157609cc1b4881f20d6451419f8b3511fb43b41e9881b242118c61e78b310c620f3c57083c715e60d4c3aa95c321921aac59688ef8c125dfa318c3cf078e2bcc5708b170ec6048431881212f2518c639783530eaa2c7caf084f50c622cb4476c6ab1e751f1630485e50a561ac43e248e98e5616ac86744c78316131cbb685dd2c7a207a467c7530eaa3052126c71504992326348967a91871dfc44e85a72ec522d63938c4c912f1c9c33f874090d30f6441d4863860e03bc22045598ab2103242bc2731569214e27084a8909354a420248478ec643c241dc40d22c6456a40ac8150c650bf615c82fc907309cc9b54837806600840a0481d8ffe0dba3fec019004a01ac3fe481b85723f62263c18b0256131a40ad2d7050218e2405d4612c9520160c5960921b5200e03884988fff307457a812b18f91ff60a081828feb162c0df87db0fae42dc86194ac8fe70844ba942fd865e0bf23f8d1450dda5cca3f7ca1716dd1fae10b97008fcb41ac99a47d5a0964f8c7ec47d198a62b7410b8c26898f5dac26347af82561eba3e3c3150622409225cc4b91ec51f1659a8b310f831caca7e47bb83665c023dbd36106d91ebe10b92068f5b062497944bb838a12e42f444b1896212d425d8f688f5306b42c047a7ae2634ba09ec137027a00da28ac6ab0a291e8e26b8e06825303c409447a18e5a56023cfc68123a515760f9855c8f3b165495f478f8b224a3a2e2c54f0b891e36265921c83b70d240ed47858aaa39d23c1c5230f7519ce0d986728eeb1d9cb4f4023805e008a333c73d0ccd1dce2cd92d28ed3021479f47138e324e3a377c3c920691b4638d92968d7b133cb3c46bb8e3254e235cc6ab2ad91aa62ca943a8d3f165453946858a9a4c0a338c3cb2ec119be35596588cd71ab4a4546698d5a202a011c01b0045199e39290228cc70f2cb8e46618b0e4d4a1afc35f2bd9197e2ca95528cbb1674aac465b8d421a9c272948e8caf03dc7f146558e2a1c6c62741118aee0442328c05921b9193e1a9941281cb0394a0b448b862e122a323c70728d511e636484792ac519062c784510a8244c2146c8e52b26223c14685608c63153c9634621a9c61d122bac70f0e0e588c2ba90a887371a4c1cd461b869a184634a86e08be34574a1145ed8102027408045eb893647f424c45d989f6240a148c3cd0521171609e84610a3916ce39683d922d64fe4867456d8b4217f22afc4590a3114be2c5818b2ca514562c9959089ab1c54a6144c9812e0702081c3cb0205131e0958595037d12869e1844d2a76234c53688d0891713643239148890b171492142eb812e165c83a82ea88ef) (q (ReplayFast.packedGroup 6 0xe6403040d1895a42ba030c0d100324fa403042a1882a1d920c1c2a11ab9052e275911280d71e3403584350a1d03563a983c281a3006411e8338818719f4a0540718b3628ba036c3c9282901ae265846e804b156c254401980320094a1a80c3073a153c2aa80610ece4fc4035807114fe2a540368a4880e3030c1ce9435004a153c2aa806127e201aca8c8071137a2a1c5278a3113d21804278872f0eaa3ac41a991f080e3030c1ce9435004a153c2aa806127e201ac1f09519112e1c9c46988d1105a01c44da8a431452277c278875506a61e442ff852b02964a82038c0c3073a50d4012854f0aaa255c03093f100d61c9c33f8071030a267a038c0c3073a50d4012854f0aaa01849f8806b00df1aac50b406baa3225a449e895d12c625244a689412a761c9c30084f10eaa193a00cc01901860e744b4943512c600944ae867b2a76234c452860100e201ac2498027889a511200cc02501860e7403780270032030c1ce8a4f00320094521806f003203444d181830c8d01be00c943514910066012943501860e74068801914fe2a54036c68101a9006601280c3073a0064013c67f0cfa2a1a00cc50512ae009c00c80c3004a0a241ce806f00d601b44de83730a7e237442283e50ffa3b8a1f2c3e500c20f84951840a8ffb01bc03587fc80db1cbc061850500c24fc41f28957004a0e74037806d00d6191c54389df06e614fc46e937f17162114090817f0422104c3fec2ad05423baa323c0c300c24fc41ce860104e6191c3cbc6ab0c4d191e45688a910522364758889713d11416068802501860e74038806b0932124c33c844d01aa060c4de8a87154225449f888ad13d220a4758418380e201ac249844d0672084401283e5112e234c46e88a5108a10341e9929f151a25444e140d5804a50d4061839d14fe26e454a8a9b0e521d049f888d310722792068c0c30ece018419c816b0306035406883b10ba6276a19ccfb30305009601283e10aaa01c403586950931009634a802480530f3c17d4025804a00a413292b48053030c1ce8969286a258c3938339129201c40359263127a255c030854127e21d0c9b68940804b4ad41328019004e0a0c30486470ffa030c1ce833914621c7c3888633089a164c51889bd0052009452785050f2e21d4414915306de27a4090812b27e224cc03081a11b711e5e518807100d61e5a3fec0c3073a26f419c8a3100e201ac1a8870d0c6a293c1328369104e18cc439844d0b261e5e40193fc8c8f50d4037806d0c8e0f4c1cb83510e1a0d743cb863504ca0da441488dd112e27943aa8339286a030c1ce9519145a2924394853d09e21d0c46388d28f2f01bc036864707a60e5c1ae83e5132a0f6495089c28c8f191c3a7c32f0dc1191e1f294350816210446a8897128a508c524464187a65dda2f8c7532ee114a629f85f0867301c4035854f273d08c6300812c830715540c141858d5619020c1c07100d6126434a96a6824f1aac9f240c3824e0f940c1823101862864394944300da01ac0c2817d0242267c030937f27e227320c2c211133e510c1f088a081870344061806d00d6153c701818502760902118c3e503061c54037806d00d6155470181850242084411883390a52268c1c6864707a64b84492840d08be20fc4228a430b2e208435595f48673060c394806b00da15540c2821100de0e341f2807100d60f4c206884111aa24443a04183824e1d3c036806b1462153c7018185024204ec108908d030604ec49989bd02420344037806d0c8e4fc419c89e91dba436c53d8a6083071d3c0938a310b3e26f41f28aa1240e26344f441278e9e049c4de818312ae141c294c5550ff9060e093806d00d616342a08183042205f44d181210f2d060e036806f071a0f4c2a0812707ca4b3c4d1412787ca01b403581270242243c1f0818302fa14e41088529114301bc036806b071a0e4c1e98351081a208c9e5884104ca3b7c46a9423129914a61f2874f024e243c4ab806d00d604840c1853902fa084429485a700c20344061824100de293c2d48a610b3a0e3432393f107a615f448289e88a5301bc036940511422114294840c921f04842aa8e02824f141c3a789f3024e243c4ab87fd80da01ac4e4412787ca1d3c4f987190a0e01b40358025149e06140c187fd0422049c0d8823112ae5d142c68ef91cda3d8c17088e0939327240c249f38a7227cca7b858d13f127ce527855512ae018415a93f113d1263639089bd00de01b41c6864707a64b84206845f10822a1c3559683258626323cbd4230f2e4e524e4c2310ff926662d388008e9f1a5c3a7940300c12516038806b100714e424c45538b3e17d21f2c9450aa6255c1f283e1217628344cc8e1314263894504806f00d619fc44b88d327e220844e490db22a60484132910b016a1a544f985411e21154e1f28e1314263894504806b0aa6200c5068695128a28144cc910b27e20c041a989c887cb0f944fcc55512ad0f967098a131c4a28244fc83e49c4b1a448d749f99c4a1a545028601140a25144fc87291c6238d2712c9f906e6234c43785391c6e281471292409c6f25144fc87291c6218643008e35a2165102718c3e51c26284c33c91af2d913896226845f2efa27ca2a9c06b0d2e154c4014e139c26234c3b388a5133201842aa807100d6200c24986950d2211344a28a0512a2) (ReplayFast.packedGroup 6 0x471a790cba12df20b5a702cf29173d1b26b798b9880f301e4087c3f11e221b0c792407f879a566a03cc07f0e420e647888f1312da19e43708345069a1b2470286cb276e1ce40a896cd021e01e2364cf110cf201fc370834d12da060478986790732153c1488103044e05442129759021e0e343b1851926923cac22686a7093a1b2479783f31e6a1d4438a88e51e4221742d684c317fa025c59146c98e7a1c5433d8681160e2eb45a2875101d90fce5c7867f1a2501fe7888f131e660f4c1f98679032a1ac403f8f3700fe199c3648f389e6f3cdc79cd06d1e5d3cce788896d0cf23ccc370834d03013cde33d86810d5a2d12799cf1305220e6408180d7044e0544212810f071a1d8414f90eb0e461ce4aa88f330d563cd63578c030cfe2d0a799c07f0d9252ac7974c4d989a347a798c58f2d1d1b2633d868117422eb416b86c917093cbe5d4867f1a7d3cb62c78ba09e5756f43408d6a975b19ec3408bac85af1cf433d82d69e5319fc698419b84460f342ce819b059d3c9e111842484c309843524f2592da19e44f286e0859f49141674f238e1615ea790c715117223d497b93ec9e3f2cbc04b8c069e3b16b45c74f1babaa2d4a78cc0c52c8d3c5e39084fb0e213c560bf8379030d3c4e35f8f118cf21b62785c58f18b13c164b686791e07213c37045d38ba2174c06e855504763a2277cd77911e91b263a8858d0b5a1c5447188e5227e4c7c835887710e607ac36487a09ddb11349fe4b118af61d7c3884a559622336452a8c3e8bdb290c06e884f0bd9046e33c811a8d934e5427893fd268614c429981432142012208dc11b0d921b62775c17902c20e4a03fc07f0da61a04a8746d396fe14fc5c0407faac214f42a0807e823725b433c855502361b64a7386d29dcf100406e43f987f20fec06e4ee381c2482276fc6ab192535d617d8d7505fd3af600097249d6f40ec28d4eb58e9e102a328c7250b0a16ac857451f8ca2147a756c38318d13aae2da8ed49d4f4af49fb4e9f86ba0f9ca7d95569d2b1d54ad04e938b461c3c514846125b1001e11d800685d71abc17548058b162012401c599100504561f381149d1316642fe4e8388b204f273fc595256139e62ca8587163539de8a9930d22d515b62aa856c937315544dc4e7587fa01b208fc19f023d39ce1e989ec9cdb04e401b42b187e60ac26a2c1391a89399e29f8b8e9cc31d4487a4e5fa9462e3a729c3f101b91ede278812b0f6e1442728c5ad0a7e50e2727c2171c9b16b42944e4b878e5732724c1892ce5391e09090529c8b0994ac54e438b0e13ccb3a90da9c7b1aac3ae4e3b8a9a167c2fb4e3789b643f271ac6ab1f0138c62d593fe9c4b169c0c48516929b08dc002456d846e15b2369c6d301b92006360894d254110d636092a110021c2438284350779384e390859f2165382e13791509c0b1ce49db8399090a171c4f284288c63168c5054209a776082431844a18c021c9c38a84a09c074efc2b3494d929a191a158c73907320ac217cc59f09f60be2063c0c7211137c67b39051096e411a257cdf11c0612bc2558f5c9c07410c25b8f5e855f0abc78584ab096e3ada6f8cf61209e12cc82245c38b861dfa6e3c44d1bfd36ee2d490d49b7313ec7ff4db5840a58ca6c9c5a30a9a4aa24dcc5a11371357633c946c803300647054d458032364a600c0191a892a8600c8df0953700646dd4a95803236d2546c0191b8d2a1e00c8c008ca30064328413d803204f240ac0191029279e00c89e6908f0064423465b8032196a405c01910150ac600c82b08647006419140af803202ba18dc019063529fe00c93c681f7006407d418180320602486c0191219001e00c8006858300641604a1d8032287253dc0192ded298600c92d68b9f00642e74a5380323a52214c0190851029600c80a4949f00645294a4980325dca365c0190d951bbe00c86ee94870064a844a3180325ac2517c0192e450fa600c83e8945b0064b6a4a2980325b8a50cc0192d19284e00c962c941b0064b17445b8032116a504c0192765281600c931c93f30064999484f8032213a4f9c019250108d600c823493d3006490f49e5803242d206ec01901b900de00c803693bf006483349cd8d820b1c4e641118d824a9c163870d0e0a48fc85381110ef52736323877a937b1ab44de49c98b7a54d24e1c839254d26f613a8d4893730064b4d49b58a764d3a4d1c12b0569267e4399394933357a405343f780320f342ce86c11e9e1d9437e848525420fdc1a686dc8ffb1b0439c87fc932b4d3c37595dc931b164c22881850dd21bac9c6944492d31454a5c49639d624dd4a3a495d87e60a424abc5410da1254e307975e92a30064bb49504929b0c9413089451f71191e91f86470a551b1e00c93bb21da083436387370c1e412c7ec90710b9a4c74baf834b0db9252636086d8928b1c1cb8c8573248525061e5842a927b0f1c702493388ca4f3428f40a981524e84029851e924b00646da8953006d24462cc85bd0e161c142bd86990ff9243e41c8710920b434cbb183d313312286304852a9073006482c48038b7a17d23fec5bd0ef5193e0bb950300e9191e30a89d08a0b02746a6443582221a8220ac5bd0bed0be62de8edd29ba0be21f2c75320fd0f8639d847a853b0a74b4c42af855e3ad21cec4f107c50ce635585f080c309941c140198032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14be27a85b50a5d38162cb8e049ee706240e04f71824201c27b6c31524c13da65aa85412ae13d962cb859315a93d8e09593949ec31504aa2463988be18e251bc309146d3d7e23080590a413d1611389169a23277c2afc54f0a36153c2af813c989b54746264ce199c215046884e8387963a0c0ed4dc184720d346e04f3d9ee23cf47a28fd69ebb164c2c48ce49eb3164c63b4f53aac2543a22dc45b14bd3d46abc8c369e83163c2c98c329e7f164c67c4f398b2e164c5864f378b265532799c5930b2e2c22797c6f50c553cb62a78a9c8457164c1154f2b8b2e2a9a789c59715fd3b8e2cb8ab68eff3a0c17d45bd81ee0bfa1dbc5bd076d17e68e485f8876f0edc3bf4e058b122c6a6ccc6f10a1d267ebb6812b133e209a03cc74f00f103ee1bf87390b3e170c2a680fa97431ca43938c4294ab1b54254410fa692043a3ccc729185d1b4e02a805903c511e652181e286ff100436693d8829f163c3cc87a0823f053c09a811e853f168485942838ea20baa115c597155d046e382837e821f0a7c18e82fa816336643694079821e19e403c828312da02c440a86d900664c84370855509221b0c33c8f051af6539c95a93ef05da1eaa087c0790cf20a0c058896d102a1b6418d939d0e76550423c8f131e0a054c33c811b0aaa08347718498816301e433c8283230a1b84087834f2e4a03f40e886090aaa02c2087c0790506186c11580d9021d08ae33c918512da037411592b52dca43dca4a84a88a3f167c27392c888cb0074232851f17411d0e1e88fb48a3f19e422e871f12da18cc38587050a3d181e60b83d9184902c64b686790bd6126406480b0821b4d24086434585564ba2141c34500f20a0c1c9c45f2c390a0e79b83450c0e01e433c86092482118c1c983c903325b94141918721561a8c0d08244872719e49208463089a18244b68393102a5afc996918905865b5c36f86c30bd90e4e333839314aa1d0c469886f104209948c386a30d623cacb68850f27fa1bc470295dc9e570e4c52a94ab1c0a242c7288f329c0b3cbc28786f91e5529562c785931e650d1603c83450c5f117c2a78e04868b181c1a2839387263cbc29f8f328727150429e8d0d0cfe2e321a2c07912da3cb440a8365072601e479b862f04ca0d1430386790cce1d0c4698821089a554452a8f2f1e665b4472886b10d462d1699686de94ab1d0c46e884511a621bc4108b4527fa1be452a836915ae311c61087eb18253cde03c867925693cb603c95510c0e1c5433c8393089a118c33392b52dca09948c3849d0bca1ac4796874311a621bc4108715168a4ff437886f906d22b5c0768bb49e6b19e49204f2d9e5a1d5c7978f331ca22c340768be69e6733bc33f8b809e5f337433f8b7e9e5b52ac3688c3a9e570da45bcc6af17690e4e33c924100f10d1603c86070cf20e641a28463072655545bc815112da186c64d415187320fc40a8838c968b4bac287439392da19e41c9814f14c10d165a2861b0cf225b418d871f0c6618e438587050c1a0e4c7e7834507de493436c84e509293c86638853f18e93c4e2408d8727d53386679853f19c13ad60338cb70a7a32aa303c079273a19e44b6831b0e761c7c30384631d6a518454d81d69d6b01e4aa0939d08c6461c7ec4b258b1e165c5924ea78d5e2b2a741d1f305fd381633c845d12da18cc385860d15190e4e38683929937060436c4ba192da19e431c863508ca29821a2c38f053e5b841a286da96f337dcb708a2505050e4e3828392968b19e40ca439387262d141c84b6b8c1a04f25a2cdf72e0d170e39c84030b852cae09084c8949f0f64a904a2d8d5e4d3a3a7c6791291196e2a08cdc8ba7153c1d88e8315391326753806c87e7116451642d78d565ba2058cf6f0cb501e65b58df91e2601e416b8f2b175a02c45b5896d0cf2211c2e9821107e619fc2648d130a7a3ed467a44c98e4a1d3c8c143f381623c4c16b867912da211c26483f30a7a3ed45c145d38cf225b4423835d24d21b6483184e7230a174a264cf1305ae02c49d88ab70b2e01e47958bad16d60d7433c92df2956237435788451686190475a42d79e262eb403c867b1e261a045bc875101622dac1ae873d0e2a25b433c93b10aaa211c5838a4f0d56165c45c875d107e234c3f092df1d6a0f4c1de818905ae14f45c2859f1f664b0c10884c9168902c65b58df916d60d747898bad19363814790867f16560f2468989ed06e60f4c0368d250b0a02c2595cf1300f2326c7958f210cfe38145d68ba116553c867898c9b1c0a2eb45b5835d1e42163c1e483f313da0dcc05883d300da2e62790cf13175a326c70280791e562adc5d0c591042e38145d0852907e5326e7898bad0ea21aac7904b6b9e221b047968f1327623c4435880790cf22eb43928b6b1e6619fc6668f2f19353cce7898f2d00f23c4435893b1175a2dac392867916d22ddc797c3d90eda23ec4228eb496d71c943a8873d0e2a19ec3408b070d562dac5bc859724dd3cb67888f131e5a1b045d64f2d9e263cb47028f110d6239441f94f2d8e4a1d4403c8f110d623c4c33d868116d62de41ec876d20d61c5479686ab11c52e865d08e050b5a0fca5d0cba10b5a0b5a795cccd0cfe2dda792d349267e0bea087c679047a3c9493484e70db101e60878f2b00f12eb65d68f2e9e5725b433c8399047a211c2124f29847a) (q (ReplayFast.packedGroup 6 0x44bc4748bf48deb15b45f18bbb0e4a01e4564919102561bd28d2d5b72b413f765c48709174906160c284510d1a18b228acb430ea2456c469886f23360f342d090f3233a25bc5a7851500f6164c2288fdd024a1d928cecb37167a164cad450f39706164c879519b845643ca8ccc549153a3d84ad051938d5645c28c8c91b1591462e355918aa31b1144316518b942e13542c98bb2a24b3ccc892518994363d928c1cd6b21e545ee355917aa2ff135450b860aa2f7135450b95b6a2eb56f445c5171942e13542cb8abe9af32a746bc4005845e0012897c59d255a03124f2cf3114363d02062c34d018a5e2c4f281810dfe44ba8b3cb2f2246317a8b2c3c513ca0fa4211408f811e024c2bf51638d5636443578bfd1776197c5645161a6be13ec53d4def9bde3b528afc3d3065e50da8aec5bb094a1dca8a6c6092299455e3a98bfaa29b1a9c12285e49b331c546cc88d30e7e1b9c95c4d9990de36628a5c0572e191fce76a87f32e0125164a286a0a1df036c8775149879a0e648e24b3b8e162cec8295141a616555c9a4914080ff0e64081404b873204ec117807f0096061a8a3c5a3003a04fcb69407f8b4601fa167c2370b420f341675141a9f20e322fcc59f0bf128ee51d85d0a2670e649c85131973a37cc55e512f894a1a82896c4d516b944ae2c784d49ffb0f3c7fe51278b3a5c6a892c6af09a9448e0959363295e1cfa890c23d24d12a362a78a8c987b30f40c58ad6847f1b742fe8d7b047e060288fc75516dd446e1e9921084930b1c12440578a16015c0fe51198b2e130a114c22904760602887c6af166d442e3578b3c876b1e045178a95076a1602884c6e7290d36666cc88b8a20f165caae51058b2e2ab21fac6d707e944063578acea1eb1abc5e550f38e4a1d441e18b438d562d0a4eac5990af91bd68ad88d310de1d6c6c890f313aa1bd4357851308a22faa5a1c6af168543ce3a089d511a61abc452817717d5401e80385cd2095054e39c8152a1e30b1412441538806054c1cb44458c2a1b04222923ea1d705d42fe50dd9576025c5a342e585ca59fcb1c50719ede43724e6c2c720e227320e6c1cd0351437699086a4a173325c63d853b190d42d60f091a2a1635be45c74b978b1e2e5a854c8a50185429e15c849d0f5542862cb8589163d42565f28bef0a762ffa849c26f20514246a868cf6824f1144093508d812e2fba7e4cd33165a085c6674a6181622e8c5c9853b170d116e530845a9b8b1d4c3aa8bc89acb37147e4473788a233c223bc7370c1e4eec6b28476a1132cb42c88d3293a30cb44e84e898b2e2cc23d9c5550f663a22843c717234d42161528d40a0ff31b4649821715dd41e668a8cf725fa34ca225c44b006d41d63a9875518d541c6382852aa0d3118403846d58d461a9430a84a88947128c36a86a080a7142c02981fc94ab142435386a300422952833c5c30d95418e0c086a288972a54225504f8d56413a4e8d5172ea215f23c0c037094e0c8a222c9d109521e0406c84449d1303741148e88a0871ca43938d1297bf1ba48144b0d961a16548214ac3958616542c58bdea0c313cc66d4f219e4214f42a08c8090031b04400877a95872b0c2c38ac4a0b3164c63a504f8d5e301a823c7510ea634ba822c597012e520a821c58716411ece2aa87630f6540ee0d0859d0a02129c2c050378ea259126c8c6ab1b21112e253844a8a13142417d4d918d5e2f8a57ac7510eaa364457a8097179d40d63858d8f13bd40ce6a18d370b5a3462814c7172a551ea6019859b094e1ea2812c7530eaa323a811c7530eaa322a810d1751a51403626f86a4a00b59242be47a78eaa327a116d713045a1e9c2d48d1c9f27025c802414789ae133478341138226051c7c941af835e109a803c6bf12a5400e2cb95a0a003167c85145df8bbe3b4201ec6a30d4a024c41c4003807a00ec001421f81d2087a7ffcd151a4e16d46a04ffd8b3a26ea586cb0d0b1633aa7fcc59715853fc67f88cac9af3167c29089db1af235ec8794ff18a7a32e27b0c5971ec13fa62cb8aee95ab3fa456c858715a93fa62ca858b186139e673c8ce50b162c22497d35f125e162c52e4cbb8e4e1ca465d46e58e5214fc37247bbae921eec86d4fe18d561352145c74111a62354452828a882b166420a414b889e052a7eec8a510de18947ebc6f50a253f4629e896895072a0c42791b701b93f3e67c853d1a2d29669af8a589f93347c2c58b229ec3162456c47adaec61eb4a5a4e119ec230bc29f8c32876f0edc3884d45ad2e35125d8c59b25852cee09f813914c128de1538a3694e32ceca4c826f1761181e3038c5888530e64214498d8e3629c2384c541131918e61e58e1082cb1b9c0b243b78e120eda309c6950c71174e9af85d2853b184c14e4dcd8e2a37327e2c71b22bd3efe2ca93b485c31c6c170424984921a8a145c7170515103e2c8840e882f162420b41f98d0207e2076c59701d928760468a1c815f024405741658eae05926cac0ef1b293ee62cb93969f5b1d549b74fa58d5a59b27cfc5912b913e7634a831a9f2b07ec4f94edd8b1e575a1dbc70f076e3b7202dc05b08cd039604280e49b8b16142c88b1a9a8b3714653446592da19e422f85a308ba11946a280369f07277c4814f81a6ce1b8c8f486608337165c59740c5818a066a7bdc5930b1e2e0261bc593186d) (ReplayFast.packedGroup 6 0xb443558079157e29942cb8919122a2b8c8ad83d910d22374a0c88df108a136c0f6916b01de59da532c6ab00f244b2492c6ab00f200141e88925142e299439c8a250d564624062828b04de11445d94a658d56285c310872115922b8c53285970189249600283d1159e2d6439c8a2500f251b435589250516114459e4b5980f21aaca368b590eaa3cac5afd46d09aa2fc41e14b599582246c5e74acf800a0f4403c8acf0e722894569c6ab1eca0a2c2288b4e959f01e4310872116ba2b2635584d50b061d92310c6ab1eca1354310828a957f2b4448d8c1c947b001451e86ab00f2285c5698c0f0b2e1d541e18729184128f651e800516be1d5403c91050d56135414596310786113429c8729153a2d3412681210a4232ec65f859f041128f60028f370d5601e4145845116e12896390905d1001287615c9026941304849684445888a14aa192c2b921810a2e38a828b0dd21b9c9ab40d781ae0c94831499f8d5e2ff24ccd1eb1fc6124a4c3c6af1591255e2cb8ade924f04ac12649258b263fe2126c24d0dce1bcca1042638c2e098a3d4c4fb0f511bd615386f482a70d840a944a38c2a128a23cd62b08f1241e2c58e028ccb03c433242df8eb60b7a3ffc3491d051fbe2ca899e8f6f16543db408f811e249237ac4cb120d198e07c8a1c8bbb02c4b18430fa2a63c82002d2c100090c063578fac830b2bbc63b8c830a7a448a002c0790009015e29c8dc680975ad41e1400580ae061402583cb000a0c04187938900de3f72187c30100ae56ec002818500960d240ed944b05720c3c12e86ab0fde285c898430f80de2af45c4865f17490c0602583012d561bfc11b83cb0692076c48b897d05860fc45414301830a015c37a804b097200141478f390d5617741808273124e2e244cf8b9486030d4c187830108a209ec67e45dd96de1ffc63e827308a25072002c057030a012c14789571a6a56e41a481db0cc6512c15c8095193e1774597938b19f215043a2800511a60f4c41692108bbb197c67c825d1a52062c94c882f106623543ef888f0e8a1d040e086eb0bba22fa0e6c5931331029e6b78e5b055a38a202bc04b047e029a029c2c70a16015c029801d004201c4340870d039a4bd2340c03f1aee12a2053c04b0d0206140538a09130e097426a917f1ad5282635580a78dea456c469882d051e0614025866323d60e640ed82b90206029c1e9921116d1266635595a88d031a040254987942e08ac26a4681847a245c1e994190ca7169c934462188a230ea0c2c653030a0a3c62f8b5d0d024e2c61d859308a21aac51e86208ca706141478c5f16ba012c571895718b21a042cb86ab130e194c60e49878eaa1b94623495780f6012a08ac39902291bd602586538692512a28ad4d5078506160c2804b0a2a19e433d8681144a1afc5ac45f9aad2416a28ac04b030a08fc03d95b71fc112e63909000830b012c0c2823f869245220c2c28f16ae198c8f58399014f198c0ed8349020650040ca8ef101ee28249a4865312f901ee1e583492265012e147804b014e01ec827807928da285c5a4407b851e012c053904f00f22d74532807b18b2163c062c16517be0f0a03dc0a7051e012c03d8e13051e012c053807916ba29940b2904f0e2a2b8c2cb909b25fe09ec631407b818a413c03d958300f251b403c8be708a20c3c20f8bce818b413c03d958300f251b45f38acf08a204aca0e407b80f22d7461d8bc108a23f2c455887300f6311a053c04b014e0614147938b018a01e48c1807922f5031603c8e1312de1aac062891b154d0616053804b030a08fc9c5807922b6234c3a891a4847f029c709804b014e061403c915b11a622943a8900315523f2c2269198830b01e48ad88d50ea21c54355818526ca2ee20c2c7210b3e42cc3558b3700f245c2053c07922b6234c3a8804b051e029c4b78185168646720c2c07912de462a053c0a7030a01e48ad88d31e821d44ad04185814e01e428a915b11a62294a3a87512b4209ec61b40a7814e01e48ad88d3114a1c945d986ab0ada0612053c0792336029c062c96f2325029e8c4807922b6234c3a895a1176638d455f404b851e03148278c5f1752301c13680a7047e12e4adc86d10a72012a25cc0c5051e413c6038c5f175209b40538e13047f317c67c85930732386c14f89571a69029e14780c5180e317c5d4826d209e066c0538d350da214fc68b40a7851e03140cd823f1e3e301c62f8ba904da029c1cc8f54814f4e8414b918f014e01c42fc423f965e317c03c8cf91f9e448a062c28f047e031437a938b00f2456c4698821097243ca37ac0c50e7601e48ad88d310421c943a891250d5e0f0c77195b51c0a58641a8829d8c1e3c5a062c29d130e1cec1cc822f229204540629006853b1cec35f86f50d22075c14e85d28deb01e48c886f522c508fe147823f18064e2c4cc4c03851e08fc4cc872100f2456c46988210e4a1d4438a86af22ea0f0c2cf8ee32b6a5bcc9de8fe8933301e48ad88d310420a3c879912509731abc26a8f5d297e3d64b7985931869107e1f38290847f300c390978300f208fc5fe915b11a61d4438a91750b1e01e48ad88d120d61c941cc854f17d61e842d6853f0d6242bc4cc84b8847f261c2a4859f0e421d947d9841f047d300e5dd8c0300f2456c468906b17c61bd45fe865f15922ff4148914907a6))) (q (ReplayFast.packedGroup 6 0x448a14ec6af0096001414782f9066e0ed41db835d00f2012c147829d00a6512cbbb8f5322bd0ede5ec811119a10ed61478005009601e41ae83b522b62374422822b0eb6012c147898717fa393c5f543b599722f6466497770a7e16b49844337851e012c17c80050eb61abc03c83b50ac2174c1db83370ca61ca473f874111a6236c46e882d113a21143a187a70fe61ce4002837f0a864a8422283d32e7d1fce394874111a6208486d8121111234d4b6597931a511e9e4908c9e8e871eb47a9890519d9194e025828f1906345c68587390cbe085c9508cdb07a6150c2ac818b1a050cde147800500961d6c03c82f90d5e0ed42b0916307a20cdc82743b780f22c4c59787390d824a841e983b68ba7012c1478add122a249a2b0d15b11a241ac2b085d3110241fc6498e4d1905174e60c83d912491586591842f96260cfc57743b595fe32e45ec8c27199231b4394853f0e7e234c468886f111241ac7b196cb195a330c1da854319a10ed63d086b11a9e174a17cc28f085e0be414e807922b6234483588d3111210bc3ad86af00960a3c17c937d17d61e9c7da854d0536096c27a85b52c2e1584358849d0d421c2c5439462853715342cf835d22ba13ec82f8a9d1d6e0ed4131829b0f6510be147804b085e194c35780790eb6012c002828f0fe61d0c4a8827918be345c1a9872928421d0409088d327464b4441688891a5213bc385818b0ace0ebc4abc49d05721a9a4a8c279165d1fce03c875b00960a3c3d382790f59194e87a8279193d10be39280790e82237442288d120d61d6c357842f0ca6167c4a8854d0fe52546147804b190625442d389da92a3012c14789e3000a1d0c392874111a622243ad94cb0d62353c2e98c8b09ea158424e86a10e162a1c96847ef91a241ac469882d15ba2c4c57797491d563b540c484391635194e39280790e822344835875b0d5e10bc025828f030a21a476a82110ca510be03c804b000a0a3c57f8cb917b2309c13c82f919a231b41a9872928421d043f7812111a632b444493a325a2330c277842e924f31041b98c52922b237442288db113a2452492cc4113da314a490cc931222320a48acc4118be314c488c53f1209200e33c88029103234c46e8821105a21143dd4803908e3ed2290c4610a411eb667c8fcf22cd06160c28c188f4f012c14789871b222eec73f8bea8f0f1d443d346cf876234a2285c35d0455081626a8cf9124e317a010d44b004200049b94021840a142c38680210d01198e2e187390d961dec9ec85c11dcd188622885128bbb1c8427d835f0ba516ee38a883f1082442445c4543a6be1ce428ec6c12542145624284778806213c36e43b78e52556c3ca43378e72289217cc35d040b07f428592f52eee512c331801d040a06a44c98d770b761294791429d9bf2413a13cc7390b861b047a7895084575ddcabb944a84130cbc3ca40b7812e4e92025c04b1bf2012c1ae86ab00f202dc2cb8589041208aca36827927860d740298ac515961cec14e427980f251b42c485970b1e113413c87210b064b0a13ccac528f62b1a115c5970d5601e457195b71ec2456c27d88d3114a08ac9e1862512ae17fc39d8f16845711349bb4209a31208aa05bc04b00f2001405b820900f21aac029828b089a0934090807128da13548ab8b5e84131aac26a8ae3185a0a2c22685150ea61b9c62887410b3613ec54e807111a6236c9bb853902421f6444e87ad18b102de03c862100f21aac26a8a17051611445c4404b8d560be450b804b016e165c2c4822b1ad61ce455981238e4213ec48883b6816f012c35582f9142e249403c828b049a1134228844f024202dc0388da702461d5425083c32c621ca429c85210a3a1d8c385820914aa2c5468282b91be5048e03c828b089a09340908071142e048c3a98b6482471c841268121051611341e196311f8a1ca429c851d0e1e11dc64240b780f2093453b826b04f20b4438a8b610eaa0f0c3ae9631106a524c5578123016e01e42ee40b78a721ca42ea88030a860464440818b227a1e1c95980b70579012e17c80790d5628f453b826b142e2494168804b0b2e16242c983370d9e128453289152b7624845924a6596422c74490d0c107b20ae446f86b123bd24563558a170d9e128439085970b0601e49af84fb0f5215249688eb70242438459987998c1e29ea367c59715550cde79c8ae71242248c39290c107b221a43ca8307057a506446f80ef227a136c0f687b080971aac50b807909aa0a2c126844d02420cdc038960b00950cde35580790516114426a8b8885f324941688a3d00f21b3c19b879905f246223ccc079147a249416886cf066e1aac38a828b089a11443cc89150eaa0f0c3ae96310dda1ca441a8539153a2e848dc82b9187a0eba48ac07915a224543738ac8922b01e41e1872918251e6660887550f320f0a19bc6ab157e188453285830b2e3d8448c891515c613ec8ad83d910d2234c46e941911be20b442285a709b607b48b5857d066e0cc40c487b12e66239c89e8359057929963aa84d50a291b3e4928a3d00f2299456986cf05f356dc7b0854905f11b3e51e892514ca01e45698b4b0eaa1aac38a828b07861d74b18844d0dda20d429c8a9d17421b3c8ef82b9075e2aa40c58b5295931d0446788d311b6166c27d8a9d00e21f6444e93770a7204843d68c1694cb) (q (ReplayFast.packedGroup 6 0x242f581671bc505f643c844d1f4605f40bf87470a7211f476787e51e8606d47578f3d1d7e000c18a84cb21f51f96a6387e513da287459a91010da22b8a50ec3d915d22b9c4a88aec93db2be457b8b0312a22bf23f2caf50fca2be45808b0313da2bf23f2c40b210620f475387e5220117462b592b50e3e1b6434e8fd9268a17441058a1d083a0e3250ec56b256a46144dd82f7221a174626f884712da1742423c6d90d32138431993db01261c7c4239372933f2dec5b683d9175d25b636086950db1242648b83cb0b7922ee034808b09a244ea3f7c7ef2932309c1368bd880af0a2c02b9630888f004c39d86bf20961c8445d8447094e465c48448bb8e76183c6c78e931e2e205a45bc079018922c6300867d2051205e348873b03ad1fde5fe8c4d1a2d1a2614282530d2a595492046838d56267a26cc1e128a9122e1e4843488774bd4386803e870f1bdc50e8386856711447df42ab84ea48c214cc71b2849043646988d1111241ac0c240159fe601e495a86090c3200547f682990d121a0c155863b021a3f9a14cd2b5116e1e9491092351e9903ae32193d0802b005434e8feb24824ad402e8ff312da10ec03c8619060e03ac1598689116222cc88b881721fe0cec7f382d11bee49fc01b40158c323fcc7fa87f71fde136431f807905323b6400a8fed061a1adc24586828fef49042408ed9002a1b7a245c8b311750056920930508764ad42f2825300ba18247f9896d1c024cb450980151fde13747b7873b15364f6a00acff5256a3fcc234945f268a3f9c00a82ab09150a667f9863f09b2186403c86831162213423880151fce361c95a40158c320c5c7f980790c7e005414c87f7116e1a0a26bc0892731080e3df884d0a5a135c1014bfd989a4082172c33305c92fc603180691de92f7e7ba836e978b01e446f4ba586660baa31bc637296e18ca5b7cd41210a373c64e477f8b4e2892306c60d0efe4dda59dc45f167618ca0dac1b51fbe06d47a38f7896d74d24b8383ba8c6f48dc0be460d8c1a09fc31b477f8e161ddc4ef45bd8b7a1dfa5b2c7531b752d7e2ca8f6296b30f4c1ec8b2580da3282591c44d0fdb0994b8647b784da1eda0c3c7ed052e061a0a8c61b0d2a0a3c304810d02a2326a22ec6952efe02d422e8b6a963b117c7a0468b8d1626a2514d32b20c50a76095829d218a4d9a499c44d2481094639487271a190436128810c8f5313ec2cd86091e2e1ea44998a2895a712941304ad1965e317c0958cf8830f463c0c342d78e2e0b5a567c2c72eee103c1e98ac991f61dba45ec3530e5a16443a8818b09ea4564b6586b11116224445e88350bfe44da563c69113512afe67d812b16612ace8a0873b1d3d2ac60958b86950f2f940958acc93531cec7ec907b135129ee3a88755179d125e1e7849694e316b439687512a624a2489f4a659e3657541378bb694ab1d4488f4a478ea254c251ec18b189d28963ba90ce93cb168c09f8e0720a5254e09f846120a5242630789090b9a254a1f8c3cd07e23c9a4f1c58f1a6d272609f9068889701c409f81391072112a4c9c7170b26049a1b0c361023d261e3a8974e92a33be43d0494586ba5dda497cc57294e30e2493c45119fd24962c7859317c1147e28f86dc8fff166c3ff492186ba0ff4bbb49158e722ac4400490598ca315c6158c45067e306a3ffc4fb20091fce0d991768fdf186453847adac3a176448184610e1643c44ef47a7813e451a3a1c18125491b96a0082390ffd1b3e4f28f7a87e71c0cb56419f8b2632aa052c3f30149007600e819f026a468a047c59d2c22023a331c6b11ca1194e4ef890e8ba71e7c79045bb806a537a00cc1a10b3a4b8c0ee80188ac30b1cb5445438c320ed21dbd46d17890ed6142800485f31ab4849429d8316198214dc44d0c51093638b86ad04ea41da102c2650455066e13a8dc4830b416c31e93a6815b1afc05641798a9235e206ad5b70785012e147804b000a035414e95bd030a01e410287290e82236c44e83c30eaa1d4c2dd81790536066c4888d1e83370a3c002804b01aa56f403c829d030a066c26a85bb040a1ca43a088db113a0f0c3aa8179053639fc3a1824d02420ec429c8905053a0a3c02580d52b7a01e4102872907861d540bc87391562324a14dc73915622bba0bcc28f0096001406a829d2b7a061403c82050e520f0c3a984d50f5a2cbc0bc8d28840b0a3c025829d000a0354ade818500f22c4c2dd8d0b21a60f4c26a929f1a2d066e03c8c4118a61f44394853f0dca42b4a5e87550b4e317ca9a8c18830b01e465c8cc90a7e1b94a5e875519a237e463641798ea2012c14795bd053a1e1c69a8053042e14fc6038529257638947cf41239b0605e46c640d580960a3c0c28f331c0a03540cd873902450356025828f030a165c06a807916261ca43a08f330fde1c844978e0505364dca0c2c28f009601e42ea829d09aa0be41da872907861d4c3aa83b7049a39fc0908205030a297407d8ce4830b1ce403c804b051e27240918184840b13541028ea10d9d0ede62f8c4b139230621dac07909aa345c5238c41049a198c0958cdb0a9a08ec98042f980f213545898b2f0e520f0c3a9875516362724577426386c6098a06ac04b000a0a3c6138079000a0a3c0258cb90e522bfc789829d12360be466887390246035466143378e16251217cccad1fe2) (ReplayFast.packedGroup 6 0x6ae1b69549104e18ac0a0c8731fad044e38f829e814316aca72863d206d01de0058ca100ee31841a9895d1a8608bc1cc83cd15320a441f8842b07a60fbc1a48a19069a30245d5826d2c32230440f8189218606049c58ad304c233ec16797391a56127469b85ab24b501de0058ca118c21c6c0508c090d5e3a243aa9099014230240058ca118c20d4c03b40a180163284630835315320f2c1a48399085244cc37281031a8634dc15c83d3075220d447d876f1a3101deb0c8baa80bb1c6c7bf402b8cb20cac99f4003814201dc2fa8599005609142fd85a10cae017402587630aa6175408986110dc20c0c8ea869708fe123443c82091dca407480d901f0006134484e41138bf608ec11e8113247102862fd85f50b4200ac32b823b047a01742cc87630aa6050405092388283012c30886e10606475433c869710f208241078f571f12402c86e819106662a1a03bc5f50b3200ac12285fb0b42195c11d823d00ba012c3b1855300ee044c02585d52472184437091d50d2e11fc24688790412415c77083452031044e2fd85f500ba1d8c050d35d045101de2ea84690a46151c43f884d040619dc03b83030dae12640ba8fc080ef08ec11e92390c221b8434b82091f62404a015c5fb0476539c2fa85a100ba012c2cc87630aa61754b86802b2c06124c248899902ea1b5c18182092022405c80790150a46076a015c23b00961394015935d109e037419385bc80571734272823b047a0a5c91c86e10d2e121c015800701ba0c9c257816b02260abc2578f5b02be01dc15495c50f3604140d587bf1f46050a015c01b005624dc4e08a35028204ac089405d8bea166405082450bf608f4050825300ba0c8491190bc8143094c2fa85a101420c8436b85fb0922126c2728175047a539c85e8f051be1094e2fa85a10ec6154c2fd86110dc216ec14286911d2e16f41298289009e4c8424943458006427212bc9451831076e3c188511106151a0d1ca87177d002e0d1930b0596555c005869d0dba0d3455081148347107c00583e7094a095a005c3e705220f1498582cd06ba412c5b583e703460e6400541a3a6160d74165927b2aae1a8436182bf0346076c06e42bf87ce095e1cc8ab283970e640e542558d1255520e5c3c5137618241ae927b2aae0f9c8ed8425069a07ec0e5818122ca1a842528ab2841308247f2420f9872313c3378c5c8413073c7ea95e7177d076e11c8114839f2e9c7ea8c048377083450241b58eba56341e141a78332452a0bfc89b067d05f6132800482db099414741518d1245320a6c8d304ca4daa0a3c3d903f219ec43490c128da237ca0c879501de07b41898e36828b0f4c4a24055878a0b1c1a481db1a9a35d4a3985bb00aa095c85583231aee4f9a075c07912dd037e1e982091ae9034e7e185f48173211441488350f7502be34a800880e70f1c16392268013024ca7f80090952005606480d919350026370884712da0024a288571002a5cac7ec953f015d005603980090ae21c7c0a68015032a5e2c9de841d24be10f436c926d0d3218da00ac14d00e64d1491080090ae215e4423896d28a20cbca7f80930e3e03acb0881a102e24cb40a382552cae1824920972d0d46418c02e8a2f217a3674358876501be073c00a82430e3e1c44391844d04ca1cd47b78499298e14e405c80770f361e943fd87bf222e21ac0a28d592e72054435788c5117242dc47a80d3120905465f78bff17ca2544606414580f21d04469882110de0544069c36f22a605140694151889a2c740a88c1f182230ec1ec943682a34ff45bc8d98828f0a0413f803681d701cc00485710e3e03ac17b876481d701cc00480eb2e4a49fc0d340eb829a01cc9a29221001215c4423896d28a2024c1d0953f0346519c252860924825cb406e8d9d00ba28bc85e80df015e090c00a817f08fa02e403b879b0f4a1fec3df911710d6034c0a280eb04063e2c7cd83451f2103ae7d08f8f1f3203ac7c64145820a05b446b814303ea3fda069c0d3028a41bc7de8fc706220afa0a2cfd31f763f340758fb681a73ebc7d38fa901d63eaa05cc0b901a6051476985df1d9105160a28eff1e123c3477784cb0f950516082814702da1f243e1886b028a3ba48378ed6828b051447e93391df905160fb852d028a003c32183151e0102e675d8ec51d8e3b0476186430171034e0a8886510c21f0c0698ecf028e05b47648ecd1d9607b426b416d820a50a20a8c16d028e054427687e31da2080c783416d9e123c3426584ec82a3051c2768edb1d7207b40dd821c802b490451782430bd611f40b38bf102a2000c03b87a510d605b40be906f002905f6816904120aa3db4826416da07e40ac82490510f8e49820a8ced91de63bec7598ef70f8e02143324077800601da0a6c6d90d325dfa039c6350d321b62004c6090c6a182431980930e3e00243b185d10afa1c1c387850303a201cc7b7942d205e058c6fe4009812600240e8815080131b6427081d1268a1c7c3b2856f0ba2024c004880b109e0534107816d02ea0e320b6c20f11fe05b42f540098db253fc27081d1268a417438f87650ade4fcc42395510ba20c8435892210c660174506932d0ed20cbc4b6834f217a037c07e927f00ba113413280930e3e00dc43c909702fa00241f08735093214e43f240099e8606d47578f3d00060c5403180770f36)))) (q (q (ReplayFast.packedGroup 6 0x5cda167c3c906ba068403683c107a60ae417242b3852e067c67181db2aa21cf4a3682cf1e62234c46e828f10422114132836f22a604842648228852f0a5c0ed95510b065c6c798807928da3d0214bc5832aa20f34901973884a701e4a36417d82fa454a0edd55103b62494129973919c60acc73a806d2e6e0f4ca0c85a7052d0ace11481db04a60b3c15988d2859f5ce43a087290b26163c66c42b390425ce47a0915304ca0a3c367429f834224f2141c32f10560ea2129c0792e71093603c9418833f163c0cf42298b1e41620edc9252aa2160c4c44077aeda207c8619145250a429c94c40438086093414f8ca1034e09fc1408282808734f40ed8d430ea2010c598807719f6165438c86ab118a21c41598c6083b7093414f8921194101de1298d430ea201dc1268cd300862cc414f8ca1045234dc0ed82cf1a7a1aac0a2924a859f2a6422e4283849a0a7c6508a99058e0d943c096ae845308a4126425384a6093414f89cd1941094e390824d053e2ec4650424d80863a240218b311812093467d8c61157e094c4de8d3d0d5e0a445918d4884a701dc669804316621d443a987570de21bcc6a18d2b2bee0dac41388730a2214e41298211042e105469b425380863ee4598424d9756318438d8c0900862cc403b8cd3066609b4126916d0422085c69b854d04a6350c20a8d2b0ea60baa129c07719a6010c5988c0906663184136871b050509366048c6104da01dc669833300862cc441f88091f25010e63082cf04a6350c3a8807719a60c84604804305721a241478d3d049a0ccc5d54043864230241298d43008634dc16a8d2b0b561c6c1678751069a34f43568275068a238c3ae86b1218620a43528369093a57621a6c695229a49021a2c71b0ea21ab413a875d2b1a40da190c29f19420f2454c82c72a5e0c843618181109e1412190c29f1942094c6a1807719a6066469e82c7079225141e982cf0ea2353c6ba832f0d5607ba16ac29f194216740d082d5127a302216ac29f194206842ce871b059e094c6a1875107920b44357875d10520b5469e828f04ca522485a42d580ee334c16782531a861d4414f8ca10d5e09d45ac82d4859f010c4f142c19142182412a425380860a7c65083c907fa10d2021cc6105820b3c69585890642350c16082cf1a56168412995e50ea601dc669871b11c6430c14f8ca107920f4c1ae83bd03120eec1ee83db0ac6159c2db8043137634f2021c71b00ee334c3ae882910220ae414f8ca1152606f41638c092d3a0934335836906de0cd402186f706aa0d5c8898431210d094e2d0829f19420f241294321853e32841e48a9906ba1ce41ff89b8859f0f4c14f8b2485830b3c69582c10b420a7c65083c900ee334c11489bb18121f1469e827505aa1d443fe8d4285ab1c6c21f875d042220a4a4493f6859f0b0403b8cd30e361d4c1678d3d0d5610fc3ae88c5042220a445382292d3a0da437b862b1f665172167c5a1053e587c65042c18582162469542c18452168414f8ca1079226ec69e969d0582350c3ad8593059e33ec1ba88f6859f0a7c65085890b2634ac67d877f29090b0614f8ca10b12164c6958db919f5094e4dd8252855f1c6c3aa875d106a3eb413281ef24220cbc15c8028853f0a7c6a182af18c21d5403b8cd315320b3c1e9840108060b541e783210452278c7d681ef04ca0cbc54180c905810c8616a829f1a860b3c20184010e720abc14f8d4315321b043bd86ab1a7a4c1426f85ec85ab0b3c1e9829f1a861ce41578c6100ee334c59882290d8234dc3bd82170b4e10342ac883f1086062c410889d1a56436cbb181212bfa2afa167c29f253e350a157cbab053e350c63082af1a7a5a748a98825101a22a460486ad00ee334c7d282b90a5617fc3a78626855f302414f8d4318c20d4c5d596190553207c36088a1228a0ae4a3b9210853f318403b8cd307b21d54157829f22a6432c460881f105242dc0c4906b059e0aa469b429f855e0cbc14f969d0c2234f214fc07719a60f6414f9211106a0b3c1148d36853f0994157832f05720b4c6048029053d0abe03b8cd307b2102c42288fb0e3601dc66983d90eaa102c73b883f105a48441d582b903120abc3ae82d918121aac69e96bf053d0abe03b8cd307b2164c2c48cfb055e34aa167c07719a623ec19f8d188553318438d82a90be21d74695859319f60abe21c8a24853f01dc66983d90eaa318438d8b31017223ec14f90db240e207c4108217228a20fc69b9211075645ac0db875d05530b541148c08853f1d9c0908abf1a32289481985b5274634aa14bc2c7292d094e3558d3c8453094c1e989450452094c03b8cd319420f643608d4285231c6435d425384a60a4467d425384a634f45d587211f66167c10892c31942318403b8cd304e65b02148c2531a7a2eac9d88b3104521ac46308273025619d447a86c11a861dd43b64253953218441a5832f04521ac4833807719a6350c3ba93fa845308a436e423b8572099486542298452328403b8cd3065e000411d8d4322d620fc410882d04a634aca278b3103165d246304253a89e318486d812127462afa11dc343045201dc54c823b0b86213a11dc0d90b82357a114c3c71f6a33ec38c807719a61b7419780010eca4dcc2c18d2b04521d4cb068e4a84531aac4768d3c841f15841f442038d2a2cea0edc71b18c1) (q (ReplayFast.packedGroup 6 0x3f6415c8c2505a2316430388cb0eba239442d883510e612f426183ad204e039c37c812f0a2508160e48546836f06dc03c8c5716aa19f49558c52836f06dc3ad863b20720ea462b963b11ba2114468906b11a621bc4168c590e5630941728449178a438c966840b0d621acc35a80ef0a2e0b1c10245178bca1aac629420580ae07b42d38c5718b230944d689b10572409c1d6835b031208140d9818b189216e428b9395080108164d881ed135a02fc88e8cd7032506de31d90390752315cb1d88dd108a234483588d3105a1c5462c8751184a26b44d88449178a438c35886b30d6a081402b970122d622e40f6832f01de02fc88e85510572409c1d6835b036e15722a8c2e51a9e17946298d7522a20f3c321420585ca0d744768c53040a4542224c2e507a6251430343a9acba0ea20a9c81502a63c0a1d4cc570e4e1124200874111a62294416842d18a61ce438f86090d8222846fc92a1260a1dec15c805707a615cc1d484a986a21c42224cc570e4e0b948cb896d18a61804025826528810b9606a8c570d2e035462b873118b21d441728c5517722d542a8819f0892314c34686ad1161112606a8c57187e154420084f10e6a42ec29c819f0e6231643a88bb92482113451642e581aa0e6c62b40d58952112432b8c5317721ab41728c550cf61c9c6fc80570eaa0352224cbb90d5e0b9462a84490c72067c4d982028c7318e432bc2c1095118e61728c5518a619ec34680c4895331643a882e518aa1c9c5dc84a90c72314c33d86ad01a918e631c92d489532ee43578c5905ca31544d9807909aa067c10184498952314a172c65718a62ee45aa868d08921ab487490ed184a0f4c40d82e48893195c3468b5500f22ee462986ad0e7a31648ad88d310123f6422482b92cd6309232bd0e5273a18e62268c59163a117c31c463d817a255c07646398802242c61f40db8d56186462b80792582112462c8c551236036c56d845127161002254c68d22a1112662b80ad0769036e35593c318ad032630495a3089212a406d80c901b228a231bc71f0c120954bc5834c87470e8c31c81210312134a319c47d034d184e54e960100e1015e02b9039192d015e60b80790c66015c649865711a623244108c990e4a184c13283690dee510202bc63300ae067c20090e5273a3264226890b190118ce03c8c950e4e1d0446988a500ae100431b863d04ca0a3c319463d80f21d044698821182e0da437b944112da324a31bc079192a1c9c3a088d310de208402b819f0802305c64c861304ca0da437b944119261a5431e92408c27015c0cf807909aa0a3c76f4057982e154464b80570c26324c31b865780f254ec8ad8c9511923262309c551192e01e460b97750c263254132872717bd015e4ee805708ba324a02bc551192e305c02b8a1b16cd015e2a88c9700f204842a78c1707623224355875314ee015c321c265009518de46986370ce918f66408f211dd918de1398b668c6710b46494611a11a2c5a2fdc58f2d0917ce69385ef84e62e6a2efc2d711a51746139866e8b9b02e43ae4291977e2f940d182908b8304ac14845b7a3621b722bccaf115be5b0c5994245848a18422acc5972e8109163048f7d0e3e5cb42ac86950db2297c36182450f664dca2b0d727256901de0c580768ab34c1436b92b50c121a9c17696e48aa717cc2f780028a9b2d142f24547ae564e0a299cbcd181a0f645ed450594da2ea4603826d18bd140e1048e1a89af1d8438183c0895f1654891449b9aa2356c9438d6e8923335469d821716690e7639685ad09e214ec3a887192a620e744c388e5206e44fc0f580f110fa133c18c815b0a6511f6304803f04fe0a041b284a7006d10f62268f34887313cc086442b84ca22da214c21727961d141e988c311b5107e2da8cc2883b20e406b4415813e0bfa200d03902f90e6e399868f0e95088615c86e482fb33c40be8cab073631d411086b1064a1b04679432587b22f12110ccf102fa32ac1cd8c75044233cc619832519da1aac678817d19560e6c63a822119e630cc1928ced142e2e02192c5e505720a3c1329153103e4f648a2911a84430e6c63a8079044233b42f283251865088603c839b18ea21a41ec824d03da2f148ad88dd108a102c511822109b6289c18680ef21fa234c4108eb118650e6e1108be100f2067c490894519e60f4c26a8bc50d6223b43558cec82fb10546788079258233cc8ad88d3186620840be4221833e2e041cd8ced0d5a09bc11088b719e10886110967119550e6e1108cab07362e042008cf3044232ac678807922b6234c4108c332de610560058c74880308849608caa844310048ca84011702088463a8df919e61d44619826d033e1abc1d392ab19d910063578cf100f2088463a819f09aa37e4679422185a210045c0833318660d4cb0c826d104a39dc4548cf30e62088434995ad19dd10066788c3300f20e84168946d19da1a2c67787270e82234c41096f317010a7e2ce829e87ff2d441378bb487e3113414543e18b42012a1c6d77b06e50dd64798d9510250db60498180868b132c900852d0f92215490e432181de470216ace11125d0ace03c8686852f156c9ed42299b861d920edd59728e9067e0cf97391e8201e4159419f83b63dec0cf826d1e81067e7a081db052e067c7bd833319c655443ad8735059e08a473b96e72546) (ReplayFast.packedGroup 6 0x70e0438089139e35544d041a59396524c4cd4113906a2b22059c26d129502ae05580b301af155c1cf40b3937e06944c780ab010a022405983c513d6524c418880d0cd6044a059c1a5131e035c05989350156021c04580850eca4dcc2cf8a6314664a14443879c81af021404487210e3e26fc5198a8901ae203c33541a5816624d4055808501120f2c25c8a3301ae20cc2ba89eb058e070c9b984d71b1226fc0d29115025636ba0e1c935010e022c0428a63250a22443f080ba81af02cc49a8087010a1f7c05dc79d137d02ce05d80ab2d561bfc4df80b307a6168411b83cd01060d244be820f13d60fb41d1812101ae36d406e4113848a2a2205dc96b131e02ac0898a89016616841e6826f010e02243b289bf050a385ca6d8de7077227aa059c9bf015608dc48b80b313d602ac4a6832f046e021c04580850112263c4b5826d05c602ec40386f906a2430c7878a63277215a2059d493105e42dc059898f2de625aa059c0ab046e245a055c0832ce2181c4f583c5056259c45518a5107e2070cb3885d70116021c531846d14664a14444889911221f842c28407015602cc042853b0e5a53cc30f8893137e1e7410d87e70f86235a303c08b010e070cb388a6308da28cc9428891106a15d22ebc1c307e259c453185a914a115d6a4989be88db070cb388a63010e022c042938b126a11b448384f514a111b61f881c32ce2298c045821108da4194528446dace226fc4488835292604544f543eda5b6524a0e1d671038624d41f683bd834216741e68083010e022c0428089277a19743818deb1bea35fc26f83bd0d3a57a21f6c3ed151226fc0458085011227aca498831101a216c335898f04ba28cc0cf920487db070c8938934838726fc53c859107da2a8c3a88087010a1c6c2ba898f0bae1d74472869f0fc2217451981c308da3dc22ebc6af131d15d61f68aa30ea20fdc12e8a3287ef021c042879d0d3e1f5c8a2949313d61aac3108a8887db021c04283f12ce226fc1f689eb292620c4419885b0fbe0fdc49a85910f3a070c519812100e211b4390859b2146263a236c44d011615721f6c3c507da15d452885d7126a0684b51846d077e1a743be45d7937e021c042905d146604ac863879c887709d4a6d43f1ace229e2062c70b09fe13ec27e86e50d02181c01b4075a51a41940c4849d087501461f880c50e96014403c946d15c501461f88075018a01442eb86330b1e1d3c4698e950026328a3b4ca1307811d3e1b98d1a8c67111c03a45d780a201d41f880c5088e34e2028d57d07e201d406286ad0e2a175c4e3953b11a6235474a8c1d00a217c462845d787e20314356957b1e15122e30c82848857163c02b4385870a175c76a43f180f21ab44b7912b01b501461e484fb2076068402889e514250a2e319807080eb03140cf86ad05163384b3e80c50516338406d8c4718760dcc469886f00e90a2e0cf86ad0e7a03ac16a94aa818b1da43a7876d0b1e0fc43a288d31d2a10ac35696310ea61b9c0628c15079225a49c48c30818b1ab41f896310dce0a2c226874511a63a5421592c1018a2674607903b08da25a460f872109f601c44e481391426243a062c6ad07e21d1421588d31d2a031413788dd108a4d34197840b16960f4c245442b8d5a56dc21543f18eda1d2c29f8ad70eda1ab4708961d0b1e0fc23b6c0db0ed335744a4474b8e9609940d8804a8e9701e4a3686ad018a164406d43ef87de394a3a3d29312311cd637282888b7b0d242de94008e6728f460d473184ca421a372c0350c2e0b1435d46cf8692242235dc6a310a61a9a34ccb7b1576085c5d1468b96f62aec5d78ba30ea2492a214cf5115be10a461444238a82339a17cc6010cfa0be21f4cdb30ec90ef61f483bc8357164c13986ab08a206aa1ffc42307fe3102211c2730d150e7e1cf908a85db0f2c21182ed1671154e2a986dc8d2f345c64183d919711a4e68a8b6f1a4d1a3e12282848d1709b45f546898eb629da343c829119919de8a9805687570eac0d990da8cdf1fcc30f46578dda076e03c87408283076cb1c412d84e60dbc0968141104d131e0b696c2853b131c14e463b8e3607bc7d6875d065e099441a973f05f518e6355858f076510ae215804a855755d415544bb8b2221d4439886f0fc2239444c84ba8c670f242d181a1127a5942310cf7d0c650c860f58320882b0f3c20a42ab8d5a0aaa306c45f0c19181e1e787a68b73164c31040d7819a035a2b9cd8f20c50b762cb82dc8abb1abc88345518b0e496a2a6c5872ea9151e52c819e829713a40a5452f8eaa231a093c717024d06be1e681ae8a2f1d4c297414f8ea2053a262c72122c112f61e78a8285bb1abc262424b825613cc0c588050496134a16dc59105b60b74b07449787b20e1a23ec35d08fa0a1a0dac7150369112603c915a8753210486f41a9a8e606a20dbc54d2569036e0db80e705ca036c62981958d2a06520dbd67101cd04be1fc894481cf06dc62a80e7025e5dd4629412f8d5606dc62a88c918b21cec09781d70c1619e43478a96825f06dc62a873b0d561c5c4d982e501ce1c844648c590392015c3aa8fd90572412c3078c250b3613ec78b84a70f320d4475b90270a7220bc41a88d50eba4b7cadb849718ad039e17281b718aa067c200820518a6232422886ab0e320b940db8c550392015c3aa904b093a))) (q (ReplayFast.packedGroup 6 0xcbc3a8934d151d0a86045808711124a14416882110121f640d2808504ca072c4bf897329261e741b789751656244a11bc08b010e22241079285105a0a84132823685430294147804b14b60a7c1cf4237846e222441681a50106021c04489b705621c7c304828104fe11f454a899711ce27141d78739095108de107808b010e2224942882d10421f6404294930f3a0da41a8823714b60e7c14f892c846f020c140827f08fa0b8c48e811f08b5083e4168809010628ac1478265039625e44d0949308fa273a0e5c085011251ba0e1c85907721aac46a80a500f2072c4d08a39041e51b40cf81c3124225e20e5c0a500f221641dc86ab11ba211441681a5010e021404488e7139e072c26a859712460a7c2648979024219a44d041cb814a1aac46a87150395083e052871514721ff40e5c5f1143d069610781a5039602940438089001611241d1420f839606940528449041e08dc4e290e90541083e05281cb0892083c0d292c1151d08de13980a5039611240d292c112e1083e0e580a5077a08dc122820f0396029422480a5010e299c53e928d14ad0ef6122820f014a021c4aa8959251a253a150d53b0379083e0e581a5014a083c03c8449078a0ef44af82a1051d0f163fe8970877b029403c805112b224ec384825d1295083e10781a5014a0014132807905420a14a1f808701120e8e96089c529b627ba150c0870116021438f861b0d2a5e2c8f98f6b1ece3d240578571054108de87288970379083e05281cb22b6225c33c81d10379072e0d288d30396083c41683a30e4209742cd8237277a0e7a11bc82d1012021404482370cd61ab449f82e8874720b43ec83a300160ef44e7949313410ef642c83b981160214355929a8747021c04289b7073e28ac3ce83bd1259083e469820f00160b8a107c72111a620b4444808701164e2c00592c1073e083c7da83a313ae27bc9788056873f26dca4989e085c72224416808701160ac41719493073d083e0528079105a20240428089079608dc33586ad138a083c26a42e3911220b44e794930561072e0e5871f11a622243ec8087011602141dc824500ae265c1e283cb258227bc97889d72f16417417143c5851e25d4404808501120994a3743b98e3e091496083a3814a234c416949301b61d5444487d911aa1c54043808b010a02244e292f113565e2c48c859103820eb410883d3122e15644b942e385c6273a1cfd28513ad0ac6043808b05610b8e3ce891c8563268494289aa846f002c4ba949312e506964cd82b1048a281c11b891f0b420294041807905c628544b7844912ee234c1e79081105a0fcc37f8001034a25f46a69777013a0fe2171c99b056209145038087011237e413c89cb087625da158c2e302da281c158899a85c7280411b891f014a021c04482e3140e01444bb899b29b6272c1ae8df9053e5ddc50a89ff07a616ac12642e3933602945008237123e021c04494db13960f240cc971512ee27d40cf85410d5e1b42158c273128d08de4cd80a5036208dc5008245140e01e4355859700960994043808929b613544e58df9142908de05282b111a608dc29f89fa846f08dc05242b1814a06c40258265010a0224404882d056251bc4bb42b1814a012c13280831336069403c847d1ff6281a11bc0790e89029681c80a4841f26ac2c5891881771c5c71e40ab858e4bd4bbb857107a64e1435240a58156283c0528935010e02ec53c92930fae430c107823714c5083e05289350156283c05d8a792526083c54487d7228a15d44f587dd10b6203405289350116021404486210c12263c35782e929ea1572107c0a5126a02ac50780bb14f24a4c3eb91450aea27ac3ef85910e2e1aac47287511bf22a8a05dc0bb14c61ff45518751048a2a2438b80a5126a02244df820f131e09d405e420f937e083c51987210176298c2cc82451512029449a808701124b0c4f585971aa9083e05d8a630ffa2a8c3a882451512029449a8087010a26fc34f83f70d5a263a05dc0a5126a021c042858b056222443f081c104223ecc05d8a32814b021c0459039041e1684171880721864514052857514c627ac94283c921ce28ca052d039010e022410787fd154602ac50782e3100e451447389eb07921d4440680a5048a1f14abf8a330e424dca171d039014a263c10780ab141e02141228a89274a25aa052c39f053e40e41cf820f0106022c0428a6305c61624446885b03320b1c3728a8907461aac04f84c308a228cc2a480a48747083c04280891b12513a1cfd03913d640e452880ab2072283c10785751066223c1718a630ffa2a8c8a287550106021c044872d22d2169cb08839f14661c642c988e30d562054544439fa072083c0d884431f690b8e81c82b1810e022c52884f5043716242b3420fa07229e44df821b14c60ac44488835041e524c4f5420fa07226fc53c821b14c616143a9871b041e263c158888f11ca06643558a888563021c11bd17714a1086e81c820f131e167410d829f13d5086e81c89bf0362083c4c7844314f2021c044858f25661aac4dd8a88841f40e44df903914f2083c53180ab141e021c04580850112086c4f58df9154625ac978833304da5bfa10dc0870112086a107d039010e02244df820f13d6086ea6d826d12d5083e81c89bf0e3602ac5078a791cea01b455183d30d5e163c3a895af12d5) (q (ReplayFast.packedGroup 6 0x76c39192a107a61c9c39488ef11922e448218cbb17424d3413980890751075e03c874503b61c9c394872322b6338468d85dd0d22075a1bac37518ed10ee39c9769048a14e436082791e9e4a8436e89f9050a0f842fe43b7850a012a1bac3b71821022685b88d5011106d60da86e70de6450a041c08306e9056e041815a873b020c1ce41478106051a0a5c0830295084e04182128847020c6ca441f810617821fbc0830cc90fce041911287e3020c35e43ed81061e2a00bc083002d0f1604187b8817f020c05f43bd81061ec21dcc083113d0e8e0418788873f020c89a438d810643f219ec0830679086e10d8e6a8083139c3bc804086e7107c66841ab88a209cc35581ab0dee1be431595030b71044e089921083cb1ab41d34139823a07944b6965d1a4e0dcc6fc965d071a067c69088c90086313c6478ce90c02341cacf872f0a7604e21c6c8c92cba2e6c0218c4f04f237e45fc8963191d0dce4b68f4f2cba349c4a480fb2cba34846278679173637e4812863885d334848888cc6856322a40de8b9a82a71a54a3096431b36054a0f2d2c11bf2045e0f281170552312a08bc1e5022e322c154c6950d8206da08bc1e505520ac408b86c112924d3433c832f28ee1e52158c1e505520ba4132828f0096347c2c786c71a4a0ac433f8b988563349439387550786096c8cb873905610ba60f282e912da347a174d153105223740f2837312da340a154ccc3051e0994154915283cb0794355907518d601e417495db11920f0c3938cc483cb01e40f28c1528da3fec5e482651192012c64691972a6e114463941e580f21d540f283530e720dfc950844507a60a0e15c828326990ba603c875503ca045c3a088d31042454c132804b269a2994000944e83cb1aac30c82e9022e1d041e188d32e963d844529197088e0792174c6ab0c160f0c46488b485cf09cc5ba42b1a5424d341e9832f0f2a50dc393842285431d04469882122a62bac08c8c7284a706a4aab4249a7b64902115c8dd112d047608e822b1a51047608e92ab1a5d0476628811d17f609241298d2884930a845908a690562092408c845d19d50926150811d17f63cd4317844d19d61abc12442b1823a59345fd42a1854234a4534820319d609146918541033e1a54684893307190a8608e8bfb28da19ec150411d823a2e7433f82a1902e34b208ec11d1a520a84675828f04ca0ac459081198256197c1b781191ee90ac608e8d29051e099415082b11922454c41488dd0e8a091467042b1823a066469442a1823a34a4534860d1a463424ae983730a7e234c14782651716324441082a0823b04747fd42498a0e2c8458685c084572e7481c8c5100de34ba10dc1251b65072e5588b5a838735043fe8d32837b19f4a9e41a5aa5e08aca39807282731c6c3aa8353131a1c4c83e881f0c46454a06ac3c9034240ec34a86090ac209543b440b38e324862052c7511749022e5708097177d021e2d886b32995020e052808311a6076c39382b0810b091402b40838106021405280871242112410d81da810f021441680a503b61ca44d2949313a5020e404808303960352041c083010e25e405989a0810f0994147808b010e2224942826510b220b4052871500960ee42c98985073e296c35783c90b3a068445c8d470ec903560428821014a25cc044c65706d1020e042882d0fb2029404180870112070c124813900a20694147826501aa076c37587230dda0b9c3d483af13ad035604280a501aa06f439381da81ab1f6404281c304920354052813900a20694aa083a3273906960d28a6f252624b2124c249056309ec0de4249814a020c39388030e81086e3948a5683871c84042882d014a23bc10d974703860e7a10dc085014a086c53783731489086e05281c3aa76111c0de4139834a26049498912810b092410d813903861c8440487d9014a0214044897301aa5d1c12289b70d5a190c17440d592e6069405280d500a21d1cb8b89b68493086c09c81c311121f640d28407014a08dc0738747053e269403a89aa846f0f1c7da421b846e04e609c882d292602940e187211112208404180870116086c4ba824906d20d4403c8ffb13a60e7c304828f0eee09fc4ef87110e7227bc52589d708be184a124c82d292604e4132828f073e09cc4a1421b905a202404280890cd6072c0b6839e8273070c4448821101209241de813904ca0dbc1b481210df201c40e580870116086c4bf4139877a092405281c311aa222441088090e2a0214044828f0096168ca8a8139056219ac19c897e82730f240418071034240ec09f81391426382401b43bd849202940e1872111aa202438a8085011211341d1828f0096168c1e483bd0cd61aaca9b85f1037a25fc30781a12076381c26243bd90b2022c04289850d5e130cba3858f14dd0e8e226880904ca0ef422f83a2877b029441083690dee229403c86288747072c4c242e791122024043808b010a02242b3875b0b160ba4489424983860f1c82e81a5014a070c46e884510420b9c132822b00961c3c1a8870d06d6092472342e790420a8444483690df20ac405282e380f23fea158c0870116086c52d42a1834e09941b48351050f18841434237905a06940438089132e239c1d689c5041f0f4c94f41c391ba211440480a50e2a021404481c3041e164c11b82a1051e261435782e71172) (ReplayFast.packedGroup 6 0x39ac0b0839081ff1c7c38e872105aa2984a9982731ea6345207cc001217901ae0e8806b01f203f407f8499000205ce38f871d050a082425e8d5b1bf605cc0b3844481f301ac11380f880d701ac03c851101f33af464d406b8e4201bc0e880fd01fe03e43c28f190932125429c844d0e42067c03c80ad1d2235cc6d18e9d2962234c91a840110de1e6c9fe884d00d5074637f972d068e3af44758d9d01ba03fc07c84250ebe1c7c37f86fd0e061d8400081d10db20a147b7847b0bd6038402586a7006a5c2c98781de884b1bfcb9683471d7a23ac06e80f91b3a1c7c00081d1050a12f48fe85eb04fa05cc52943478a06089e00a8761073212f41a38a4907de089c2124511873239c2281c71f00020ed21e2c855078903a67068e3f1cf638a40749628897b1c7c38e82850a0512c607f8240890b413c45c427d8e3e1c74025820904f911166e5861d1b5510a613780a4880719e40a943f9817202ea1bac22f28010d8e04e809f128a0d741fc92f51aee067441c43298b4e023a11ac5950b8106961e3824506ba0b1c0d241e3a5da38c202ac0552779045e079838c80df232408b81e325821ce44b6806f046a10040338b83161233d410b867f0e4e4a8c966423580de08d44b6811703c637e419480570cbe2bba194c0ad11a6208411a8117055101be11a811703c602b446988211bf201bc200805708925db442b406f815a234c03781f98eaa0b5a037c1f91bf208d40378b6083f3045c05688d31042078c02882351192197c0fc8ab915963ac44908af083f3045c11a87390e4e02b446e884525824a846fc934d07a60cbc2058aad03f22b9211ad2c1022e25b446481e30e72036c36092a10db21dec1e986790b4e10a4393874111ba2114194934d065e102c11a432981b630d43e894f085e32bbc154c64322a507661b18e08822f1ce40ec82a925420f4c05688dd108a4b0408b806708160cbc9a642a99e9e147208bcdf90e724a841e9837f015a234c41681e32582111415c81170a82036c9088056822f07646fc92c106fe111408b87390d821dec95083d31e9e02b4469886f00f2078c0cf934d08760cbc17884df286e3514258850e822f1ce43608df91e9e02b446981e3033e4b0438a88b90ea610ec242811683b31ce4360877b0b4e37e415492a108063d3c1bf80ad11a621bc03c81e3033e1c5413084df01ba0ca40cd88b90aee1d5437386f100ae0dd479090ad0a22084409081d901f24d32194c1e31bf20aa439c92a108060f4c360877b06fe02b446d889d00f2067c6c886c104c2137c96082a90b4e172c2bb86830a82179c108934d065e4604a1b81d90d5604846368c27056a32e211ac70900cd066e05688d300f21c540cd41e38ad202b446981e306fe170c39c9769048a16841e784bd289e4dec000823501ba1b4c04e832883c71ff438a81e3144239644ec937d1171078e1bf85c30e725da42b485a10ffa08d406e8df9269a245407c876103c506d65618ad528da39e20cdc8b9036a233c0cd90228ad3012c13c868e836b1c5445c81b5119d159e033853b1979155e3a996528a6b1d4c49c41e383be4f240f144f9a8e6001226bc68d0891131633c86da869b09541a644c38ea24be2254c6951efa0d9223bc6b10f8111d6395970f29f911b605688d120d61e841928c20889319dc06d443b88ee4f6219ed1531039022619e8d130876010c14782651886022452680ad11a620848a9847d190910ee19e92ab1a250d96304836510150cf681c8043188601bc5c841db8e42513a044d039188602246898bed00861ab40ed408997da4aac0218c43067a022405688d310420a3c13291532e2e321220fc0790369022614782650d5e2c542cb871b05a20b0468d87510112231219eccdd051e1abc13280790b2606d215bc7532475054e13a81e480cf2dc42548cad00ce09ec4fb8153058105b60b6915280cf2dc4659847508020adc65484c31962019c236860917a209ec657889711a6043441086f92c32307a15bc4c31962019c5e8827b195e0adc6338b71112e234c41096f3183d0ade2618cb100ce11b45e8871519661d4423a840113ee035457b847311a61122033c475080232cc26284c3196232cc13d8caf16e219fca0c83d329961ac47258c6707be11d444b88d90ff21ad4200808705a21cac0cf89f1194e019c29490af01e2107c19e91290f8610eca60916f245a0ada21dccb116e2225c468887723f610ec27c814289872dc49558cad095312a426144c58b5a329a261c71708ea067c13d8caf16e2130c5e886ad28ea22b44548829183e5bcca468c671bf232ca261c27b195e130c6588b710cfa1c7430084750802307c3558627114622b4835882922a6319c1ae8df9128a4b0c65983d30e5623a40558ca8898709ecafc8cae88eb2dc41228cad08ea12a61398c1e88eb55ac65880ad11a622941228cad04f632bc33d86010f2d11b66568bd10d5a09ec6578e0b16e1116eb2180dd0d961b6c18f877c864307ac18583210fd202fa21dc7290a690ea61e481a108ea16740f04251815a234c03c8715117213543a9811c83b7285c5c841d797a6248463440ad83ae02b4122807903b61ca48ad8d17172a01bc62341d7815a01e421d8744815b075c0ed87270e5201e48ad92c10016346c0568ac683af076c393872900f21d140eb83a91192196c12843a983ae))))) (q (q (q (ReplayFast.packedGroup 6 0x47848e3402d80024d32015c00f005615dc1038001269a16da015d3690002003c10386dd18021e149a68f18803f001c00785a700021c7c3b087210dc21b7433c869100561ac4b70934905f6007c01a802d1ab6389c70c8e232012385c70d806309960df41bb8dcb1c3e07d44b3912908ce547a016c71f0e3a1c840164007801e169c000871f0ec21c74390800700d619e434886dd0d6200bc01593491ab60bec016c20900de00b2017c00700d6120c6b78d6d00021d7c3b0871d0e4200bc6ab85fd0bc601f421381c7289901f60358483005e1d7c2fe80010dba0104007402f80021b74017800f09c61c7c37f820103a21de419689f31b1e060452182392dda3534142827c80d70004370402f800211fc370402da9961412003c00f09c6000438f871d0e421b8436e8483012203842dd802f005a001c0208a6103a203a2003c08d000e0742007c06b001e000436e86e10ebe1c0403e806308ae028c6ed8ddf1bba133424184891bae37549cd879b0f4a2134435878d20de13b42558dc90b5216b42d78dd9096e04e41dc84e11afa15f41828f94814701f400086e1014612240b381611cc639bc7348e011b424e6a051c00100fa115c0078e991cd63a8c266815f02b252946df84ed23425bd203ec06b001e354c0718d6e80d7003c00086dd0dc21c7c035826522fa0a14a3985bb00560b44048807d0146029c09686c101f104b638e871f1a2a31143908cdf04ca0004a338b1702560a4c6a88db11b5a115451b40f980021b7436186ff2e9a1bf438187610e3a1c0453f822d02e22c440c0869d07d5029e358871f0e061c8403780a71882345c1c1906d0c82320a053c6ab22a21afc04440a38e3a003c00086e10cf21c7c3908e9b1ae239747478e41054e1bd45c78b9316fe19244b4407d80021b8436e871f00d616ec048828505a200ac00786b10cf21c74390807d1d3635c472e8e8f1c820a9c37a80a70c8a028c3278b86814f1c7c390806f0e521cfc46988a529962e242168ba880fb01940fb852d00f90246272920a80fb00047458e571ad238e403e84cd06120a9c1c6406b801e000436e86b10dc21c7c3b0871d0e4201ac048802d0cb24d2407082fb014e08240378505287214b472b82ad1ad1029e715852d1c45024600086dd0d621b8433c871d0e42024405180a7170e010c300864e814f000437086790dba1ac404880a30e4201bc333873f11b222bc0538b8517121804a1c852d0c95029e00086e10cf21c8403780910cce1b743588fd101471c7c38e8721174e2e0c5ab806f175212bc87c8ab727622e7a048c0010d7e1b72035c0010dba1afc38e800f00021b8433c871f0e4201ac5c78b9316fe01bc333896880d700043708065001e1b743b0802d2692038417d806b091202446ad8e271c56386470b8e231c42115c0fb84cd12ce44e43c640918e3e0ffa035c001014d003e00086dd0dc21d7c38e87210a7217d4035869114c203fc0488e1b1c56386401681f70a4a4d241bb80e10146389c26680f3001e388a048c53900d61c843af85f50e3a00043708a610d220b5438f80fd0cf21b742dd9321092648342268089024a08c203ec001012101ae000807d00d6024622b80f31ac101f63af85390bea000436e86e10e3e376c74d807d1b7a04942918e8b0d22139423d92870b76389a03ec1591cd101ae3af85390bea0004370807d1ae201ac6a9809110ce1fa407c8155025a35420aac1250a1a148c6b3847f1ad104b6000815902aa379203ec07d025a176c048886510ce44a43f4939b245a5bd40b48173030605ac0ac8dc8830736a40af8da482e707b410f41698e3e1c8473194bb1c3504b66ef875f0a7217d409683991cdd04b629c871d0e4239bc0af94a5289901f6000807d1cba377c737815f06f2383c2048e7c80fb101c3af85390bea000437086790bb6039c048886510ce44a43f480f90d221c84200819f0e3e1c7403e922d27365bd41b7812d105234cc1158f8481f31c842ed840101ce354c6b1815f02b2355c6a881ed02563e5a048c5db099a13b2046c75f238d01ae6b78d6d0e4235c46f485db080100ee29e8124805b00b401d8d5b054e385201dc2ad030500b60008d611c320a8c719401b88a22e1a000c001011a006c048802d26b25cc41cc801b012200b404693592e621c7c8be80050979000607c803b00d61d7c38f8f2902d20004142800502e505a638f816880d700ec035875f0e3e123c794816980020a141cc8e6b01fe386a0adcddd1c1a3a6471f8e7b1d1a36fc07883150996056a07ecf53212100ee035803b0d220fd201dc71d01f201ac38f872102d2077c03781e500021b5c1a79181041238bc07e8dfb1ab6389c6c284cf02e600ec71485e32139079638f80010509077e000806b02d21c7407c8679065e1c7c142834f2cae460407e87851e321b5c0ef83d303ca03fc3f79437041107966ad80631bf638547158e271c5e0c5c1fb41df8e42067c38f82850e3a1d7c37e87030ec20e3cb85839702b211e424d80e9076e03fc16a90952122352c0f241698dfe5cb207cc16901f20c7c18e81d18dfa1c0c8d64169884201ac0ae81d11ac505760ae8487091e05a46e88e651cd6149c10d41d1845e106c210875f0e3e1c0c3b0872103a2386c1a0828528e60bb4a338d8b05a224041f488e1037237b20e8c23d0836108437e870301fe) (q (ReplayFast.packedGroup 6 0x32d2040c02b014600bc56a806f011900be015802f015a01e4469804b04ca02047b086ab116d020641088a50cea0da409086f70536369a026c8dd108a234c416970122d60134813402f8056028c015802f00560914015859f000202b446988210056012c2cb8265083e454c12d92c30101028e1228c4a813319e41d94091848a349a03ec001258501ae122802a805f091458d402ba072018c0158c231982331c0178cc300a202b45ea88d3104232d40358c6b05ce454a035c01f128a39cc08e402f80c6308c57d865f11de019a015c02f1a422c6406d806b1632036c4778139015a2204015805680d7100473f8d00805f00bc58f8c4f042e01ac4b6811d00fa33a409594071a0d01f6477806b805e349c0358c8f00fa2fe404881110239024658f835d159e341a03ec02f2bc22c7c03186550d5a01f4b8882e880fb1d4409c402f80d600bc03e801f023a02b4468906b01222c6c0288ac5128a1d245874091815a237442288db113a164410b90d307a625144988d0300a22fa203ec0ad11ba211446d889d15d6212c10b8c7f0a7e2444a6c811c805f01f4035802f15d6197c4778c72805f23bc4b6811d0e4a1d44304807d033e024458283810d5e00bc562409192da182432f8251005e519203ecad9042e01ac60a80ad00f237e446e811d108a20ec20983d3128a2edc1998b5280d701ac56c8c4f042e01e4434813880d70d4c035826522a6208441f807d22a601fe41488dd015901ae025806b22a6208441f835300fb2c7c10b87eb1046083c08e406b809617cc58f806b12da0472035c21702fe341a031c06b00fe59c403180ad11aa2c64960811d0caa1d4403e855917e502061228c8a80ff01fc03e967100c64b0408e82450016020405688d3104203ac3648c8a80ff01f4b388063015a4b0408e875111aa195456c8559176d01f603f807d2aae59c4031804b0ce207ec122825280ff01fc0ca8c4b2ce2018c9608f61011b1aac128407face2018c03e804b04ca4b0408e872500f212e4150407d80d6036cb3880632582047403c807f07ce015c32196c280d701acb388063015a234c960811d0ea201f42d6819505ae340a03ec06b2ce2018c960811d049a0f4c03f406bace2018c005806b1efa0324025406b8baa59c403192c1023a01ac03e808197ea2f243cf8b3e80fb1754b388063015a236c44e88d3105a4b0408e807901d635946458b1b1a0609441a990e12d8614fca6c81b305b20eba035cbb700a2312a031c06300f64b040318c4f00d6323c690811d0732040c1e98d070442044a035d43f00c70afc64780631a4e0914af08bf9189e2e6c13682591f59018e031804317f2313c356827522a60ac4412406380161cec803404188a23cbc2dc403b889a18f2019c0010ec900be1e38945058e1a041fd8033244d00b6256865080570edc025835d128a4bd41fd81a8803f012c037828502221b043fe8fb505ee0bcc28f86d4801f1a4c596400788a2421a000c00700021b72003c007001e058c0bd816f005600bc243848d2a96007c0168ddd1d323a1475181050689007e007800702f605bc0b1802b005e121caa581750ebe17dc00f871d28b256ac687402f805e00ac003800f0ec205bc0bd81630ebe08a47528de12a8e3aa2015c007001e1d84015871f050a013c93c80010a8a058c07a917d1b0e1bf438189e9072d00ae00380010056123c370402b8056007c003871f0e3a1c8401780410076121c2408e2d1d0e14344d38c38807700ac020803b02490106017801f00564bbc090800f000e000438f87610e3a38a47528487091a3a647468e8504120c0c17d80f502ea058c1938e0d1bba07a408283451d4627a40ad86591e4900ee090800f000e1d7c0ba81630132471ca99402f8cf201aa015c00f005600b6003817b007500ae29c800f000e1d7c0b78dab21d603fa00fc00f000e05d437f8d8f003e00ac090800f000e02040b184e70dfa1c0c4f483971b0e0cac06e8207207a012a015c0790056003c0178dbf003e169c390806f0d621d7ca6585fd19c100ae003848f00d5007e0078007003e00ac0bd872100de001c38f871d02de36fc05880fd005a384201dc16f1b7d00ae007800702f600ec09081b1003e1c8403786b100021c7c01580411cb638347518e9901e607b426694a5080208743f1845114d634d4211906c8077003c003817b001e00bc00f872100de1ac4000802b0076010472d8e0d1d463a6407984cd294a100406d812b12522ca4190906c80831c842869459080100ee017872100de1c7c38e8dbf28b2036c05880fd005b2f74670402b8e4200b4a2c8401005600ec6db402f82de001a015c007000200aa016c00700023a14015c48d0dc1007e00780070ebe05ec2fb400f8002003c3708007091a398c2478e6b090e399473480011caa1d7c3b0871d0e4205747008de50bc6100428683e902ae374453081290a4e0cc465b400f800e0004370848f0ebe17f4003800102ba1b82003c02b001e00043af87010dba001c2c0802c800f003c00086dd00821de4003801f03a1001e00080410dba003c3bc809309ce00bc2e386cd01ba007c00386fd0e0604040cb970b0925010604980010dba003c03180410f0a27a2031c063001e000400f86fd0e0628ec105839680c71e14007802f0b7e00041b686dc805f003c00086dd005b139c3af802d0b92) (ReplayFast.packedGroup 6 0x524169802b2bd6301422181d683ab34cc0e88d150ede23ec422840d04220f240ea802b03bf57ac0ebcd1509ea34cc3b788f5111216b4b3995f30312075c2d190d083af34cc68a876f11f2227447a886f0b5a33dc07e93070a1d07560e88d1503aa0fec699876f11f621143b381a109921ffc0908dd283ab0d74036886d005657ac72441d19a661d9c3a8840707a642141ae806d10da00acaf581892a3634548bb888f11ca1f142038767028a42120e6c71b11c5071e9aa8c9c836b13cc2c6828c836745b45d341a9879a00ca0cbc3c7036220840108fb504ca53ac67b40a5974e546c60281cf014602945964193974e546c2cc819300fa30143e281cf014a0b3c596419398ba101c64e82a506a65b9c6028193107e20840ab836b165a048409593a319ed064e64e85992e0208448e341838256134a0bdd5211a2905de22181588293156c64e882121b619cc3e7810722a601142ce8121031205243de871b0eaa06c409885930f8a22e20b7c3fd0792028c21a408996e605bc1cd8089184205ec0b98cb90d5605dc38b8273037a22b44548829291a454c0eb8cbe82f705bc1cd82d102e632e435581770e2e02246108b730fde51d445688a9105252348a98cbf1bf231a20bbc173197205bc2c185970b2616242c78af900ce00ac65b84fb1502152c28c812102ae42fc2268c2117a602240bac275055505ce955816f997a05bc0b8c8d3015905be65e817102e605bc65c8079184227f41c587ad17a505ce65e816f197201e4610806700de32fc3a8915b039a234a0b8ccbd02de32e405688d310422294610807900961aac132838882df32f44fe816f197e1174037416f96e605bc57c8c21197a27f422e824500ce197c65b416f82de2f4c65e8c2107260a3c132824503323ad4756416f997a308413686af083e165c2c98af90726019a0b4c7fd00550006000865282cf00048404163800224520b0c0010f31057e000978a82bb0004400415b80024dca0acc00127e5055e000944e82ab000454d41478002279a09cc00104bd04be00081d4825b0004b56412980020d7a092c00127790476000931482330004851411380021c42082cc6506a63292081c585117e58542f3410191a6208426b40ff9eee2514163812f13d2403207cc0ad11a6208407c828f04ca0c3a07cc06f0e7a298467085d301f903d68b582d3204d03ae0158715067103a60008a0a81c7301cb1c8ba881bf00041e683490bf24fcc015408186c63532035c36303f901861ec863a805740e409c806b015a237442288d120d6236445788d3105a01e43928061005606c404080f501be2f544bd8bc910d245ac1928ed503da0c3407784db01d20ef422087cd0022093c0c9973281bf01ac056808101ea018c07180df11a61d44075974b2b4103d6000802b01be020403580ad11a61d4438a9747033e018c12d88b881bf037c07a808100c201ac07c8bd501d6308a07cc06b005603d422380810e4a03e44bd8bc917ee051c5db40f980d600ac07a8d9300a103d6477808100d602b406f80e391a620840308bf51986322c62596f322a60d4c02640df800218c40154081800202048bc802a81030004040806b00f20184015944f01be330c07a806681bf038c040806b015a234c3a880f901be30540e68c7281bf1b9401583cf00d601e439282c701be251207cc00100560f3ca27806b00f2339468f8c8b0dca1504163894522be35d2071c08100d602b446e884511a241ac46c88af11a620b441080790e4a00ac0d880f910d245ac1928ed501de07b4197830d09b603a415c802904ca454c07140f9800200ac035807900c2330c033944f01eb1c2466040e987b2409c1d686f706b60d640c987d3223a22541cf80bf0d6e01a432640e3810201ac05688d120d6234c41688a500f201846258c2318620f641c38176810301ac05688d120d6234c41087670056091434a8f7d051e080c13281990102038c6f78c1481c721bc41091532a1609140cf806b00ae31cc9208541255d03868ad88dd108a234483588d3105a5d2486088691daa45ac19281f3062603bc26d844081030184611915318d50186030823f00550186035854300c20a3c0ca90f70c12095435d4061800200ac03096ab076a01aa030c06b076a01846458a5d00ab000402a4061989601ac1da8d1f00d64b0408e802b232e3394002854100c101ae627806b1a4e17bc04040c98d561d44053d0870d0e02ea040cc4f00d6349c355808102723eb46478751014e00ac1e7808100d6349c3558717058e1b9400589451aea4ebc66340a78102313c0358d270d5600ac5fc82751f5a323c6fc90472b0a1bdc843844d08a2587467440a380025d1a048c44d02f1020601596911b2657ba035c0630056066462780630056323c0ca869512da331cb5f92b504760472031c609069900be356874c805700ac122802f00c655ac6934063805600bc031956b189d018e015802f00c655ac5cd406380d600bc139806304f6010c300867d02721d44850902880d700bc031802b0d560242031d56b005500be0408063015a00bc037811d0146220403588dd108a01e40538e790d1206d444282650a15029e017806f04a2028c0358079010200bc025826502321aac67240a380d602b44698081005e01bc08e8751163607345824063815a234c4378081005e018c57d806716be))) (q (ReplayFast.packedGroup 6 0x6642244027889a00a200ec715015a235406a801d09f6009a00ec0eb015a234c41088a500f21aac06a801d0c3209942dd81650c4e18b42ff844d26ee047414495b30d020b5c224411d9e5a1b9208cc11d02c101c6038802a81f7012c0a680ac81d3160c08c40d5803a03540ab80eb04ca01e40b280ad11a61c543558ffb01f5035603c80ad11a62294075826501aa1cf403c80ad11a603ac132816501d103ae075801d009603f61e7815881d30b5c0be408d815a2374422916b2b4e0c9203acc4700ea2b8c60e96cb188d00762a1801c80a315ec015401d803a02b407488d303f2007404680ad11ba211407485d500a22b045e190d307a64a7c00e80ad01d21754028808d17862b0410b859111b622745e78931178d009e19c802a803b00747a78026803b4ec40288171011a29ec00e82d700ad00769d88051011a29ec07e80ad11a241ac0b8801d00a21c545e086ab05ca0e1445c402780f205c4452808d00de1b0439c837f02c6111c27d826102723dbc29585ff0c2e009c225401d9042186438a835322a63ac4026904f003a12842238c0a82031ff439c815c803b413c00e88b881a7168401981790a923ecc4ed8d7b03a60ec4a3180d30e1646c435040fd811a01445eb80ad14f6177a074c0fd015a234c41088a511aa01e4025826502ca1aac313862d0dee11441b480e91eca56845d940e98d561c5407440fd8c32023408080ac81d311342f8947b005502360468619076d0236074808d079204b4037861900a2067c03c8be71b221352075c0ad11aa03aa074c0ad11aa04ec14580ea811b141c38a808d00f202b4469804b04ca059407486ab01f73d9445c40e980960994171408d891603a41f0859d0056141c0cf806f0ab6023206ac6ab23190316b6b85ec8003364c052802b0ea623bc2a787151dba23140008682814b168c2a780c50dca3adc7c14001805623bc47b888b258a58743d684ef0e0e1c2c38784ff08c20614000904f04c6057204ac0d500c500a63a8863c803b164c5f3401b84ca0014007813304e6006a007c01d0052003c0eb4029965a31740528cf70256165404a8029038d029600e800f0d0a333a04ac00f199e007404a84b90f89025662e8b2d0052327407d8cf70256025401584f31ffe201204ac01d001e333c0ad83cb0f890076699801d005207b200ec0fb003a00ac6998d411a2a317438d8029193a025467b9197117a2cb204ac00f199e0e640148c9d18ba03ec6a0829d06ea2cb200ecd151a6631740148c9d001e333c00e8b2d012a09744d18cf6812b00748448d1501f634cc0148c9d18ba0d4c6a087510f8a0e7467b859b09f6153cb444029801e002c667400f98ba003c60280fb012a00ac07e8b2d0e36101c0148fc90f8a14d40c14029801e03ec01480a51a81003e0bd80fd02de003c01482c7165a03ec04a802b080e35043d18fc90fea06247a5417b805203ec07e8b2d012a065c41f81a482df00a407d8d41028a025401580fd165a162c38d817a81fb00a41e480fb012a00ac6a08d151ffe1cb407e90cf11f621142068211025a077a07ec0fb00520f246a0812d03a100a607d8095080e350464e908506a634547ff872d0b66433c19788f511f6208441680b922a6409c596826505720b4c0148c0481f703ec69980fd036605bc64e9197039d06ce07d8c5d1bf232743aa83530366083c9608fc9165a34cc62e8ccf2a36492c206800f2cc506ce07d8d332a3637e464e875525823f242c78ccf0f8a083c21f41938246367a07ec0fd165a007439c92c118ba333c0b792a1259632741e9864706a60a0a07ec73919ee4b0407d8d3318ba333ca8d8217025603f43ab92cb0b4e12ec83c40fd99ee317409592c1199e03ec699858f0b8257dca7684b70d52345207dc193165a03ec62e87fd005603f464e8cf70ea627343e282091a9103ee54580fa832705bc3b381d5193905260f482e12c1d03f662e8cf70e72092a04ac0951a82064c1d08407003a2cb45428d331f9242240a483d307ba0f6c1ae8d1518ba03f40d9800f0f8903f62d6872d0ea2156c38d8367148e435481b875d107e14e407e84cf1052104c1d8841901e6048405f8e81097d06ce00e8b2d03d25ddc6024183907e06ca0a4c01d080e3f24699840d107a41acb404095880e350400e8c9d210a345404a8d331f9205fa04ac72d003a2cb462e80b911f6433c2d3814913aa062404a4149803a2cb462e80b911f60d4ca8d875109de13ec37d8cf72eda207c8a28386812b060c2698a0919ed00760d88177003a070c0f6816f1a81007604a801d0326333a04ac01d0292333a00ec1e5012a0f342ce8a8b1a66073c64e81a120760764117801d03ba00da0f6c1cf193902560d88176801f101c596875b151604840958cf7012a34cc9d1859f00fa03ec0074095965a04ac67b81210eb6085c04a881f104e430c44e9793005634542d49065095a17a204acb2d025633dc0909793165a085c01581ed193a062c8a982651a2a5b2c2d484f511224f044228835012a104c17e929883db2cb40958cf700a6273468a82651a82586c56741e98eb60b7ca7687db0fbe42dc421836f05b6104a0f2c40703af15b466741d59a8217540e1873902ae0e840ae41cf8f8a163c62e81cf1f59052669981d11a2a1dbc47d884511ea20b441081b118ba102c206821103aa3274ba4921122a6) (q (ReplayFast.packedGroup 6 0x12e403a804b04ca454c1b7844904ba320c29f866f005501d6036801d05e1006e05688d31042007401f800b00da009c39e80e900ea2cbc5848b1315de242c00d915280eb02b4469886f1042002c00e8075055231da03ac01d16be5db4641403f80da007403c808d007e01d45978cf91f9e12ba01fc0ad11a621bc036801d007e02ac5778b5f190502ae056803f11a62084036801d21b65db456880bf15fd023605688d310420074036808d015602c41548c6c816302b4469882100da009c05880bf1102015c2cf804b04ca16ec1b7812100660bccbc992d10e161aea05fc0ad11a6208403c806d004e0b4400f801d12562bbc05ad15304ce0382058c8d120d6007421788db113a00744408591042e24c464140ab80da00741548c9e811b02b446e801d004e0b1c1ae83c700ea2cbc668840f1f6a34d203ac027128a0f4c1e3835d058e02b446e884511a241ac00e827b20862f1412686b11a9e35d4197840b19720dcc055803280db007403a8c41003a01d4013806d15ba56d462f80ad11b62274058802b016a166403e801d00ea009c56e806d18be02c401580ad11b62274ada80b502b60f2c613808d183102d600e80db1ca224c435892a50fa102c605688d3111200742c585b5049a45541e9818b04ad01d60138195004e3df434a92b508fa1a5412280db00ea02c4728846d182502be05783d3178a02c635881b680eb01e4036827b18c61c9c616824501b62b8c10b92cd07a6164401386952482113405688d3111221bc03a8c47005614fc9fe85291876169c004877280db25b401392c1015a237442288db113a007456e8c27188209e448880da804f0edc147802700da25b413d82452ba2234c43786090d2a23bc52f85612dca3d942269187015e17941e986b1178a384462393fd1875009e036827b003e007438a867f18b62ef456f828f0c1225b479a8265004e318a036c3b7003e01b41368715015a234c46a882106d21bcc12288ef033e5d02036c079048a01b4477819e80db0914025826504f625b4ae888d3104221bc1b486f911de25b4304873d14be1a5422684632dca461c05785e507a61ac446f82950a1e2f9a02ac02b033e1fdc2b1915520c100fe00e8cf900ce30d401f8b08809b0434827403f910231da014c01d17b25bcc613401f803e01b401f80b1005218dc47780df16b900a601f80b116fa01b45a4801f051e09943048f7d009a00a438a809514be23bcab38abd089a015410b863d012e15040c940b192da007a036c01f0952013202ac03f00de2e2201fc01f009a0154310801f00aa0134014802b0b5618244768d77007e1ac4a6586790491015601480b10a824b7c469886f00aa00aca1e928b0956194202ac0290162150496f88d50b1a007c14780550ea2013438a806d2e822a9a058c01f051e4d6c026809500aa007c01485d51ad62a9c55786af0c5e1352036c59d0342035202ac01f051e099402a875100521c5403680b522b6234c05f910b08be184c05840bf816a456c46980290ea21c5432f80b0816b015400f80290ea21c54317910b0a82197c96f88d3016311cc59b406d803e0a3c03681511e6901b6014802b0b5601549be81b1003e01342ea915b11b6227422e910b0b4a150432f81252ec62d3202ac01f051e099401485910ea21c5426a94ab1e6a18242a0844d08be18f459e401f805200742c7801f17521d4402a8b431cbd015600e806d12c20154026406d803a007c5d4872500da2adc014858f009a2ddc10b807909aa4b340a28b42803f01b400f804c80db00a400e858f009a02c40368ba900de03ec5ab94c902420a2c015875300f258c2036c029003a3c7405a802b0162013447883d300d902d605892df11b62274468906b11a62224437804d003a256c1d080290b56194482d86e311e213a427581eb063202fc88e8f8100262e0a058c029003a399a026c0b1003a03ac0378ba9016a2da40148b830a820e0c13292df06a600140268b7681d700740588b690eaa00a407590b101f7465c5a140eb8162007405a80fb16d1037e0378029157a197c5c440b181be02d405880eb020201e43a288d3104205b2080c0b500522aac32f8b6081d7037c05a80b10052117c317828f0e8a099446988db2bfe184c4108889113a00ac8a98aab0cde2d8a06fc8ef0052150405a8b6100f201bc0148541098e2e22058c0290baa0e4c058828f04ca0e4c01485d5033e02d434a80790e8a234c410886f22a62d841b486f91266143a05ac0df11de02d206fc01d16ad02d600e8b5700de2d7401485d51ed24b7c46a80b515522d3c5a58a55033e1c54462828f25be234483580290d5e2cdc06f827f0502182421c8b4d00560ca476a40b5969600745ab806f16ba00a42ea819f00de29545a78541016a4b7c46e88450fd62d340ca910e816b58c421e8994805303ac01480ad11a621bc12280db156a02d42008b5f171902d60758029048a036c05688d31042012c132836f024202d2075c029003a2adc5cf8b57015a234c410804b04ca0a141b7915302562da411b8b828053007401480eb16ae04745bb801d015a234c410815701462da48a98353009a04045d4411d81d600a40ab83b481d7091401440d5879207848ff402980522d0400e8b9f01b602b44698821051e0994357844906de107c09083a9172d00a600e8b9f015a234c410828f04ca) (ReplayFast.packedGroup 6 0xf2c17f809b2d5216f436782fb00663f6c0ca8d750b761cd4a398617028e15bc191409d86920f2c0198fdb0dba1a6c162807b1b820f2c04e80f701362504213837b06e2044c0aa90350b49079619f82d711e9078603f80db01be1cb42c785ad2eb5077e13980d082931cac474852f11e9003e10b8148800300040074177800205da082c0010209075e0008a7283ab000484a41d38002159a045c0010115072e00081ca83a3000434c41cf80021a2a0e3c0010e65070e0008610836f000414841b3800214ca0d1c001034506be00084908087000402141a5800208220cdc001133d065e00090dc832700044934133800204ca0c8c0012171062e0008736830b000485041838002411a0bec001045905ee000902482e300046ac416f800228fa0b2c0010f890586000844282bf00040c8415980025bc20a8c0012bc5053600095ee828b0004ae1413980022702096c001131504960008a74823f0004508411d80022a92086c001153d040e0008cde8203000464340fd8002343a07dc001188903e60008c6e81d7000466540e980022aea073c001164d038e0008acc81c3000461540df8002306a06ac0011871034e0008ba281a300045d740bf80022f9205ac00117fd02c60008bda815f000460640ad80022642055c00119a902960008ca4813f000468e408f800234ea046c00119fd021e0008bcc810b000463d407f8002319203cc001160101d60008af280df00045b6406d80022cd2031c00117dd017e0008b9280b300045df405580022d1a026c00115c1012e0008b5a807f00045bd402d80022c5a014c001170d007e0008b0a803700041228451001d0066b08802a800b13ec01540018036006401f8001000a00a400f802d1876304405688d120d6055c0ca80e7183e0cfc617402d91de001200fc00511de007c002828f04ca006403c96c3010a007c03c8005051e0994b61802900321a540578c710cc64c1200fc029000a0a3c132803f003200b48a9882911ba00a4002800100360a3c13f803f04f6007cae8889708ca33f2016c8ef18f900a60028245015a234c437882100020014304801b051e09947be80190892150452f8f9d102a1134a1e811f0055007616186c50da9001600d8001003200747ed834902be001427c8735013e01640d7823304461d0a00ec079003600041e7804b0056013402f805526f616ac00e8edd0e4a006401f878704f6007cae894e10786532c46988d911a20c644108877005a31b46668a03184e5b0c87083df04e2021c13380290d2d00b601f8725003200743c383c329c2000400d83d90f5a31dc2a0802d2515017e00081570035015600082d1003209ec00f801d1a6229ac02b8cc901b619fc86096c3048e0382026c001009600ac00e8019007e1e1c00d827b003e34fc64f8c5f175a1c9c44b815706a6162446988db1a6a50841e18889113a04843fb802b0b1200fc00e827b1a7e1c9c00d804d0b4633e42a080d10aa1013601f801d152200ac000801b009a029467c404d803600041e7854109e6040a025c01b01fa0002014c58f0a7e4d0c85784ad096a13ac1f984f70c0a11ac21b4001807e006400d80ad11a6208443780010052182434a955500c618dc1228a5f04aa1a9c351800904ca16740cf844d0d620f4c4e88bc509de338428796d0805300fc00c801d0f0e000405688d50e2a00a45e58f592e8100a601f80ad11a6000400c801d0f0e0ed40268821003e012c014404d803a1c5479f8484809702b446e884511a6208403c801f003a5cec5dd89830169000600d803f11de007400c8001015a234c41089c912a6034c0158edd033613bc385804d09ad000600d803f11de006405688d120d6234c41088d50e2a0a14025802b01a6135c15b937d209e416c358801b0b4609ec00e8d11000200c49a4803c8097176400d403f8032006c037803f0e7217640ae403f8036465c037401980360f2400c938900dd006600c801b004f06647be80948033006c1e4812d015a234c444801b079243641ae800b04f6007c00e804b007e4d2416682cb00aa16740d08f0f09b20f4c1fd80270b4e023c2bf80191c0e1e4c252925d13e6017c0b58ef080ab01b400e801b015a234c444804b06ba002c3fb802707a621b40c4805508c25872036c01d003602b44698889009600fc16683c921b20d7400587f7004e0f4c43681891f060152013c0ad11ba211400e824d004d00fe05688dd108a234c444801d00160d7400d83c9003e0f041dd8189033a06841e9802b007e1ac435186a5007a1c2c24e8953250a2f8cb1c806680970f2486c835d053e0b1c1b192f5005654bc6a68189033a213c3618d7713861a943858953093a3b74942856519f216ac200403f815a2374422801d178a009e0718cd08037006c013804b04ca18247be806d003e091434a88ef14be0d940cf844d007e01d433f88972d86234c02b882110de0da407c80af0df24c1428786b11ca231c203ac03f00363df447780270d2a0d94025824512da09ec132806d00f203e42bc96c3095e31e201fc02700363df4477869506ca25b4025826500da01fc19e401b815a237442288db113a234c410801b004e248401f92c100da007402582650892454c6368c8312222bba01fc01b00de009c3fe859f0a92012c7af8734803700fc0368027003a02b400588d311b62084444889d0036)))) (q (q (ReplayFast.packedGroup 6 0x3040cf800105f2010a060c033011a000c05f80190ea6024c05180952096067c20080011b9a12742d586ad01aa09d43ae969507c900660b180188127489401140198066056c00c80930182032c06680cf004605e42b685ce8033028c0ad803302de00640ba817902ee139c4d7416f87920b2c1e083bf0e1a089200cc15b02ba0f240ec8a4303ba1bbc50980370782006478c81ba82bb05740b78176834303ac83280888007000c4a2417982c6056c0bc41298252157a0cec4f10a25061e06c8298822b03649aa40d780fe04ac036407b847a04542aa807b01ae0e6411e856d02424e4c0c3926d0575035e342856d01ae066403d81a301b2013403a826d060106660e580e8832b19b4021419381b2453a028c15500a101f6000827300420692029c03f0096167c01980d10ea201f4037815700a603641fc418b800a055428d415182a2023c2d4809e830b12748258042830709140008091026506060bf912101c105a63a8875302d201fa0bfc0f702f6016406c804d0066091403f80010ea202ec408817d816e012a0bdc17b0ea200cc03f417b81ee016402680db042e044c1b38147907e051a015c57d005505e62bf802a82ef16040154175894a00aa0b7c4a70055058e0d0802a82bb1404015415b8b3a00aa0aac59b005505362cc802a80831aac020414b8e2e0ce200ac0cf002905162c894ec827300cc0bc412f88a6052a093c58516c904462c6839c81ef00cc010c0210d6203dc0018e4a81ef03dc06d858f00fe049ca8d809b01c2037c07b80db025e0f640898111227d03de07d80df024e546c03f87510136044c0ab80d901c222e447a88cb11520f64000872d219e169c13d804313b6012c09980c28043026c07081272a3601fc09c80f701b600840ab80df07b21d4408980d9009a238c73081c70fe10086093800100fe1d4408983c7039201f40518fb50086160c01081330c021cc209cc13901ee036a09cc12f01360384093951b00fe044c0ad8157078e036406f83d91cc103de2c7812f01360384093951b00fe044c07b412fa99e01fa07bc0f71cc1049e2548245024e531c089809b01c2078407d4127848a026c06d80df00fe04e40708203009a085c0a24113824e04bc0894147a2da012a097c0e1006601fc3558001048a036c254812f042e037c0a2c17f01f504be0938081006601fc070804d0272080c122860914be035406d844d0d5e01640cc820501be010c1ec812f1ffa00aa097c8e911ea21bca53943c824f026c089c6af00b104462d680fa812300cc04840ff8f4203ea07bc3d307b2251406f40dd8256501a06cc27b028a09140a281850ffa05bc27d817925a2113409085970002036402180e302ea013206cc14502de165c02940c781c6085c0584033acba00ca035d09f07d900ce4a48df900660b0446480430cf2059403580010eaa1bcc06f808703ae5622035c9491bf200cc16088c9008619e403580010c02069497f9029115a163c41484d6806725246fc8033036219e40358695232e05dc000817b01b2100406380d481b337e401981b102ee05ec4a48695000223240218679132500ce06c837f0e721b046fc92c1259609841e880330ad6057206cc0d900661ce49658f4f0d824d3421d82ef09be48fa06cc73925423d3c360851525821ce496592a1041a1b046a78f4f129201ac2d28337214a172c12084a30a9e2a3409e848d1e29031e31c8028813b0694843406b84f21ff40b1405382c23ed2003cfd90085000e00182c7022201ac7ec8043078e3ddc1fd835d07820a1c0c480010c02001c6a681fd0696213c9a2826501fe15cc0c086150d4a41c424e84a5005605340be85652062222c33c947e800f001c1e3905d000e0b1c7bb836300a60d7414383c707f6573a035c4a90101001e0018007034e000408886ab000e069c000800307a6026c0358751013a077c03f406b8006026c1638fd90086001c0d383d300d60004a63819f039e19f4093801c80d7001c1e3935d00d5001e0018111058e000c1e984a90136099404e80010d56001a04ec7510de6060c03f80ab10460a7c0d740079fb2010c000860104ca067c0038193210d001e7ec80430002180413294c7033e026c063809d000e019a063c601033e04cc843409d9fb2010c395860104ca067c0e6908720521d74730906b03161ac447492a700561c3414f840f160d01ceac2807e803b0074200404f84e600fa00ec0672496007a001c00300e60834934400383fe000c1a1834b003a3ddc06e809b00e612c41ae8f77078e0b1c0c08fd91a9e4bd46bb806b0d4a2dac0ce87051072013c48684dd1dd6124a039c3c702b6028c122807328e6008200ec00303fe026c8b98279013607fc00191730e720d2c197821107a612c40d883cf232e04bc0bb94c7033e00ac0bd92cb0b4e51a4788801d0272038422d843f0d2a02063558000803b1ce404d801d01d6047c01f806708b61a540e985d100010076208883f1086227400e8057010a0644a02401d905a20848a98e452421000e04d8081000600749a681ff080a4b7420a80c6803b000c04d81ff01024d3420296ed21de0334063841d06c20072040c00303fe026c040824101ee3532040c3c726f20202001c09b03fe027442486dd0ef21554001409d8aa601f204dc09b013a3d1404d809d01b23f6c1f7409d9fb61d0a04dc09d0692) (q (ReplayFast.packedGroup 6 0x531c019800901b2024c02a801b01460314067803900920a64007826d01d101263a886f301820344036853b0f6d00e6019800900721d4402440cf806602bc0d180c7280e018a066c03300da01d4022835301e9012606c8049005a044403640c5806601fc02680590ea20d9c10b81468037006c02a40c18ea2027a051c0db0066023c3a880e7016a00244de8d490fda000202ac09301b2531c05f801f014610040148033011a091400094c700a9028e0048033011a1d4445c80a1907e085c8b6802881270364a6380330012000c07b817101260234042809d8b9a007a049c033000605c4a6380f701b2002404988c510e2025400a92fd0201025600480d901ee4d54019800302e203dc06c80090129024e019800302e2531c07b80d90012024c08a8095807204ac1ec81610c75024e019817101b2002400a8057118a091485b800106de09cc037407785f206140764055817e019c214801e806f26ec00940098012059412286af016a00cc05780bf0eae1d64089803701c6068c02a806325fa16b425d800b018d015600486af0066059408980370346091405a80bf010e0ad40314037815e182400c863704aa555404380b11fb21794132847700850026019809b0006002403b86ab0002091401b805480ef02540408265013a01dc0d880330136000c3ad8695048a4904089844d06a60da4413882110e620fc04980a1011a1fac20040a18256067204ec0770362026c03386ab0002044c0af824501d60ad40b940778136002403b803700f101de03b8095851e020203bc03304ca01dc03686ab0002044c3048205219611d40214077801200de0ad81668013026c00180090d56000434a9241089a00cc05286ab0002091402b85ab010a1d6c0c88101082e435a004c03300120234355800102261a5403b9241256a0584036844d04ca0034b5f8e4305720bd4090950729b50026004800302b21aac00081130d2a091410292b50802010c13290cd11d1002600481130d56000403b8245006e039a004c11301020a740b08695012a0f4c1ec8009023e01e40068815051e4c143d5813505ea1b0c3628478812b13cc3ac869502920814021405580ea000c08080a501f2021402b821700a9024e07e8101005a040c04f87af0111015606e8112809304ac0074045a2a600541b74041835a05da017c189093a05da008d103227a163c9aa8fad008a0d4c283875503620e4c09880010022063c01782bd256500f6088802c8073035c046402789de00142d4858507c9008e010807f0b26044c0b488c510e2232c4548183048a008c0c080a3004e398435882450146037c2d08001022605a446588a911c6451483581a901c2420c24b832f098a1892013c001004201fc0898026806b000408988cb115244fc013c6e90e56189402186791351008e12280010046038403d81a50081008e0bf83d90146037a00ac07502560212006c00d0d5600043048f7d0032056c34a955528a6297c00a82970f56568c17a80c5102900362d0815b0ea6160c2d194c711c60064019803d09e60034055803f01c203e407583531f5a00d43c8826500fa1cac01c400d82b616843a985830b46531c0138033007a003400c80230336012402b8191036901263a983d9074a01cc132828f00f9008e2c187530eba21143b180230816029403f80d1066618ec057403d8b46531c013801902b60214033808d07b2008a01cd5410085008e2c1913f0eea1d4c2c188e320d644fc3758022804f00cc013403781d61aac3578001016a0a3cb5f823b01b5009e2d0815102b5008e2c183e50ee21ac48cf4019800600cc04980950025005e3a9871b0eba5a542ab40138026000c1e480010e2e1ab40518037004600e401980190ea61d744628829114e21ec013813f034a290401e812501b6023c1b481532abe029c376810906aa113422780171bfe054407e88550a7240dc0248530807b1ab409f87170ea623144538a4102a204fc2d1875311ca22742ab818903ba381c108965f1bfd009e00180190ea600cc05180370026000435680c1004e00f404e87530d5a1c5c37b8035004900f60608451000100d63a988e5111e0282018c07f01b603ec16a8a46804b1ab403f827500e5008e1ae801300021ab4051803700460064019809302a2000438b904b093a0f9427781188047010c05180370016004c00086ad0e2e0f24019802300321d4c47282f9111e009401e80c109e603443958f3b004e19841a881e2804f028c009802701b5009601880350c2e009201ec0a3006e0004009800b00321d4c0118a310c2a015401e80da80ab277c2d19684807b028c01b8001002600643a995a111ea1ab438b88e5111e01fc07f85ab0d621a8424e95f301f500de0cf80030b12151c02a4025806e0b3401e86a709c20092065c6ad0e2e09d4b5d80fa8027028c00940558792058c00289e50b460f240b1815d03b239b48d1401381961ac400180ad0066033400980c1016a02bc00c85ab012a1afc000804308a21cac3b58055215223d2065c003015a032c066c003012a0592065c019002603042798719000602d42c78033015e033424e93050002032c02c40cd816a16ac1f240cb800618640b280190ea6161c22881a5014d02862ff86e90141009e00c85870ea6009c00086ad04ea114405340c18066000c05f80190ea6024c01480a3012a) (ReplayFast.packedGroup 6 0xa43a881650012001c04888b91132238c835875d0fc22114465880d1152113c226809700621344255803b038207140f8812100e2423c07580fd07b6104c19a947d0426054c0bd403b801601a438b81eb03a202dca3a826f01d611c405e82eb042a44e44b3400780521d44018816501b201a40008717007607ac4658077275603b445484cb01e210cc041904505720c446c083b9227222cc430803d2816001a01ec4cb08de0acc276863f029d00ee01487510062059406c8001012e01a438b800b0eba01dc9d580ed108a1f842658433038207140f88107005609dc13483a30076104c01f403b861603cc45d402b8e2e4eac05e82eb210e03cc30187b4805300c40b2800b01b200cc0008009015601b40578023012e00e401480430c021ae4843862b059212743a988ab08120554002802a807300cc03680af012e008c00580ab00021c5c004844d012206bc01b82eb0666034201bc0090ea6055400280a902461462018c165001600cc000871700120054055806d015e025c0118031089a024404781af249610343a9883f00e21f640908144804700cc0578023000100c6019800b01560004014804302820342015c7df1ee605da014c09720963f6424e82b910be157200ac0290ea2059400580d900021c5c00488cb11c6216c835802b011201e439695210ede025c89f80eb0b4e024400a849d223100ae3a880d902ca000438b95af00be1d4406c80010e2e0024a908155000a5a140bf40298ea2059400580d900021c5c00480b100c6038c21f872d2496084489f80b50b4e38ea011c27500fd007e39d87d4803b364c004400f8a9e13f44ef813d0a41002e007809b0d22002c4d4401b82aa0014b41401982aa0102007c00f0d2a003c920845f001100560028050801f010c004938b01b2002c04d81a5000218040b2800f0cfa012c7d6806e801f002404d816527160364019800b02e240a4000400d816a16b40314009801a0e6400e801b0032005413294c700660024007800b0019007600a800d013618dc142401b802a003404d868f033d0066019807f0ea2003404d8059002a0994a6382850d2a18dc30492410076013200ac033002a01fc00e80db01aa002408880fa802b007400d801504da003404d80b5006602bc0d2819f298e002434a84c300c5005600c800d1c3a00740cf80090532002c00a4019803a067ca63800d006600241e680191f5a029402b8101032229c200ac19f00123eb400a401d803a006c019824500fa003403d8f870002007c2b688370266016c807401f848a003403d81ab0001007600d80d500120914000800d013602fc03d955f104a22a40de827b0085006e025800d013600cc06887510012006c122807b034a15b40c3401b8052017c278800d006603443a894c70012067c0698a6107c629c41e68198801f05c43ae88290089003601980390046003c00d800d006e00cc010805900fe531c004819f0ea222e441f804f01bd006e06d819f298e002402682170061003e01c80230036007400794c70012067c3aa88e3228a017441f835300663eb400f808d01ea02fa00fc19f00123eb4a63875511ca21cc471914500ba20fc1a98033003e4ff429d81d501ea023a00fc09f01ea018a00dc0230066002400f800d006e006c042401f803a00e4011819f001e531c0198009036e00ac0468401003e1d441b380a0805708d4036803d01cd00760118009003a00ac01980030037029400d80568057002401c8023033e00cc001817106a600ac1e78049023a01cc31d826507a6066c03e869528c218d4aa0831b021e046c40a404987b20aba015c01d012a00e200ec033000605c40118039298e0024046808502b2024c00e40238072531c01980090046023406a8751005602fc00180850126036404e402b8066008c046875101aa09140008039001e002413a80a701b2004c042815900a9008e01c800f298e00cc004802b00fe012406f83d90045013eb9d804a806b00cc03f80df07b200840b48245006a169caca817e804705a4019802100fe09142c980230b4e00d2024c033004201640b482450002004c06c804d119620340be402b848a003c0198009005620a402780490ea202ca027c755016500ae12280010066013c75880d100720914000804f1d621d541d085d5001e531c00483d90146036445c81cd11ca1d7441f914510e65d240c4802b02560334033402b8a26153427786eb029a59bc01540a3848a000475887550baa06c48a982750166019e1a98845106a5c048b59749204e03bc0f383070676206410e404f848a0004007803300120124027800d0026059c04382450ea2000413a8593014d013e3a880d9001e002411a80a700ea09d400181b68093029411a801300d900e60338593009200cc0558751298e00243ae8829048a000401c80f9009e0382024c03901f200cc055875101c2531c004819f0eba20a40248001009f013c8a94049a98e00e4004803301561d440cf875d105203e40b680e0807300cc055875101c2019c0078009000602242788039048a067c4da80ea807302c43a880090002004c13a80d9014d003e007803900cd003e019800f001a00dc01c8085011a03541a983d90126012405f4093806602341ec8009055e055c0cf405586a601261ca80288073113422892d5000100de1e4803680370444080400f889a))) (q (ReplayFast.packedGroup 6 0x3600280010e2e0364040800f002216d400e84f50aae1d4447188770e5a001c29b810b218657cc00683dd0eba204400a817d0099005603287170eba20a413a955f014e0da4023843106aa01ac0a14011803a003c00180010e2e02043a880d90eba204403181c3274a017a006c031000700cc0108003007603640408005001e000438b800d2a42006c080400d80021c5c0058033000600ec040800f0ea2007406c88cb1152238c861906b000a01042da947d2be61ac424e9275008606f40cd400581020024002800f0ea200cc000871700160034001801101b21d74414801525a200b4090805300fa0dba00ac033001a000c00880d9003a003c3a880010042005407383f900ad005600e800100220364007800d0066008400187170ea2238c835875d1052002400281550a9e17140c58519024204dc1b7801904ca28bc6a782c50d6214243d0801f02c100460049197001b00240028903001200140aa801d001e1d44000871701b21d7442287e1001a4b447d981210422104c19780112d0a45b40cb81c50099004600489db0b4e003c000871701b2018c3969569206d003600087170016003c3a8801d01b2232c454875d108a00240028155002a0f7400880b5025a018c056800d018e053c2a790d5082614641f88129089a030c0214011801e000438b875101b21d743f08009000a0554b4280d9001200140aa800f0ea20074000804d006a022c0148144801f00cc008808f001e01b406c80010d56002404f8717004602bc0018171014a238c86196cb02aa0014012854f0a31009600480330016008c0578003014a003c0368011011e027c06c80010e2e1aac0b888e321865b2c47287df035e009401481be804b007401980010d56003c0368011011e03640058717004602bc001817111ca1f7c42e80a50012027c47190c32d960554002844d004a06bc21f81b9074a432403f40258f1e00bc88c40238066003c0058011035e01b400482d1012e008c3a980372742048c6c18d8d02d6062a011c2d1004600cc007800b002206bc047806d01b20004355810d003a1c5c472843f0fbe217401c8f9f05ba13a4015401180123ecc1088033001e007400087170d56036409c801102e222e441f8413065e1b84068809900fd0046019800f00da002400180af012e008c06c80010d56001c22684592742276c13d921500fe365c053400f801200cc007808f0a92004400292c48023004c0198009001e023c03f80a500021aac2c48fad03b6008a007c025002600cc00780a5003a0f541eb80010e2e1aac004809f021a153c09d89030316009c03f8011024e127c27583bc804b004c019800f014a00741ea83d700021c5c3558009013e043410c854f0276240c0c5802700fe004424f83bc801f00cc0098171003a000438b80a50d56163c47190c30eba20d42ea80090b46027c08e810d0a9e04ec481818b004e003c03f810502a2455424f824303de10fc9088025031a218a01ac03d01b500b606c801d00021c5c0c18034803703640198171003a000438b802d00da1aac00d402d81b200cc0b8801d00020fe400a81610d5618ea00ec00b0066007400180f901c200fc03c80d900021aac05587510e2e00b201fc0091b26002c0448033015603ac2d6858f003a000c07c80010d561cb43a8871701c202ec89f882922a609cc0cd401d8002002c01980ab0ea202c401f801301f20074075858f017620a49c380e0803b007401fc00b01620004004803301561d4438b80d900f2011401f809100ed0116005807901b202c4355875101121c5c075814f0d62038413a82eb065e100c36f4041813e0f64080403d80125a1405a401f813e02e40804007800e007c01dd1970011007e0008033000e004c0b8801f007600f40528009020209d435685a308d21c5c00e8057085617ec0a783a70e0e1c2c358863f0cf2065201ec03b003e000413a9153216e001c004814b000a240a01dc00b000e004c019817100020024058808700c602bc0f28d930169007e019801f0042016200fc0070012364c01980070026002c07080fb00021ab438b81e0800f001c0058033000605c406c80010e2e008400f8079015603e4355802d86a6002c00480892192145c014c12102aa0014ae0401f800e00cc010800302e20364000801f00da058403a86ab00c1007e00380330042036400f8033000605c400083f90d56077c7d6401f800e00cc010800302e2036423480010d562594454806f037a0ecc0218679003d006e3ae8835118a42dc1d5843e800f00c40b2800b000200a400380b107b60f74005871701b21d443ae8845118a42dc07180b100d2002402c8419002e09ac00d802d082608440638fb3016900b602c827301b201a438b802d2752064c26880e4805b01a4265811680371d4400580d90e2e0024048800d016a031c09790d4802f1d4438b80d90016238c86188c50012018c053801b012253a405a84ab018e049a003c0290ea200c40b280d900021c5c0048007005a232c46288e3101a42dc861804d04ea006c1b4803b29d216d41ab83550966005c839866a807709d4064400780521d4401881650016036403480010e2e002404b8007089a024422788cb0eba238c454880d10b621143f090c3007a1304265803b038207140f8812100e253a40d0878d07b6104c19a83c4807b000438b800b01b2) (q (ReplayFast.packedGroup 2 0x23bc0044001800a16240078005002216d427a872d0016000c0068013010200743a880070066000438b875d11c6548452783e50aae20a443b83dd0366037c0eb836f0a6e041c00a4011800600340098081000a0074007803300020104031810101f616240658fac801b003c00180010102003402c81a5002d) (ReplayFast.packedGroup 0 0x10390002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42135 : (runProg 6 (evenMask 217) (s42135,get4 s42135 0) p42135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h64 h76 h84 h90 h91 h100 h102 h104 h107 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,Z7501,(R u1 Z3 1)⟩,⟨(R u71 Z740 71),Z4443,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1597 91),Z5297,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2509 57),(R Z6310 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3726,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z909,Z4675,Z909,Z909⟩,⟨(R u100 Z1848 100),(R Z5552 u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2681,Z6606,Z2681,Z2681⟩⟩,⟨⟨(R Z386 u104 104),(R Z3911 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1127 u118 118),Z4989,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),(R Z5789 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),Z6854,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4227,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u91 Z1377 91),(R Z5150 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2346 u125 125),Z6042,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7075,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3564,Z7561,(R u65 Z23 65)⟩,⟨(R u76 Z785 76),Z4560,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1649,(R (R Z5343 u90 90) u107 107),Z1649,Z1649⟩,⟨Z2576,Z6370,Z2576,Z2576⟩⟩,⟨⟨Z294,Z3764,Z294,Z294⟩,⟨Z971,Z4730,Z971,Z971⟩,⟨(R Z1897 u53 53),Z5579,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6689,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4081,Z440,Z440⟩,⟨(R u71 Z1165 71),Z5035,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2188,Z5821,Z2188,Z2188⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6890,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z635,(R Z4275 u90 90),Z635,Z635⟩,⟨Z1447,(R Z5173 u84 84),Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z6090,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,Z7170,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7738 u28 28),(R u1 Z39 1)⟩,⟨Z808,(R Z4596 u107 107),Z808,Z808⟩,⟨(R u65 Z1698 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,Z6438,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z318 71),Z3825,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1050,Z4923,Z1050,Z1050⟩,⟨(R u38 Z1948 38),Z5625,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6735,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4134 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1210,(R Z5066 u84 84),Z1210,Z1210⟩,⟨Z2254,Z5862,Z2254,Z2254⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6922 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4308 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1498 u125 125),(R Z5207 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2435,Z6158,Z2435,Z2435⟩,⟨Z3424,(R Z7251 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3689,(R Z7834 u104 104),Z88⟩,⟨(R u65 Z856 65),Z4642,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1753 100),(R Z5410 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2652,(R Z6534 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),Z3868,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1095,(R Z4950 u90 90),Z1095,Z1095⟩,⟨(R u71 Z2019 71),(R Z5760 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6799,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4168 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5105 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2316,Z5986,Z2316,Z2316⟩,⟨(R u126 Z3206 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z703,Z4399,Z703,Z703⟩,⟨(R Z1574 u27 27),Z5270,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2469,Z6226,Z2469,Z2469⟩,⟨Z3458,(R Z7359 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R Z7517 u104 104),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),Z4450,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5305,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6326,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),Z4687,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1858 100),Z5559,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2692 u36 36) u56 56),Z6626,(R (R Z2692 u36 36) u56 56),(R (R Z2692 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z395 1),Z3955,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1135 7),Z5015,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,(R Z5795 u107 107),Z2140,Z2140⟩,⟨(R u121 Z2957 121),Z6866,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,Z4235,Z599,Z599⟩,⟨(R u91 Z1386 91),(R Z5156 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6054,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3321,Z7091,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R Z7590 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z791 76),Z4566,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1657 u128 128),(R Z5347 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2584,Z6386,Z2584,Z2584⟩⟩,⟨⟨(R Z298 u102 102),Z3780,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z977,(R (R Z4905 u84 84) u90 90),Z977,Z977⟩,⟨(R Z1919 u102 102),Z5609,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6702,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z458,Z4093,Z458,Z458⟩,⟨(R u71 Z1172 71),Z5041,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2202,Z5827,Z2202,Z2202⟩,⟨(R u57 Z3021 57),Z6894,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z647,(R Z4282 u90 90),Z647,Z647⟩,⟨(R Z1469 u30 30),(R Z5182 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2402,Z6110,Z2402,Z2402⟩,⟨Z3373,Z7190,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3627,(R (R Z7749 u28 28) u104 104),(R u1 Z45 1)⟩,⟨(R u1 Z823 1),(R Z4602 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z5390 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2633,Z6462,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z322 71),Z3837,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1062 117),Z4931,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2857 120),Z6749,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4150 u84 84),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u120 Z1223 120),(R Z5072 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u100 Z2279 100),Z5895,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3118 u128 128),Z6930,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z681,Z4370,Z681,Z681⟩,⟨(R u126 Z1536 126),Z5227,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2448 u107 107),Z6174,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3430,Z7266,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3694,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z871,Z4648,Z871,Z871⟩,⟨Z1765,(R Z5512 u107 107),Z1765,Z1765⟩,⟨Z2658,(R (R Z6550 u28 28) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z339 7),Z3876,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1101 u30 30),(R Z4970 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z2032 38),Z5766,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u57 Z2939 57),(R Z6813 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4182 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5109 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2321,Z6002,Z2321,Z2321⟩,⟨Z3231,(R Z7022 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z710 7),Z4414,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,(R Z5277 u107 107),Z1581,Z1581⟩,⟨(R Z2478 u64 64),Z6242,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3472,Z7420,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R Z7524 u28 28),(R u1 Z15 1)⟩,⟨Z758,Z4464,Z758,Z758⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5330 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6342,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3741,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z938 u27 27),Z4692,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5565,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u120 (R u100 Z2698 100) 120),Z6646,(R u120 (R u100 Z2698 100) 120),(R u120 (R u100 Z2698 100) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4054,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R Z5022 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,(R Z5801 u107 107),Z2159,Z2159⟩,⟨(R (R u121 Z2964 121) u125 125),Z6879,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z620,Z4248,Z620,Z620⟩,⟨(R u91 Z1390 91),(R (R Z5160 u84 84) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u62 Z2364 62),Z6067,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3327,Z7138,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7615,(R u65 Z31 65)⟩,⟨(R u76 Z797 76),Z4582,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),(R Z5374 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,Z6402,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z306 7),Z3793,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z986,(R (R Z4912 u84 84) u107 107),Z986,Z986⟩,⟨(R u38 Z1930 38),Z5615,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2825,Z6716,Z2825,Z2825⟩⟩,⟨⟨(R Z462 u12 12),Z4103,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1187,Z5049,Z1187,Z1187⟩,⟨Z2210,Z5838,Z2210,Z2210⟩,⟨(R u121 Z3045 121),Z6898,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z652,(R Z4287 u90 90),Z652,Z652⟩,⟨Z1475,(R Z5195 u90 90),Z1475,Z1475⟩,⟨Z2409,Z6126,Z2409,Z2409⟩,⟨Z3384,Z7209,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R (R Z7761 u28 28) u104 104),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),(R Z4615 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1729 38),(R Z5396 u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2642,Z6486,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z327 71),Z3858,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R Z4938 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5642,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2863 117),(R Z6759 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z4156 u84 84) u107 107),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1235,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1235,Z1235⟩,⟨(R u76 Z2284 76),Z5958,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6939,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z689,(R Z4386 u107 107),Z689,Z689⟩,⟨(R Z1547 u90 90),Z5237,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2452 u107 107),(R Z6194 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3446,(R Z7278 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z878,Z4654,Z878,Z878⟩,⟨(R Z1788 u36 36),(R Z5542 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,(R Z6562 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z4974,Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2943 57),(R Z6829 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4187 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 Z1368 91),(R Z5117 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2330,Z6018,Z2330,Z2330⟩,⟨(R Z3235 u64 64),Z7055,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4429,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1585 91),(R Z5284 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2487,Z6262,Z2487,Z2487⟩,⟨Z3501,(R Z7450 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,(R Z7547 u104 104),(R u65 Z19 65)⟩,⟨Z778,(R Z4554 u107 107),Z778,Z778⟩,⟨Z1638,(R Z5334 u90 90),Z1638,Z1638⟩,⟨Z2560,Z6358,Z2560,Z2560⟩⟩,⟨⟨Z268,Z3759,Z268,Z268⟩,⟨(R Z943 u27 27),Z4704,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5571,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u117 Z2757 117),(R Z6674 u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4059 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z5029,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,(R Z5809 u107 107),Z2183,Z2183⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6886,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z628,(R Z4262 u90 90),Z628,Z628⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5166 u84 84),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u126 Z2377 126),Z6078,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,Z7155,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3611,Z7631,Z35⟩,⟨(R u76 Z801 76),Z4587,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1689 65),(R Z5380 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u118 118),Z6422,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 Z314 7),Z3818,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R Z4916 u84 84),Z1023,Z1023⟩,⟨(R u38 Z1940 38),(R Z5619 u107 107),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6726 u104 104),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z473,Z4118,Z473,Z473⟩,⟨Z1203,(R Z5059 u84 84),Z1203,Z1203⟩,⟨Z2242,Z5846,Z2242,Z2242⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6911,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z657,(R Z4294 u90 90),Z657,Z657⟩,⟨Z1487,(R Z5201 u90 90),Z1487,Z1487⟩,⟨Z2423,Z6142,Z2423,Z2423⟩,⟨Z3390,Z7224,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,Z7820,(R u65 Z69 65)⟩,⟨(R u65 Z849 65),Z4624,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1740 100),(R Z5402 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2646,(R Z6514 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),Z3862,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1083,(R Z4944 u90 90),Z1083,Z1083⟩,⟨(R u7 Z1996 7),(R Z5754 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6783 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4163 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1253 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5971,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u62 Z3188 62),Z6975,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z699,Z4392,Z699,Z699⟩,⟨Z1557,Z5241,Z1557,Z1557⟩,⟨Z2458,Z6210,Z2458,Z2458⟩,⟨Z3452,(R Z7297 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3718,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z884,Z4667,Z884,Z884⟩,⟨(R u100 Z1797 100),Z5546,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2666,(R Z6582 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z363 71),Z3885,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R Z4982 u107 107),Z1114,Z1114⟩,⟨(R u57 Z2099 57),Z5778,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2947 57),(R Z6844 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4215,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u91 Z1373 91),(R Z5122 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2339,Z6030,Z2339,Z2339⟩,⟨Z3257,(R Z7063 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z725 7),(R Z4434 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1590 91),Z5290,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6278,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3512,Z7471,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z7503,(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z4445,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1598 91),Z5298,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2516 57),Z6314,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z194,Z3729,Z194,Z194⟩,⟨(R (R Z911 u84 84) u90 90),Z4676,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1852 100),(R Z5553 u107 107),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2687 u36 36) u56 56),(R Z6610 u104 104),(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩⟩,⟨⟨Z387,Z3919,Z387,Z387⟩,⟨(R Z1128 u118 118),Z4990,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),(R Z5790 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),Z6857,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4229,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u91 Z1381 91),(R Z5151 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,Z6043,Z2348,Z2348⟩,⟨Z3317,(R Z7077 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3566,Z7562,(R u65 Z24 65)⟩,⟨Z787,Z4561,Z787,Z787⟩,⟨(R Z1654 u128 128),(R Z5344 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2579,Z6374,Z2579,Z2579⟩⟩,⟨⟨(R Z295 u102 102),Z3775,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z973,Z4731,Z973,Z973⟩,⟨(R u117 Z1909 117),Z5580,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6690,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z446,Z4083,Z446,Z446⟩,⟨(R u71 Z1167 71),Z5036,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z5822,Z2194,Z2194⟩,⟨Z3018,(R Z6891 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z641,(R (R Z4278 u90 90) u107 107),Z641,Z641⟩,⟨Z1458,(R Z5176 u84 84),Z1458,Z1458⟩,⟨(R u126 Z2393 126),Z6094,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3357,Z7179,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R Z7742 u28 28),(R u1 Z40 1)⟩,⟨Z811,(R Z4598 u107 107),Z811,Z811⟩,⟨(R u65 Z1700 65),(R (R Z5385 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6442,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z319 71),Z3830,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1053 117),Z4927,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z1949 38),Z5626,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6741,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4135 u84 84),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u120 Z1212 120),(R Z5067 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5868,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6923,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4310 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1499 u125 125),Z5222,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2437,Z6162,Z2437,Z2437⟩,⟨Z3425,(R Z7253 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3690,Z7852,(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,Z4643,Z859,Z859⟩,⟨(R u100 Z1754 100),(R Z5411 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2655,(R Z6538 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),Z3873,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1097 u30 30),(R Z4951 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),Z5761,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2936 57),Z6802,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4170 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1279 121),(R (R Z5106 u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2318,(R Z5990 u28 28),Z2318,Z2318⟩,⟨(R u126 Z3209 126),(R Z6997 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z704,Z4400,Z704,Z704⟩,⟨(R Z1578 u27 27),Z5271,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2472,Z6230,Z2472,Z2472⟩,⟨Z3469,Z7367,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,Z7518,(R u1 Z12 1)⟩,⟨(R u71 Z749 71),Z4451,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5306,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6330 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z4688,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1859 100),Z5560,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u120 Z2693 120),(R Z6634 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3967,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),Z5019,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2149,(R Z5796 u107 107),Z2149,Z2149⟩,⟨(R u121 Z2961 121),(R Z6869 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z609,Z4245,Z609,Z609⟩,⟨(R u91 Z1387 91),(R (R Z5157 u84 84) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u62 Z2358 62),(R Z6062 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3323,Z7100,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R (R Z7592 u28 28) u104 104),(R u65 Z28 65)⟩,⟨Z794,Z4567,Z794,Z794⟩,⟨(R Z1658 u128 128),(R Z5350 u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2585,Z6390,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z302 7),Z3782,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z980,(R Z4907 u84 84),Z980,Z980⟩,⟨(R u38 Z1925 38),Z5610,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6706,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨Z459,Z4097,Z459,Z459⟩,⟨(R u71 Z1174 71),Z5042,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,Z5830,Z2204,Z2204⟩,⟨(R u57 Z3029 57),Z6895,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z649,(R Z4283 u90 90),Z649,Z649⟩,⟨(R Z1470 u30 30),(R Z5185 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,Z6114,Z2404,Z2404⟩,⟨Z3375,Z7195,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7750 u28 28),(R u65 Z62 65)⟩,⟨(R u1 Z825 1),(R Z4603 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,(R Z5391 u90 90),Z1706,Z1706⟩,⟨Z2634,Z6466,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z324 71),Z3840,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u117 Z1064 117),Z4932,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1984 7),Z5636,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2859 120),Z6751,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4151 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u120 Z1224 120),(R (R Z5074 u84 84) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2280,Z5899,Z2280,Z2280⟩,⟨(R Z3119 u128 128),Z6933,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z682,Z4371,Z682,Z682⟩,⟨(R u126 Z1541 126),Z5229,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u107 107),Z6178,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3441,(R Z7267 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,Z4649,Z873,Z873⟩,⟨Z1779,Z5513,Z1779,Z1779⟩,⟨Z2659,(R Z6554 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z340 7),Z3877,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1102 u30 30),Z4971,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z2045 38),Z5767,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u57 Z2940 57),Z6814,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4183 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5110 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2323,Z6006,Z2323,Z2323⟩,⟨(R Z3232 u64 64),Z7025,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4415,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,(R Z5279 u107 107),Z1582,Z1582⟩,⟨(R Z2479 u64 64),Z6246,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3489,(R Z7424 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R Z7525 u28 28),(R u1 Z16 1)⟩,⟨Z768,Z4466,Z768,Z768⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5331 u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6346,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3754,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z940,Z4701,Z940,Z940⟩,⟨(R (R u100 Z1866 100) u104 104),Z5566,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u120 Z2703 120),(R Z6654 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4055,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),(R Z5023 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,(R Z5802 u107 107),Z2161,Z2161⟩,⟨Z2965,Z6882,Z2965,Z2965⟩⟩,⟨⟨Z621,Z4250,Z621,Z621⟩,⟨(R u91 Z1391 91),(R (R Z5163 u84 84) u107 107),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6070,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3328,Z7146,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7627,(R u65 Z32 65)⟩,⟨Z798,Z4583,Z798,Z798⟩,⟨(R u1 Z1672 1),(R Z5375 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u118 118),Z6406,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z308 7),Z3795,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z989,(R Z4913 u84 84),Z989,Z989⟩,⟨(R u38 Z1931 38),Z5616,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2842,(R Z6721 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R Z466 u12 12),Z4114,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1193,Z5050,Z1193,Z1193⟩,⟨Z2212,Z5841,Z2212,Z2212⟩,⟨(R u121 Z3046 121),Z6899,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z653,(R Z4288 u90 90),Z653,Z653⟩,⟨Z1476,(R Z5198 u90 90),Z1476,Z1476⟩,⟨Z2411,(R Z6130 u28 28),Z2411,Z2411⟩,⟨Z3385,Z7212,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z7763 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R Z4616 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1731 38),(R Z5397 u90 90),(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨Z2643,Z6490,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z328 71),Z3859,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,(R Z4939 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5645,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2864 117),Z6761,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4158 u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u57 Z1242 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2285 100),Z5962,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6941 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z690,(R Z4387 u107 107),Z690,Z690⟩,⟨Z1553,(R Z5238 u107 107),Z1553,Z1553⟩,⟨(R Z2453 u107 107),Z6198,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3447,(R Z7285 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨Z879,Z4655,Z879,Z879⟩,⟨(R Z1789 u36 36),Z5543,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2663,(R Z6566 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1107,Z4977,Z1107,Z1107⟩,⟨(R u57 Z2089 57),Z5773,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2944 57),(R Z6839 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4191 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1369 91),(R (R Z5118 u84 84) u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2332,Z6022,Z2332,Z2332⟩,⟨Z3254,(R Z7058 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z720 7),Z4430,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u91 Z1586 91),Z5285,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2493,Z6266,Z2493,Z2493⟩,⟨Z3503,(R Z7451 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7549,(R u65 Z20 65)⟩,⟨(R Z779 u12 12),(R Z4555 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1640,(R Z5338 u90 90),Z1640,Z1640⟩,⟨Z2564,(R Z6362 u28 28),Z2564,Z2564⟩⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,⟨(R u91 Z954 91),Z4706,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5572,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u117 Z2758 117),(R Z6678 u104 104),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4066,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z5030,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2185,(R Z5810 u107 107),Z2185,Z2185⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6887,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z629,(R Z4263 u90 90),Z629,Z629⟩,⟨(R u91 Z1427 91),(R Z5170 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2380 126),(R Z6082 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z7156,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7694 u28 28),(R u1 Z36 1)⟩,⟨(R u76 Z802 76),(R Z4590 u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1692 65),(R Z5381 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6426,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z3821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,(R Z4919 u84 84),Z1044,Z1044⟩,⟨(R u38 Z1943 38),(R Z5620 u107 107),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2850 u56 56),Z6731,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4123 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1205 u56 56),(R Z5060 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2243,Z5852,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6912 u104 104),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z663,(R Z4295 u90 90),Z663,Z663⟩,⟨(R Z1495 u125 125),(R Z5202 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2429,Z6146,Z2429,Z2429⟩,⟨Z3413,(R Z7233 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,Z7827,(R u65 Z70 65)⟩,⟨(R u65 Z851 65),Z4627,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1741 100),(R Z5403 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2647,Z6518,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z332 71),Z3863,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R Z4945 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z5755 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6788 u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4165 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1254 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z5974,Z2295,Z2295⟩,⟨(R u62 Z3191 62),(R Z6987 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z700,Z4394,Z700,Z700⟩,⟨Z1562,Z5245,Z1562,Z1562⟩,⟨Z2459,(R Z6214 u104 104),Z2459,Z2459⟩,⟨Z3454,Z7298,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3719,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z885,Z4670,Z885,Z885⟩,⟨(R Z1817 u107 107),Z5549,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2668,Z6586,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z365 71),Z3886,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u118 118),Z4983,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2115 121),Z5781,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2948 57),(R Z6845 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4221,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u91 Z1374 91),(R Z5125 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2342 u125 125),Z6031,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7069,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4435 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1591 91),Z5291,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6294,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3517,Z7483,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R Z7512 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z4446,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,Z5301,Z1603,Z1603⟩,⟨(R u57 Z2521 57),Z6318,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3732,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z4685,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1853 100),(R Z5554 u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2689 u36 36) u56 56),Z6614,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z3923,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z5013,Z1129,Z1129⟩,⟨(R Z2131 u107 107),(R Z5791 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2955 121),(R Z6858 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4231,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u91 Z1384 91),(R Z5152 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2351 62),Z6046,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3318,Z7079,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3568,(R Z7568 u28 28),(R u65 Z25 65)⟩,⟨Z788,Z4562,Z788,Z788⟩,⟨(R Z1655 u128 128),(R Z5345 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2581,Z6378,Z2581,Z2581⟩⟩,⟨⟨(R Z296 u102 102),Z3776,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z974,Z4732,Z974,Z974⟩,⟨(R u117 Z1911 117),Z5586,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6694,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z447,(R Z4086 u107 107),Z447,Z447⟩,⟨(R u71 Z1169 71),Z5037,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z5823,Z2196,Z2196⟩,⟨(R u57 Z3019 57),Z6892,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z644,(R (R Z4279 u90 90) u107 107),Z644,Z644⟩,⟨Z1459,(R Z5177 u84 84),Z1459,Z1459⟩,⟨(R Z2396 u102 102),Z6102,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3359,Z7185,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R (R Z7743 u28 28) u104 104),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R Z4599 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z6446,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1056 117),Z4929,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z1950 38),Z5627,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6745,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4138 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u120 Z1217 120),(R Z5068 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5883,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6925,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4311 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1530 126),Z5225,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2441,Z6166,Z2441,Z2441⟩,⟨Z3427,(R Z7254 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3691,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,Z4646,Z864,Z864⟩,⟨Z1758,(R Z5417 u90 90),Z1758,Z1758⟩,⟨Z2656,(R Z6542 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),Z3874,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1098 u30 30),Z4966,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),Z5762,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2937 57),Z6803,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4171 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1280 121),(R Z5107 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2319,Z5994,Z2319,Z2319⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6998 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z705,Z4402,Z705,Z705⟩,⟨(R Z1579 u27 27),Z5275,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2475 u64 64),Z6234,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3470,Z7392,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,Z7519,(R u1 Z13 1)⟩,⟨(R u71 Z751 71),Z4462,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6334,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3738,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,Z4690,Z917,Z917⟩,⟨(R u100 Z1860 100),Z5561,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2695 100),Z6638,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u1 Z402 1),Z3971,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1139 7),Z5020,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R Z5797 u107 107),Z2151,Z2151⟩,⟨(R u121 Z2962 121),(R Z6875 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z615,Z4246,Z615,Z615⟩,⟨(R u91 Z1388 91),(R (R Z5158 u84 84) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u62 Z2360 62),(R Z6063 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3324,Z7104,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7594 u28 28),(R u65 Z29 65)⟩,⟨(R u76 Z795 76),Z4570,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1659,(R Z5351 u90 90),Z1659,Z1659⟩,⟨Z2586,Z6394,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z304 7),Z3783,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z982,(R Z4908 u84 84),Z982,Z982⟩,⟨(R u38 Z1927 38),Z5611,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u62 Z2790 62),Z6713,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z460,Z4099,Z460,Z460⟩,⟨(R u71 Z1175 71),Z5045,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z5831,Z2207,Z2207⟩,⟨(R u57 Z3030 57),(R Z6896 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z650,(R Z4285 u90 90),Z650,Z650⟩,⟨(R Z1471 u30 30),(R Z5186 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2407,Z6118,Z2407,Z2407⟩,⟨Z3378,Z7199,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R Z7751 u28 28),(R u65 Z63 65)⟩,⟨(R u1 Z827 1),(R Z4604 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,(R Z5392 u90 90),Z1712,Z1712⟩,⟨Z2637,(R Z6474 u104 104),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z325 71),Z3841,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u117 Z1067 117),Z4935,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1986 7),Z5638,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2860 120),Z6752,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4154 u84 84) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u120 Z1228 120),(R (R Z5075 u84 84) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2281 76),(R Z5915 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3120 u128 128),(R Z6936 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z683,Z4382,Z683,Z683⟩,⟨(R u126 Z1542 126),Z5233,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2450 u107 107),Z6182,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3443,(R Z7273 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,Z4650,Z875,Z875⟩,⟨Z1782,Z5515,Z1782,Z1782⟩,⟨Z2660,(R Z6555 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z341 7),Z3878,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,Z4972,Z1103,Z1103⟩,⟨(R (R Z2055 u36 36) u56 56),Z5768,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z2941 57),Z6815,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4184 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1312 u28 28),(R Z5113 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2325,(R Z6010 u104 104),Z2325,Z2325⟩,⟨(R Z3233 u64 64),Z7031,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4418,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1583,(R Z5280 u107 107),Z1583,Z1583⟩,⟨(R Z2480 u64 64),(R Z6254 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3498,(R Z7434 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R Z7527 u28 28),(R u1 Z17 1)⟩,⟨Z773,Z4467,Z773,Z773⟩,⟨Z1633,(R Z5332 u90 90),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6350,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨(R Z941 u27 27),Z4702,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5567,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u120 (R u100 Z2704 100) 120),Z6666,(R u120 (R u100 Z2704 100) 120),(R u120 (R u100 Z2704 100) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4057 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z5024 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,(R Z5805 u107 107),Z2162,Z2162⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6884,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z625,(R Z4258 u90 90),Z625,Z625⟩,⟨(R u91 Z1392 91),(R (R Z5164 u84 84) u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u62 Z2367 62),Z6074,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3333,(R Z7147 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7628,(R u65 Z33 65)⟩,⟨Z799,Z4584,Z799,Z799⟩,⟨(R u1 Z1674 1),(R Z5376 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2608 u118 118),(R Z6410 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z309 7),Z3799,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z992 u28 28),(R Z4914 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u38 Z1936 38),(R Z5617 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2843,Z6723,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z467 76),Z4115,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1196,Z5056,Z1196,Z1196⟩,⟨Z2214,Z5842,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6900,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z654,(R Z4290 u90 90),Z654,Z654⟩,⟨Z1481,(R (R Z5199 u90 90) u107 107),Z1481,Z1481⟩,⟨Z2413,Z6134,Z2413,Z2413⟩,⟨Z3386,(R Z7217 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7766 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R Z4618 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,(R Z5398 u90 90),Z1732,Z1732⟩,⟨Z2644,(R Z6494 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z329 71),Z3860,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1080,(R Z4942 u90 90),Z1080,Z1080⟩,⟨(R u7 Z1993 7),Z5652,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2865 117),Z6764,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4159 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1244 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5966,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z692,Z4390,Z692,Z692⟩,⟨Z1555,Z5239,Z1555,Z1555⟩,⟨Z2454,Z6202,Z2454,Z2454⟩,⟨Z3449,Z7287,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3715,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z882,Z4665,Z882,Z882⟩,⟨(R Z1790 u36 36),Z5544,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2664,Z6570,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z361 71),Z3882,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z4978,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z5774,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),(R Z6841 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4199,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u91 Z1370 91),(R Z5119 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2334,Z6026,Z2334,Z2334⟩,⟨Z3255,Z7059,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z722 7),Z4431,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1588,Z5286,Z1588,Z1588⟩,⟨(R (R Z2501 u104 104) u128 128),Z6270,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3505,(R Z7452 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7554,(R u65 Z21 65)⟩,⟨(R Z780 u12 12),(R Z4556 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1643,(R Z5339 u90 90),Z1643,Z1643⟩,⟨Z2570,(R Z6363 u28 28),Z2570,Z2570⟩⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,⟨(R u91 Z958 91),Z4707,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,Z5575,Z1871,Z1871⟩,⟨(R u117 Z2761 117),(R Z6682 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4067,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z5031,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2186,(R Z5816 u107 107),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z631,(R Z4264 u90 90),Z631,Z631⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5171 u84 84),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u126 Z2384 126),Z6086,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,(R Z7158 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z7727,(R u1 Z37 1)⟩,⟨(R u76 Z803 76),(R Z4592 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1694 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2616,(R Z6430 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1046 u53 53),(R Z4920 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u38 Z1945 38),(R Z5623 u107 107),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2851 u53 53),Z6732,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4126 u84 84) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1206 u56 56),(R Z5063 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨Z3071,Z6919,Z3071,Z3071⟩⟩,⟨⟨Z674,(R Z4306 u90 90),Z674,Z674⟩,⟨(R Z1496 u125 125),(R Z5203 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2430,(R Z6150 u104 104),Z2430,Z2430⟩,⟨Z3415,Z7235,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,Z7830,(R u65 Z71 65)⟩,⟨(R u65 Z853 65),Z4628,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R Z5406 u90 90),Z1746,Z1746⟩,⟨Z2649,Z6522,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z333 71),Z3864,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1089,(R Z4946 u90 90),Z1089,Z1089⟩,⟨(R u71 Z2016 71),(R Z5756 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6790,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4166 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5087 u84 84) u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2299,Z5978,Z2299,Z2299⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6993 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z701,Z4396,Z701,Z701⟩,⟨Z1563,(R Z5268 u107 107),Z1563,Z1563⟩,⟨Z2461,Z6218,Z2461,Z2461⟩,⟨Z3455,Z7300,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3722,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z887,Z4671,Z887,Z887⟩,⟨(R u100 Z1846 100),Z5550,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2670,Z6590,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z366 71),Z3899,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1125 u118 118),Z4984,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),Z5782,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),Z6849,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4222,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u91 Z1375 91),(R Z5126 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2344 u125 125),Z6034,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7072 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4436 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u91 Z1592 91),Z5292,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6298,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3519,(R Z7491 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,Z7513,(R u1 Z6 1)⟩,⟨(R u71 Z746 71),Z4447,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z5302,Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6322,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z913 u84 84),Z4686,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1854 100),(R Z5557 u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2691 u36 36) u56 56),Z6622,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3939 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z5014,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z5794 u107 107),Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z6864 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4232,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u91 Z1385 91),(R Z5155 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u62 Z2354 62),Z6050,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3319,(R Z7085 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3569,(R Z7578 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z790 76),Z4563,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1656 u128 128),(R Z5346 u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2582,(R Z6382 u104 104),Z2582,Z2582⟩⟩,⟨⟨(R Z297 u102 102),Z3778,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z976,(R Z4904 u84 84),Z976,Z976⟩,⟨(R u117 Z1914 117),(R Z5608 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6698,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z450,(R Z4088 u107 107),Z450,Z450⟩,⟨(R u71 Z1171 71),Z5040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z5826,Z2198,Z2198⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z646,(R (R Z4280 u90 90) u107 107),Z646,Z646⟩,⟨Z1461,(R Z5181 u84 84),Z1461,Z1461⟩,⟨Z2401,Z6106,Z2401,Z2401⟩,⟨Z3372,Z7189,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R Z7746 u28 28),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),(R Z4600 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R (R Z5389 u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z6454 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1058 117),Z4930,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z5630,Z1977,Z1977⟩,⟨(R u120 Z2856 120),Z6746,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4139 u84 84),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1222,(R Z5071 u84 84),Z1222,Z1222⟩,⟨(R (R Z2267 u12 12) u36 36),Z5891,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3107,(R Z6927 u104 104),Z3107,Z3107⟩⟩,⟨⟨Z680,(R Z4312 u90 90),Z680,Z680⟩,⟨(R u126 Z1535 126),(R Z5226 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2443,Z6170,Z2443,Z2443⟩,⟨Z3428,Z7262,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3692,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z866,Z4647,Z866,Z866⟩,⟨(R Z1763 u102 102),Z5511,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2657,(R Z6546 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1100 u30 30),Z4969,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2023 71),Z5763,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2938 57),(R Z6808 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4172 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1296,(R Z5108 u84 84),Z1296,Z1296⟩,⟨Z2320,Z5998,Z2320,Z2320⟩,⟨Z3211,(R Z6999 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z707 7),Z4403,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1580 91),Z5276,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2477 u64 64),Z6238,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,(R Z7413 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3533,(R Z7523 u28 28),(R u1 Z14 1)⟩,⟨Z754,Z4463,Z754,Z754⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5327 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6338,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3739,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z924,Z4691,Z924,Z924⟩,⟨(R u100 Z1864 100),Z5564,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u120 Z2697 120),Z6642,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4050 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1141 7),(R Z5021 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,(R Z5800 u107 107),Z2157,Z2157⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z618,Z4247,Z618,Z618⟩,⟨(R u91 Z1389 91),(R (R Z5159 u84 84) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6066,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3326,Z7115,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z7602,(R u65 Z30 65)⟩,⟨(R u76 Z796 76),Z4571,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1663 1),(R (R Z5373 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6398,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z305 7),Z3789,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z983,(R Z4911 u84 84),Z983,Z983⟩,⟨(R u38 Z1928 38),Z5612,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6715,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R Z461 u12 12),Z4100,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1182,Z5046,Z1182,Z1182⟩,⟨Z2208,Z5837,Z2208,Z2208⟩,⟨(R u57 Z3032 57),Z6897,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z651,(R Z4286 u90 90),Z651,Z651⟩,⟨(R Z1472 u30 30),(R Z5192 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2408,Z6122,Z2408,Z2408⟩,⟨Z3382,Z7200,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R (R Z7754 u28 28) u104 104),(R u65 Z64 65)⟩,⟨(R u1 Z828 1),(R Z4614 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1718 38),(R Z5395 u90 90),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2640,Z6478,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z326 71),Z3854,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1070,Z4936,Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z5641,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2862 117),Z6757,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4155 u84 84) u107 107),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1229 u84 84),(R (R Z5078 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5954,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R Z3123 u128 128),Z6937,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z684,Z4383,Z684,Z684⟩,⟨(R u126 Z1546 126),Z5234,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2451,Z6186,Z2451,Z2451⟩,⟨Z3445,Z7275,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z877,Z4651,Z877,Z877⟩,⟨(R Z1787 u36 36),Z5519,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2661,(R Z6558 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z342 7),Z3879,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1104,Z4973,Z1104,Z1104⟩,⟨Z2083,Z5769,Z2083,Z2083⟩,⟨(R u57 Z2942 57),Z6826,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4186 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5114 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2326,Z6014,Z2326,Z2326⟩,⟨(R Z3234 u64 64),Z7050,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4419,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1584 91),(R Z5283 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2484,Z6258,Z2484,Z2484⟩,⟨Z3500,(R Z7446 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z7528 u28 28),(R u1 Z18 1)⟩,⟨Z774,(R Z4553 u107 107),Z774,Z774⟩,⟨Z1637,(R Z5333 u90 90),Z1637,Z1637⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6354,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u38 Z267 38),Z3758,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z942 u27 27),Z4703,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u100 Z1868 100),Z5570,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u120 (R u100 Z2709 100) 120),Z6670,(R u120 (R u100 Z2709 100) 120),(R u120 (R u100 Z2709 100) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4058 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R Z5027 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,(R Z5806 u107 107),Z2175,Z2175⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6885,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z626,(R Z4259 u90 90),Z626,Z626⟩,⟨(R u91 Z1393 91),(R Z5165 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6075,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3337,Z7149,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3610,Z7630,(R u65 Z34 65)⟩,⟨Z800,Z4586,Z800,Z800⟩,⟨Z1680,(R Z5377 u90 90),Z1680,Z1680⟩,⟨(R Z2611 u118 118),Z6418,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z312 7),Z3800,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z995 u28 28),(R Z4915 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u38 Z1937 38),(R Z5618 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6725,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z470 76),Z4116,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1199,(R (R Z5057 u84 84) u90 90),Z1199,Z1199⟩,⟨Z2215,Z5845,Z2215,Z2215⟩,⟨(R u121 Z3055 121),Z6909,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z656,(R Z4291 u90 90),Z656,Z656⟩,⟨Z1485,(R Z5200 u90 90),Z1485,Z1485⟩,⟨Z2415,Z6138,Z2415,Z2415⟩,⟨Z3388,(R Z7222 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R Z7818 u104 104),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R Z4619 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1736 u36 36),(R Z5401 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,Z6506,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R (R Z4943 u90 90) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5753 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2911 120),Z6780,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4162 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1245 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2287 76),Z5970,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 Z3181 62),Z6955,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z693,Z4391,Z693,Z693⟩,⟨Z1556,Z5240,Z1556,Z1556⟩,⟨Z2455,Z6206,Z2455,Z2455⟩,⟨Z3451,Z7294,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3716,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z883,Z4666,Z883,Z883⟩,⟨Z1791,Z5545,Z1791,Z1791⟩,⟨Z2665,Z6578,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z362 71),Z3883,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1113,Z4981,Z1113,Z1113⟩,⟨(R u57 Z2097 57),Z5777,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2946 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4203,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u91 Z1372 91),(R Z5121 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2336,Z6029,Z2336,Z2336⟩,⟨Z3256,Z7061,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z723 7),Z4432,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1589,Z5287,Z1589,Z1589⟩,⟨(R Z2503 u128 128),(R Z6274 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3506,Z7458,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R Z7558 u104 104),(R u65 Z22 65)⟩,⟨(R Z783 u12 12),Z4559,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1646,(R Z5342 u90 90),Z1646,Z1646⟩,⟨Z2573,Z6366,Z2573,Z2573⟩⟩,⟨⟨Z290,Z3763,Z290,Z290⟩,⟨(R Z966 u84 84),Z4729,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1873 38),Z5576,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u117 Z2764 117),(R Z6686 u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z436,Z4071,Z436,Z436⟩,⟨(R u71 Z1163 71),Z5034,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,Z5817,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6889,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z632,(R Z4274 u90 90),Z632,Z632⟩,⟨(R u76 Z1439 76),(R Z5172 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2386 126),Z6087,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,Z7167,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R (R Z7736 u28 28) u104 104),(R u1 Z38 1)⟩,⟨Z804,(R Z4594 u107 107),Z804,Z804⟩,⟨(R u65 Z1695 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,Z6434,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1049 u53 53),(R Z4921 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u38 Z1946 38),(R Z5624 u107 107),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6733,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z484,(R (R Z4127 u84 84) u90 90),Z484,Z484⟩,⟨(R Z1207 u56 56),(R Z5065 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2248,Z5856,Z2248,Z2248⟩,⟨(R Z3092 u64 64),Z6920,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4307 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1497 u125 125),(R Z5206 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2431,Z6154,Z2431,Z2431⟩,⟨Z3422,(R Z7250 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z87,Z3679,Z7831,Z87⟩,⟨(R u65 Z854 65),Z4631,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1752 100),(R Z5407 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2651,Z6526,Z2651,Z2651⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨Z1092,(R Z4947 u90 90),Z1092,Z1092⟩,⟨(R u71 Z2018 71),(R Z5759 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6796 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4167 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5102 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2310,Z5982,Z2310,Z2310⟩,⟨(R u126 Z3205 126),(R Z6995 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z702,Z4398,Z702,Z702⟩,⟨Z1569,Z5269,Z1569,Z1569⟩,⟨Z2463,Z6222,Z2463,Z2463⟩,⟨Z3456,(R Z7302 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3725,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z897,Z4674,Z897,Z897⟩,⟨(R u100 Z1847 100),(R Z5551 u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2675,Z6602,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z368 71),(R Z3903 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1126 u118 118),Z4985,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2119 121),Z5788,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),Z6853,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4223,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u91 Z1376 91),(R (R Z5148 u84 84) u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2345 u125 125),Z6038,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7073,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4439,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1594,Z5296,Z1594,Z1594⟩,⟨Z2507,Z6302,Z2507,Z2507⟩,⟨Z3521,Z7497,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42135 ok42135)
