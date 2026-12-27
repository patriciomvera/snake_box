import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s12440 : Store4 := (node (node (node (node (node (lf 548875) (lf 1613893) (lf 3375425) (lf 119853881786458)) (node (lf 7600842271574581133446) (lf 14564352199) (lf 100064618266635) (lf 891787498379329544)) (node (lf 123705863905425) (lf 195719848542276) (lf 15436284006) (lf 7453250302382673575962)) (node (lf 35737416605737) (lf 17114775742) (lf 105565330604086) (lf 91266847735846))) (node (node (lf 13221601413) (lf 40136939708425) (lf 3195211) (lf 6051207670890045292552)) (node (lf 10403111059) (lf 15101272217) (lf 327691) (lf 7305604284502109274124)) (node (lf 55528357437477) (lf 13355992207350703931434) (lf 100062269456424) (lf 747685504442744864)) (node (lf 105015777091735) (lf 3178765) (lf 109964048269376) (lf 105015777091735))) (node (node (lf 684626317392527492) (lf 14564270217) (lf 3424613) (lf 7305631303900850290696)) (node (lf 119309428072601) (lf 6510321755) (lf 1008911876090232843) (lf 7969741114352389636108)) (node (lf 22542605918217) (lf 13651140118577370775602) (lf 819240) (lf 882806693040783396)) (node (lf 12013887643) (lf 3195163) (lf 123158724870216) (lf 12013887643))) (node (node (lf 9664831626) (lf 5302214727) (lf 3408249) (lf 765686706665242632)) (node (lf 2080595991) (lf 9371954918371161129118) (lf 16643981323) (lf 765694403246637078)) (node (lf 1351104630041640972) (lf 17114783927) (lf 1035927976698888236) (lf 91266847473702)) (node (lf 1441187619047604256) (lf 3457325) (lf 139652607492186) (lf 1441187619047604256)))) (node (node (node (lf 1335429) (lf 109964384813188) (lf 3506497) (lf 82471626866710)) (node (lf 3288473613) (lf 14564253847) (lf 105563317338119) (lf 74774173319176)) (node (lf 1008911880453079184) (lf 1892455) (lf 1035947771264024666) (lf 909811792090628122)) (node (lf 1466419) (lf 3227907) (lf 12214435894) (lf 118753162035248))) (node (node (lf 319495) (lf 48933703852101) (lf 3211601) (lf 7453160220494521352200)) (node (lf 1252030385236402182) (lf 136904298930377) (lf 105557411594251) (lf 6051252709085342334988)) (node (lf 1351842) (lf 69826438291503) (lf 1008911876090232872) (lf 7305793446681575456800)) (node (lf 9076653868811560468630) (lf 3326221) (lf 119859653066816) (lf 9076653868811560468630))) (node (node (lf 900803498022609030) (lf 99740291179273090748661770) (lf 3408231) (lf 7305649318299359805448)) (node (lf 972878685320454280) (lf 794717) (lf 105562176831552) (lf 891789696731316236)) (node (lf 1333088032240467976) (lf 1728691) (lf 17046683688) (lf 101166076510244)) (node (lf 69823350956087) (lf 3244321) (lf 14630469708) (lf 69823350956087))) (node (node (lf 385035) (lf 7449862223) (lf 3375485) (lf 101164196954120)) (node (lf 6375858207) (lf 53332287299617) (lf 1245224) (lf 6051252716781923729434)) (node (lf 3288719399) (lf 25233924184) (lf 6711509036) (lf 909828290939273254)) (node (lf 106115624272032) (lf 3309873) (lf 136354475212896) (lf 106115624272032)))) (node (node (node (lf 1597575) (lf 56629748359235) (lf 3195205) (lf 5534653800828964536328)) (node (lf 5435957257) (lf 1108007568621060246) (lf 109961363914763) (lf 7305586270103599759372)) (node (lf 2886000675) (lf 15504007367) (lf 360488) (lf 909811792493494298)) (node (lf 1466515) (lf 3449251) (lf 123157516910646) (lf 891820483728162884))) (node (node (lf 1368199) (lf 13490512069) (lf 3342675) (lf 6125012661583527231496)) (node (lf 10671562903) (lf 51133398212635) (lf 864791188308672523) (lf 6272631652368769122316)) (node (lf 56628540153895) (lf 110621361574202983892762670) (lf 13422362664) (lf 747687703466000420)) (node (lf 136902151184537) (lf 3293455) (lf 12885770304) (lf 136902151184537))) (node (node (lf 614411) (lf 44535388921925) (lf 3285391) (lf 738665113061720072)) (node (lf 221197) (lf 12913153249393756454942) (lf 13422362635) (lf 693636809208578070)) (node (lf 10994736874783114616842) (lf 8121147447) (lf 1144034160575987752) (lf 891802891542118436)) (node (lf 17114325175) (lf 3408169) (lf 868428) (lf 17114325175))) (node (node (lf 81605370723245044590002182) (lf 53331750412361) (lf 3473789) (lf 74774173057032)) (node (lf 14966595743) (lf 123710025179297) (lf 12215058486) (lf 7969732114849716273178)) (node (lf 4228243499) (lf 1007723) (lf 15435874348) (lf 101166210727974)) (node (lf 5033730115) (lf 3473717) (lf 16643981412) (lf 5033730115)))) (node (node (node (lf 9463472261) (lf 8486430125394151096454) (lf 3227975) (lf 7305541231908302716936)) (node (lf 9731940489) (lf 1777753) (lf 105562176487464) (lf 6051225687487578062860)) (node (lf 15235063971) (lf 1892553) (lf 100060658843688) (lf 828752502127362080)) (node (lf 11437512784544503578662) (lf 3227913) (lf 139650191573046) (lf 118754638495824))) (node (node (lf 1188989885118226438) (lf 13490512009) (lf 3318163) (lf 7453178234893030866952)) (node (lf 101715631349911) (lf 122610245066907) (lf 100064618643510) (lf 738667312084975628)) (node (lf 1035923583015338118) (lf 974899) (lf 126450682921000) (lf 891802890870849572)) (node (lf 136352328261784) (lf 3227927) (lf 1035933474257403968) (lf 136352328261784))) (node (node (lf 1663115) (lf 5436465227) (lf 3359091) (lf 7305658325498614562824)) (node (lf 2214846491) (lf 140202833862863) (lf 15033491552) (lf 738672805482364950)) (node (lf 26941055131661) (lf 2040055) (lf 100060658843692) (lf 101166210220070)) (node (lf 1581121) (lf 3195179) (lf 126450951569484) (lf 1581121))) (node (node (lf 1433745) (lf 12396576851988690042896) (lf 3383707) (lf 7305766411889671651336)) (node (lf 1318945) (lf 6913040483) (lf 13423018056) (lf 747682205907861530)) (node (lf 7449600047) (lf 69826438225983) (lf 123152013983788) (lf 7969885243834116915238)) (node (lf 13624713411) (lf 3424567) (lf 16643981418) (lf 13624713411))))) (node (node (node (node (lf 1161964990027087878) (lf 55530505183301) (lf 3408193) (lf 1117012562409193562)) (node (lf 1187857) (lf 14967054535) (lf 10201653288) (lf 7969885227341442498568)) (node (lf 123708011454617) (lf 195719848542244) (lf 16644243576) (lf 765696604417376282)) (node (lf 26941055115281) (lf 140204243140798) (lf 8043645207327418089526) (lf 93463857463338))) (node (node (lf 13221798021) (lf 48933703852103) (lf 3244363) (lf 675614714117668872)) (node (lf 12013723795) (lf 16711885001) (lf 6711214091) (lf 7453178237092054122508)) (node (lf 6778331173) (lf 69826438324327) (lf 1035927976698888232) (lf 7305676353091263610912)) (node (lf 105015642841239) (lf 3195149) (lf 105559827775552) (lf 105015642841239))) (node (node (lf 7379382255801213173892) (lf 972888033719779464) (lf 3457381) (lf 720650712538939400)) (node (lf 972878685320454294) (lf 6241869901) (lf 105562176782400) (lf 765688905688498188)) (node (lf 26940786663433) (lf 2023635) (lf 15435874344) (lf 891813892295540772)) (node (lf 12752142506) (lf 3440925) (lf 13422592072) (lf 12752142506))) (node (node (lf 139275) (lf 6375989323) (lf 3449251) (lf 7453250292487068925960)) (node (lf 4228112411) (lf 1843297) (lf 17046757502) (lf 882787994900496406)) (node (lf 1351106279510409228) (lf 2023607) (lf 12885426220) (lf 855785095410728998)) (node (lf 175926222913568) (lf 3522861) (lf 15033204832) (lf 175926222913568)))) (node (node (node (lf 1597573) (lf 109964384813188) (lf 3522881) (lf 101166076616740)) (node (lf 5435957261) (lf 14966907031) (lf 105563317919808) (lf 6124994649384040972300)) (node (lf 2617548835) (lf 65428391780423) (lf 1035951069798908000) (lf 84667764441114)) (node (lf 450611) (lf 3252619) (lf 1008906378532192310) (lf 891820490707484740))) (node (node (lf 581639) (lf 44535120437257) (lf 3244369) (lf 675614716265152520)) (node (lf 152834129715206) (lf 123709622395033) (lf 109960223064108) (lf 7305631306099873546252)) (node (lf 11074289796) (lf 13503516619794991923246) (lf 105559827677224) (lf 747687701318516772)) (node (lf 106115288719513) (lf 3162383) (lf 123158187999296) (lf 106115288719513))) (node (node (lf 106507) (lf 113263322349706) (lf 3457383) (lf 7453223270889304653832)) (node (lf 1270064574955216906) (lf 761933) (lf 1116998269764829248) (lf 76971183046668)) (node (lf 1333091880732491784) (lf 135255098540210) (lf 1008926169741606952) (lf 7305793448880598712356)) (node (lf 11732696719620923834398) (lf 3277089) (lf 15033172044) (lf 11732696719620923834398))) (node (node (lf 647179) (lf 13893198023) (lf 3391869) (lf 891787497708060680)) (node (lf 10805829787) (lf 12986944728738600517664) (lf 119856968712232) (lf 7231844337501482516506)) (node (lf 4228259887) (lf 16711884985) (lf 126450682921004) (lf 101166210482214)) (node (lf 106115624272032) (lf 3375413) (lf 139653010145376) (lf 106115624272032)))) (node (node (node (lf 1597579) (lf 12027628456416746422278) (lf 3227973) (lf 5682227753418909384712)) (node (lf 3288604689) (lf 1108004269683425430) (lf 1245319) (lf 7453160222693544607756)) (node (lf 11208532131) (lf 16577781959) (lf 119852807585832) (lf 7969903251635556663322)) (node (lf 20669939748) (lf 3547567) (lf 12214632502) (lf 7969885260326791331908))) (node (node (lf 1630343) (lf 110514274869385) (lf 3342681) (lf 6272586614173472079880)) (node (lf 12282175639) (lf 52232909840411) (lf 900819990092513334) (lf 828752500785184780)) (node (lf 56628540203047) (lf 1007735) (lf 1117002666804314152) (lf 7969741127546529169444)) (node (lf 105565532897432) (lf 3326223) (lf 136352327729216) (lf 105565532897432))) (node (node (lf 1155211) (lf 44535388921869) (lf 3309935) (lf 747672308155727880)) (node (lf 270349) (lf 15101321435) (lf 1008916274136809479) (lf 7453178242589612261398)) (node (lf 10994736874783047434250) (lf 8523800631) (lf 123152013983784) (lf 7969885242734605287460)) (node (lf 17114325167) (lf 3457321) (lf 16643981388) (lf 17114325167))) (node (node (lf 1187979) (lf 53331750395977) (lf 3506557) (lf 882806691161735176)) (node (lf 14966579355) (lf 15101313240) (lf 12886147136) (lf 747682203760377882)) (node (lf 7449468971) (lf 1007707) (lf 868396) (lf 882796791798988838)) (node (lf 5570601027) (lf 3522869) (lf 17046683748) (lf 5570601027)))) (node (node (node (lf 11074084997) (lf 1646665) (lf 3260743) (lf 630578719991365640)) (node (lf 10805715085) (lf 66526963769417) (lf 105557411561483) (lf 6125012663782550487052)) (node (lf 11476983971) (lf 2040009) (lf 12214255656) (lf 738678305187987488)) (node (lf 11437512784544503578646) (lf 3260681) (lf 8486484158687564480566) (lf 11437512784544503578646))) (node (node (lf 9740205152083120300038) (lf 14564270277) (lf 3490145) (lf 693629114774667272)) (node (lf 119307817394327) (lf 122610245001371) (lf 900825483422728199) (lf 828753600296828940)) (node (lf 1035927981531652230) (lf 1007715) (lf 136347495530536) (lf 909817289648767012)) (node (lf 12819259563) (lf 3277079) (lf 1035933474525855808) (lf 12819259563))) (node (node (lf 5167751181) (lf 5436465223) (lf 3391859) (lf 7453232278088559411208)) (node (lf 2214846487) (lf 17114587355) (lf 15436144742) (lf 828752501456273430)) (node (lf 24741897609229) (lf 16712130743) (lf 12214255660) (lf 909818389160394790)) (node (lf 35738356162593) (lf 3244331) (lf 14630551642) (lf 35738356162593))) (node (node (lf 1695889) (lf 12396644407632502259728) (lf 3408255) (lf 7305793433487435923464)) (node (lf 6510092321) (lf 7181475939) (lf 1144024266716463176) (lf 7969741122048971030554)) (node (lf 11745452199) (lf 14093884496544902529086) (lf 1035951066443415596) (lf 909818389563260966)) (node (lf 13624729795) (lf 3522871) (lf 139654620758136) (lf 13624729795))))) (node (node (node (node (lf 1106053) (lf 1459208065542299714) (lf 3440961) (lf 1117012562409242714)) (node (lf 1140957193) (lf 14967054487) (lf 10200875019) (lf 8191246156226359771144)) (node (lf 864779649745617040) (lf 1603336999258325028) (lf 17046896766) (lf 7969759136447480545306)) (node (lf 35737416605713) (lf 3162371) (lf 864791190724673590) (lf 107757508788272))) (node (node (lf 73735) (lf 44535120453641) (lf 3490125) (lf 7231799291609604079624)) (node (lf 12013756563) (lf 14564270233) (lf 126452897726504) (lf 693631313797922828)) (node (lf 6778363941) (lf 61030076833839) (lf 105558217064488) (lf 891800691847594016)) (node (lf 9076653869361651925158) (lf 3244301) (lf 1035933474257207360) (lf 9076653869361651925158))) (node (node (lf 900799099506311300) (lf 58829979623499) (lf 3506533) (lf 828752500516749320)) (node (lf 972878684850667656) (lf 761947) (lf 105559827677195) (lf 765688907835981836)) (node (lf 26940786647049) (lf 2023603) (lf 868392) (lf 909828290805055524)) (node (lf 12752142490) (lf 3473693) (lf 13422641224) (lf 12752142490))) (node (node (lf 253969) (lf 7449731147) (lf 3187075) (lf 765686708812726280)) (node (lf 4228112407) (lf 53332690018385) (lf 126452897726564) (lf 82468741185558)) (node (lf 1433647) (lf 2039929) (lf 105559827677228) (lf 882806693175001126)) (node (lf 106115691389089) (lf 3211569) (lf 126458870415456) (lf 106115691389089)))) (node (node (node (lf 1204359) (lf 13222035588) (lf 3547567) (lf 101166210834470)) (node (lf 2214731785) (lf 1108007568621060294) (lf 105563317338123) (lf 6272568601973985820684)) (node (lf 2885984291) (lf 61029808136231) (lf 100059182366760) (lf 972862187813339162)) (node (lf 1499315) (lf 3318163) (lf 100062269636662) (lf 107764488208452))) (node (node (lf 1122439) (lf 48933166948361) (lf 3293521) (lf 675614718278418440)) (node (lf 1252030385236402182) (lf 136904298930329) (lf 123151745122315) (lf 720652911562194956)) (node (lf 11074289796) (lf 13503584176538449985582) (lf 105560230330408) (lf 828753601907441700)) (node (lf 136902151184567) (lf 3244303) (lf 12885721152) (lf 136902151184567))) (node (node (lf 221195) (lf 119860593516682) (lf 3391851) (lf 738665111048454152)) (node (lf 981871590588432522) (lf 1826911) (lf 1144019867529101376) (lf 972854491231944716)) (node (lf 10994466657705893576714) (lf 8523817079) (lf 1035947767908483112) (lf 882795692287361060)) (node (lf 12953575607) (lf 3162407) (lf 819276) (lf 12953575607))) (node (node (lf 385055) (lf 14966972619) (lf 3416479) (lf 909801896485978120)) (node (lf 10805829783) (lf 12986944728738600452128) (lf 1245228) (lf 7305631313796454940698)) (node (lf 7449485359) (lf 136905708208312) (lf 15033172012) (lf 972878685722574886)) (node (lf 1597507) (lf 3391797) (lf 15435874404) (lf 1597507)))) (node (node (node (lf 1597587) (lf 12027736546106338197510) (lf 3162439) (lf 630578717843881992)) (node (lf 5436088337) (lf 1108007568620961942) (lf 1245195) (lf 675616915288408076)) (node (lf 11476967587) (lf 15503777959) (lf 123151745122344) (lf 909811794506760218)) (node (lf 1499191) (lf 3178761) (lf 12214681654) (lf 972885277557784644))) (node (node (lf 1122313) (lf 14564270279) (lf 3359067) (lf 693629112627183624)) (node (lf 6715326495144419672198) (lf 50033349713947) (lf 12214919222) (lf 7305649320498383061004)) (node (lf 88859811084653856798556166) (lf 974947) (lf 622632) (lf 7453250307880231714852)) (node (lf 136352328261814) (lf 3162391) (lf 8486484164185122619456) (lf 136352328261814))) (node (node (lf 1269899) (lf 44535388872717) (lf 3342703) (lf 828753600028393480)) (node (lf 6241394701) (lf 140202833862875) (lf 109960223293512) (lf 693636811356061718)) (node (lf 95668988559498) (lf 7986798647) (lf 1117015860944044072) (lf 972867685371740196)) (node (lf 17114325151) (lf 3522857) (lf 1117015860944044108) (lf 17114325151))) (node (node (lf 1187975) (lf 53331750363153) (lf 3539325) (lf 891813890416492552)) (node (lf 14966579351) (lf 123709958062240) (lf 981890282084319296) (lf 828753601236353050)) (node (lf 4228243495) (lf 25502367836) (lf 16643981356) (lf 7969876236634862157862)) (node (lf 5033746499) (lf 3359031) (lf 136354877866086) (lf 5033746499)))) (node (node (node (lf 13221568645) (lf 44535120453701) (lf 3342663) (lf 630578722004631560)) (node (lf 10805715081) (lf 189122443157576) (lf 109960223064104) (lf 6272586616372495335436)) (node (lf 6778298403) (lf 16644882632) (lf 981884780365135912) (lf 828753601639006240)) (node (lf 11437512780695877238806) (lf 3293449) (lf 1008906378800791606) (lf 11437512780695877238806))) (node (node (lf 1188989886728839174) (lf 119310502109321) (lf 3514795) (lf 693629116787933192)) (node (lf 101715631349897) (lf 122060489244874) (lf 900825487650652224) (lf 7305658327697637818380)) (node (lf 8486322024707295297670) (lf 1007667) (lf 14630469672) (lf 90165322580004)) (node (lf 12819259547) (lf 3293463) (lf 13422395464) (lf 12819259547))) (node (node (lf 9887797121270329483274) (lf 6376005711) (lf 3252619) (lf 747672310303211528)) (node (lf 4228128799) (lf 140202699612367) (lf 15435874315) (lf 747680004737122326)) (node (lf 26941055082509) (lf 17114783975) (lf 981884780365135916) (lf 91264834207782)) (node (lf 175926223028272) (lf 3309867) (lf 126458467762266) (lf 175926223028272))) (node (node (lf 1302663) (lf 185823505571906) (lf 3441023) (lf 882780299124572168)) (node (lf 10625756967207516225552) (lf 7181492323) (lf 14630977626) (lf 747682207921127450)) (node (lf 12819226795) (lf 14093884496544902398014) (lf 126450683117612) (lf 7969903258232626429990)) (node (lf 14161600707) (lf 3309887) (lf 1008926170010091610) (lf 14161600707))))) (node (node (node (node (lf 1204357) (lf 13423386818) (lf 3473729) (lf 1035951066443448416)) (node (lf 2214731789) (lf 16577667271) (lf 10200907787) (lf 972852292208951304)) (node (lf 1008894837821472912) (lf 195719848296484) (lf 119856968794202) (lf 765696606430642202)) (node (lf 11215841098488869093392) (lf 3195139) (lf 8486367065097252634678) (lf 111056043720752))) (node (node (lf 188423) (lf 48933166964745) (lf 3178833) (lf 7305586267904576503816)) (node (lf 14161240211) (lf 16711884953) (lf 100059182366731) (lf 693631315811188748)) (node (lf 11074289796) (lf 69826438291535) (lf 12885426216) (lf 7305766425083811184672)) (node (lf 9076626847213796245654) (lf 3293453) (lf 1116998268757835840) (lf 9076626847213796245654))) (node (node (lf 900803497552822404) (lf 99739700883462732043010058) (lf 3539301) (lf 7231862342004387381256)) (node (lf 7969822190145161576584) (lf 6510321741) (lf 1035933476472012864) (lf 765688909849247756)) (node (lf 1333091880732508196) (lf 1859763) (lf 16643981352) (lf 101166076264484)) (node (lf 1564735) (lf 3178785) (lf 136352864600136) (lf 1564735))) (node (node (lf 253963) (lf 6375989319) (lf 3219847) (lf 765686710825992200)) (node (lf 6375596055) (lf 53332689952801) (lf 10200907816) (lf 882787995705966614)) (node (lf 3288719403) (lf 25233924214) (lf 13422362668) (lf 891813892429758502)) (node (lf 12953567416) (lf 3244337) (lf 15033253984) (lf 12953567416)))) (node (node (node (lf 1335431) (lf 13423386756) (lf 3178821) (lf 107764488560708)) (node (lf 3288473609) (lf 999917878626533526) (lf 109961364430920) (lf 675616913140924428)) (node (lf 3422855203) (lf 13208400238163494748198) (lf 105557411594280) (lf 84669777707034)) (node (lf 1466531) (lf 3326211) (lf 119858981978166) (lf 108863999836230))) (node (node (lf 1237127) (lf 48933703852041) (lf 3342673) (lf 6051225685288554807304)) (node (lf 10268893331) (lf 1794139) (lf 6711246859) (lf 6125057699778824273932)) (node (lf 1351812) (lf 13503584176538181550126) (lf 1116998268757737512) (lf 7453232293481722200100)) (node (lf 136901614297241) (lf 3260687) (lf 126456722931776) (lf 136901614297241))) (node (node (lf 352267) (lf 981897982089117834) (lf 3162479) (lf 7969732104954111623176)) (node (lf 270363) (lf 69825498701855) (lf 13422878792) (lf 6272586621870053474326)) (node (lf 90068884478223274941366282) (lf 8121147495) (lf 1117012562409111592) (lf 7969876235535350530084)) (node (lf 17114341567) (lf 3309863) (lf 15435874380) (lf 17114341567))) (node (node (lf 647199) (lf 14966972615) (lf 3441021) (lf 972852292208689160)) (node (lf 12819112095) (lf 12986944727638820388896) (lf 119856968712236) (lf 828752501724708890)) (node (lf 3154468903) (lf 1040507) (lf 819244) (lf 999900283486847014)) (node (lf 4765294659) (lf 3424565) (lf 868452) (lf 4765294659)))) (node (node (node (lf 7158066364012550996100) (lf 15503794375) (lf 3211591) (lf 7231754255613330292744)) (node (lf 5436219409) (lf 1108007568218308758) (lf 2953117707) (lf 675616917301673996)) (node (lf 12013838499) (lf 2040039) (lf 126450682658856) (lf 84669777969178)) (node (lf 34638307581975) (lf 3211529) (lf 136351656640566) (lf 972886377069412422))) (node (node (lf 1188972292932182022) (lf 119310502125705) (lf 3277151) (lf 7305604282303086018568)) (node (lf 88520954929289) (lf 104576584825608357357961290) (lf 12214255627) (lf 7453223273088327909388)) (node (lf 819750800901554310) (lf 974931) (lf 6711509032) (lf 101166076002340)) (node (lf 136351858475160) (lf 3211543) (lf 1008911876358930496) (lf 136351858475160))) (node (node (lf 1400971) (lf 12249052440094493409292) (lf 3482023) (lf 7231871349203642138632)) (node (lf 1279072873855795212) (lf 17114603743) (lf 1035937874518523976) (lf 7305631311597431685142)) (node (lf 26941055131685) (lf 17114800375) (lf 126450683117608) (lf 828755801064947750)) (node (lf 9371810785588483047582) (lf 3162411) (lf 126450683117644) (lf 9371810785588483047582))) (node (node (lf 1302673) (lf 101553310987325458780586000) (lf 3359103) (lf 101164197216264)) (node (lf 14966841503) (lf 15101264032) (lf 1035933477612863552) (lf 7453232287984164061210)) (node (lf 7449468967) (lf 2089087) (lf 1035947767908483116) (lf 891803991053746214)) (node (lf 13356277955) (lf 3408183) (lf 139653412798566) (lf 13356277955)))) (node (node (node (lf 11074117765) (lf 48933166964805) (lf 3162443) (lf 5682272789415183171592)) (node (lf 87970662154376) (lf 16711950553) (lf 1105960) (lf 693631311650439180)) (node (lf 3020234789) (lf 61030076604459) (lf 1008906378532012072) (lf 7305658338692754096160)) (node (lf 105015777091751) (lf 3326217) (lf 1035927976699265078) (lf 105015777091751))) (node (node (lf 110511187435657) (lf 13490495625) (lf 3391845) (lf 7231844327605877866504)) (node (lf 119307817394313) (lf 999919527894007962) (lf 1008911876090232839) (lf 747674509326467084)) (node (lf 26940786663461) (lf 811059) (lf 15033172008) (lf 972867685371478052)) (node (lf 12819194011) (lf 3326231) (lf 119860189937736) (lf 12819194011))) (node (node (lf 79174300680324) (lf 7449747535) (lf 3375481) (lf 7969741112153366380552)) (node (lf 6375612447) (lf 17114587343) (lf 16644104312) (lf 828753600967917590)) (node (lf 11068262641749675245580) (lf 2089207) (lf 100062269456428) (lf 972868784883105830)) (node (lf 175926223028256) (lf 3326251) (lf 136354072559706) (lf 175926223028256))) (node (node (lf 1695879) (lf 1794259) (lf 3539327) (lf 7969876220142187741192)) (node (lf 106113677861009) (lf 6913024067) (lf 1245284) (lf 765696602269892634)) (node (lf 12819226791) (lf 17114775774) (lf 864791189114060854) (lf 972868784883367974)) (node (lf 15235342531) (lf 3350935) (lf 9150593986731289870426) (lf 15235342531))))))
set_option maxRecDepth 524288 in
private def p12440 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b0c09b86be87cb059c30986a50d4e1b0c12f8395083e0cb41efc31f0f5e1a8a0adc19502b61bc406886330c7a059c0ac825f0de60f7c1ec845107ca0cbc0c38309026204e431846f3829a044409b86308de3034431d415b82b6034438b87030de205b40ac811107fa1f1c0a646f1826e1be20adc6c3072a0e741cf83d7076a0e34217847700da038408986f1026e056a378c14308aa1c1c368c1590222053222ac455030e094c0ac87af0e01056e37e845504a61ebc37b41138e0a05640ad81870de2050c08986fa8d870ff401c8037045e08ac0a281370e661dd4198c023025904f6198813d0d9a034438643318c6a034430a413d866208bc01c8395027a1b0c06886fe86631b2c068870a827b1b4420f83b507ae11dc036806f01c21c3c3f3815306620444184813d0de51f9e18f87af0e11056e086815b02991f9604e80bf00851b4634780d10da1081e13582068fc71ed420241c3839a06340e1420f85f20c0a103c1fb0431002e103800b041d082601081f904111f860c581c903351f7e16d838282ab04540aa432180a2013c19047dd8592013402580fb01ad0c8617d83208fb7014c04d80808fb3008402f47d78122021404786ca8fab1f3c01c47a1801a033215cc2b9014d1dee00e87a081530394054446582de04441fe84650729116e047814302de044422d42bd845e1dea064c27f05a60af205ac0b5050a03223e9c08b04aa01720fec1ff03fa0d2a3e4c23104311ef612e843c8f670d7c16b838288eb08bc01c839f085e09ea239c0f501690b06160838e88e30ba413b446d83de084a235c3090431119e0c983ed0806077222ec45d072911961eb815288b7056422d4455811e08bc22a446381c211da22ec3b50155116e0a787c7006d0e9e1d3814e88af0dd420581de88ab097c13c445386be0b5c1bf429580960a52094c02902510c4e0198312889f02443e440ab81b602aa1bec36f06f900ee012803a806f009401b403d804a00f201cc02500710c861b8832080bb012c02e414f809e053a065c04d019509260288248842700ac10942158056085209ac0290269091e028824682a7013c0a9437b86de0dea0a8c04f02a10fe623183f88883118c220444b88da11aa1c4c45d071110f6232845a870b11941c2441f88ca113a206c465083d102e206840a87e710341f943e3881a0f8a1eac40d07a910ee21e843a884b10f4212444388ae112a1ffc457088509f61ff827c88a30ffc22a443387fe10ca217c3ff085d10e621c8452879711441e5438788ce0e1a208c46708210dd623a837488df11cc1ba446b88d60dd2218c47106e90e3e237837484fb10c413e4003871e000a1c4c38900050e1e1c38002870b0e14001404181320064020445980ae1eca09bc031026d092e02c824a827b00c409e4139806204e209dc0310275055602b8154843300cc10c40b5805e02d2021c02d00850126016804880bf014c02f406180a60182022c02d0089029e02a80a6819b0154066423d803a08f221bc3f107c3115c1f043fd811e1ef2054c029032e02a21d7c0f105e2041a168c43907f90ad618d81b480e301c41d78451086e0b4200dc02d00360112158c2b5056211623e8c3af00e10a5614a805c8f9f10541ca47cd882e10862338420849b016412643ab80e20eac23283950071093e02c824e8f97109c13d47c9845609da1e4c3c901f90ec603883b10872114c19747c787320f6a1d6c071075a0e6401d43b3876601c2055c0250155067e173819e8f8b0e64215445b875601c2094c12902690d06236845b068110760128141006d0f9e1cc83e6878f01c41e380fc8827117420943a187fe107214ac3a100e1067e038827b052a0eaa089c113033d0f761cc83a4829b013c0a641e38302078a1d4c42f07fe0ea21d3c3dd08720e9a1fdc46107f51f0e1b3837508c211b423547c187e20f4e22b83d28f7f0ec403847bb81321eea1ebc46507ad011e00d804687930f241ccc45d07311ef60148143006d11de01380aa815b009c056446988ee0d9a1d1c467074511661a0837508d211621ecc46707b10ee601483b887430eac23283a08f77014c3dd4419875a01c21f4c45d08310ee60888134871711741dc40ad80e20eb41c583b901590e361c683e8876b11941da47bb8032017a3d3c0270f4d11e603884790729067e0bf8031033e04da1e6c4650799010601680408783119c1e0441588ca10521e3c479078d1e9e03883ad07160ee4055444d80b21e9a1e7c38d079d04be236844c82530f3c038838d076100260948009025d11e623283aa87f70d341b3439387260fea23bc46107db11b41f6440186b606b41b6437d86a60df21fac40107df11e41fa439187de077c1c8840487d711dc23c83ea8f73062c09881988f6f0d5c1c047b588c60fba3d9c17b02a91ec61a981c9033107160e781c4808f00b412080468f5f016413581fb049d1eae3d582928f5b106c1ddc45107750c4e10c831106260d2a3d5c0f106be0b823d4c3750882118c2374119822e04641a547a784da093a076c09d01da02dc083423d813a00b405f823d00851e9603a807d02111e8e1ab836c8f4300b411f80448f3f09dc20a829588ca109a147c29506860a3a21ac37503ba11ac2368402856f0b0c1b98245056e0dd421a846988f211a23cec36706061e6e230843f88da10fa053c0a70199) (ReplayFast.packedGroup 6 0x1400783b9044a1de409684828773086c019802d00220014341821d041619fa0adc0c7054605440d7849f006600c4002800f02b60ee41128779025b05040968752877300c40168005001e197c096864f062e0f6a0adc031000a003c09683b90e660c6c09184d4818f127c063815b0925031e1ef8493005e00b40d787a5018d0f7e18d83de888b062c23343df87be0a8c019802d002200142228223045e08a4105867a888b12cc098831709ad109609184c287bf0c6c15184cf006600c40168223045e1962151c033006200b41ef8493035e0a8c24f84250cba1ddc113831b099d10ce018802d0cba1cc40a2875c884b109418b84da884b04c425a43b9862e0c6c1dc43db824612e409884e485470a8c1ed441f827e050433743e782e6064a1edc0310efe0014007812d062e00b41ed875502821a1a1edc3db0949061e1f3818687b700cc3cb830d0f3101fe03f807d006600bc1ed82e0883306c424944118636123a1f2c41104090f7e151815087b709fc14943d983920df40ee840b08fd0a8e1b582a2879f00c401781d1035306340d442a3854600cc018802d00220014007820b025a1e3c3b586770f1a1d1c110814109390f060a181410e6d0ee6259813109ad0e9e002800f02590e8e1cd8225007104a60b48128873b006404c8042871b0d841c0438b82da022420c4385804e039c3df436985761eba1aec09900890cb61ae837e86030bec18042ff84060c0216bc42508890afe1b1828c857b07240ef429d8caa1d9411087668367111c1ea8146832b1d5c3b4831f0ee106161ae83808307112c230836882fb0d443e1417b860605ce1ff83f082b706c40a8415784fe0b6c15f415380720f7402e415186b20db20a7c43f08960cec181414d86b20a9c1b6413982f6046c09c413d8a8214d41018530826f00a40858384822707dc3e4411181e20202077c79b06cd03863ea8212817306cc1b6401f83ca065400f81b2807b0acc123401f868a0d240f280ef032a02f406080b905220a4c1378033027a06f402b801f007a1ebc07081130c7218cc31e8173063e04dc0a6817f0c6218d4088808902b20e9c02e413784a618ea089c0d1003d038600f808501de0d141a480c101720a4c148826f006604f402b819503ca06f406880e1026e094c12c814d02ca05fc0a78395073a0e7c1eb838d085e04241718277045e044c386414f806e00e4117870d02861bea0a6c1e5069203041a280b902b60a4209bc0d1010a03bc0f2826f0066015c0de803d0f5e1c54389822f00720e741cf838d085e05443808173010a05fc37b870902861152070c19501820d241a280b905220a4c09e801f01a203bc0f2826f0066015c0de803d0f5e03bc08482d70e221c0c38b81d7063e05fc37c845b0e15032e21d846e807b03bc1d1401f868a0d2406080b905260a4409e819503ca02f417f8137009a0384196814d019600cc077826f0fb6059401e847707760e6c1df8433077a0f3c0a983fd003e1e240a78784807b024412c87a6803f007c0fb803301de09bc3ed816500ae1cf43c18141007a0ee410d846a82a700cc077826f0fb605fc0b284770716009c0a9876104ca1064048875c82a7023c3d3826504b21e020a7c22d0539032e0a683450692030405c8293032a0794148813d026e0bfc0708477076e0f0406582af017a0cb4077826f00661ebc3ed817f01c211dc1dd839b003e054c1fe814f0ef9054e3ad873b0f0e024420e414f811e0ff415e8038829b065407781e5069203041a280b905220a4c1378033027a015c09b82ff01c211dc1db83c101960abc3d780bd065a1f6c0bf816507b20e2c0a7866d0cc6196c088814d003e055c325414f806603bc13787db02fe0594070804d004e015c05e814f0ca619843388111063e054a0a7c03301de09bc3ed817f02ca015c0f280bd02fa106404b865d0cca1a24088831f029e060c0c2852c82fb099412c868880af015c0be8080865b0384026847707760e6c077810905ae075c0b2817f065a1b343658615012208bc01c432d88ee0eec1cd832d0c3a186c04b83e4865b1f5c1fe80390d8208bc35f4137832a07941a480c1068a02e4148813d052602f40c7832d02fe04da196c1bb01de06f403083a306590a7608482e305390cb634e869f0c261a9c34d83df08c90bfe05c832d0d1e02e405e862305fe0244372401f803e017a17fc0b9017a0d141a480c1052600cc077829104de1f6c311817d0dc205fc36e8165027a06240e3805f003e0bfc0a086d885ff013c08880290c1200dc1ca83cd070a0ee40f682ff06120d5410c819b07ee08c41a081f30dc50cb60ca813d03760d141a480c101720a4c14880bd03ca03bc196816502fe018430886970d1a1a2c1fe8111072a0f5c0a9831f0d261ebc1d1c2d302110cb60f2815b81de05460eb82d7021104f61a480c1068a02e41488293017a0794077819500f2020c04d81d706ee0b6c0dd81bd031e04f40ad81510d1a184434a869702ce1a8c12f8395083e0cb418f87af0d2505460a880d10da905460a880d10d9d05460b38159074605441ed83990d86034430f43a382b21ebc1d1862d063e18a21d1c6c3072e0e8c02e825301a21b4a1f2c25f0f4d056e0ca815b07ca1b1c362869d02da097c352c04d01c21e9a1f2c04f02ce0f9407084770f4e0eec1cd86a30c36097c30e46a387fa)) (q (ReplayFast.packedGroup 6 0x59a21bc61304561a0a0afc15f086e064a30ec0950f7900ee112803a802700cc04080130431186e17182768c130b94304419f81be067a30cc08d007111be23782128c2f0874236461581220eb225ec1fd0431067e12e819e8077024401d404584660112247c48f0fc612f2309c6130cfe08943ca4613843a08843434611850e0a041a5460984ba11d2058c0b1018911560738454885318242154153810a054a18fc2510c220c7c21484210491184612884e28c130e6401c4475812211d21d4c3a904f1180610f84f88bff06b42954045803a01122eec6a901a21ba21d2c3a507d21362056c2c9015915e61b882cb089512d6164844a886b0d4423483fc867f12d421a857884fb0cfc0c941f38f9e1362001c1f304fa000a2e8c25b0f3e13622e7c0910ba10b7e16f837e85370a6c2f145cb8f82172a19cc1250671135e091833882cf0274083408f804a023c0b387d088e3048c08f855e88bb088c238419d83f2135a014c0270052067219cc45d066a0ce222ec45d06cd061e04781870075138e12c827889bf039423b40178046005a1d6c0250759136613081f50425120e050806c83df07bc10f820486b313641ac835f09c60b241c5435986b2137a14bc35f006600bc13f82db052d0226044848286b70d6c0d785ce8ba308ac01c40ab84220eec05545cf855a0db216cc2d906fd0d8e1b18292802f016400b45558302052a00bc1f9002d14ee29f81310bc90e461c881928a670d4c3f0447d8a661554139853a878311f432283c10e59172e08f814688fb11f40a2813f0ca911f63ac83c10cd1038601580e0841b0fe423e4011800a00440168033041a090a255c0370955075e03c807703ad17060e887b28a6b0b3417a43e387c6058a19cc3390605127e091849e87d706a41f583fc8867048c21943e387c6111a20ec125083914b61b983710c0114560bd819289cb071c3db44db8806078a26bc26d04951356166837e899f16f416385c0867b0cf40c9448f830207720c8c037091d063e0c78191002d07a60e781e88703073c1c044bd823e064a25cc39107f90f9e08f83fc86730ce41f344b5824a048c28a44a585920b142ff449f824a144a21ac11f0aa50c0616582c90ba90af607d82bc8587072421a420b8bba0b0c2e741cd8bc615b409a853e838717c4092857481df03bc18041ad824a048c28741a5888210120c6c0230415032e0c681c3039a0d6c0d680cb0349120617c834f0f3911960f1854688bb11841f68193067e1e7215fc27f057d116e13f836301660a4222cc17b07f910ce0c5841d883a0fc40c9441d85f60ffc1814411824a0ff60c5819287f70b2416585ca87b70b2c2e943d7859617421e6c1c908ad07ee0fd826b04950ee6091837105f60ece3d48302875f0d7c1a543ab806e12f21d1c0b3026d0dee1a981c906f50e2e1b782b886bb0d5c1bf42ef81d6020215cc44b07f50a3601b84ce81eb0d5c1c140ad81f602b205ac0f5016904560488114842302441d141e580960e2a079c029076501b6079806c835307241be405d810a017200cc01906b9069e0d8814c82d303cc15c41418282192c0a1873a828304fc0a0866c82c304940b04137854a0a3a09ac121041d03861d5800101c104b61af83808257000410941298692069a08dc35f04fe0b6c1464115845e0ba413d410b822a04aa065c11b08b1031e0f7825b0fa60e941f482128153007411f8042806f086c0548037025a00bc24f8221044a1b9a01bc037092503060858128815b032c1774037877200da036c2bb0199017e06d81a8806f02a401b802d02d202b406084b500ea0014069805f094900de054822502d202b4060806d011a031c22e8037074e10ca063c08d044a031c1d3845d083a1cf2036c22500621c8423286ad074e1c6c08581410096021420e8395076a0f3409b8477042201b409a416982d202a41128221044e086c096879482d3086c0548169043e088c016812d0cf906a604987a682d3086c01680a90d0e0874096867e815b00b4056821b0cee02a410e812d0ce502b61dc80ac82b7036c23b410581ce11da056c0a9044208943c640a9806602b405483b902b61e3a054c3b9015202b401981050182124a082c105045e08b43c841058f2608ac3cb40a9806604143928033005e041436b80310e3e02b41fe8169072a0f5c1da80a90e4e1194355845b037e1b44391410581a600cc03a802f000a041402f8690820b034c019807500620014082805f0d79041605680d30066119436480c788ba0ff2056c02d006619d4056864101a61042056c033005a031c34180c1006200cc0168659005e189c03e8075075e041434281e501ce19ac33c868102d2025c0cb825d015a06a424040c7805a00cc06383db0823119430c43db805a00cc1ed80d10c6d031e14c8033005e0a3c16980c70822136225ac033005a18fc321821d0c81129630d821d0c2d0ece025816901120eca24fc02f005a189410e862a8907057402e447f82e60c1a094c13f02510f3e1b083ce83530d8c0d4446f88360eec23b446785f60c0a232c075000a017a22dc45b0dda0344355445b81a6033c3504455876a11da208c29b09bd0f7e0fa824687b701f43d043b98022001410d820a8547049418340c789260a9c063415b844a08ac3c5412d8022001410540c7818e056c20840c782b6031c15180330062) (ReplayFast.packedGroup 6 0x1dbc013876700ae1aec3b88759009600ac3b5802102da025c0cf842b0e3a0e6404e807080af009c3b380570edd00ee32a83c10075015e3b5825d0042020c13d809b0e3a00ac3b5825d004210ac21383e900ae04ac0db402780ae009a039c2930ca9015e02b875880e3184c32a405782da1dc2013c76b0ede097401386bb0132015c32a8021010610a202bc0210ed6020c13d40278ed61dbc12e80210106012c03886df004e039c02b407180e21c7404e86550eb200843b58613073e10bc04b877080e31dbc06f804b0ed60974010808300e6015e21e8071084e0abc13b825300ad01ce07c8021004a195411c84d305120bd2010c76b00421db411782ca80af1ebc3b44021856e01ec16182d30eca044c0fb8309051a0a2436f875900e6049c35d802100ad049e3b5877102da1dbc013825f010601ec0258385024e10e43b1832b0376092c0ca42d38ed608ac165c2970ca90b0e14182b7852e0512151c2790d750a8606986ba852f026435d8293813a09e6069871c84cf06fc3ab4225850a1b7a106c36f058502ce15380b283330d4c0cc820d06f9085e09883e70302172a0d6c739044e1cfa08cc09d0ef502961b78504802f0d2c08c80a5002d060e0d685ff023e15920bec25904a2113a09dc21d04f104de09d87b6813f027c3a041118ece099c3b741078e961d34112820081030b24083407f86de0dcc2a8400382fa173403f800302fa02041b285ef071613fc1b885f303061f0c14c8293066e0d3c2f6845b042e176c1fa83a280ff000c0be808109fe01fc2968137052e04442f74297871617ca0bec33909ae1442088c33706c20b8c0be811109aa0ada093c179024d067e04a819e837307c40dc41c5838a0a5c3e1417382e60a8a04fc64504421d0a01fc03f013d01fe150807e826f0d9c09b87c2857f11a41f342b582420eca152c2c50a7909fe13f83ae85370a442e3413787ae04dc2304297866a0eca149c5c3053617c2148c5f10406174a07ac0f509ed0936110875082ef09340bb428d862218420a2c1450ca90936126865d045a1dca126c22f0452195a0a2c767044a1daa0a1c145083e193c0a1873e828b1d7c0a28732848b08ac3a7417782ee197a109c743044a1d1a0bbc77504561dfa043c087078d05be0b781770ccd0806324864d043a191a07ec08d01f9052e1e8814a826f15e409b417d83a20b52083c2c50a95000e08380030b29041e001810700060dc42c9812f8862146a001c003086a04bc08f8544825f000c2b9400d84fe0d7c006411d80321952001c35106ce11841b8844b00060202077c371096900a607c853480070d441b38461086a117c1f7818b005204bc1b882fb064203bc08e817d06820b1400141fb87da07a609183fc812f025c30f4101853e04020e2c3330675065e04a81968373096418f41b781be18720cbc25b08b906460c5841c831f0b142c74137858a1722094c2c90b21049e1348378820f0b2c2c440c981f6078a03fc0c903f601fa07ac0fb0a15020616585cc80ff0b4c15f407d859616f203ac121090101561af87de805f01540e787b7005d01562e1853100aa048c00884cf04f9015602a802f8b8600bc2e3405586ba170c2e285bd0a62048c2d0835705b216fc12682450ace00240c0873a800b001402a4059800a016200bc005002d015e002818e806f001402b4033800a1f6a018c005010100be26b853080230dc42e2400f85b603d2006c2db05210016002800d08320802006c28d001a124c0028031005e06ac0948362801b003c006807f09250036007807d001a0a5c066835f000a01d4019802f038a0d2414982a5020e06dc0f4400f8022124a002c00f000a0642016c25b0425003e00281b9040100161468011000a0a341e7807e800b00dc0168005001e0ad4259849d0956049c08f8181006200bc36c8445032e1caa03fc359006600bc152807f026d0196032803880230aac00842b5856a08021b1c033005e0a941b1420189260a34152862283230c6c0c8402d875600b418c84c6805b00b40198031074e08041a6c7430e5a0c343a44201884a1262016c02d099a18941e781b4828b051432f402d875600b4152848a805b0eac18d84cb069a00cc01682430402130c07784c88c4b0c6c1d54623805a00bc06245dd8e6e0dac39f42ef84a6017202ac05505dd11be2ee80d3019e1a62000c7a7000211ba197c25f02da0cba30fc25f04f5040616982f2813f040404f430585f2048c18243e387be1f3426c4383830204841f142ff85f20bfa16ac36105aa0e0a1fac2cd056d0c4e1fa81de85bf0d7c0fb82df043102ce05980c283fb022c1298259052905d60fe831282e305d40b88756811f013c04743df84c20f7a30bc25b0c2d184e0428038886f0d7c16f43cd86de0f32063c21d018d0ec604d87d886870aec2264129868604a21bcc0e906f20ec20bfc17f0c26089c111821f0cf905fe0bf8437045a08a434044378f2208bc33d417f886e1e4a09dc17f02750b7616e837e834b04d40d281e2886f10dc3cb435d85aa0d721fac3f50331079e0e781e688b70b6c22d443f87a20522218c12304f909e612d827884fb10c41ba83ff07e609f2181c125087e0fb413ec27d060517f60d7814c807b098c01e43e387c60c0a19dc33b0f390446088854b0222135c2fe411188a60d342f0405980b209b4088416781d6))) (q (q (ReplayFast.packedGroup 6 0x1aec010801701a61aec00a876b05ce00143b4803f0239005e00a876b05ce0254002876904c6086c00b876503e2094413b842b0826081200bc0330436034c35d8001002e00863ec8764802f00143b481f5002a1dac173809504c6094413b842b07d200b200ac0050ed2005412c876a802b1dc4150801500b21d9200ac0170ec605e406e80150eda00143b4805100421954069803a80430094116808d08f2186200bc0150eda1dac174801708ea195200bc0d30d7600543b6876b05d202543b780f9000a1da401080310ece00dc3b28251002e012201bc23f006d012612881ee806f034c02440318002014c3b880f7000a1da41378057006200dc0b287570eb2025c21681b908721d9419581f7046611aa010c76d0436088c1ce805d0ecd00563b782830042005406980490289015e002800101ee00dc0ca404980321aea00ac76f05061d9c00280150ed100861418767000a1da410d8015850a136401086de800b001438e8015054100863d6815a802b1dac02487650f7619542e78021072900163b580490eca005401083950b9e195405f8004804301243b28015082a0ed430b80710ecd001601080490eca005400280bf00ae1d9c3b5808b04aa185c12d821d01a20fa437a842b0c36059a02bc0050002010400a4005809600540008655010a034437a805704d60a0c14480050ede1b7c0b280e70f4e09a43b840578caa01243b280150ece0a7401c8395082a0ed4236806f022211dc1124049802a016402486ba802b005435d800100c1010e2e7876a802f104c2158196802b09e400b804300ee1dbc15d86550eda015c3b3822701e209b4042876b014e120c3d580150dbd015e02180770ede03441b486f48087010c135876b01a21bd403c86df00ae0da43b740578116097402b404580020112021c76d0ece1dac111807a803b1db400080b700860074300876480f71d9c3b6876b0116034437a80790dbe0054043876f05ca01ea043c2bb04da05a43d5401585c601ec3b782bb00da0054226407b84b611543e5407989060bcc07640778eda1954304876a80e707cc01c40718506011c3b7405d8516030a023c289008d016600087d8809308ec02c804905060a243b786df01ce11dc1dd839b0c2601c432a40598ed6017402c865480bb034c38e81f90ece017403986df050a1dbc05d876704b600ac3b8808b00720e7c21783990eb2025c0f2802f059e13ea039c2110776118c08286f506861dba02cc2090d76022c0fc876704b6000400e804300e2016405b827880b3000436f828f018601640b286a506861bd2038c23d04f101763b38223028a1db43dd823d0545015e025800101ce1e9c0b2800504f1012610d800a808f041436f4041846e02fc024403f8b9e1f140be403b8f761aea019c2310ecd009e2e7825103e20f941cb4023800202a43b282890482011c3b3839d0e5a1d6435d815d018d008602086ba802f034437a400180021bd400b80d10d75005e00086f50136033c38e40018ed600043b7825d004606f43b181c101d21d5c00b86bb0132026c32a87590e3a023c17381db079603f200bc759004607043ab804f037a1d8c0b880010ede03a40ac80730ed600043b7825d00460d1c1a283490042020c01a80250c2a07f414a83c10ed2095400b876480031dac0008765052e19542e78395082a0ed430b876705161b7c01d84df0ec500063b5802700461dac00080330eda0a0c14287670dbe0a5c32a8211077600fa019c2970532000401186550066015c36f81a3014602d202bc76b053200cc38e803b077e10bc08a403b807e008a019c023004201ec03b807900661aec3098395082a0ed401d86df007f118c0de86f48077008c010876b00f6068c051828b08e61d9c07f802d09b2075c0f687690236093a000c0210ed61d8c01d86bb00021c7404e86550eb205ac01f80e301ca1bd436f828b0ece184c1ca8415005a13640f683430ed100fe32a804b0046008404183ad0782045c19840018ec6008404180f901ba1d640f5816b007e1db414182850ece000436f403f8eb2076c0b580dd00761aec010876b05d2012c04384bf097600fc244403b80421dac0418099013619543ac871d03b6037402b803b0ed9015e141805d0ecd00ee17483c90c31008e3b58023004f097c3b8402380461aec013876d052e195404d871d0ed60ba423a4023804601e43ac82970caa008402b81528047044c011402780e21aec14980710d761dac01387670046008403d807701561c741788127007602243b2823b02161da401782e1055e0f8a044c76b010604ec21583e90c2d00ee3ac872d00760f74044410b83f2042a093c02300e21aec089c76b04a61da412a819d0ec902ae32a805d0ed501c63b58023004e1d9c04c865501361c7402ec28501561b7a013c28300471dac03d876f004e0b943b680230ece08d4143828102e9008e03b807900f61dac3b782e70e3a00cc35d809d0caa1d64172876d004201c43b4805d04aa1d943b881f902da008c0c383c1021708ec0c640238ed609543b2875902ba056439687570046042a02ec07700f201ec3b582e70e3a00cc35d875900ae01dc03c807b0ed60b9c38e80330d76027432a825d0042020c1d4805c80e31dac173871d0eb201dc03c807b00661aec04e8655004201c41d282ee80e301e402bc15d02b21cb40aa8756804f) (ReplayFast.packedGroup 6 0x10c2015c5070006140c274806509ea003c2f0836f062e13b4284805905f200aa037c4fd0bb6019c2fe8067001e17841b7806f07e60fec1ba406f8b1e07a429e406b805e009a034c02500cb0194033c0030bbd01960d384fc809304842aa402788960dd423d8026805f112c23d83f706f607242998457041a0ca4193802e805700ac0d240118b8601f429880110861011600185f1008a009403185930a820c5c2f682170add01160228003009217c2022c0030be2018c18b85930a82000c2f880450bd9018e00185f10bfa13fa030c123067a10c202ac05504fe06f40ab402786f606a413481c90316102c1f9839303ba077c1fe87b10126037c013405f87ce1f8c0f1405d86e60b0202cc12504f9009629385ad024616c4233844106e200942d6856300ba16cc02c85af0a4e04d422383f307ce16041ad84f280bb16b42b180590b5e01d4293405980060c5c2d9405786aa07ec1fb84e50f71014e0c5848e809b17e402585b3009a001c07d80ef08061192026c5c10be217e40c8859680970d7c1c04027804e0302017c02700bd003e02982f9009a127c007802f0a2a062c2c1851d0706034c0d2402f80960a643d181af06ee00bc10d8317093e014c007820f088e0fcc0c981890066002402685a909d606040d680208097127c0078009009a177402587a3035e16a40c084ea801f003c02b836b029a13ba02bc7a3035e13ba007c3770a26127c004805305f200bc18b81370aba07ec0008355001e04c4224836b061e089c399403386ae00ca029c317009a0ddc01785b50aee0494004854d0042060400285dc809f049422c404d80720dac0f3404b854e13f2024c36b007100be2f08003005e0c6c30286030a9e114c25283b8808b04dc000400f826207ec091843e801b1e8c00681a1001d006e163801a808307441c6402780060114020848d0082011424d8041008a009c25884a90096013c1f383f107c20122013c4e1008a0104026804b06b61304164805301ae03e40134053878a0f8402280410952012c0278048808301042438041092e010427080530bfa129a029c04100a612b43ee83c30f6a07a4257405380821384031806b00ce01a4257848706b6129c18b849709ba07a4091813106aa0be41f883ff07a6110c1828149061e088407040418942010402984b680a30f8420381e280830104092811f09450106270831700121384028804b009e137402086b10d6e04e435786b9061a1ad418d82068083002402b8051009e1eec02c80410e6a04e43978141090901063dd804080b30c6c27040418412081c020849080af1384028804b035e0c5c18d87450d66081c10487bb013e1342029c18b0096013c0c0811f02bd01260b084c4808f0a7c01c404589c2069c24a40438b4e03ec2ea4041820e0804115824c807f0be415a403d82e6104201cc03902a206c42744039862e00e201dc7530e9e08743aa403982a206c420084ed00720fc41f384f080730ffc280813509fd00de116822f0e9900ce21b84bc8063062c1f581c907b204fc0cc402d85f207a4091817a805703541c14027835e02ca012c3fb071d008e10986448043048c0c0830302950076101812308fe07a200dc27304ae0b5c17f401788e2146a00ac33f01f6060a000c1310001001e2b683fb0a7e178c0908007038a17a2003c0070b5600540658590802b178c29f812107ce0fc41ff8317041e1792003c0070b2200542f48351057e14fa00ac53f0302001c2c883170bc6179429d812103660732003c5e706e2001c29f83fb062e17942f182fd0569001e1fd85e9057217ac3e181d1030a0d3c2f24005845e1cf2000c0150e3a000400d87650ed6001400b87688003000432a800704361dac0488039073e10bc00284e30ed1006e003821b000219540028769004e1daa003c0010caa002c3b2800704561daa003c01b0ede002c3b280010caa001c00e804707760e6c021401d80161d940028769003a09443b5401d80161d9427c8001018a02bc05880050ed2006c3b7826303e20814207840d048e00f415780cd0de9006e005876500021954003828b050603143b6822d09f100060038045000e08e43b280050ed21dac12880010eda08a42de4001800e005438e80010081001e0038767002a1c7400287690ed6006c0768655028a0244039401b8ed6005438e80070ece00143b482e3003602dc3dd86bb0116094c2e8821b0046007200dc76b000a1da43b382610caa051400a871d000a1da4048803f00721d941cf842f04ee005e12983b10d75001e01080170dbe00143b48767005a136401283b708420f7c157801b0ede0acc37a80150e3a03ac10d80cd000e1f94019401b8ece00143b481f504c21b7c00b802d042a00941db842104920bf41ef83bd05a2136410d802100560144000860d0ee20654192830b0646006c3968387021e00c415886f48063005438e80f1000206fc3b180e50062042417880338ed6088c3b6403183b2072a012c0050ed21d9c36f8017005a136410d81f504c2008401580510002118c26f86f50ec6006c39680250492108c1c4810d04cd00960028024805b00143b481f504c2105c20d84210776092423184df0dea1d8c012c1bf0329008636f8767000a1da432a814509b2106c1d083bb073e019423b40178ed600143b480150e3a094c12886bb07621d9200ac00101a6)) (q (ReplayFast.packedGroup 5 0xd5c18d82dd002200bc009850d0a42147c00d85188027004400985530a6e09cc08d829906d602b4005813d0c1d004e17c804f02360a9c273400f80820064044831b0a72145c29185570022080c01e40058032114c009800f08a60064020804b025a071c0098015024616bc00f845300320104025812d038e008c00980150606100c002818103c20a9c07a4005802604b40e3804b00820064229800f000a00562cf857d00a616e2002c4530032004c0078005006a04b40e3804102460054010801f8af6158407d84b8802b012c02084530032004c0078587086616ea007c00f06e6020428b80590aad0016011804100260c6c0088009003204dc00285428027008c1ab837f059a0c6c0088041025a071c025801908a6004c19f80170306005416481df081210ec17582ed0532088c114827504e20db405c801f0066008c18d800a80671ca405e8064803f071c0ef840507f20d5416f8033031206f400f819b06261bac09986a48027008c1ab837f063600440048019008204dc09681d303aa012c01d82df040e09bc0098283051600cc041836d017206f40dd80370f7602f4237403782ee010c01b864b0c5e18840b7865104ca1a92021c755048a193a01dc023063600440048019008204dc005834d06d600ea00dc20300b6006a017c219040e07fc02a4005800a050a011c04d00e100660c281cf063201d418b8009010e1cdc3a48003030a071c196830908a60ddc0088023006a00643598747005e097c042832f08ce114422383d5029203cc021811900fa1d02021c0190d66182c38c80d901b61bbc36d80a100ee010c03682530e89008e18b80870012114c00883170e8e008c0428315078101d618b818503a206d2021c04308ae01d2001c0030be10136001804c8087000c0214089800617d2043c00303850216001847c80ff000c14d407d80060a4203dc00307b501e6001850280ef000c18040758006169a039c0030b2d01c6001857480df000c2fd406b800614ba02ec0030a8d012602d80110406006a017c0030bf10036017857e800b00142298006800b0a6401c8025008a0c5c229806b07f6002400685fd000a15c402b855a800b06040a783d1000a0122006c039008a0c5c1ab80b909da14040068135001e110402e406b82460112034c2a90071019e080800e807700ec033874d043e1d42033c22304521d2a032c17f04860042017c5590192162a015c36f00d5009e0c581c90721003e2ed806f00d200ac00180270a9e0d6c007851d062e178403f854d054a00ba013c06700d200ac037835b001e0c5c2f0836f00ca166c105802680cb003c2f0836f00de00ac1ad802d031e) (q (ReplayFast.packedGroup 4 0x6001800f002200042fe85048023000c00083170b32152401685f6801f00241b7802501f6003c0918013004e00442ad40138896136a008c0030bfa0c5c276803f0a01003e001800f0012009407d83cd0a35003e2fe84e88013003c274800100120fec05284310006069c27f400f834e000e03d8071000201bc1b780590005002e0c5835306250026004806900f2002408182ab05ed002600780110006021c004800b00fe0c1c3a0844703560fcc1fe807280230ab401c400f808e01e2006c3550f71001602285f28003006422980410096003c0098011001a00540118137000200242dc81830b6e161413981310e61000600a800d0026003c00280410032114c1ab813705ba00bc00b80010afa181c07d805e802f005c2ce855f01f6016c0c0805102c50006000836b02350056006800f0082012c00c85a30bae15a410b858c801b004c00780410096006418e8015003600342d280570afd006e2b580570ab1003600780190082012c00a812308a60c0c0c083d10806051c00681310866176200ac0130022114c020800f0406048c00e83070252111c1f9806080270104025801908a60c6c004808900ee000c04381b505f2182c1d9400f8026003c0258453002a0c6c295850f0a5201242924015809601aa009c05d001e0104002801908a6) (ReplayFast.packedGroup 2 0x83fb058a004a000c001001e0024002802500c6164c0058007057a10141fc80090006001401281c9062e00342f6400b8012000c00280250b26072414f83170bda04c401880290015003e2a080018002001c007800306b6004c1b9805909d9003e00780108027019c001400f801200941b7802b025d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12440 : (runProg 5 (evenMask 217) (s12440,get4 s12440 0) p12440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h30 h64 h78 h84 h90 h93 h104 h106 h107 h116 h118 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u118 (R u116 Z2905 116) 118) 120)
  have u88 := (R u120 (R u118 (R u116 Z2917 116) 118) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s12440 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1712,Z3614,(R (R Z5824 u114 114) u117 117)⟩,⟨(R u71 Z333 71),(R u107 Z2217 107),Z3915,(R Z6864 u104 104)⟩,⟨Z802,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z4863 u12 12) u42 42) u106 106),Z7337⟩,⟨Z1193,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R Z5433 u42 42) u106 106),(R (R Z7626 u104 104) u119 119)⟩⟩,⟨⟨(R u65 Z68 65),Z1822,Z3663,Z6750⟩,⟨(R u65 Z424 65),(R u107 Z2275 107),(R (R (R Z4151 u42 42) u84 84) u106 106),Z6925⟩,⟨Z877,(R Z2744 u54 54),(R (R Z5096 u84 84) u114 114),(R Z7418 u104 104)⟩,⟨Z1373,Z3372,(R (R Z5588 u42 42) u106 106),Z1373⟩⟩,⟨⟨(R Z188 u84 84),(R u116 Z1864 116),Z3778,Z6786⟩,⟨Z591,(R u62 Z2351 62),Z4443,Z6967⟩,⟨Z973,(R (R u57 Z2948 57) u58 58),(R (R (R (R Z5151 u42 42) u84 84) u106 106) u114 114),(R Z7523 u28 28)⟩,⟨(R u93 Z1490 93),Z3443,(R (R Z5665 u42 42) u106 106),(R u93 Z1490 93)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R u7 Z1990 7),Z3859,(R Z6818 u88 88)⟩,⟨(R u7 Z716 7),Z2451,(R (R Z4583 u42 42) u106 106),(R Z7227 u88 88)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u121 Z3057 121),(R Z5217 u86 86),(R (R Z7587 u88 88) u119 119)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3531,(R (R Z5767 u42 42) u106 106),(R (R Z1631 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1760 u102 102) u106 106),Z3618,(R Z6191 u88 88)⟩,⟨(R u7 Z337 7),(R u107 Z2224 107),(R Z3997 u12 12),(R (R Z6877 u104 104) u119 119)⟩,⟨(R Z808 u78 78),Z2613,(R Z4878 u12 12),(R Z7347 u88 88)⟩,⟨Z1235,Z3321,(R (R (R Z5454 u42 42) u102 102) u106 106),(R (R Z7723 u88 88) u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1829,Z3690,Z6758⟩,⟨(R (R Z514 u9 9) u12 12),Z2285,(R Z4203 u86 86),Z6932⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z2843,(R Z5120 u84 84),Z7461⟩,⟨Z1393,Z3380,(R (R Z5609 u42 42) u106 106),Z1393⟩⟩,⟨⟨(R Z192 u84 84),Z1894,Z3786,Z6799⟩,⟨(R Z598 u74 74),(R u62 (R u14 Z2364 14) 62),(R Z4454 u117 117),(R Z6985 u88 88)⟩,⟨(R (R Z994 u28 28) u52 52),(R u121 Z2963 121),(R (R (R Z5156 u42 42) u84 84) u106 106),(R (R Z7530 u28 28) u119 119)⟩,⟨Z1560,Z3471,(R (R (R Z5709 u42 42) u102 102) u106 106),Z1560⟩⟩,⟨⟨(R u7 Z309 7),(R u7 Z1997 7),Z3873,(R (R Z6829 u28 28) u88 88)⟩,⟨(R u7 Z725 7),Z2472,(R (R (R (R Z4758 u12 12) u42 42) u84 84) u106 106),Z7293⟩,⟨(R u7 Z1135 7),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5262 u86 86) u102 102) u114 114),(R Z7591 u28 28)⟩,⟨(R (R Z1655 u94 94) u128 128),Z3550,(R (R Z5772 u42 42) u106 106),(R (R Z1655 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1768,Z3633,Z6714⟩,⟨(R u7 Z341 7),(R u107 Z2238 107),(R Z4003 u12 12),Z6910⟩,⟨(R u1 Z823 1),(R u116 Z2642 116),(R (R (R (R Z5063 u42 42) u84 84) u86 86) u106 106),(R Z7383 u104 104)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z3333,(R (R Z5466 u42 42) u106 106),(R Z7798 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u116 Z1847 116),Z3706,Z6766⟩,⟨(R u107 Z526 107),Z2304,Z4319,Z6947⟩,⟨Z926,Z2851,(R (R (R Z5128 u42 42) u84 84) u106 106),(R Z7496 u104 104)⟩,⟨Z1439,Z3388,(R (R (R Z5613 u42 42) u106 106) u117 117),Z1439⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1925,Z3823,(R Z6805 u119 119)⟩,⟨(R u14 (R u10 Z657 10) 14),(R Z2423 u43 43),(R (R Z4475 u42 42) u106 106),(R Z7177 u88 88)⟩,⟨(R Z1047 u29 29),(R u57 Z3022 57),(R Z5171 u84 84),(R Z7547 u104 104)⟩,⟨(R u93 Z1592 93),Z3509,(R (R (R (R Z5713 u42 42) u102 102) u106 106) u117 117),(R u93 Z1592 93)⟩⟩,⟨⟨(R u7 Z317 7),Z2035,Z3877,(R (R Z6838 u88 88) u119 119)⟩,⟨(R u71 Z740 71),Z2487,(R (R (R Z4803 u12 12) u42 42) u106 106),Z7316⟩,⟨(R u7 Z1143 7),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5272 u42 42) u86 86) u106 106),(R (R Z7596 u28 28) u119 119)⟩,⟨(R u1 Z1666 1),Z3568,(R (R (R Z5777 u42 42) u106 106) u114 114),(R u1 Z1666 1)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1814,Z3645,Z6724⟩,⟨(R u71 Z361 71),Z2242,(R Z4138 u84 84),Z6918⟩,⟨(R u65 Z847 65),(R u120 (R u116 Z2698 116) 120),(R (R Z5091 u84 84) u102 102),(R Z7401 u28 28)⟩,⟨(R Z1363 u28 28),Z3353,(R (R Z5472 u42 42) u106 106),(R (R Z7845 u104 104) u119 119)⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),(R u116 Z1854 116),Z3756,Z6773⟩,⟨Z578,Z2334,(R Z4346 u114 114),(R Z6958 u119 119)⟩,⟨(R Z966 u84 84),(R u57 Z2941 57),(R (R Z5143 u84 84) u102 102),(R Z7515 u88 88)⟩,⟨(R (R Z1446 u84 84) u90 90),Z3425,(R Z5638 u114 114),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u7 Z1981 7),Z3833,Z6811⟩,⟨(R u7 Z707 7),Z2435,(R (R Z4562 u42 42) u106 106),(R Z7204 u88 88)⟩,⟨Z1079,(R u121 (R u107 Z3047 107) 121),(R (R Z5211 u86 86) u102 102),(R (R Z7578 u28 28) u88 88)⟩,⟨Z1606,Z3519,(R (R Z5743 u102 102) u117 117),Z1606⟩⟩,⟨⟨(R u71 Z321 71),(R Z2053 u56 56),Z3881,Z6849⟩,⟨Z758,(R u57 Z2509 57),(R (R (R Z4839 u12 12) u42 42) u106 106),(R Z7327 u104 104)⟩,⟨(R u7 Z1149 7),Z3231,(R (R Z5292 u86 86) u114 114),Z7614⟩,⟨(R u65 Z1692 65),Z3575,(R (R (R Z5784 u42 42) u106 106) u117 117),(R u65 Z1692 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1724,Z3615,(R Z5826 u114 114)⟩,⟨Z334,(R u107 Z2220 107),(R (R Z3978 u12 12) u84 84),Z6865⟩,⟨Z803,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z4866 u12 12) u42 42) u106 106),(R Z7338 u104 104)⟩,⟨Z1194,(R (R Z3260 u125 125) u128 128),Z5435,(R (R Z7638 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z71 65),Z1823,Z3665,(R Z6753 u88 88)⟩,⟨(R u65 Z427 65),(R u107 Z2276 107),(R (R Z4167 u84 84) u114 114),Z6926⟩,⟨(R u26 Z879 26),Z2836,(R Z5097 u84 84),Z7427⟩,⟨Z1379,Z3373,(R (R Z5602 u102 102) u114 114),Z1379⟩⟩,⟨⟨Z189,(R Z1866 u104 104),Z3780,(R Z6788 u104 104)⟩,⟨(R Z595 u74 74),(R u62 Z2356 62),(R Z4446 u114 114),(R Z6971 u88 88)⟩,⟨Z976,(R u121 Z2956 121),(R (R (R Z5152 u42 42) u84 84) u106 106),(R Z7524 u28 28)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z3454,(R (R (R Z5666 u42 42) u106 106) u114 114),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R u7 Z1992 7),Z3861,Z6823⟩,⟨(R u7 Z719 7),Z2454,(R (R Z4586 u42 42) u106 106),(R Z7240 u88 88)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u121 (R u107 Z3060 107) 121),(R (R (R Z5237 u42 42) u86 86) u106 106),(R Z7588 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3534,(R (R (R Z5768 u42 42) u106 106) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1762 u106 106) u114 114),Z3619,(R Z6363 u28 28)⟩,⟨(R u7 Z338 7),(R u107 Z2233 107),(R Z3998 u12 12),Z6904⟩,⟨(R u1 Z814 1),Z2630,(R Z4884 u12 12),(R (R Z7348 u88 88) u104 104)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3322,(R Z5457 u102 102),(R Z7741 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1831,Z3691,(R Z6759 u104 104)⟩,⟨(R (R (R Z515 u9 9) u12 12) u43 43),Z2286,(R Z4206 u86 86),Z6939⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z2848 u56 56),(R (R Z5121 u84 84) u114 114),(R Z7490 u88 88)⟩,⟨Z1426,Z3382,(R (R Z5610 u42 42) u106 106),Z1426⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1920 u102 102) u117 117),Z3789,Z6800⟩,⟨(R (R Z625 u9 9) u29 29),(R u62 (R u14 Z2368 14) 62),Z4462,(R (R Z6987 u88 88) u104 104)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5165 u84 84),Z7539⟩,⟨(R Z1577 u29 29),Z3472,(R (R (R Z5710 u42 42) u102 102) u106 106),(R Z1577 u29 29)⟩⟩,⟨⟨(R u7 Z310 7),(R u71 Z2016 71),Z3874,(R Z6832 u88 88)⟩,⟨(R u71 Z733 71),(R Z2477 u64 64),(R (R Z4760 u12 12) u84 84),Z7299⟩,⟨(R u7 Z1137 7),(R u116 Z3117 116),(R (R Z5263 u86 86) u102 102),(R (R Z7592 u28 28) u104 104)⟩,⟨(R (R Z1657 u88 88) u128 128),Z3563,(R (R Z5773 u42 42) u106 106),(R (R Z1657 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1787 u43 43),Z3635,Z6715⟩,⟨(R u7 Z342 7),(R u107 Z2239 107),(R (R (R Z4010 u12 12) u42 42) u106 106),Z6911⟩,⟨(R u65 Z840 65),(R u116 Z2647 116),(R (R Z5065 u84 84) u86 86),Z7384⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z3339,(R (R (R Z5467 u42 42) u106 106) u114 114),Z7799⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1848,Z3732,Z6767⟩,⟨(R u107 Z529 107),Z2310,Z4322,(R Z6949 u28 28)⟩,⟨Z935,(R u57 Z2938 57),(R Z5136 u84 84),Z7497⟩,⟨(R (R Z1441 u84 84) u90 90),Z3390,(R (R Z5615 u42 42) u106 106),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1928,Z3824,(R Z6807 u88 88)⟩,⟨(R u14 (R u10 Z663 10) 14),(R u107 Z2428 107),Z4485,Z7182⟩,⟨(R Z1049 u29 29),(R u57 Z3031 57),(R (R Z5172 u84 84) u114 114),Z7548⟩,⟨(R u93 Z1594 93),Z3512,(R (R (R Z5715 u42 42) u102 102) u106 106),(R u93 Z1594 93)⟩⟩,⟨⟨(R u71 Z318 71),Z2041,Z3878,(R Z6840 u28 28)⟩,⟨(R u71 Z746 71),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z4828 u12 12) u42 42) u106 106),(R Z7321 u88 88)⟩,⟨(R u7 Z1145 7),(R u62 (R u57 Z3130 57) 62),(R (R (R (R Z5273 u42 42) u86 86) u106 106) u117 117),(R Z7607 u104 104)⟩,⟨(R u1 Z1668 1),Z3570,(R (R (R Z5778 u42 42) u106 106) u114 114),(R u1 Z1668 1)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1818,Z3647,(R Z6726 u104 104)⟩,⟨(R u71 Z362 71),Z2259,(R Z4139 u84 84),Z6919⟩,⟨(R u65 Z849 65),(R u120 (R u116 Z2709 116) 120),(R (R (R Z5092 u42 42) u84 84) u106 106),(R Z7406 u104 104)⟩,⟨(R Z1364 u28 28),Z3355,Z5483,(R Z1364 u28 28)⟩⟩,⟨⟨(R Z164 u2 2),(R u116 Z1858 116),Z3762,(R Z6774 u104 104)⟩,⟨Z579,Z2336,Z4421,(R Z6961 u28 28)⟩,⟨(R Z968 u84 84),(R u57 Z2942 57),(R (R Z5146 u84 84) u102 102),(R Z7516 u88 88)⟩,⟨(R u93 Z1484 93),Z3427,(R Z5643 u117 117),(R u93 Z1484 93)⟩⟩,⟨⟨(R u14 Z267 14),(R u7 Z1984 7),Z3835,Z6812⟩,⟨(R u7 Z710 7),(R u107 Z2439 107),(R (R Z4570 u42 42) u106 106),(R Z7205 u28 28)⟩,⟨Z1082,(R u121 Z3048 121),(R (R (R Z5212 u42 42) u86 86) u106 106),(R Z7582 u88 88)⟩,⟨Z1614,Z3521,(R (R (R Z5762 u42 42) u106 106) u114 114),Z1614⟩⟩,⟨⟨(R u71 Z322 71),(R Z2055 u56 56),Z3882,Z6856⟩,⟨(R u14 Z774 14),(R u57 Z2512 57),(R Z4848 u12 12),Z7328⟩,⟨(R u71 Z1167 71),(R Z3233 u64 64),(R Z5293 u86 86),(R Z7618 u104 104)⟩,⟨(R u65 Z1698 65),Z3579,(R (R Z5788 u42 42) u106 106),(R u65 Z1698 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1734 u2 2) u42 42),Z3616,(R Z5833 u117 117)⟩,⟨(R u7 Z335 7),(R u107 Z2222 107),(R (R Z3979 u12 12) u84 84),Z6866⟩,⟨(R Z805 u78 78),(R (R Z2584 u52 52) u58 58),(R (R (R Z4867 u12 12) u42 42) u106 106),Z7339⟩,⟨Z1196,Z3317,(R Z5437 u114 114),(R (R Z7707 u88 88) u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1825,Z3677,Z6756⟩,⟨(R u65 Z430 65),(R u107 Z2277 107),(R Z4170 u84 84),(R Z6927 u104 104)⟩,⟨(R u26 Z882 26),Z2838,(R (R Z5116 u84 84) u102 102),(R Z7437 u88 88)⟩,⟨Z1389,Z3375,(R Z5603 u102 102),Z1389⟩⟩,⟨⟨(R Z190 u84 84),Z1879,Z3782,(R Z6796 u28 28)⟩,⟨(R Z596 u74 74),(R u62 (R u14 Z2358 14) 62),(R Z4447 u114 114),(R Z6977 u104 104)⟩,⟨Z982,(R u121 Z2957 121),(R (R (R (R Z5153 u42 42) u84 84) u106 106) u117 117),(R Z7525 u28 28)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z3455,(R (R (R Z5668 u42 42) u106 106) u117 117),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1993 7),Z3866,(R Z6824 u104 104)⟩,⟨(R u7 Z722 7),Z2459,(R Z4674 u114 114),(R (R Z7243 u88 88) u104 104)⟩,⟨Z1129,Z3071,(R (R Z5241 u86 86) u114 114),(R Z7589 u28 28)⟩,⟨Z1638,Z3546,(R (R Z5769 u42 42) u106 106),Z1638⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1763 u102 102) u106 106) u114 114),Z3620,(R Z6411 u28 28)⟩,⟨(R u7 Z339 7),(R u107 Z2236 107),(R Z3999 u12 12),Z6905⟩,⟨(R u1 Z817 1),Z2632,(R (R Z5058 u84 84) u86 86),(R Z7349 u88 88)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z3326,(R (R Z5458 u102 102) u114 114),(R (R Z7743 u28 28) u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1833,Z3694,(R Z6763 u119 119)⟩,⟨(R (R Z519 u9 9) u43 43),Z2287,(R Z4227 u86 86),(R Z6941 u104 104)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z2849 u56 56),(R (R Z5123 u84 84) u117 117),(R Z7491 u28 28)⟩,⟨Z1427,Z3385,(R (R (R Z5611 u42 42) u106 106) u114 114),Z1427⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1921 u102 102) u117 117),Z3803,(R Z6801 u104 104)⟩,⟨(R Z647 u78 78),Z2401,Z4466,(R Z6988 u88 88)⟩,⟨(R Z1044 u29 29),(R u57 Z3019 57),(R Z5167 u84 84),(R Z7541 u104 104)⟩,⟨(R u93 Z1580 93),Z3498,(R (R (R (R Z5711 u42 42) u102 102) u106 106) u114 114),(R u93 Z1580 93)⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z2018 71),Z3875,(R Z6833 u88 88)⟩,⟨(R u71 Z736 71),(R Z2478 u64 64),(R (R (R (R Z4774 u12 12) u42 42) u86 86) u106 106),Z7300⟩,⟨(R u7 Z1139 7),(R (R Z3120 u122 122) u128 128),(R (R (R Z5270 u42 42) u86 86) u106 106),(R Z7593 u28 28)⟩,⟨Z1659,Z3564,(R (R (R Z5774 u42 42) u106 106) u114 114),Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1791 u43 43),Z3642,(R Z6720 u88 88)⟩,⟨(R u7 Z343 7),(R u107 Z2240 107),(R (R (R Z4011 u12 12) u42 42) u106 106),(R Z6912 u104 104)⟩,⟨(R u65 Z843 65),(R u116 Z2649 116),(R (R Z5066 u84 84) u86 86),(R Z7387 u119 119)⟩,⟨Z1341,Z3351,(R (R (R Z5469 u42 42) u106 106) u117 117),(R Z7808 u104 104)⟩⟩,⟨⟨Z141,(R u116 Z1852 116),Z3733,(R Z6768 u88 88)⟩,⟨Z540,Z2313,(R (R Z4330 u42 42) u106 106),Z6952⟩,⟨Z940,(R u57 Z2939 57),(R (R (R (R Z5138 u42 42) u84 84) u102 102) u106 106),Z7506⟩,⟨(R (R Z1442 u84 84) u90 90),Z3422,Z5627,(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1937,Z3825,(R Z6808 u28 28)⟩,⟨(R u14 Z667 14),Z2430,(R Z4490 u114 114),(R Z7183 u104 104)⟩,⟨(R (R Z1072 u86 86) u117 117),(R u57 Z3033 57),(R Z5176 u84 84),(R Z7557 u104 104)⟩,⟨(R u93 Z1595 93),Z3515,(R Z5736 u102 102),(R u93 Z1595 93)⟩⟩,⟨⟨(R u71 Z319 71),Z2048,Z3879,(R Z6841 u28 28)⟩,⟨(R u71 Z749 71),(R (R Z2505 u104 104) u128 128),(R Z4830 u12 12),(R Z7322 u28 28)⟩,⟨(R u7 Z1146 7),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R (R Z5275 u42 42) u86 86) u106 106),Z7608⟩,⟨(R u1 Z1672 1),Z3572,(R (R Z5781 u42 42) u106 106),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1819,Z3651,(R Z6730 u119 119)⟩,⟨(R u71 Z365 71),(R (R (R Z2264 u12 12) u42 42) u43 43),(R Z4142 u84 84),Z6920⟩,⟨(R u26 Z873 26),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z5094 u84 84),(R Z7413 u28 28)⟩,⟨(R Z1365 u28 28),Z3357,(R Z5488 u114 114),(R Z1365 u28 28)⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),Z1859,Z3763,(R Z6778 u119 119)⟩,⟨Z589,(R (R Z2342 u110 110) u125 125),Z4422,Z6964⟩,⟨Z969,(R u57 Z2944 57),(R (R (R Z5149 u42 42) u84 84) u106 106),(R (R Z7517 u88 88) u104 104)⟩,⟨(R u93 Z1485 93),Z3428,(R (R (R Z5653 u42 42) u102 102) u106 106),(R u93 Z1485 93)⟩⟩,⟨⟨(R Z270 u2 2),(R u7 Z1986 7),Z3854,(R Z6813 u104 104)⟩,⟨(R u7 Z713 7),Z2441,(R (R Z4571 u42 42) u106 106),(R Z7216 u88 88)⟩,⟨Z1088,(R u121 Z3055 121),(R Z5214 u86 86),(R (R Z7583 u88 88) u104 104)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3524,(R (R Z5763 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z2105 u9 9) u42 42) u43 43),Z3883,(R Z6858 u104 104)⟩,⟨(R Z783 u12 12),(R u57 Z2518 57),(R (R (R Z4860 u12 12) u42 42) u106 106),(R Z7331 u119 119)⟩,⟨(R u71 Z1169 71),(R Z3234 u64 64),(R (R Z5298 u86 86) u114 114),Z7619⟩,⟨(R u65 Z1700 65),Z3611,(R Z5817 u114 114),(R u65 Z1700 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1759 u102 102) u106 106) u114 114),Z3617,(R Z5838 u114 114)⟩,⟨(R u7 Z336 7),(R u107 Z2223 107),(R (R Z3983 u12 12) u86 86),(R Z6874 u104 104)⟩,⟨(R Z806 u78 78),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4877 u12 12) u114 114),(R Z7342 u119 119)⟩,⟨(R Z1205 u56 56),Z3319,Z5438,(R (R Z7718 u88 88) u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1827,Z3689,Z6757⟩,⟨(R u65 Z431 65),(R u107 Z2278 107),(R Z4195 u86 86),(R Z6931 u119 119)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z2842,(R (R (R Z5117 u42 42) u84 84) u106 106),Z7454⟩,⟨Z1391,Z3378,(R Z5606 u102 102),Z1391⟩⟩,⟨⟨(R Z191 u84 84),Z1893,Z3783,Z6798⟩,⟨Z597,(R u62 Z2362 62),Z4450,(R Z6981 u119 119)⟩,⟨(R (R Z992 u28 28) u52 52),(R u121 Z2962 121),(R (R (R Z5155 u42 42) u84 84) u106 106),(R (R Z7526 u28 28) u104 104)⟩,⟨Z1553,Z3469,(R (R Z5670 u42 42) u106 106),Z1553⟩⟩,⟨⟨(R u7 Z308 7),(R u7 Z1995 7),Z3868,(R Z6828 u119 119)⟩,⟨(R u7 Z723 7),Z2463,(R (R (R Z4751 u12 12) u84 84) u86 86),(R Z7267 u104 104)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5248 u42 42) u86 86) u106 106),(R Z7590 u28 28)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z3547,(R (R (R Z5770 u42 42) u106 106) u117 117),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1764 u102 102) u106 106) u114 114),Z3632,(R Z6539 u28 28)⟩,⟨(R u7 Z340 7),(R u107 Z2237 107),(R Z4002 u12 12),(R Z6906 u88 88)⟩,⟨(R u1 Z819 1),(R Z2637 u52 52),(R (R Z5060 u84 84) u86 86),(R (R Z7352 u88 88) u119 119)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z3327,(R (R Z5465 u42 42) u106 106),(R (R Z7749 u28 28) u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1836,Z3696,Z6765⟩,⟨(R u107 Z523 107),Z2295,(R (R Z4231 u86 86) u114 114),Z6946⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R Z2850 u56 56),(R Z5125 u84 84),Z7495⟩,⟨Z1430,Z3386,(R (R Z5612 u42 42) u106 106),Z1430⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1923 u117 117),Z3818,Z6802⟩,⟨(R u14 (R u10 Z653 10) 14),Z2411,(R (R Z4474 u42 42) u106 106),Z7176⟩,⟨Z1046,(R u57 Z3020 57),(R Z5170 u84 84),Z7542⟩,⟨(R u93 Z1583 93),Z3505,(R (R (R Z5712 u42 42) u102 102) u106 106),(R u93 Z1583 93)⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z2021 71),Z3876,(R Z6835 u88 88)⟩,⟨(R u71 Z739 71),(R Z2480 u64 64),(R (R Z4776 u12 12) u86 86),(R Z7310 u28 28)⟩,⟨(R u7 Z1141 7),(R u62 (R u57 Z3125 57) 62),(R (R (R (R Z5271 u42 42) u86 86) u106 106) u114 114),(R Z7594 u28 28)⟩,⟨(R u1 Z1663 1),Z3566,(R (R (R (R Z5775 u42 42) u106 106) u114 114) u117 117),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u107 Z1799 107),Z3644,Z6723⟩,⟨(R u7 Z344 7),(R u107 Z2241 107),(R (R Z4123 u84 84) u86 86),(R Z6916 u119 119)⟩,⟨(R u65 Z845 65),(R u120 (R u116 Z2697 116) 120),(R (R Z5068 u84 84) u86 86),(R (R Z7391 u104 104) u119 119)⟩,⟨Z1358,Z3352,(R (R Z5471 u42 42) u106 106),(R Z7823 u104 104)⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),Z1853,Z3754,Z6772⟩,⟨Z577,Z2316,(R (R Z4331 u42 42) u106 106),Z6953⟩,⟨(R Z964 u84 84),(R u57 Z2940 57),(R (R (R Z5142 u84 84) u102 102) u114 114),(R (R Z7512 u28 28) u88 88)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3424,(R Z5632 u114 114),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z1950 u54 54),Z3830,Z6810⟩,⟨(R (R u14 Z676 14) u30 30),(R u107 Z2433 107),Z4494,Z7195⟩,⟨Z1077,(R u121 Z3045 121),(R (R Z5178 u84 84) u114 114),(R Z7568 u28 28)⟩,⟨Z1604,Z3517,(R (R Z5738 u102 102) u114 114),Z1604⟩⟩,⟨⟨(R u71 Z320 71),Z2052,Z3880,(R (R Z6843 u28 28) u104 104)⟩,⟨(R u71 Z751 71),(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z4833 u12 12),Z7326⟩,⟨(R u7 Z1148 7),Z3211,(R Z5287 u86 86),(R Z7613 u104 104)⟩,⟨(R u65 Z1689 65),Z3574,(R (R Z5782 u42 42) u106 106),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1820,Z3661,Z6748⟩,⟨(R (R Z386 u88 88) u104 104),(R u107 Z2274 107),(R (R (R Z4150 u42 42) u84 84) u106 106),(R Z6921 u88 88)⟩,⟨(R u26 Z875 26),Z2735,(R Z5095 u84 84),Z7416⟩,⟨Z1372,Z3359,(R Z5494 u114 114),Z1372⟩⟩,⟨⟨Z185,(R u116 Z1860 116),Z3776,Z6785⟩,⟨Z590,(R Z2347 u125 125),Z4441,(R Z6966 u104 104)⟩,⟨Z971,(R u57 Z2946 57),(R (R (R Z5150 u42 42) u84 84) u106 106),(R Z7518 u88 88)⟩,⟨(R u93 Z1487 93),Z3430,(R (R Z5664 u42 42) u106 106),(R u93 Z1487 93)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R u7 Z1987 7),Z3858,Z6814⟩,⟨(R u7 Z714 7),(R u107 Z2444 107),(R (R Z4582 u42 42) u106 106),(R Z7217 u28 28)⟩,⟨(R Z1097 u30 30),(R u121 (R u107 Z3056 107) 121),(R (R Z5216 u86 86) u114 114),(R Z7584 u88 88)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3525,(R (R Z5766 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R u121 (R u107 Z2121 107) 121),Z3886,Z6859⟩,⟨Z801,(R u57 Z2521 57),(R (R (R (R Z4862 u12 12) u42 42) u106 106) u114 114),(R Z7332 u88 88)⟩,⟨(R u71 Z1172 71),(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z5432 u102 102),(R Z7623 u104 104)⟩,⟨(R u65 Z1701 65),Z3613,Z5821,(R u65 Z1701 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12440 ok12440)
